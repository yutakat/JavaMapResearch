package io.github.maps.impl.masstree;

import java.nio.charset.StandardCharsets;
import java.util.AbstractMap;
import java.util.AbstractSet;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.Set;
import java.util.function.BiConsumer;

/**
 * **Masstree ({@code MasstreeMap<V>})**: faithful in-memory Java 25 implementation of Masstree
 * (Mao, Kohler &amp; Morris, *EuroSys 2012*) — a **trie of B+-Trees over 8-byte ({@code long}) key
 * slices** with prefix-compressed multi-layer descent, 64-bit permutation words ({@code perm}),
 * and linked leaf chains per layer.
 *
 * <h3>Architecture</h3>
 * <ul>
 *   <li><b>8-byte {@code long} slice B+-Trees (fanout {@code WIDTH = 15})</b>: each layer indexes
 *       the next 8 bytes of the key as an unsigned big-endian {@code long ikey}. Shared 8-byte
 *       prefixes (e.g., 109-byte URLs) are stored once in upper layers and only split into deeper
 *       layers when two distinct keys collide on the same 8-byte {@code ikey} with remaining suffix
 *       bytes.</li>
 *   <li><b>Exact unsigned byte lexicographic order</b>: within a {@link LeafNode}, entries are
 *       ordered by {@code (unsigned ikey, keylenx)} where {@code 0..8} denote exact inline lengths
 *       and {@code KEYLENX_SUFFIX (64)} / {@code KEYLENX_LAYER (128)} denote {@code > 8}-byte keys
 *       (with {@code KEYLENX_SUFFIX} and {@code KEYLENX_LAYER} mutually exclusive per {@code ikey}).</li>
 *   <li><b>Zero-allocation ASCII {@link #get}</b>: packs 8-byte {@code ikey}s directly from
 *       {@code String.charAt} without allocating a {@code byte[]} key buffer.</li>
 *   <li><b>64-bit {@code perm} word</b>: stores count ({@code bits 0..3}) + 15 × 4-bit logical-to-physical
 *       slot indices, avoiding array shifting on {@code put()} while keeping logical traversal sorted.</li>
 * </ul>
 */
public final class MasstreeMap<V> extends AbstractMap<String, V> {

    /** Classic Masstree B+-Tree node fanout (15 keys, 16 children in interior nodes). */
    public static final int WIDTH = 15;

    private static final int KEYLENX_SUFFIX = 64;
    private static final int KEYLENX_LAYER  = 128;
    private static final byte[] EMPTY_BYTES = new byte[0];

    private sealed interface Node permits InteriorNode, LeafNode {}

    private static final class InteriorNode implements Node {
        int nKeys;
        final long[] ikeys = new long[WIDTH];
        final Node[] children = new Node[WIDTH + 1];
    }

    private static final class LeafNode implements Node {
        long perm; // bits 0..3 = count (0..15); bits 4*(i+1)..4*(i+1)+3 = physical slot for logical pos i
        final long[] ikeys = new long[WIDTH];
        final byte[] keylenx = new byte[WIDTH];
        final Object[] vals = new Object[WIDTH]; // V for inline/suffix, or next-layer root Node for KEYLENX_LAYER
        byte[][] suffixes; // lazily allocated only when at least one slot has KEYLENX_SUFFIX
        LeafNode next;

        int count() {
            return (int) (perm & 0xFL);
        }

        int slotAt(int logicalPos) {
            return (int) ((perm >>> ((logicalPos + 1) << 2)) & 0xFL);
        }

        int findFreeSlot() {
            int n = count();
            int used = 0;
            for (int i = 0; i < n; i++) {
                used |= 1 << slotAt(i);
            }
            return Integer.numberOfTrailingZeros(~used);
        }

        void insertPermAt(int logicalPos, int physSlot) {
            int n = count();
            int shift = (logicalPos + 1) << 2;
            long lowMask = (1L << shift) - 1L;
            long low = perm & lowMask;
            long high = perm & ~lowMask;
            long updated = (low & ~0xFL) | (n + 1L) | ((long) physSlot << shift) | (high << 4);
            this.perm = updated;
        }

        void removePermAt(int logicalPos) {
            int n = count();
            int shift = (logicalPos + 1) << 2;
            long lowMask = (1L << shift) - 1L;
            long low = perm & lowMask;
            long high = (perm >>> 4) & ~lowMask;
            this.perm = (low & ~0xFL) | (n - 1L) | high;
        }

        void setSuffix(int physSlot, byte[] suf) {
            if (suffixes == null) suffixes = new byte[WIDTH][];
            suffixes[physSlot] = suf;
        }
    }

    private Node root;
    private int size;
    private boolean allFastAscii = true;

    // Mutation scratch
    private Object oldValue;
    private boolean found;
    private long splitKey;
    private Node splitRight;

    public MasstreeMap() {
        this.root = new LeafNode();
    }

    @SuppressWarnings("unchecked")
    public static <V> MasstreeMap<V> fromObjectArrays(Object[] keys, Object[] vals) {
        MasstreeMap<V> m = new MasstreeMap<>();
        for (int i = 0; i < keys.length; i++) {
            m.put((String) keys[i], (V) vals[i]);
        }
        return m;
    }

    @Override public int size() { return size; }
    @Override public boolean isEmpty() { return size == 0; }

    @Override
    public void clear() {
        root = new LeafNode();
        size = 0;
        allFastAscii = true;
    }

    /* ===================== Hot-Path Lookup (0 B/op for ASCII) ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public V get(Object key) {
        if (!(key instanceof String s) || size == 0) return null;
        if (allFastAscii) {
            int slen = s.length();
            for (int i = 0; i < slen; i++) {
                if (s.charAt(i) > 0x7F) return null;
            }
            return (V) getAscii(s, slen);
        }
        byte[] kb = s.getBytes(StandardCharsets.UTF_8);
        return (V) getBytes(kb, 0, kb.length);
    }

    @Override
    public boolean containsKey(Object key) {
        return get(key) != null || containsKeySlow(key);
    }

    private boolean containsKeySlow(Object key) {
        if (!(key instanceof String s) || size == 0) return false;
        byte[] kb = s.getBytes(StandardCharsets.UTF_8);
        return containsBytes(kb, 0, kb.length);
    }

    private Object getAscii(String s, int slen) {
        Node layerRoot = this.root;
        int depth = 0;
        while (true) {
            int rem = slen - depth;
            long ikey = packIkeyAscii(s, depth, rem);
            int targetKlx = (rem > 8) ? KEYLENX_SUFFIX : rem;

            LeafNode leaf = descendToLeaf(layerRoot, ikey);
            long perm = leaf.perm;
            int n = (int) (perm & 0xFL);
            int lo = 0, hi = n - 1;
            while (lo <= hi) {
                int mid = (lo + hi) >>> 1;
                int slot = (int) ((perm >>> ((mid + 1) << 2)) & 0xFL);
                int cmp = Long.compareUnsigned(leaf.ikeys[slot], ikey);
                if (cmp == 0) {
                    int klx = leaf.keylenx[slot] & 0xFF;
                    if (klx == targetKlx) {
                        if (klx <= 8) return leaf.vals[slot];
                        byte[] suf = leaf.suffixes[slot];
                        int sufRem = rem - 8;
                        if (suf.length != sufRem) return null;
                        for (int i = 0; i < sufRem; i++) {
                            if ((suf[i] & 0xFF) != s.charAt(depth + 8 + i)) return null;
                        }
                        return leaf.vals[slot];
                    }
                    if (klx == KEYLENX_LAYER && rem > 8) {
                        layerRoot = (Node) leaf.vals[slot];
                        depth += 8;
                        break;
                    }
                    cmp = Integer.compare(klx, targetKlx);
                }
                if (cmp < 0) lo = mid + 1;
                else hi = mid - 1;
            }
            if (lo > hi) return null;
        }
    }

    @SuppressWarnings("unchecked")
    public V getBytes(byte[] key) {
        Objects.requireNonNull(key, "key");
        return (V) getBytes(key, 0, key.length);
    }

    private Object getBytes(byte[] key, int off, int len) {
        Node layerRoot = this.root;
        int depth = 0;
        while (true) {
            int rem = len - depth;
            long ikey = packIkeyBytes(key, off + depth, rem);
            int targetKlx = (rem > 8) ? KEYLENX_SUFFIX : rem;

            LeafNode leaf = descendToLeaf(layerRoot, ikey);
            long perm = leaf.perm;
            int n = (int) (perm & 0xFL);
            int lo = 0, hi = n - 1;
            while (lo <= hi) {
                int mid = (lo + hi) >>> 1;
                int slot = (int) ((perm >>> ((mid + 1) << 2)) & 0xFL);
                int cmp = Long.compareUnsigned(leaf.ikeys[slot], ikey);
                if (cmp == 0) {
                    int klx = leaf.keylenx[slot] & 0xFF;
                    if (klx == targetKlx) {
                        if (klx <= 8) return leaf.vals[slot];
                        byte[] suf = leaf.suffixes[slot];
                        int sufRem = rem - 8;
                        return (suf.length == sufRem && Arrays.equals(suf, 0, sufRem, key, off + depth + 8, off + len))
                                ? leaf.vals[slot]
                                : null;
                    }
                    if (klx == KEYLENX_LAYER && rem > 8) {
                        layerRoot = (Node) leaf.vals[slot];
                        depth += 8;
                        break;
                    }
                    cmp = Integer.compare(klx, targetKlx);
                }
                if (cmp < 0) lo = mid + 1;
                else hi = mid - 1;
            }
            if (lo > hi) return null;
        }
    }

    private boolean containsBytes(byte[] key, int off, int len) {
        Node layerRoot = this.root;
        int depth = 0;
        while (true) {
            int rem = len - depth;
            long ikey = packIkeyBytes(key, off + depth, rem);
            int targetKlx = (rem > 8) ? KEYLENX_SUFFIX : rem;

            LeafNode leaf = descendToLeaf(layerRoot, ikey);
            long perm = leaf.perm;
            int n = (int) (perm & 0xFL);
            int lo = 0, hi = n - 1;
            while (lo <= hi) {
                int mid = (lo + hi) >>> 1;
                int slot = (int) ((perm >>> ((mid + 1) << 2)) & 0xFL);
                int cmp = Long.compareUnsigned(leaf.ikeys[slot], ikey);
                if (cmp == 0) {
                    int klx = leaf.keylenx[slot] & 0xFF;
                    if (klx == targetKlx) {
                        if (klx <= 8) return true;
                        byte[] suf = leaf.suffixes[slot];
                        int sufRem = rem - 8;
                        return suf.length == sufRem && Arrays.equals(suf, 0, sufRem, key, off + depth + 8, off + len);
                    }
                    if (klx == KEYLENX_LAYER && rem > 8) {
                        layerRoot = (Node) leaf.vals[slot];
                        depth += 8;
                        break;
                    }
                    cmp = Integer.compare(klx, targetKlx);
                }
                if (cmp < 0) lo = mid + 1;
                else hi = mid - 1;
            }
            if (lo > hi) return false;
        }
    }

    private static LeafNode descendToLeaf(Node node, long ikey) {
        while (node instanceof InteriorNode in) {
            int n = in.nKeys;
            int lo = 0, hi = n;
            while (lo < hi) {
                int mid = (lo + hi) >>> 1;
                if (Long.compareUnsigned(in.ikeys[mid], ikey) <= 0) lo = mid + 1;
                else hi = mid;
            }
            node = in.children[lo];
        }
        return (LeafNode) node;
    }

    /* ===================== Put (Multi-Layer Split + B+-Tree Split) ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public V put(String key, V value) {
        Objects.requireNonNull(key, "null keys are not supported");
        if (allFastAscii) {
            int slen = key.length();
            for (int i = 0; i < slen; i++) {
                if (key.charAt(i) > 0x7F) { allFastAscii = false; break; }
            }
        }
        byte[] kb = key.getBytes(StandardCharsets.UTF_8);
        return putBytes(kb, value);
    }

    @SuppressWarnings("unchecked")
    public V putBytes(byte[] key, V value) {
        Objects.requireNonNull(key, "key");
        found = false;
        oldValue = null;
        this.root = putInLayer(this.root, key, 0, value);
        if (!found) size++;
        return (V) oldValue;
    }

    private Node putInLayer(Node layerRoot, byte[] key, int depth, Object value) {
        splitRight = null;
        insertIntoBTree(layerRoot, key, depth, value);
        if (splitRight != null) {
            InteriorNode newRoot = new InteriorNode();
            newRoot.nKeys = 1;
            newRoot.ikeys[0] = splitKey;
            newRoot.children[0] = layerRoot;
            newRoot.children[1] = splitRight;
            splitRight = null;
            return newRoot;
        }
        return layerRoot;
    }

    private void insertIntoBTree(Node node, byte[] key, int depth, Object value) {
        if (node instanceof InteriorNode in) {
            int rem = key.length - depth;
            long ikey = packIkeyBytes(key, depth, rem);
            int lo = 0, hi = in.nKeys;
            while (lo < hi) {
                int mid = (lo + hi) >>> 1;
                if (Long.compareUnsigned(in.ikeys[mid], ikey) <= 0) lo = mid + 1;
                else hi = mid;
            }
            insertIntoBTree(in.children[lo], key, depth, value);
            if (splitRight != null) {
                insertChildIntoInterior(in, lo, splitKey, splitRight);
            }
            return;
        }

        LeafNode leaf = (LeafNode) node;
        int rem = key.length - depth;
        long ikey = packIkeyBytes(key, depth, rem);
        int targetKlx = (rem > 8) ? KEYLENX_SUFFIX : rem;

        long perm = leaf.perm;
        int n = (int) (perm & 0xFL);
        int lo = 0, hi = n - 1;
        while (lo <= hi) {
            int mid = (lo + hi) >>> 1;
            int slot = (int) ((perm >>> ((mid + 1) << 2)) & 0xFL);
            int cmp = Long.compareUnsigned(leaf.ikeys[slot], ikey);
            if (cmp == 0) {
                int klx = leaf.keylenx[slot] & 0xFF;
                if (klx == targetKlx) {
                    if (klx <= 8) {
                        oldValue = leaf.vals[slot];
                        leaf.vals[slot] = value;
                        found = true;
                        return;
                    }
                    // Both have > 8 bytes with same 8-byte ikey!
                    byte[] oldSuf = leaf.suffixes[slot];
                    int newSufLen = rem - 8;
                    if (oldSuf.length == newSufLen && Arrays.equals(oldSuf, 0, newSufLen, key, depth + 8, key.length)) {
                        oldValue = leaf.vals[slot];
                        leaf.vals[slot] = value;
                        found = true;
                        return;
                    }
                    // Suffix collision on same 8-byte ikey -> create next-layer B+-Tree!
                    Object oldVal = leaf.vals[slot];
                    leaf.suffixes[slot] = null;
                    LeafNode nextLayer = new LeafNode();
                    Node subRoot = createNextLayer(nextLayer, oldSuf, oldVal, key, depth + 8, value);
                    leaf.keylenx[slot] = (byte) KEYLENX_LAYER;
                    leaf.vals[slot] = subRoot;
                    return;
                }
                if (klx == KEYLENX_LAYER && rem > 8) {
                    Node sub = (Node) leaf.vals[slot];
                    leaf.vals[slot] = putInLayer(sub, key, depth + 8, value);
                    return;
                }
                cmp = Integer.compare(klx, targetKlx);
            }
            if (cmp < 0) lo = mid + 1;
            else hi = mid - 1;
        }

        // Insert new entry at logical position `lo`
        byte[] newSuf = (rem > 8) ? Arrays.copyOfRange(key, depth + 8, key.length) : null;
        if (n < WIDTH) {
            int phys = leaf.findFreeSlot();
            leaf.ikeys[phys] = ikey;
            leaf.keylenx[phys] = (byte) targetKlx;
            leaf.vals[phys] = value;
            if (newSuf != null) leaf.setSuffix(phys, newSuf);
            leaf.insertPermAt(lo, phys);
            return;
        }

        // Leaf full (n == WIDTH) -> split leaf into leaf (left) and rightLeaf!
        splitLeafAndInsert(leaf, lo, ikey, targetKlx, value, newSuf);
    }

    private Node createNextLayer(LeafNode nextLeaf, byte[] oldSuf, Object oldVal,
                                 byte[] newKey, int newOff, Object newVal) {
        // Insert oldSuf at depth 0 of nextLeaf, then newKey[newOff..]
        int oldLen = oldSuf.length;
        long oldIkey = packIkeyBytes(oldSuf, 0, oldLen);
        int oldKlx = (oldLen > 8) ? KEYLENX_SUFFIX : oldLen;
        nextLeaf.ikeys[0] = oldIkey;
        nextLeaf.keylenx[0] = (byte) oldKlx;
        nextLeaf.vals[0] = oldVal;
        if (oldLen > 8) nextLeaf.setSuffix(0, Arrays.copyOfRange(oldSuf, 8, oldLen));
        nextLeaf.perm = 1L; // count=1, slot 0 at pos 0

        // Now insert newKey[newOff..] into this new layer (may recurse if next 8 bytes also match!)
        return putInLayer(nextLeaf, newKey, newOff, newVal);
    }

    private void splitLeafAndInsert(LeafNode left, int insPos, long insIkey, int insKlx,
                                    Object insVal, byte[] insSuf) {
        int total = WIDTH + 1;
        long[] allIkeys = new long[total];
        byte[] allKlx = new byte[total];
        Object[] allVals = new Object[total];
        byte[][] allSufs = new byte[total][];

        int src = 0;
        for (int i = 0; i < total; i++) {
            if (i == insPos) {
                allIkeys[i] = insIkey;
                allKlx[i] = (byte) insKlx;
                allVals[i] = insVal;
                allSufs[i] = insSuf;
            } else {
                int s = left.slotAt(src++);
                allIkeys[i] = left.ikeys[s];
                allKlx[i] = left.keylenx[s];
                allVals[i] = left.vals[s];
                allSufs[i] = (left.suffixes != null) ? left.suffixes[s] : null;
            }
        }

        // Choose split point `mid` so identical ikeys stay on the same side of separator `allIkeys[mid]`!
        int mid = total >>> 1; // 8
        while (mid < total && allIkeys[mid] == allIkeys[mid - 1]) mid++;
        if (mid == total) {
            mid = total >>> 1;
            while (mid > 1 && allIkeys[mid] == allIkeys[mid - 1]) mid--;
        }

        // Rebuild left with [0 .. mid-1]
        left.perm = 0L;
        if (left.suffixes != null) Arrays.fill(left.suffixes, null);
        Arrays.fill(left.vals, null);
        for (int i = 0; i < mid; i++) {
            left.ikeys[i] = allIkeys[i];
            left.keylenx[i] = allKlx[i];
            left.vals[i] = allVals[i];
            if (allSufs[i] != null) left.setSuffix(i, allSufs[i]);
            left.insertPermAt(i, i);
        }

        // Build right with [mid .. total-1]
        LeafNode right = new LeafNode();
        int rCnt = total - mid;
        for (int i = 0; i < rCnt; i++) {
            int j = mid + i;
            right.ikeys[i] = allIkeys[j];
            right.keylenx[i] = allKlx[j];
            right.vals[i] = allVals[j];
            if (allSufs[j] != null) right.setSuffix(i, allSufs[j]);
            right.insertPermAt(i, i);
        }
        right.next = left.next;
        left.next = right;

        this.splitKey = allIkeys[mid];
        this.splitRight = right;
    }

    private void insertChildIntoInterior(InteriorNode in, int childIdx, long sepKey, Node rightChild) {
        int n = in.nKeys;
        if (n < WIDTH) {
            for (int i = n; i > childIdx; i--) {
                in.ikeys[i] = in.ikeys[i - 1];
                in.children[i + 1] = in.children[i];
            }
            in.ikeys[childIdx] = sepKey;
            in.children[childIdx + 1] = rightChild;
            in.nKeys = n + 1;
            this.splitRight = null;
            return;
        }
        // Interior node full (n == WIDTH) -> split into left (7 keys) + promoted key + right (8 keys)
        long[] ks = new long[WIDTH + 1];
        Node[] chs = new Node[WIDTH + 2];
        chs[0] = in.children[0];
        for (int i = 0, j = 0; i < WIDTH + 1; i++) {
            if (i == childIdx) {
                ks[i] = sepKey;
                chs[i + 1] = rightChild;
            } else {
                ks[i] = in.ikeys[j];
                chs[i + 1] = in.children[j + 1];
                j++;
            }
        }
        int mid = WIDTH >>> 1; // 7
        long promote = ks[mid];
        in.nKeys = mid;
        System.arraycopy(ks, 0, in.ikeys, 0, mid);
        System.arraycopy(chs, 0, in.children, 0, mid + 1);
        Arrays.fill(in.children, mid + 1, WIDTH + 1, null);

        InteriorNode right = new InteriorNode();
        int rKeys = WIDTH - mid; // 8
        right.nKeys = rKeys;
        System.arraycopy(ks, mid + 1, right.ikeys, 0, rKeys);
        System.arraycopy(chs, mid + 1, right.children, 0, rKeys + 1);

        this.splitKey = promote;
        this.splitRight = right;
    }

    /* ===================== Remove ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public V remove(Object key) {
        if (!(key instanceof String s) || size == 0) return null;
        byte[] kb = s.getBytes(StandardCharsets.UTF_8);
        found = false;
        oldValue = null;
        removeInLayer(this.root, kb, 0);
        if (found) size--;
        return (V) oldValue;
    }

    private void removeInLayer(Node layerRoot, byte[] key, int depth) {
        int rem = key.length - depth;
        long ikey = packIkeyBytes(key, depth, rem);
        int targetKlx = (rem > 8) ? KEYLENX_SUFFIX : rem;

        LeafNode leaf = descendToLeaf(layerRoot, ikey);
        long perm = leaf.perm;
        int n = (int) (perm & 0xFL);
        int lo = 0, hi = n - 1;
        while (lo <= hi) {
            int mid = (lo + hi) >>> 1;
            int slot = (int) ((perm >>> ((mid + 1) << 2)) & 0xFL);
            int cmp = Long.compareUnsigned(leaf.ikeys[slot], ikey);
            if (cmp == 0) {
                int klx = leaf.keylenx[slot] & 0xFF;
                if (klx == targetKlx) {
                    if (klx <= 8) {
                        oldValue = leaf.vals[slot];
                        leaf.vals[slot] = null;
                        leaf.removePermAt(mid);
                        found = true;
                        return;
                    }
                    byte[] suf = leaf.suffixes[slot];
                    int sufRem = rem - 8;
                    if (suf.length == sufRem && Arrays.equals(suf, 0, sufRem, key, depth + 8, key.length)) {
                        oldValue = leaf.vals[slot];
                        leaf.vals[slot] = null;
                        leaf.suffixes[slot] = null;
                        leaf.removePermAt(mid);
                        found = true;
                    }
                    return;
                }
                if (klx == KEYLENX_LAYER && rem > 8) {
                    removeInLayer((Node) leaf.vals[slot], key, depth + 8);
                    return;
                }
                cmp = Integer.compare(klx, targetKlx);
            }
            if (cmp < 0) lo = mid + 1;
            else hi = mid - 1;
        }
    }

    /* ===================== Ordered Iteration & Range Scan ===================== */

    @Override
    public void forEach(BiConsumer<? super String, ? super V> action) {
        Objects.requireNonNull(action);
        if (size == 0) return;
        byte[][] pathHolder = {new byte[256]};
        forEachLayer(this.root, pathHolder, 0, action);
    }

    @SuppressWarnings("unchecked")
    private void forEachLayer(Node layerRoot, byte[][] pathHolder, int depth,
                              BiConsumer<? super String, ? super V> action) {
        Node cur = layerRoot;
        while (cur instanceof InteriorNode in) cur = in.children[0];
        LeafNode leaf = (LeafNode) cur;
        while (leaf != null) {
            long perm = leaf.perm;
            int n = (int) (perm & 0xFL);
            for (int i = 0; i < n; i++) {
                int slot = (int) ((perm >>> ((i + 1) << 2)) & 0xFL);
                long ikey = leaf.ikeys[slot];
                int klx = leaf.keylenx[slot] & 0xFF;
                if (klx <= 8) {
                    ensureBuf(pathHolder, depth + klx);
                    unpackIkey(ikey, klx, pathHolder[0], depth);
                    action.accept(decodeKey(pathHolder[0], depth + klx), (V) leaf.vals[slot]);
                } else if (klx == KEYLENX_SUFFIX) {
                    byte[] suf = leaf.suffixes[slot];
                    int total = depth + 8 + suf.length;
                    ensureBuf(pathHolder, total);
                    unpackIkey(ikey, 8, pathHolder[0], depth);
                    System.arraycopy(suf, 0, pathHolder[0], depth + 8, suf.length);
                    action.accept(decodeKey(pathHolder[0], total), (V) leaf.vals[slot]);
                } else { // KEYLENX_LAYER
                    ensureBuf(pathHolder, depth + 8);
                    unpackIkey(ikey, 8, pathHolder[0], depth);
                    forEachLayer((Node) leaf.vals[slot], pathHolder, depth + 8, action);
                }
            }
            leaf = leaf.next;
        }
    }

    /** Scans up to {@code limit} entries with {@code key >= start} in exact unsigned byte order. */
    public int rangeScan(byte[] start, int limit, BiConsumer<byte[], V> consumer) {
        Objects.requireNonNull(consumer);
        if (size == 0 || limit <= 0) return 0;
        byte[] bound = (start == null) ? EMPTY_BYTES : start;
        byte[][] pathHolder = {new byte[256]};
        int[] emitted = new int[1];
        rangeScanLayer(this.root, pathHolder, 0, bound, bound.length > 0, limit, emitted, consumer);
        return emitted[0];
    }

    @SuppressWarnings("unchecked")
    private void rangeScanLayer(Node layerRoot, byte[][] pathHolder, int depth, byte[] start,
                                boolean checkBound, int limit, int[] emitted,
                                BiConsumer<byte[], V> consumer) {
        if (emitted[0] >= limit) return;
        LeafNode leaf;
        int startPos = 0;
        if (!checkBound || start.length <= depth) {
            Node cur = layerRoot;
            while (cur instanceof InteriorNode in) cur = in.children[0];
            leaf = (LeafNode) cur;
            checkBound = false;
        } else {
            int sRem = start.length - depth;
            long sIkey = packIkeyBytes(start, depth, sRem);
            leaf = descendToLeaf(layerRoot, sIkey);
            long perm = leaf.perm;
            int n = (int) (perm & 0xFL);
            int lo = 0, hi = n;
            while (lo < hi) {
                int mid = (lo + hi) >>> 1;
                int slot = (int) ((perm >>> ((mid + 1) << 2)) & 0xFL);
                int cmp = Long.compareUnsigned(leaf.ikeys[slot], sIkey);
                if (cmp < 0) lo = mid + 1;
                else hi = mid;
            }
            startPos = lo;
        }

        while (leaf != null && emitted[0] < limit) {
            long perm = leaf.perm;
            int n = (int) (perm & 0xFL);
            for (int i = startPos; i < n && emitted[0] < limit; i++) {
                int slot = (int) ((perm >>> ((i + 1) << 2)) & 0xFL);
                long ikey = leaf.ikeys[slot];
                int klx = leaf.keylenx[slot] & 0xFF;
                if (klx <= 8) {
                    ensureBuf(pathHolder, depth + klx);
                    unpackIkey(ikey, klx, pathHolder[0], depth);
                    int total = depth + klx;
                    if (checkBound) {
                        if (Arrays.compareUnsigned(pathHolder[0], 0, total, start, 0, start.length) < 0) continue;
                        checkBound = false;
                    }
                    consumer.accept(Arrays.copyOf(pathHolder[0], total), (V) leaf.vals[slot]);
                    emitted[0]++;
                } else if (klx == KEYLENX_SUFFIX) {
                    byte[] suf = leaf.suffixes[slot];
                    int total = depth + 8 + suf.length;
                    ensureBuf(pathHolder, total);
                    unpackIkey(ikey, 8, pathHolder[0], depth);
                    System.arraycopy(suf, 0, pathHolder[0], depth + 8, suf.length);
                    if (checkBound) {
                        if (Arrays.compareUnsigned(pathHolder[0], 0, total, start, 0, start.length) < 0) continue;
                        checkBound = false;
                    }
                    consumer.accept(Arrays.copyOf(pathHolder[0], total), (V) leaf.vals[slot]);
                    emitted[0]++;
                } else { // KEYLENX_LAYER
                    ensureBuf(pathHolder, depth + 8);
                    unpackIkey(ikey, 8, pathHolder[0], depth);
                    boolean subCheck = checkBound;
                    if (subCheck) {
                        int sRem = start.length - depth;
                        long sIkey = packIkeyBytes(start, depth, sRem);
                        int cmp = Long.compareUnsigned(ikey, sIkey);
                        if (cmp > 0) subCheck = false;
                        else if (cmp < 0) continue;
                    }
                    rangeScanLayer((Node) leaf.vals[slot], pathHolder, depth + 8, start, subCheck, limit, emitted, consumer);
                    if (!subCheck || emitted[0] > 0) checkBound = false;
                }
            }
            startPos = 0;
            leaf = leaf.next;
        }
    }

    @Override
    public Set<Entry<String, V>> entrySet() {
        return new AbstractSet<>() {
            @Override public int size() { return MasstreeMap.this.size; }
            @Override public Iterator<Entry<String, V>> iterator() {
                List<Entry<String, V>> list = new ArrayList<>(MasstreeMap.this.size);
                MasstreeMap.this.forEach((k, v) -> list.add(new AbstractMap.SimpleImmutableEntry<>(k, v)));
                Iterator<Entry<String, V>> it = list.iterator();
                return new Iterator<>() {
                    private Entry<String, V> last;
                    @Override public boolean hasNext() { return it.hasNext(); }
                    @Override public Entry<String, V> next() {
                        if (!it.hasNext()) throw new NoSuchElementException();
                        last = it.next();
                        return last;
                    }
                    @Override public void remove() {
                        if (last == null) throw new IllegalStateException();
                        MasstreeMap.this.remove(last.getKey());
                        last = null;
                    }
                };
            }
        };
    }

    /** Returns {@code [interiorNodes, leafNodes, layerLinks, maxDepthLayers]}. */
    public int[] treeStats() {
        int[] st = new int[4];
        collectStats(this.root, 1, st);
        return st;
    }

    private void collectStats(Node node, int layer, int[] st) {
        if (layer > st[3]) st[3] = layer;
        if (node instanceof InteriorNode in) {
            st[0]++;
            for (int i = 0; i <= in.nKeys; i++) collectStats(in.children[i], layer, st);
        } else {
            LeafNode leaf = (LeafNode) node;
            st[1]++;
            int n = leaf.count();
            for (int i = 0; i < n; i++) {
                int slot = leaf.slotAt(i);
                if ((leaf.keylenx[slot] & 0xFF) == KEYLENX_LAYER) {
                    st[2]++;
                    collectStats((Node) leaf.vals[slot], layer + 1, st);
                }
            }
        }
    }

    /* ===================== 8-Byte Slice Packing Helpers ===================== */

    private static long packIkeyAscii(String s, int off, int rem) {
        int n = Math.min(8, rem);
        long w = 0L;
        for (int i = 0; i < n; i++) {
            w |= ((long) (s.charAt(off + i) & 0xFF)) << (56 - (i << 3));
        }
        return w;
    }

    private static long packIkeyBytes(byte[] b, int off, int rem) {
        int n = Math.min(8, rem);
        long w = 0L;
        for (int i = 0; i < n; i++) {
            w |= ((long) (b[off + i] & 0xFF)) << (56 - (i << 3));
        }
        return w;
    }

    private static void unpackIkey(long ikey, int len, byte[] dst, int dstOff) {
        for (int i = 0; i < len; i++) {
            dst[dstOff + i] = (byte) (ikey >>> (56 - (i << 3)));
        }
    }

    private static void ensureBuf(byte[][] holder, int need) {
        if (holder[0].length < need) {
            holder[0] = Arrays.copyOf(holder[0], Math.max(need, holder[0].length << 1));
        }
    }

    private String decodeKey(byte[] buf, int len) {
        return allFastAscii
                ? new String(buf, 0, len, StandardCharsets.ISO_8859_1)
                : new String(buf, 0, len, StandardCharsets.UTF_8);
    }
}

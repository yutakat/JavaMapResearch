package io.github.maps.impl.art;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.util.AbstractMap;
import java.util.AbstractSet;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Iterator;
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.Set;
import java.util.function.BiConsumer;

/**
 * Single-trie, key-absorbing two-level ordered map ({@code Map<String, Map<String, V>>}) backed by
 * a single flat Arena-packed Adaptive Radix Tree ({@code byte[][]` slabs + 128-bit `ByteVector`
 * `Node16` + chunked `byte[][] suffixArena`}).
 *
 * <p>Composite keys {@code (k1, k2)} are encoded as {@code enc(k1) + 0x01 + enc(k2)} (terminated
 * virtually by {@code 0x00}). Because {@code 0x01} never occurs inside {@code enc(k1)}, every
 * outer key {@code k1} corresponds to a unique, contiguous subtree handle inside the flat ART:
 * <ul>
 *   <li><b>Zero inner {@code Map} objects</b>: Eliminates all {@code G} inner {@code HashMap}/
 *       {@code TreeMap} headers, {@code Node[]} tables, and all {@code 2*N} retained {@code String}
 *       objects.</li>
 *   <li><b>Zero-copy {@link #get(Object) get(k1)} sub-map view</b>: Walks {@code k1 + 0x01} once
 *       without modifying the trie and returns a lightweight {@code 24 B} live {@link Map} view
 *       anchored directly at {@code subRoot}. Calling {@code subMap.get(k2)} descends straight from
 *       {@code subRoot} (never re-scanning {@code k1}!), and {@code subMap.forEach} scans only
 *       entries in group {@code k1} in ascending {@code k2} order.</li>
 *   <li><b>Zero-allocation 2-key fast paths</b>: {@link #get(String, String)},
 *       {@link #put(String, String, Object)}, {@link #remove(String, String)}, and
 *       {@link #forEachInGroup(String, BiConsumer)} operate directly on {@code (k1, k2)} with
 *       {@code 0 B/op} key concatenation.</li>
 * </ul>
 */
public final class TwoLevelArenaArtMap<V> extends AbstractMap<String, Map<String, V>> {

    private static final VarHandle INT_LE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private static final int SEP_BYTE = 1; // Strictly separates enc(k1) from enc(k2)
    private static final int END_BYTE = 0; // Virtual key terminator

    private static final int TAG_SHIFT = 29;
    private static final int ID_MASK = (1 << TAG_SHIFT) - 1;

    private static final int TAG_EMPTY = 0;
    private static final int TAG_LEAF = 1;
    private static final int TAG_NODE1 = 2;
    private static final int TAG_NODE4 = 3;
    private static final int TAG_NODE16 = 4;
    private static final int TAG_NODE48 = 5;
    private static final int TAG_NODE256 = 6;

    private static final int LEAF_SHIFT = 11;
    private static final int LEAF_CHUNK = 1 << LEAF_SHIFT;
    private static final int LEAF_MASK = LEAF_CHUNK - 1;

    private static final int SUF_SHIFT = 16;
    private static final int SUF_CHUNK = 1 << SUF_SHIFT;
    private static final int SUF_MASK = SUF_CHUNK - 1;
    private static final int SUFFIX_EMPTY = -1;
    private static final int SUFFIX_FREED = -2;

    // Node1: child(4), len(4), raw prefix bytes[0..15] at offset 8..23
    private static final int N1_STRIDE = 24;
    private static final int N1_SHIFT = 9;
    private static final int N1_CHUNK = 1 << N1_SHIFT;
    private static final int N1_MASK = N1_CHUNK - 1;

    private static final int N4_STRIDE = 20;
    private static final int N4_SHIFT = 10;
    private static final int N4_CHUNK = 1 << N4_SHIFT;
    private static final int N4_MASK = N4_CHUNK - 1;

    private static final int N16_STRIDE = 80;
    private static final int N16_SHIFT = 8;
    private static final int N16_CHUNK = 1 << N16_SHIFT;
    private static final int N16_MASK = N16_CHUNK - 1;

    private static final int N48_STRIDE = 456;
    private static final int N48_SHIFT = 6;
    private static final int N48_CHUNK = 1 << N48_SHIFT;
    private static final int N48_MASK = N48_CHUNK - 1;

    private static final int N256_STRIDE = 1028;
    private static final int N256_SHIFT = 5;
    private static final int N256_CHUNK = 1 << N256_SHIFT;
    private static final int N256_MASK = N256_CHUNK - 1;

    private static final int SHRINK_16_TO_4 = 3;
    private static final int SHRINK_48_TO_16 = 12;
    private static final int SHRINK_256_TO_48 = 37;

    private int root;
    private int totalEntries;
    private boolean allFastAscii = true;

    private Object[][] leafVals;
    private int[][] leafOff;
    private int leafNext;
    private int[] freeLeaves;
    private int freeLeafCount;

    private byte[][] suffixChunks;
    private int sufChunkIdx;
    private int sufChunkPos;
    private long liveSuffixBytes;
    private long deadSuffixBytes;

    private byte[][] node1s;
    private int n1Next;
    private int n1Free = -1;

    private byte[][] node4s;
    private int n4Next;
    private int n4Free = -1;

    private byte[][] node16s;
    private int n16Next;
    private int n16Free = -1;

    private byte[][] node48s;
    private int n48Next;
    private int n48Free = -1;

    private byte[][] node256s;
    private int n256Next;
    private int n256Free = -1;

    // Scratch for mutations & zero-alloc sub-root lookup
    private Object oldValue;
    private boolean found;
    private int lastSubSkip;

    public TwoLevelArenaArtMap() {
    }

    public static <V> TwoLevelArenaArtMap<V> fromTriples(String[] k1s, String[] k2s, V[] vals) {
        if (k1s.length != k2s.length || k1s.length != vals.length) {
            throw new IllegalArgumentException("array length mismatch");
        }
        TwoLevelArenaArtMap<V> map = new TwoLevelArenaArtMap<>();
        for (int i = 0; i < k1s.length; i++) {
            map.put(k1s[i], k2s[i], vals[i]);
        }
        return map;
    }

    public int totalEntries() {
        return totalEntries;
    }

    @Override
    public boolean isEmpty() {
        return totalEntries == 0;
    }

    @Override
    public int size() {
        if (root == TAG_EMPTY) return 0;
        return countOuterGroups(root);
    }

    /* ===================== Direct 2-Key Zero-Allocation API ===================== */

    @SuppressWarnings("unchecked")
    public V get(String k1, String k2) {
        if (root == TAG_EMPTY || k1 == null || k2 == null) {
            return null;
        }
        int leafId = allFastAscii
                ? findLeafTwoFast(root, k1, k1.length(), k2, k2.length())
                : findLeafBytes(root, encodePair(k1, k2));
        return leafId >= 0 ? (V) leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] : null;
    }

    public boolean containsKey(String k1, String k2) {
        if (root == TAG_EMPTY || k1 == null || k2 == null) {
            return false;
        }
        return (allFastAscii
                ? findLeafTwoFast(root, k1, k1.length(), k2, k2.length())
                : findLeafBytes(root, encodePair(k1, k2))) >= 0;
    }

    @SuppressWarnings("unchecked")
    public V put(String k1, String k2, V value) {
        Objects.requireNonNull(k1, "k1");
        Objects.requireNonNull(k2, "k2");
        boolean fast = isFastAscii(k1) && isFastAscii(k2);
        if (allFastAscii && !fast) {
            allFastAscii = false;
        }
        oldValue = null;
        found = false;
        if (fast) {
            int l1 = k1.length();
            int l2 = k2.length();
            int total = l1 + 1 + l2;
            if (root == TAG_EMPTY) {
                int off = allocSuffixFromTwoAscii(k1, l1, k2, l2, 0);
                root = allocLeaf(value, off);
                totalEntries = 1;
                return null;
            }
            root = insertTwoAscii(root, k1, l1, k2, l2, total, value, 0);
        } else {
            byte[] enc = encodePair(k1, k2);
            if (root == TAG_EMPTY) {
                int off = allocSuffixFromBytes(enc, 0, enc.length);
                root = allocLeaf(value, off);
                totalEntries = 1;
                return null;
            }
            root = insertBytes(root, enc, enc.length, value, 0);
        }
        if (!found) {
            totalEntries++;
        }
        V prev = (V) oldValue;
        oldValue = null;
        return prev;
    }

    @SuppressWarnings("unchecked")
    public V remove(String k1, String k2) {
        if (root == TAG_EMPTY || k1 == null || k2 == null) {
            return null;
        }
        oldValue = null;
        found = false;
        if (allFastAscii) {
            if (!isFastAscii(k1) || !isFastAscii(k2)) {
                return null;
            }
            int l1 = k1.length();
            int l2 = k2.length();
            root = deleteTwoAscii(root, k1, l1, k2, l2, l1 + 1 + l2, 0);
        } else {
            byte[] enc = encodePair(k1, k2);
            root = deleteBytes(root, enc, enc.length, 0);
        }
        V prev = (V) oldValue;
        oldValue = null;
        if (found) {
            totalEntries--;
            if (totalEntries == 0) {
                clear();
            } else if (deadSuffixBytes > 65_536L && deadSuffixBytes > liveSuffixBytes) {
                compactSuffixArena();
            }
        }
        return prev;
    }

    /** Zero-view-allocation group scan: visits every {@code (k2, v)} under {@code k1} in ascending {@code k2} order. */
    public void forEachInGroup(String k1, BiConsumer<? super String, ? super V> action) {
        Objects.requireNonNull(action);
        if (root == TAG_EMPTY || k1 == null) return;
        int subHandle = findSubRootHandle(k1);
        if (subHandle == TAG_EMPTY) return;
        forEachSubHandle(subHandle, lastSubSkip, action);
    }

    /* ===================== Map<String, Map<String, V>> Outer API ===================== */

    /**
     * Zero-copy, zero-trie-modification lookup of the inner {@code Map<String, V>} for {@code k1}.
     * Returns {@code null} if {@code k1} has no entries.
     */
    @Override
    public Map<String, V> get(Object key) {
        if (root == TAG_EMPTY || !(key instanceof String k1)) {
            return null;
        }
        int subHandle = findSubRootHandle(k1);
        if (subHandle == TAG_EMPTY) {
            return null;
        }
        return new SubMapView(k1, subHandle, lastSubSkip);
    }

    @Override
    public boolean containsKey(Object key) {
        return root != TAG_EMPTY && (key instanceof String k1) && findSubRootHandle(k1) != TAG_EMPTY;
    }

    @Override
    public Map<String, V> put(String k1, Map<String, V> inner) {
        Objects.requireNonNull(k1, "k1");
        Objects.requireNonNull(inner, "inner");
        Map<String, V> prev = remove(k1);
        for (Map.Entry<String, V> e : inner.entrySet()) {
            put(k1, e.getKey(), e.getValue());
        }
        return prev;
    }

    @Override
    public Map<String, V> remove(Object key) {
        if (root == TAG_EMPTY || !(key instanceof String k1)) {
            return null;
        }
        int subHandle = findSubRootHandle(k1);
        if (subHandle == TAG_EMPTY) {
            return null;
        }
        java.util.LinkedHashMap<String, V> removed = new java.util.LinkedHashMap<>();
        forEachSubHandle(subHandle, lastSubSkip, removed::put);
        for (String k2 : removed.keySet()) {
            remove(k1, k2);
        }
        return removed;
    }

    @Override
    public void clear() {
        root = TAG_EMPTY;
        totalEntries = 0;
        allFastAscii = true;
        leafVals = null;
        leafOff = null;
        leafNext = 0;
        freeLeaves = null;
        freeLeafCount = 0;
        suffixChunks = null;
        sufChunkIdx = 0;
        sufChunkPos = 0;
        liveSuffixBytes = 0;
        deadSuffixBytes = 0;
        node1s = null;
        n1Next = 0;
        n1Free = -1;
        node4s = null;
        n4Next = 0;
        n4Free = -1;
        node16s = null;
        n16Next = 0;
        n16Free = -1;
        node48s = null;
        n48Next = 0;
        n48Free = -1;
        node256s = null;
        n256Next = 0;
        n256Free = -1;
        oldValue = null;
        found = false;
    }

    /* ===================== Hot-Path 2-Key & SubRoot Lookup (C2-Inlined) ===================== */

    private static int twoAsciiByteAt(String k1, int l1, String k2, int l2, int idx) {
        if (idx < l1) return k1.charAt(idx);
        if (idx == l1) return SEP_BYTE;
        int i2 = idx - l1 - 1;
        return i2 < l2 ? k2.charAt(i2) : END_BYTE;
    }

    private int findLeafTwoFast(int cur, String k1, int l1, String k2, int l2) {
        int total = l1 + 1 + l2;
        int depth = 0;
        while (true) {
            int tag = cur >>> TAG_SHIFT;
            int id = cur & ID_MASK;
            if (tag == TAG_LEAF) {
                return matchLeafTwoFast(id, k1, l1, k2, l2, total, depth) ? id : -1;
            }
            if (tag == TAG_NODE1) {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = matchNode1TwoFast(slab, base, k1, l1, k2, l2, total, depth);
                if (len < 0) return -1;
                depth += len;
                cur = (int) INT_LE.get(slab, base);
            } else {
                int b;
                if (depth < l1) {
                    char c = k1.charAt(depth);
                    if (c < 3 || c > 0x7F) return -1;
                    b = c;
                } else if (depth == l1) {
                    b = SEP_BYTE;
                } else if (depth < total) {
                    char c = k2.charAt(depth - l1 - 1);
                    if (c < 3 || c > 0x7F) return -1;
                    b = c;
                } else if (depth == total) {
                    b = END_BYTE;
                } else {
                    return -1;
                }
                cur = findChild(tag, id, b);
                if (cur == TAG_EMPTY) return -1;
                depth++;
            }
        }
    }

    private static int matchNode1TwoFast(byte[] slab, int base, String k1, int l1, String k2, int l2,
                                         int total, int depth) {
        int len = (int) INT_LE.get(slab, base + 4);
        if (depth + len > total) return -1;
        int pOff = base + 8;
        if (depth + len <= l1) {
            for (int i = 0; i < len; i++) {
                if (k1.charAt(depth + i) != (slab[pOff + i] & 0xFF)) return -1;
            }
            return len;
        }
        if (depth > l1) {
            int start2 = depth - l1 - 1;
            for (int i = 0; i < len; i++) {
                if (k2.charAt(start2 + i) != (slab[pOff + i] & 0xFF)) return -1;
            }
            return len;
        }
        for (int i = 0; i < len; i++) {
            if (twoAsciiByteAt(k1, l1, k2, l2, depth + i) != (slab[pOff + i] & 0xFF)) return -1;
        }
        return len;
    }

    private boolean matchLeafTwoFast(int leafId, String k1, int l1, String k2, int l2, int total, int depth) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (depth > total) return off == SUFFIX_EMPTY;
        int rem = total - depth;
        if (off == SUFFIX_EMPTY) return rem == 0;
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int pos = off & SUF_MASK;
        int b0 = chunk[pos] & 0xFF;
        int sufLen = ((b0 & 0x80) == 0)
                ? b0
                : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
        int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
        if (rem != sufLen) return false;
        if (depth > l1) {
            int start2 = depth - l1 - 1;
            for (int i = 0; i < sufLen; i++) {
                if (k2.charAt(start2 + i) != (chunk[dataPos + i] & 0xFF)) return false;
            }
            return true;
        }
        for (int i = 0; i < sufLen; i++) {
            if (twoAsciiByteAt(k1, l1, k2, l2, depth + i) != (chunk[dataPos + i] & 0xFF)) return false;
        }
        return true;
    }

    /**
     * Walks {@code enc(k1) + SEP_BYTE} down the flat ART without modifying it.
     * Sets {@link #lastSubSkip} to the byte offset inside the returned {@code TAG_NODE1} or
     * {@code TAG_LEAF} where {@code enc(k2)} begins, or returns {@code TAG_EMPTY} if absent.
     */
    private int findSubRootHandle(String k1) {
        if (allFastAscii) {
            return findSubRootFast(k1, k1.length());
        }
        return findSubRootBytes(encodeSingleWithSep(k1));
    }

    private int findSubRootFast(String k1, int l1) {
        int targetLen = l1 + 1; // k1 + SEP_BYTE
        int cur = this.root;
        int depth = 0;
        while (depth < targetLen) {
            int tag = cur >>> TAG_SHIFT;
            int id = cur & ID_MASK;
            if (tag == TAG_LEAF) {
                int rem = targetLen - depth;
                if (!matchLeafPrefixK1Fast(id, k1, l1, depth, rem)) {
                    return TAG_EMPTY;
                }
                lastSubSkip = rem;
                return cur;
            }
            if (tag == TAG_NODE1) {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = (int) INT_LE.get(slab, base + 4);
                int toCheck = Math.min(len, targetLen - depth);
                int pOff = base + 8;
                for (int i = 0; i < toCheck; i++) {
                    int expected = (depth + i < l1) ? k1.charAt(depth + i) : SEP_BYTE;
                    if ((slab[pOff + i] & 0xFF) != expected) {
                        return TAG_EMPTY;
                    }
                }
                if (toCheck < len) {
                    // SEP landed strictly inside this Node1! k2 begins at byte `toCheck` of this Node1.
                    lastSubSkip = toCheck;
                    return cur;
                }
                depth += len;
                cur = (int) INT_LE.get(slab, base);
            } else {
                int b;
                if (depth < l1) {
                    char c = k1.charAt(depth);
                    if (c < 3 || c > 0x7F) return TAG_EMPTY;
                    b = c;
                } else {
                    b = SEP_BYTE;
                }
                cur = findChild(tag, id, b);
                if (cur == TAG_EMPTY) return TAG_EMPTY;
                depth++;
            }
        }
        lastSubSkip = 0;
        return cur;
    }

    private boolean matchLeafPrefixK1Fast(int leafId, String k1, int l1, int depth, int rem) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (off == SUFFIX_EMPTY) return false;
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int pos = off & SUF_MASK;
        int b0 = chunk[pos] & 0xFF;
        int sufLen = ((b0 & 0x80) == 0)
                ? b0
                : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
        int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
        if (sufLen < rem) return false;
        for (int i = 0; i < rem; i++) {
            int expected = (depth + i < l1) ? k1.charAt(depth + i) : SEP_BYTE;
            if ((chunk[dataPos + i] & 0xFF) != expected) return false;
        }
        return true;
    }

    private int findSubRootBytes(byte[] k1Sep) {
        int targetLen = k1Sep.length;
        int cur = this.root;
        int depth = 0;
        while (depth < targetLen) {
            int tag = cur >>> TAG_SHIFT;
            int id = cur & ID_MASK;
            if (tag == TAG_LEAF) {
                int rem = targetLen - depth;
                int off = leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK];
                if (off == SUFFIX_EMPTY) return TAG_EMPTY;
                byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
                int pos = off & SUF_MASK;
                int b0 = chunk[pos] & 0xFF;
                int sufLen = ((b0 & 0x80) == 0)
                        ? b0
                        : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
                int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
                if (sufLen < rem || !Arrays.equals(k1Sep, depth, targetLen, chunk, dataPos, dataPos + rem)) {
                    return TAG_EMPTY;
                }
                lastSubSkip = rem;
                return cur;
            }
            if (tag == TAG_NODE1) {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = (int) INT_LE.get(slab, base + 4);
                int toCheck = Math.min(len, targetLen - depth);
                if (!Arrays.equals(slab, base + 8, base + 8 + toCheck, k1Sep, depth, depth + toCheck)) {
                    return TAG_EMPTY;
                }
                if (toCheck < len) {
                    lastSubSkip = toCheck;
                    return cur;
                }
                depth += len;
                cur = (int) INT_LE.get(slab, base);
            } else {
                cur = findChild(tag, id, k1Sep[depth] & 0xFF);
                if (cur == TAG_EMPTY) return TAG_EMPTY;
                depth++;
            }
        }
        lastSubSkip = 0;
        return cur;
    }

    /**
     * Sub-map lookup starting directly at {@code (subHandle, skipBytes)} matching ONLY {@code k2}!
     * Never re-traverses {@code k1}.
     */
    private int findLeafInSub(int subHandle, int skipBytes, String k2) {
        if (allFastAscii) {
            return findLeafInSubFast(subHandle, skipBytes, k2, k2.length());
        }
        byte[] enc2 = encodeSingle(k2);
        return findLeafInSubBytes(subHandle, skipBytes, enc2, enc2.length);
    }

    private int findLeafInSubFast(int cur, int skip, String k2, int l2) {
        int depth = 0;
        if (skip > 0) {
            int tag = cur >>> TAG_SHIFT;
            int id = cur & ID_MASK;
            if (tag == TAG_LEAF) {
                return matchLeafK2WithSkipFast(id, skip, k2, l2) ? id : -1;
            }
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            depth = matchNode1K2Fast(slab, base, skip, k2, l2, 0);
            if (depth < 0) return -1;
            cur = (int) INT_LE.get(slab, base);
        }
        while (true) {
            int tag = cur >>> TAG_SHIFT;
            int id = cur & ID_MASK;
            if (tag == TAG_LEAF) {
                return matchLeafK2Fast(id, k2, l2, depth) ? id : -1;
            }
            if (tag == TAG_NODE1) {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = matchNode1K2Fast(slab, base, 0, k2, l2, depth);
                if (len < 0) return -1;
                depth += len;
                cur = (int) INT_LE.get(slab, base);
            } else {
                int b;
                if (depth < l2) {
                    char c = k2.charAt(depth);
                    if (c < 3 || c > 0x7F) return -1;
                    b = c;
                } else if (depth == l2) {
                    b = END_BYTE;
                } else {
                    return -1;
                }
                cur = findChild(tag, id, b);
                if (cur == TAG_EMPTY) return -1;
                depth++;
            }
        }
    }

    private static int matchNode1K2Fast(byte[] slab, int base, int skip, String k2, int l2, int depth) {
        int rem = ((int) INT_LE.get(slab, base + 4)) - skip;
        if (depth + rem > l2) return -1;
        int pOff = base + 8 + skip;
        for (int i = 0; i < rem; i++) {
            if (k2.charAt(depth + i) != (slab[pOff + i] & 0xFF)) return -1;
        }
        return rem;
    }

    private boolean matchLeafK2WithSkipFast(int leafId, int skip, String k2, int l2) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (off == SUFFIX_EMPTY) return false;
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int pos = off & SUF_MASK;
        int b0 = chunk[pos] & 0xFF;
        int sufLen = ((b0 & 0x80) == 0)
                ? b0
                : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
        int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3) + skip;
        int k2Len = sufLen - skip;
        if (k2Len != l2) return false;
        for (int i = 0; i < l2; i++) {
            if (k2.charAt(i) != (chunk[dataPos + i] & 0xFF)) return false;
        }
        return true;
    }

    private boolean matchLeafK2Fast(int leafId, String k2, int l2, int depth) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (depth > l2) return off == SUFFIX_EMPTY;
        int rem = l2 - depth;
        if (off == SUFFIX_EMPTY) return rem == 0;
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int pos = off & SUF_MASK;
        int b0 = chunk[pos] & 0xFF;
        int sufLen = ((b0 & 0x80) == 0)
                ? b0
                : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
        int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
        if (rem != sufLen) return false;
        for (int i = 0; i < sufLen; i++) {
            if (k2.charAt(depth + i) != (chunk[dataPos + i] & 0xFF)) return false;
        }
        return true;
    }

    private int findLeafInSubBytes(int cur, int skip, byte[] enc2, int l2) {
        int depth = 0;
        if (skip > 0) {
            int tag = cur >>> TAG_SHIFT;
            int id = cur & ID_MASK;
            if (tag == TAG_LEAF) {
                int off = leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK];
                if (off == SUFFIX_EMPTY) return -1;
                byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
                int pos = off & SUF_MASK;
                int b0 = chunk[pos] & 0xFF;
                int sufLen = ((b0 & 0x80) == 0)
                        ? b0
                        : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
                int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3) + skip;
                return (sufLen - skip == l2 && Arrays.equals(enc2, 0, l2, chunk, dataPos, dataPos + l2)) ? id : -1;
            }
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int len = (int) INT_LE.get(slab, base + 4);
            int remN1 = len - skip;
            if (remN1 > l2 || !Arrays.equals(slab, base + 8 + skip, base + 8 + len, enc2, 0, remN1)) {
                return -1;
            }
            depth = remN1;
            cur = (int) INT_LE.get(slab, base);
        }
        return findLeafBytesFrom(cur, enc2, l2, depth);
    }

    private int findLeafBytes(int cur, byte[] enc) {
        return findLeafBytesFrom(cur, enc, enc.length, 0);
    }

    private int findLeafBytesFrom(int cur, byte[] enc, int elen, int depth) {
        while (true) {
            int tag = cur >>> TAG_SHIFT;
            int id = cur & ID_MASK;
            if (tag == TAG_LEAF) {
                return matchLeafBytes(id, enc, elen, depth) ? id : -1;
            }
            if (tag == TAG_NODE1) {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = (int) INT_LE.get(slab, base + 4);
                if (depth + len > elen || !Arrays.equals(slab, base + 8, base + 8 + len, enc, depth, depth + len)) {
                    return -1;
                }
                depth += len;
                cur = (int) INT_LE.get(slab, base);
            } else {
                int b = (depth < elen) ? (enc[depth] & 0xFF) : ((depth == elen) ? END_BYTE : -1);
                if (b < 0) return -1;
                cur = findChild(tag, id, b);
                if (cur == TAG_EMPTY) return -1;
                depth++;
            }
        }
    }

    private boolean matchLeafBytes(int leafId, byte[] enc, int elen, int depth) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (depth > elen) return off == SUFFIX_EMPTY;
        int rem = elen - depth;
        if (off == SUFFIX_EMPTY) return rem == 0;
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int pos = off & SUF_MASK;
        int b0 = chunk[pos] & 0xFF;
        int sufLen = ((b0 & 0x80) == 0)
                ? b0
                : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
        int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
        return rem == sufLen && Arrays.equals(enc, depth, elen, chunk, dataPos, dataPos + sufLen);
    }

    private int findChild(int tag, int id, int b) {
        if (tag == TAG_NODE4) {
            byte[] slab = node4s[id >>> N4_SHIFT];
            int base = (id & N4_MASK) * N4_STRIDE;
            int k = (int) INT_LE.get(slab, base);
            if ((k & 0xFF) == b) return (int) INT_LE.get(slab, base + 4);
            if (((k >>> 8) & 0xFF) == b) return (int) INT_LE.get(slab, base + 8);
            if (((k >>> 16) & 0xFF) == b) return (int) INT_LE.get(slab, base + 12);
            if ((k >>> 24) == b) return (int) INT_LE.get(slab, base + 16);
            return TAG_EMPTY;
        }
        if (tag == TAG_NODE16) {
            byte[] slab = node16s[id >>> N16_SHIFT];
            int base = (id & N16_MASK) * N16_STRIDE;
            return ArenaArtMap.VECTOR_NODE16_ENABLED
                    ? VectorNode16Helper.findChildNode16(slab, base, b)
                    : ArenaArtMap.findChildNode16Swar(slab, base, b);
        }
        return findChildLarge(tag, id, b);
    }

    private int findChildLarge(int tag, int id, int b) {
        if (tag == TAG_NODE48) {
            byte[] slab = node48s[id >>> N48_SHIFT];
            int base = (id & N48_MASK) * N48_STRIDE;
            int slot = slab[base + 8 + b];
            return slot != 0 ? (int) INT_LE.get(slab, base + 264 + ((slot - 1) << 2)) : TAG_EMPTY;
        }
        byte[] slab = node256s[id >>> N256_SHIFT];
        int base = (id & N256_MASK) * N256_STRIDE;
        return (int) INT_LE.get(slab, base + 4 + (b << 2));
    }

    /* ===================== Insert & Delete ===================== */

    private int insertTwoAscii(int cur, String k1, int l1, String k2, int l2, int total, V val, int depth) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_LEAF) {
            return splitOrUpdateLeafTwoAscii(cur, id, k1, l1, k2, l2, total, val, depth);
        }
        if (tag == TAG_NODE1) {
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int len = (int) INT_LE.get(slab, base + 4);
            int mismatch = 0;
            while (mismatch < len && depth + mismatch < total
                    && (slab[base + 8 + mismatch] & 0xFF) == twoAsciiByteAt(k1, l1, k2, l2, depth + mismatch)) {
                mismatch++;
            }
            if (mismatch < len) {
                return splitNode1TwoAscii(id, slab, base, len, mismatch, k1, l1, k2, l2, total, val, depth);
            }
            int child = (int) INT_LE.get(slab, base);
            int nextChild = insertTwoAscii(child, k1, l1, k2, l2, total, val, depth + len);
            if (nextChild != child) {
                INT_LE.set(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE, nextChild);
            }
            return cur;
        }
        int b = twoAsciiByteAt(k1, l1, k2, l2, depth);
        int child = findChild(tag, id, b);
        if (child != TAG_EMPTY) {
            int nextChild = insertTwoAscii(child, k1, l1, k2, l2, total, val, depth + 1);
            if (nextChild != child) {
                replaceChild(tag, id, b, nextChild);
            }
            return cur;
        }
        int off = (depth + 1 < total) ? allocSuffixFromTwoAscii(k1, l1, k2, l2, depth + 1) : SUFFIX_EMPTY;
        int newLeaf = allocLeaf(val, off);
        return addChild(tag, id, b, newLeaf);
    }

    private int splitOrUpdateLeafTwoAscii(int leafHandle, int leafId, String k1, int l1, String k2, int l2,
                                          int total, V val, int depth) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (depth > total) {
            oldValue = leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
            leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = val;
            found = true;
            return leafHandle;
        }
        int remNew = total - depth;
        int sufLen = 0;
        byte[] chunk = null;
        int dataPos = 0;
        if (off != SUFFIX_EMPTY) {
            chunk = suffixChunks[off >>> SUF_SHIFT];
            int pos = off & SUF_MASK;
            int b0 = chunk[pos] & 0xFF;
            sufLen = ((b0 & 0x80) == 0)
                    ? b0
                    : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
            dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
        }
        int minLen = Math.min(sufLen, remNew);
        int lcp = 0;
        while (lcp < minLen && (chunk[dataPos + lcp] & 0xFF) == twoAsciiByteAt(k1, l1, k2, l2, depth + lcp)) {
            lcp++;
        }
        if (lcp == sufLen && lcp == remNew) {
            oldValue = leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
            leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = val;
            found = true;
            return leafHandle;
        }
        int bOld = (lcp < sufLen) ? (chunk[dataPos + lcp] & 0xFF) : END_BYTE;
        int bNew = (lcp < remNew) ? twoAsciiByteAt(k1, l1, k2, l2, depth + lcp) : END_BYTE;
        if (sufLen > 0) {
            trimLeafSuffix(leafId, off, sufLen, (bOld == 0) ? sufLen : (lcp + 1));
        }
        int newOff = (depth + lcp + 1 < total)
                ? allocSuffixFromTwoAscii(k1, l1, k2, l2, depth + lcp + 1)
                : SUFFIX_EMPTY;
        int newLeaf = allocLeaf(val, newOff);
        int branch = allocNode4Pair(bOld, leafHandle, bNew, newLeaf);
        return wrapNode1ChainTwoAscii(branch, k1, l1, k2, l2, depth, lcp);
    }

    private int splitNode1TwoAscii(int n1Id, byte[] slab, int base, int len, int mismatch,
                                   String k1, int l1, String k2, int l2, int total, V val, int depth) {
        int existingChild = (int) INT_LE.get(slab, base);
        int bOld = slab[base + 8 + mismatch] & 0xFF;
        int bNew = (depth + mismatch < total) ? twoAsciiByteAt(k1, l1, k2, l2, depth + mismatch) : END_BYTE;
        int remOld = len - mismatch - 1;
        int oldBranchChild;
        if (remOld > 0) {
            byte[] remBytes = Arrays.copyOfRange(slab, base + 8 + mismatch + 1, base + 8 + len);
            oldBranchChild = allocNode1Bytes(existingChild, remBytes, 0, remOld);
        } else {
            oldBranchChild = existingChild;
        }
        int newOff = (depth + mismatch + 1 < total)
                ? allocSuffixFromTwoAscii(k1, l1, k2, l2, depth + mismatch + 1)
                : SUFFIX_EMPTY;
        int newLeaf = allocLeaf(val, newOff);
        int branch = allocNode4Pair(bOld, oldBranchChild, bNew, newLeaf);
        if (mismatch == 0) {
            freeNode1Id(n1Id);
            return branch;
        }
        byte[] s1 = node1s[n1Id >>> N1_SHIFT];
        int b1 = (n1Id & N1_MASK) * N1_STRIDE;
        INT_LE.set(s1, b1, branch);
        INT_LE.set(s1, b1 + 4, mismatch);
        Arrays.fill(s1, b1 + 8 + mismatch, b1 + 24, (byte) 0);
        return makeHandle(TAG_NODE1, n1Id);
    }

    private int insertBytes(int cur, byte[] enc, int elen, V val, int depth) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_LEAF) {
            return splitOrUpdateLeafBytes(cur, id, enc, elen, val, depth);
        }
        if (tag == TAG_NODE1) {
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int len = (int) INT_LE.get(slab, base + 4);
            int mismatch = 0;
            while (mismatch < len && depth + mismatch < elen
                    && slab[base + 8 + mismatch] == enc[depth + mismatch]) {
                mismatch++;
            }
            if (mismatch < len) {
                int existingChild = (int) INT_LE.get(slab, base);
                int bOld = slab[base + 8 + mismatch] & 0xFF;
                int bNew = (depth + mismatch < elen) ? (enc[depth + mismatch] & 0xFF) : END_BYTE;
                int remOld = len - mismatch - 1;
                int oldBranchChild;
                if (remOld > 0) {
                    byte[] remBytes = Arrays.copyOfRange(slab, base + 8 + mismatch + 1, base + 8 + len);
                    oldBranchChild = allocNode1Bytes(existingChild, remBytes, 0, remOld);
                } else {
                    oldBranchChild = existingChild;
                }
                int newOff = (depth + mismatch + 1 < elen)
                        ? allocSuffixFromBytes(enc, depth + mismatch + 1, elen - depth - mismatch - 1)
                        : SUFFIX_EMPTY;
                int newLeaf = allocLeaf(val, newOff);
                int branch = allocNode4Pair(bOld, oldBranchChild, bNew, newLeaf);
                if (mismatch == 0) {
                    freeNode1Id(n1IdFor(id));
                    return branch;
                }
                byte[] s1 = node1s[id >>> N1_SHIFT];
                int b1 = (id & N1_MASK) * N1_STRIDE;
                INT_LE.set(s1, b1, branch);
                INT_LE.set(s1, b1 + 4, mismatch);
                Arrays.fill(s1, b1 + 8 + mismatch, b1 + 24, (byte) 0);
                return cur;
            }
            int child = (int) INT_LE.get(slab, base);
            int nextChild = insertBytes(child, enc, elen, val, depth + len);
            if (nextChild != child) {
                INT_LE.set(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE, nextChild);
            }
            return cur;
        }
        int b = (depth < elen) ? (enc[depth] & 0xFF) : END_BYTE;
        int child = findChild(tag, id, b);
        if (child != TAG_EMPTY) {
            int nextChild = insertBytes(child, enc, elen, val, depth + 1);
            if (nextChild != child) {
                replaceChild(tag, id, b, nextChild);
            }
            return cur;
        }
        int off = (depth + 1 < elen) ? allocSuffixFromBytes(enc, depth + 1, elen - depth - 1) : SUFFIX_EMPTY;
        int newLeaf = allocLeaf(val, off);
        return addChild(tag, id, b, newLeaf);
    }

    private static int n1IdFor(int id) {
        return id;
    }

    private int splitOrUpdateLeafBytes(int leafHandle, int leafId, byte[] enc, int elen, V val, int depth) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (depth > elen) {
            oldValue = leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
            leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = val;
            found = true;
            return leafHandle;
        }
        int remNew = elen - depth;
        int sufLen = 0;
        byte[] chunk = null;
        int dataPos = 0;
        if (off != SUFFIX_EMPTY) {
            chunk = suffixChunks[off >>> SUF_SHIFT];
            int pos = off & SUF_MASK;
            int b0 = chunk[pos] & 0xFF;
            sufLen = ((b0 & 0x80) == 0)
                    ? b0
                    : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
            dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
        }
        int minLen = Math.min(sufLen, remNew);
        int lcp = 0;
        while (lcp < minLen && chunk[dataPos + lcp] == enc[depth + lcp]) {
            lcp++;
        }
        if (lcp == sufLen && lcp == remNew) {
            oldValue = leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
            leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = val;
            found = true;
            return leafHandle;
        }
        int bOld = (lcp < sufLen) ? (chunk[dataPos + lcp] & 0xFF) : END_BYTE;
        int bNew = (lcp < remNew) ? (enc[depth + lcp] & 0xFF) : END_BYTE;
        if (sufLen > 0) {
            trimLeafSuffix(leafId, off, sufLen, (bOld == 0) ? sufLen : (lcp + 1));
        }
        int newOff = (depth + lcp + 1 < elen)
                ? allocSuffixFromBytes(enc, depth + lcp + 1, elen - depth - lcp - 1)
                : SUFFIX_EMPTY;
        int newLeaf = allocLeaf(val, newOff);
        int branch = allocNode4Pair(bOld, leafHandle, bNew, newLeaf);
        return wrapNode1ChainBytes(branch, enc, depth, lcp);
    }

    private int deleteTwoAscii(int cur, String k1, int l1, String k2, int l2, int total, int depth) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_LEAF) {
            if (!matchLeafTwoFast(id, k1, l1, k2, l2, total, depth)) return cur;
            oldValue = leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK];
            found = true;
            freeLeaf(id);
            return TAG_EMPTY;
        }
        if (tag == TAG_NODE1) {
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int len = matchNode1TwoFast(slab, base, k1, l1, k2, l2, total, depth);
            if (len < 0) return cur;
            int child = (int) INT_LE.get(slab, base);
            int nextChild = deleteTwoAscii(child, k1, l1, k2, l2, total, depth + len);
            if (!found) return cur;
            return collapseNode1AfterDelete(cur, id, nextChild);
        }
        int b = (depth < total) ? twoAsciiByteAt(k1, l1, k2, l2, depth) : ((depth == total) ? END_BYTE : -1);
        if (b < 0) return cur;
        int child = findChild(tag, id, b);
        if (child == TAG_EMPTY) return cur;
        int nextChild = deleteTwoAscii(child, k1, l1, k2, l2, total, depth + 1);
        if (!found) return cur;
        if (nextChild == TAG_EMPTY) return removeChild(tag, id, b);
        if (nextChild != child) replaceChild(tag, id, b, nextChild);
        return cur;
    }

    private int deleteBytes(int cur, byte[] enc, int elen, int depth) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_LEAF) {
            if (!matchLeafBytes(id, enc, elen, depth)) return cur;
            oldValue = leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK];
            found = true;
            freeLeaf(id);
            return TAG_EMPTY;
        }
        if (tag == TAG_NODE1) {
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int len = (int) INT_LE.get(slab, base + 4);
            if (depth + len > elen || !Arrays.equals(slab, base + 8, base + 8 + len, enc, depth, depth + len)) {
                return cur;
            }
            int child = (int) INT_LE.get(slab, base);
            int nextChild = deleteBytes(child, enc, elen, depth + len);
            if (!found) return cur;
            return collapseNode1AfterDelete(cur, id, nextChild);
        }
        int b = (depth < elen) ? (enc[depth] & 0xFF) : ((depth == elen) ? END_BYTE : -1);
        if (b < 0) return cur;
        int child = findChild(tag, id, b);
        if (child == TAG_EMPTY) return cur;
        int nextChild = deleteBytes(child, enc, elen, depth + 1);
        if (!found) return cur;
        if (nextChild == TAG_EMPTY) return removeChild(tag, id, b);
        if (nextChild != child) replaceChild(tag, id, b, nextChild);
        return cur;
    }

    private int collapseNode1AfterDelete(int n1Handle, int n1Id, int nextChild) {
        if (nextChild == TAG_EMPTY) {
            freeNode1Id(n1Id);
            return TAG_EMPTY;
        }
        byte[] slab = node1s[n1Id >>> N1_SHIFT];
        int base = (n1Id & N1_MASK) * N1_STRIDE;
        int nTag = nextChild >>> TAG_SHIFT;
        int nId = nextChild & ID_MASK;
        if (nTag == TAG_LEAF) {
            prependNode1ToLeafSuffix(nId, slab, base);
            freeNode1Id(n1Id);
            return nextChild;
        }
        if (nTag == TAG_NODE1) {
            int len1 = (int) INT_LE.get(slab, base + 4);
            byte[] cSlab = node1s[nId >>> N1_SHIFT];
            int cBase = (nId & N1_MASK) * N1_STRIDE;
            int len2 = (int) INT_LE.get(cSlab, cBase + 4);
            if (len1 + len2 <= 16) {
                System.arraycopy(cSlab, cBase + 8, slab, base + 8 + len1, len2);
                INT_LE.set(slab, base, (int) INT_LE.get(cSlab, cBase));
                INT_LE.set(slab, base + 4, len1 + len2);
                freeNode1Id(nId);
                return n1Handle;
            }
        }
        INT_LE.set(slab, base, nextChild);
        return n1Handle;
    }

    /* ===================== Sub-Map & Outer-Group Traversal ===================== */

    @SuppressWarnings("unchecked")
    private void forEachSubHandle(int subHandle, int skip, BiConsumer<? super String, ? super V> action) {
        byte[] pathBuf = new byte[128];
        if (skip > 0) {
            int tag = subHandle >>> TAG_SHIFT;
            int id = subHandle & ID_MASK;
            if (tag == TAG_LEAF) {
                String k2 = reconstructLeafSuffixFrom(id, skip);
                V v = (V) leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK];
                action.accept(k2, v);
                return;
            }
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int len = (int) INT_LE.get(slab, base + 4);
            int rem = len - skip;
            pathBuf = ensureBuf(pathBuf, rem);
            System.arraycopy(slab, base + 8 + skip, pathBuf, 0, rem);
            forEachK2Node((int) INT_LE.get(slab, base), pathBuf, rem, action);
            return;
        }
        forEachK2Node(subHandle, pathBuf, 0, action);
    }

    @SuppressWarnings("unchecked")
    private void forEachK2Node(int handle, byte[] pathBuf, int depth, BiConsumer<? super String, ? super V> action) {
        int tag = handle >>> TAG_SHIFT;
        int id = handle & ID_MASK;
        switch (tag) {
            case TAG_LEAF -> {
                String k2 = reconstructKey(id, pathBuf, depth);
                V v = (V) leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK];
                action.accept(k2, v);
            }
            case TAG_NODE1 -> {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = (int) INT_LE.get(slab, base + 4);
                pathBuf = ensureBuf(pathBuf, depth + len);
                System.arraycopy(slab, base + 8, pathBuf, depth, len);
                forEachK2Node((int) INT_LE.get(slab, base), pathBuf, depth + len, action);
            }
            case TAG_NODE4 -> {
                byte[] slab = node4s[id >>> N4_SHIFT];
                int base = (id & N4_MASK) * N4_STRIDE;
                int keys = (int) INT_LE.get(slab, base);
                pathBuf = ensureBuf(pathBuf, depth + 1);
                for (int i = 0; i < 4; i++) {
                    int ch = (int) INT_LE.get(slab, base + 4 + (i << 2));
                    if (ch != TAG_EMPTY) {
                        int b = (keys >>> (i << 3)) & 0xFF;
                        if (b == END_BYTE) {
                            emitTerminatedLeaf(ch, pathBuf, depth, action);
                        } else {
                            pathBuf[depth] = (byte) b;
                            forEachK2Node(ch, pathBuf, depth + 1, action);
                        }
                    }
                }
            }
            case TAG_NODE16 -> {
                byte[] slab = node16s[id >>> N16_SHIFT];
                int base = (id & N16_MASK) * N16_STRIDE;
                pathBuf = ensureBuf(pathBuf, depth + 1);
                for (int i = 0; i < 16; i++) {
                    int ch = (int) INT_LE.get(slab, base + 16 + (i << 2));
                    if (ch != TAG_EMPTY) {
                        int b = slab[base + i] & 0xFF;
                        if (b == END_BYTE) {
                            emitTerminatedLeaf(ch, pathBuf, depth, action);
                        } else {
                            pathBuf[depth] = (byte) b;
                            forEachK2Node(ch, pathBuf, depth + 1, action);
                        }
                    }
                }
            }
            case TAG_NODE48 -> {
                byte[] slab = node48s[id >>> N48_SHIFT];
                int base = (id & N48_MASK) * N48_STRIDE;
                pathBuf = ensureBuf(pathBuf, depth + 1);
                for (int b = 0; b < 256; b++) {
                    int slot = slab[base + 8 + b];
                    if (slot != 0) {
                        int ch = (int) INT_LE.get(slab, base + 264 + ((slot - 1) << 2));
                        if (b == END_BYTE) {
                            emitTerminatedLeaf(ch, pathBuf, depth, action);
                        } else {
                            pathBuf[depth] = (byte) b;
                            forEachK2Node(ch, pathBuf, depth + 1, action);
                        }
                    }
                }
            }
            case TAG_NODE256 -> {
                byte[] slab = node256s[id >>> N256_SHIFT];
                int base = (id & N256_MASK) * N256_STRIDE;
                pathBuf = ensureBuf(pathBuf, depth + 1);
                for (int b = 0; b < 256; b++) {
                    int ch = (int) INT_LE.get(slab, base + 4 + (b << 2));
                    if (ch != TAG_EMPTY) {
                        if (b == END_BYTE) {
                            emitTerminatedLeaf(ch, pathBuf, depth, action);
                        } else {
                            pathBuf[depth] = (byte) b;
                            forEachK2Node(ch, pathBuf, depth + 1, action);
                        }
                    }
                }
            }
            default -> {}
        }
    }

    @SuppressWarnings("unchecked")
    private void emitTerminatedLeaf(int leafHandle, byte[] pathBuf, int depth,
                                    BiConsumer<? super String, ? super V> action) {
        int id = leafHandle & ID_MASK;
        action.accept(decodeBytes(pathBuf, depth), (V) leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK]);
    }

    private int countLeaves(int handle) {
        int tag = handle >>> TAG_SHIFT;
        int id = handle & ID_MASK;
        return switch (tag) {
            case TAG_LEAF -> 1;
            case TAG_NODE1 -> countLeaves((int) INT_LE.get(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE));
            case TAG_NODE4 -> {
                byte[] s = node4s[id >>> N4_SHIFT];
                int b = (id & N4_MASK) * N4_STRIDE;
                int sum = 0;
                for (int i = 0; i < 4; i++) {
                    int ch = (int) INT_LE.get(s, b + 4 + (i << 2));
                    if (ch != TAG_EMPTY) sum += countLeaves(ch);
                }
                yield sum;
            }
            case TAG_NODE16 -> {
                byte[] s = node16s[id >>> N16_SHIFT];
                int b = (id & N16_MASK) * N16_STRIDE;
                int sum = 0;
                for (int i = 0; i < 16; i++) {
                    int ch = (int) INT_LE.get(s, b + 16 + (i << 2));
                    if (ch != TAG_EMPTY) sum += countLeaves(ch);
                }
                yield sum;
            }
            case TAG_NODE48 -> {
                byte[] s = node48s[id >>> N48_SHIFT];
                int b = (id & N48_MASK) * N48_STRIDE;
                long occ = (long) LONG_LE.get(s, b);
                int sum = 0;
                while (occ != 0L) {
                    int slot = Long.numberOfTrailingZeros(occ);
                    sum += countLeaves((int) INT_LE.get(s, b + 264 + (slot << 2)));
                    occ &= occ - 1L;
                }
                yield sum;
            }
            case TAG_NODE256 -> {
                byte[] s = node256s[id >>> N256_SHIFT];
                int b = (id & N256_MASK) * N256_STRIDE;
                int sum = 0;
                for (int i = 0; i < 256; i++) {
                    int ch = (int) INT_LE.get(s, b + 4 + (i << 2));
                    if (ch != TAG_EMPTY) sum += countLeaves(ch);
                }
                yield sum;
            }
            default -> 0;
        };
    }

    /** Counts distinct outer keys {@code k1} by stopping every time {@code SEP_BYTE} is crossed. */
    private int countOuterGroups(int handle) {
        int tag = handle >>> TAG_SHIFT;
        int id = handle & ID_MASK;
        return switch (tag) {
            case TAG_LEAF -> 1;
            case TAG_NODE1 -> {
                byte[] s = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = (int) INT_LE.get(s, base + 4);
                for (int i = 0; i < len; i++) {
                    if ((s[base + 8 + i] & 0xFF) == SEP_BYTE) yield 1;
                }
                yield countOuterGroups((int) INT_LE.get(s, base));
            }
            case TAG_NODE4 -> {
                byte[] s = node4s[id >>> N4_SHIFT];
                int base = (id & N4_MASK) * N4_STRIDE;
                int keys = (int) INT_LE.get(s, base);
                int sum = 0;
                for (int i = 0; i < 4; i++) {
                    int ch = (int) INT_LE.get(s, base + 4 + (i << 2));
                    if (ch != TAG_EMPTY) {
                        int b = (keys >>> (i << 3)) & 0xFF;
                        sum += (b == SEP_BYTE) ? 1 : countOuterGroups(ch);
                    }
                }
                yield sum;
            }
            case TAG_NODE16 -> {
                byte[] s = node16s[id >>> N16_SHIFT];
                int base = (id & N16_MASK) * N16_STRIDE;
                int sum = 0;
                for (int i = 0; i < 16; i++) {
                    int ch = (int) INT_LE.get(s, base + 16 + (i << 2));
                    if (ch != TAG_EMPTY) {
                        sum += ((s[base + i] & 0xFF) == SEP_BYTE) ? 1 : countOuterGroups(ch);
                    }
                }
                yield sum;
            }
            case TAG_NODE48 -> {
                byte[] s = node48s[id >>> N48_SHIFT];
                int base = (id & N48_MASK) * N48_STRIDE;
                int sum = 0;
                for (int b = 0; b < 256; b++) {
                    int slot = s[base + 8 + b];
                    if (slot != 0) {
                        int ch = (int) INT_LE.get(s, base + 264 + ((slot - 1) << 2));
                        sum += (b == SEP_BYTE) ? 1 : countOuterGroups(ch);
                    }
                }
                yield sum;
            }
            case TAG_NODE256 -> {
                byte[] s = node256s[id >>> N256_SHIFT];
                int base = (id & N256_MASK) * N256_STRIDE;
                int sum = 0;
                for (int b = 0; b < 256; b++) {
                    int ch = (int) INT_LE.get(s, base + 4 + (b << 2));
                    if (ch != TAG_EMPTY) {
                        sum += (b == SEP_BYTE) ? 1 : countOuterGroups(ch);
                    }
                }
                yield sum;
            }
            default -> 0;
        };
    }

    private void collectOuterGroups(int handle, byte[] pathBuf, int depth,
                                    ArrayList<Map.Entry<String, Map<String, V>>> out) {
        int tag = handle >>> TAG_SHIFT;
        int id = handle & ID_MASK;
        switch (tag) {
            case TAG_LEAF -> {
                int off = leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK];
                byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
                int pos = off & SUF_MASK;
                int b0 = chunk[pos] & 0xFF;
                int sufLen = ((b0 & 0x80) == 0)
                        ? b0
                        : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
                int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
                int sepIdx = 0;
                while (sepIdx < sufLen && (chunk[dataPos + sepIdx] & 0xFF) != SEP_BYTE) sepIdx++;
                byte[] full = ensureBuf(pathBuf, depth + sepIdx);
                System.arraycopy(chunk, dataPos, full, depth, sepIdx);
                String k1 = decodeBytes(full, depth + sepIdx);
                out.add(new AbstractMap.SimpleImmutableEntry<>(k1, new SubMapView(k1, handle, sepIdx + 1)));
            }
            case TAG_NODE1 -> {
                byte[] s = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = (int) INT_LE.get(s, base + 4);
                for (int i = 0; i < len; i++) {
                    if ((s[base + 8 + i] & 0xFF) == SEP_BYTE) {
                        pathBuf = ensureBuf(pathBuf, depth + i);
                        System.arraycopy(s, base + 8, pathBuf, depth, i);
                        String k1 = decodeBytes(pathBuf, depth + i);
                        int subH = (i + 1 < len) ? handle : (int) INT_LE.get(s, base);
                        int skip = (i + 1 < len) ? (i + 1) : 0;
                        out.add(new AbstractMap.SimpleImmutableEntry<>(k1, new SubMapView(k1, subH, skip)));
                        return;
                    }
                }
                pathBuf = ensureBuf(pathBuf, depth + len);
                System.arraycopy(s, base + 8, pathBuf, depth, len);
                collectOuterGroups((int) INT_LE.get(s, base), pathBuf, depth + len, out);
            }
            case TAG_NODE4 -> {
                byte[] s = node4s[id >>> N4_SHIFT];
                int base = (id & N4_MASK) * N4_STRIDE;
                int keys = (int) INT_LE.get(s, base);
                pathBuf = ensureBuf(pathBuf, depth + 1);
                for (int i = 0; i < 4; i++) {
                    int ch = (int) INT_LE.get(s, base + 4 + (i << 2));
                    if (ch != TAG_EMPTY) {
                        int b = (keys >>> (i << 3)) & 0xFF;
                        if (b == SEP_BYTE) {
                            String k1 = decodeBytes(pathBuf, depth);
                            out.add(new AbstractMap.SimpleImmutableEntry<>(k1, new SubMapView(k1, ch, 0)));
                        } else {
                            pathBuf[depth] = (byte) b;
                            collectOuterGroups(ch, pathBuf, depth + 1, out);
                        }
                    }
                }
            }
            case TAG_NODE16 -> {
                byte[] s = node16s[id >>> N16_SHIFT];
                int base = (id & N16_MASK) * N16_STRIDE;
                pathBuf = ensureBuf(pathBuf, depth + 1);
                for (int i = 0; i < 16; i++) {
                    int ch = (int) INT_LE.get(s, base + 16 + (i << 2));
                    if (ch != TAG_EMPTY) {
                        int b = s[base + i] & 0xFF;
                        if (b == SEP_BYTE) {
                            String k1 = decodeBytes(pathBuf, depth);
                            out.add(new AbstractMap.SimpleImmutableEntry<>(k1, new SubMapView(k1, ch, 0)));
                        } else {
                            pathBuf[depth] = (byte) b;
                            collectOuterGroups(ch, pathBuf, depth + 1, out);
                        }
                    }
                }
            }
            case TAG_NODE48 -> {
                byte[] s = node48s[id >>> N48_SHIFT];
                int base = (id & N48_MASK) * N48_STRIDE;
                pathBuf = ensureBuf(pathBuf, depth + 1);
                for (int b = 0; b < 256; b++) {
                    int slot = s[base + 8 + b];
                    if (slot != 0) {
                        int ch = (int) INT_LE.get(s, base + 264 + ((slot - 1) << 2));
                        if (b == SEP_BYTE) {
                            String k1 = decodeBytes(pathBuf, depth);
                            out.add(new AbstractMap.SimpleImmutableEntry<>(k1, new SubMapView(k1, ch, 0)));
                        } else {
                            pathBuf[depth] = (byte) b;
                            collectOuterGroups(ch, pathBuf, depth + 1, out);
                        }
                    }
                }
            }
            case TAG_NODE256 -> {
                byte[] s = node256s[id >>> N256_SHIFT];
                int base = (id & N256_MASK) * N256_STRIDE;
                pathBuf = ensureBuf(pathBuf, depth + 1);
                for (int b = 0; b < 256; b++) {
                    int ch = (int) INT_LE.get(s, base + 4 + (b << 2));
                    if (ch != TAG_EMPTY) {
                        if (b == SEP_BYTE) {
                            String k1 = decodeBytes(pathBuf, depth);
                            out.add(new AbstractMap.SimpleImmutableEntry<>(k1, new SubMapView(k1, ch, 0)));
                        } else {
                            pathBuf[depth] = (byte) b;
                            collectOuterGroups(ch, pathBuf, depth + 1, out);
                        }
                    }
                }
            }
            default -> {}
        }
    }

    /* ===================== Zero-Copy Live SubMapView ===================== */

    /**
     * Lightweight zero-copy {@code Map<String, V>} view rooted directly at {@code (subHandle, skipBytes)}
     * inside the parent ART. Reads descend straight from {@code subHandle} (skipping {@code k1}
     * completely); mutations delegate cleanly to the parent and refresh {@code subHandle}.
     */
    private final class SubMapView extends AbstractMap<String, V> {
        private final String k1;
        private int subHandle;
        private int skipBytes;

        SubMapView(String k1, int subHandle, int skipBytes) {
            this.k1 = k1;
            this.subHandle = subHandle;
            this.skipBytes = skipBytes;
        }

        private void refresh() {
            int h = findSubRootHandle(k1);
            this.subHandle = h;
            this.skipBytes = (h == TAG_EMPTY) ? 0 : lastSubSkip;
        }

        @Override
        @SuppressWarnings("unchecked")
        public V get(Object key) {
            if (subHandle == TAG_EMPTY || !(key instanceof String k2)) {
                return null;
            }
            int leafId = findLeafInSub(subHandle, skipBytes, k2);
            return leafId >= 0 ? (V) leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] : null;
        }

        @Override
        public boolean containsKey(Object key) {
            return subHandle != TAG_EMPTY && (key instanceof String k2)
                    && findLeafInSub(subHandle, skipBytes, k2) >= 0;
        }

        @Override
        public V put(String k2, V value) {
            V prev = TwoLevelArenaArtMap.this.put(k1, k2, value);
            refresh();
            return prev;
        }

        @Override
        public V remove(Object key) {
            if (!(key instanceof String k2)) return null;
            V prev = TwoLevelArenaArtMap.this.remove(k1, k2);
            refresh();
            return prev;
        }

        @Override
        public void forEach(BiConsumer<? super String, ? super V> action) {
            Objects.requireNonNull(action);
            if (subHandle != TAG_EMPTY) {
                forEachSubHandle(subHandle, skipBytes, action);
            }
        }

        @Override
        public int size() {
            return subHandle == TAG_EMPTY ? 0 : countLeaves(subHandle);
        }

        @Override
        public boolean isEmpty() {
            return subHandle == TAG_EMPTY;
        }

        @Override
        public Set<Map.Entry<String, V>> entrySet() {
            return new AbstractSet<>() {
                @Override public int size() { return SubMapView.this.size(); }
                @Override public Iterator<Map.Entry<String, V>> iterator() {
                    ArrayList<Map.Entry<String, V>> list = new ArrayList<>();
                    SubMapView.this.forEach((k2, v) -> list.add(new AbstractMap.SimpleEntry<>(k2, v)));
                    return list.iterator();
                }
            };
        }
    }

    @Override
    public Set<Map.Entry<String, Map<String, V>>> entrySet() {
        return new AbstractSet<>() {
            @Override public int size() { return TwoLevelArenaArtMap.this.size(); }
            @Override public void clear() { TwoLevelArenaArtMap.this.clear(); }
            @Override public Iterator<Map.Entry<String, Map<String, V>>> iterator() {
                ArrayList<Map.Entry<String, Map<String, V>>> list = new ArrayList<>();
                if (root != TAG_EMPTY) {
                    collectOuterGroups(root, new byte[128], 0, list);
                }
                return list.iterator();
            }
        };
    }

    /* ===================== Encoding, Suffix Arena & Slab Helpers ===================== */

    private static boolean isFastAscii(String s) {
        int n = s.length();
        for (int i = 0; i < n; i++) {
            char c = s.charAt(i);
            if (c < 3 || c > 0x7F) return false;
        }
        return true;
    }

    private static byte[] encodeSingle(String s) {
        byte[] utf8 = s.getBytes(StandardCharsets.UTF_8);
        int extra = 0;
        for (byte b : utf8) {
            int ub = b & 0xFF;
            if (ub <= 2) extra++;
        }
        if (extra == 0) return utf8;
        byte[] out = new byte[utf8.length + extra];
        int p = 0;
        for (byte b : utf8) {
            int ub = b & 0xFF;
            if (ub <= 2) {
                out[p++] = 2;
                out[p++] = (byte) (ub + 2); // 0->2, 1->3, 2->4
            } else {
                out[p++] = b;
            }
        }
        return out;
    }

    private static byte[] encodeSingleWithSep(String k1) {
        byte[] e1 = encodeSingle(k1);
        byte[] out = Arrays.copyOf(e1, e1.length + 1);
        out[e1.length] = SEP_BYTE;
        return out;
    }

    private static byte[] encodePair(String k1, String k2) {
        byte[] e1 = encodeSingle(k1);
        byte[] e2 = encodeSingle(k2);
        byte[] out = new byte[e1.length + 1 + e2.length];
        System.arraycopy(e1, 0, out, 0, e1.length);
        out[e1.length] = SEP_BYTE;
        System.arraycopy(e2, 0, out, e1.length + 1, e2.length);
        return out;
    }

    private String reconstructLeafSuffixFrom(int leafId, int skip) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (off == SUFFIX_EMPTY) return "";
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int pos = off & SUF_MASK;
        int b0 = chunk[pos] & 0xFF;
        int sufLen = ((b0 & 0x80) == 0)
                ? b0
                : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
        int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3) + skip;
        int len = sufLen - skip;
        if (len <= 0) return "";
        if (allFastAscii) {
            return new String(chunk, dataPos, len, StandardCharsets.ISO_8859_1);
        }
        return decodeBytesSlice(chunk, dataPos, len);
    }

    private String reconstructKey(int leafId, byte[] pathBuf, int depth) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (off == SUFFIX_EMPTY) {
            return decodeBytes(pathBuf, depth);
        }
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int pos = off & SUF_MASK;
        int b0 = chunk[pos] & 0xFF;
        int sufLen = ((b0 & 0x80) == 0)
                ? b0
                : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
        int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
        byte[] full = ensureBuf(pathBuf, depth + sufLen);
        System.arraycopy(chunk, dataPos, full, depth, sufLen);
        return decodeBytes(full, depth + sufLen);
    }

    private String decodeBytes(byte[] buf, int len) {
        if (len == 0) return "";
        if (allFastAscii) {
            return new String(buf, 0, len, StandardCharsets.ISO_8859_1);
        }
        return decodeBytesSlice(buf, 0, len);
    }

    private static String decodeBytesSlice(byte[] buf, int from, int len) {
        byte[] raw = new byte[len];
        int out = 0;
        for (int i = 0; i < len; i++) {
            int b = buf[from + i] & 0xFF;
            if (b == 2 && i + 1 < len) {
                int nx = buf[from + (++i)] & 0xFF;
                raw[out++] = (byte) (nx - 2);
            } else {
                raw[out++] = (byte) b;
            }
        }
        return new String(raw, 0, out, StandardCharsets.UTF_8);
    }

    private static byte[] ensureBuf(byte[] buf, int needed) {
        return needed <= buf.length ? buf : Arrays.copyOf(buf, Math.max(needed, buf.length << 1));
    }

    private int allocSuffixSpace(int len) {
        if (len <= 0) return SUFFIX_EMPTY;
        int hdr = (len < 128) ? 1 : 3;
        int total = hdr + len;
        if (suffixChunks == null) {
            suffixChunks = new byte[8][];
            suffixChunks[0] = new byte[Math.max(256, Math.min(SUF_CHUNK, total))];
            if (total > SUF_CHUNK) suffixChunks[0] = new byte[total];
            sufChunkIdx = 0;
            sufChunkPos = 0;
        }
        byte[] cur = suffixChunks[sufChunkIdx];
        if (sufChunkIdx == 0 && sufChunkPos + total > cur.length && cur.length < SUF_CHUNK && total <= SUF_CHUNK) {
            suffixChunks[0] = Arrays.copyOf(cur, Math.min(SUF_CHUNK, Math.max(cur.length << 1, sufChunkPos + total)));
            cur = suffixChunks[0];
        }
        if (sufChunkPos + total > cur.length) {
            sufChunkIdx++;
            if (sufChunkIdx >= suffixChunks.length) {
                suffixChunks = Arrays.copyOf(suffixChunks, suffixChunks.length << 1);
            }
            suffixChunks[sufChunkIdx] = new byte[Math.max(SUF_CHUNK, total)];
            sufChunkPos = 0;
            cur = suffixChunks[sufChunkIdx];
        }
        int pos = sufChunkPos;
        if (hdr == 1) {
            cur[pos] = (byte) len;
        } else {
            cur[pos] = (byte) (0x80 | (len & 0x7F));
            cur[pos + 1] = (byte) ((len >>> 7) & 0xFF);
            cur[pos + 2] = (byte) ((len >>> 15) & 0xFF);
        }
        sufChunkPos += total;
        liveSuffixBytes += total;
        return (sufChunkIdx << SUF_SHIFT) | pos;
    }

    private int allocSuffixFromTwoAscii(String k1, int l1, String k2, int l2, int from) {
        int total = l1 + 1 + l2;
        int len = total - from;
        if (len <= 0) return SUFFIX_EMPTY;
        int off = allocSuffixSpace(len);
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int dataPos = (off & SUF_MASK) + (len < 128 ? 1 : 3);
        for (int i = 0; i < len; i++) {
            chunk[dataPos + i] = (byte) twoAsciiByteAt(k1, l1, k2, l2, from + i);
        }
        return off;
    }

    private int allocSuffixFromBytes(byte[] src, int from, int len) {
        if (len <= 0) return SUFFIX_EMPTY;
        int off = allocSuffixSpace(len);
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int dataPos = (off & SUF_MASK) + (len < 128 ? 1 : 3);
        System.arraycopy(src, from, chunk, dataPos, len);
        return off;
    }

    private void trimLeafSuffix(int leafId, int off, int oldLen, int consume) {
        int newLen = oldLen - consume;
        if (newLen <= 0) {
            int oldTotal = oldLen + (oldLen < 128 ? 1 : 3);
            liveSuffixBytes -= oldTotal;
            deadSuffixBytes += oldTotal;
            leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = SUFFIX_EMPTY;
            return;
        }
        if (oldLen < 128) {
            int chunkIdx = off >>> SUF_SHIFT;
            int newPos = (off & SUF_MASK) + consume;
            suffixChunks[chunkIdx][newPos] = (byte) newLen;
            leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = (chunkIdx << SUF_SHIFT) | newPos;
            liveSuffixBytes -= consume;
            deadSuffixBytes += consume;
            return;
        }
        byte[] oldChunk = suffixChunks[off >>> SUF_SHIFT];
        int newOff = allocSuffixFromBytes(oldChunk, (off & SUF_MASK) + 3 + consume, newLen);
        int oldTotal = oldLen + 3;
        liveSuffixBytes -= oldTotal;
        deadSuffixBytes += oldTotal;
        leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = newOff;
    }

    private void prependByteToLeafSuffix(int leafId, int b) {
        int oldOff = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (oldOff == SUFFIX_EMPTY) {
            int newOff = allocSuffixSpace(1);
            suffixChunks[newOff >>> SUF_SHIFT][(newOff & SUF_MASK) + 1] = (byte) b;
            leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = newOff;
            return;
        }
        byte[] oldChunk = suffixChunks[oldOff >>> SUF_SHIFT];
        int oldPos = oldOff & SUF_MASK;
        int b0 = oldChunk[oldPos] & 0xFF;
        int oldLen = ((b0 & 0x80) == 0)
                ? b0
                : ((b0 & 0x7F) | ((oldChunk[oldPos + 1] & 0xFF) << 7) | ((oldChunk[oldPos + 2] & 0xFF) << 15));
        int oldHdr = (b0 & 0x80) == 0 ? 1 : 3;
        int newLen = oldLen + 1;
        int newOff = allocSuffixSpace(newLen);
        byte[] newChunk = suffixChunks[newOff >>> SUF_SHIFT];
        int newDataPos = (newOff & SUF_MASK) + (newLen < 128 ? 1 : 3);
        newChunk[newDataPos] = (byte) b;
        System.arraycopy(oldChunk, oldPos + oldHdr, newChunk, newDataPos + 1, oldLen);
        liveSuffixBytes -= (oldLen + oldHdr);
        deadSuffixBytes += (oldLen + oldHdr);
        leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = newOff;
    }

    private void prependNode1ToLeafSuffix(int leafId, byte[] n1Slab, int n1Base) {
        int n1Len = (int) INT_LE.get(n1Slab, n1Base + 4);
        int oldOff = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        int oldLen = 0;
        int oldHdr = 0;
        byte[] oldChunk = null;
        int oldPos = 0;
        if (oldOff != SUFFIX_EMPTY) {
            oldChunk = suffixChunks[oldOff >>> SUF_SHIFT];
            oldPos = oldOff & SUF_MASK;
            int b0 = oldChunk[oldPos] & 0xFF;
            oldLen = ((b0 & 0x80) == 0)
                    ? b0
                    : ((b0 & 0x7F) | ((oldChunk[oldPos + 1] & 0xFF) << 7) | ((oldChunk[oldPos + 2] & 0xFF) << 15));
            oldHdr = (b0 & 0x80) == 0 ? 1 : 3;
        }
        int newLen = n1Len + oldLen;
        int newOff = allocSuffixSpace(newLen);
        byte[] newChunk = suffixChunks[newOff >>> SUF_SHIFT];
        int newDataPos = (newOff & SUF_MASK) + (newLen < 128 ? 1 : 3);
        System.arraycopy(n1Slab, n1Base + 8, newChunk, newDataPos, n1Len);
        if (oldLen > 0) {
            System.arraycopy(oldChunk, oldPos + oldHdr, newChunk, newDataPos + n1Len, oldLen);
            liveSuffixBytes -= (oldLen + oldHdr);
            deadSuffixBytes += (oldLen + oldHdr);
        }
        leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = newOff;
    }

    private void compactSuffixArena() {
        byte[][] oldChunks = this.suffixChunks;
        this.suffixChunks = null;
        this.sufChunkIdx = 0;
        this.sufChunkPos = 0;
        this.liveSuffixBytes = 0;
        this.deadSuffixBytes = 0;
        for (int id = 0; id < leafNext; id++) {
            int off = leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK];
            if (off >= 0) {
                byte[] oc = oldChunks[off >>> SUF_SHIFT];
                int op = off & SUF_MASK;
                int b0 = oc[op] & 0xFF;
                int len = ((b0 & 0x80) == 0)
                        ? b0
                        : ((b0 & 0x7F) | ((oc[op + 1] & 0xFF) << 7) | ((oc[op + 2] & 0xFF) << 15));
                int hdr = (b0 & 0x80) == 0 ? 1 : 3;
                leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK] = allocSuffixFromBytes(oc, op + hdr, len);
            }
        }
    }

    private int wrapNode1ChainTwoAscii(int child, String k1, int l1, String k2, int l2, int depth, int len) {
        int cur = child;
        int rem = len;
        byte[] tmp = new byte[16];
        while (rem > 0) {
            int chunk = Math.min(rem, 16);
            int start = depth + rem - chunk;
            for (int i = 0; i < chunk; i++) {
                tmp[i] = (byte) twoAsciiByteAt(k1, l1, k2, l2, start + i);
            }
            cur = allocNode1Bytes(cur, tmp, 0, chunk);
            rem -= chunk;
        }
        return cur;
    }

    private int wrapNode1ChainBytes(int child, byte[] enc, int depth, int len) {
        int cur = child;
        int rem = len;
        while (rem > 0) {
            int chunk = Math.min(rem, 16);
            int start = depth + rem - chunk;
            cur = allocNode1Bytes(cur, enc, start, chunk);
            rem -= chunk;
        }
        return cur;
    }

    private static int makeHandle(int tag, int id) {
        return (tag << TAG_SHIFT) | id;
    }

    private int allocLeaf(V val, int sufOff) {
        int id;
        if (freeLeafCount > 0) {
            id = freeLeaves[--freeLeafCount];
        } else {
            id = leafNext++;
            int c = id >>> LEAF_SHIFT;
            int l = id & LEAF_MASK;
            if (leafVals == null) {
                leafVals = new Object[8][];
                leafOff = new int[8][];
            }
            if (c >= leafVals.length) {
                leafVals = Arrays.copyOf(leafVals, leafVals.length << 1);
                leafOff = Arrays.copyOf(leafOff, leafOff.length << 1);
            }
            if (c == 0) {
                if (leafVals[0] == null) {
                    leafVals[0] = new Object[16];
                    leafOff[0] = new int[16];
                } else if (l >= leafVals[0].length) {
                    int nc = Math.min(LEAF_CHUNK, leafVals[0].length << 1);
                    leafVals[0] = Arrays.copyOf(leafVals[0], nc);
                    leafOff[0] = Arrays.copyOf(leafOff[0], nc);
                }
            } else if (leafVals[c] == null) {
                leafVals[c] = new Object[LEAF_CHUNK];
                leafOff[c] = new int[LEAF_CHUNK];
            }
        }
        leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK] = val;
        leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK] = sufOff;
        return makeHandle(TAG_LEAF, id);
    }

    private void freeLeaf(int id) {
        int c = id >>> LEAF_SHIFT;
        int l = id & LEAF_MASK;
        int off = leafOff[c][l];
        if (off >= 0) {
            byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
            int pos = off & SUF_MASK;
            int b0 = chunk[pos] & 0xFF;
            int oldTotal = ((b0 & 0x80) == 0)
                    ? (b0 + 1)
                    : (((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15)) + 3);
            liveSuffixBytes -= oldTotal;
            deadSuffixBytes += oldTotal;
        }
        leafVals[c][l] = null;
        leafOff[c][l] = SUFFIX_FREED;
        if (freeLeaves == null) freeLeaves = new int[16];
        else if (freeLeafCount == freeLeaves.length) freeLeaves = Arrays.copyOf(freeLeaves, freeLeaves.length << 1);
        freeLeaves[freeLeafCount++] = id;
    }

    private int allocNode1Bytes(int child, byte[] src, int from, int len) {
        int id;
        if (n1Free >= 0) {
            id = n1Free;
            byte[] s = node1s[id >>> N1_SHIFT];
            int b = (id & N1_MASK) * N1_STRIDE;
            n1Free = (int) INT_LE.get(s, b);
            Arrays.fill(s, b, b + N1_STRIDE, (byte) 0);
        } else {
            id = n1Next++;
            int c = id >>> N1_SHIFT;
            int l = id & N1_MASK;
            if (node1s == null) node1s = new byte[8][];
            if (c >= node1s.length) node1s = Arrays.copyOf(node1s, node1s.length << 1);
            if (c == 0) {
                if (node1s[0] == null) node1s[0] = new byte[8 * N1_STRIDE];
                else if (l >= node1s[0].length / N1_STRIDE) {
                    node1s[0] = Arrays.copyOf(node1s[0], Math.min(N1_CHUNK, (node1s[0].length / N1_STRIDE) << 1) * N1_STRIDE);
                }
            } else if (node1s[c] == null) {
                node1s[c] = new byte[N1_CHUNK * N1_STRIDE];
            }
        }
        byte[] s = node1s[id >>> N1_SHIFT];
        int base = (id & N1_MASK) * N1_STRIDE;
        INT_LE.set(s, base, child);
        INT_LE.set(s, base + 4, len);
        System.arraycopy(src, from, s, base + 8, len);
        return makeHandle(TAG_NODE1, id);
    }

    private void freeNode1Id(int id) {
        INT_LE.set(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE, n1Free);
        n1Free = id;
    }

    private int allocNode4Id() {
        int id;
        if (n4Free >= 0) {
            id = n4Free;
            byte[] s = node4s[id >>> N4_SHIFT];
            int b = (id & N4_MASK) * N4_STRIDE;
            n4Free = (int) INT_LE.get(s, b);
            Arrays.fill(s, b, b + N4_STRIDE, (byte) 0);
            return id;
        }
        id = n4Next++;
        int c = id >>> N4_SHIFT;
        int l = id & N4_MASK;
        if (node4s == null) node4s = new byte[8][];
        if (c >= node4s.length) node4s = Arrays.copyOf(node4s, node4s.length << 1);
        if (c == 0) {
            if (node4s[0] == null) node4s[0] = new byte[8 * N4_STRIDE];
            else if (l >= node4s[0].length / N4_STRIDE) {
                node4s[0] = Arrays.copyOf(node4s[0], Math.min(N4_CHUNK, (node4s[0].length / N4_STRIDE) << 1) * N4_STRIDE);
            }
        } else if (node4s[c] == null) {
            node4s[c] = new byte[N4_CHUNK * N4_STRIDE];
        }
        return id;
    }

    private void freeNode4Id(int id) {
        INT_LE.set(node4s[id >>> N4_SHIFT], (id & N4_MASK) * N4_STRIDE, n4Free);
        n4Free = id;
    }

    private int allocNode4Pair(int b1, int c1, int b2, int c2) {
        int id = allocNode4Id();
        byte[] s = node4s[id >>> N4_SHIFT];
        int base = (id & N4_MASK) * N4_STRIDE;
        if (b1 < b2) {
            INT_LE.set(s, base, b1 | (b2 << 8));
            INT_LE.set(s, base + 4, c1);
            INT_LE.set(s, base + 8, c2);
        } else {
            INT_LE.set(s, base, b2 | (b1 << 8));
            INT_LE.set(s, base + 4, c2);
            INT_LE.set(s, base + 8, c1);
        }
        return makeHandle(TAG_NODE4, id);
    }

    private int allocNode16Id() {
        int id;
        if (n16Free >= 0) {
            id = n16Free;
            byte[] s = node16s[id >>> N16_SHIFT];
            int b = (id & N16_MASK) * N16_STRIDE;
            n16Free = (int) INT_LE.get(s, b);
            Arrays.fill(s, b, b + N16_STRIDE, (byte) 0);
            return id;
        }
        id = n16Next++;
        int c = id >>> N16_SHIFT;
        int l = id & N16_MASK;
        if (node16s == null) node16s = new byte[8][];
        if (c >= node16s.length) node16s = Arrays.copyOf(node16s, node16s.length << 1);
        if (c == 0) {
            if (node16s[0] == null) node16s[0] = new byte[4 * N16_STRIDE];
            else if (l >= node16s[0].length / N16_STRIDE) {
                node16s[0] = Arrays.copyOf(node16s[0], Math.min(N16_CHUNK, (node16s[0].length / N16_STRIDE) << 1) * N16_STRIDE);
            }
        } else if (node16s[c] == null) {
            node16s[c] = new byte[N16_CHUNK * N16_STRIDE];
        }
        return id;
    }

    private void freeNode16Id(int id) {
        INT_LE.set(node16s[id >>> N16_SHIFT], (id & N16_MASK) * N16_STRIDE, n16Free);
        n16Free = id;
    }

    private int allocNode48Id() {
        int id;
        if (n48Free >= 0) {
            id = n48Free;
            byte[] s = node48s[id >>> N48_SHIFT];
            int b = (id & N48_MASK) * N48_STRIDE;
            n48Free = (int) INT_LE.get(s, b);
            Arrays.fill(s, b, b + N48_STRIDE, (byte) 0);
            return id;
        }
        id = n48Next++;
        int c = id >>> N48_SHIFT;
        int l = id & N48_MASK;
        if (node48s == null) node48s = new byte[8][];
        if (c >= node48s.length) node48s = Arrays.copyOf(node48s, node48s.length << 1);
        if (c == 0) {
            if (node48s[0] == null) node48s[0] = new byte[2 * N48_STRIDE];
            else if (l >= node48s[0].length / N48_STRIDE) {
                node48s[0] = Arrays.copyOf(node48s[0], Math.min(N48_CHUNK, (node48s[0].length / N48_STRIDE) << 1) * N48_STRIDE);
            }
        } else if (node48s[c] == null) {
            node48s[c] = new byte[N48_CHUNK * N48_STRIDE];
        }
        return id;
    }

    private void freeNode48Id(int id) {
        INT_LE.set(node48s[id >>> N48_SHIFT], (id & N48_MASK) * N48_STRIDE, n48Free);
        n48Free = id;
    }

    private int allocNode256Id() {
        int id;
        if (n256Free >= 0) {
            id = n256Free;
            byte[] s = node256s[id >>> N256_SHIFT];
            int b = (id & N256_MASK) * N256_STRIDE;
            n256Free = (int) INT_LE.get(s, b);
            Arrays.fill(s, b, b + N256_STRIDE, (byte) 0);
            return id;
        }
        id = n256Next++;
        int c = id >>> N256_SHIFT;
        int l = id & N256_MASK;
        if (node256s == null) node256s = new byte[8][];
        if (c >= node256s.length) node256s = Arrays.copyOf(node256s, node256s.length << 1);
        if (c == 0) {
            if (node256s[0] == null) node256s[0] = new byte[N256_STRIDE];
            else if (l >= node256s[0].length / N256_STRIDE) {
                node256s[0] = Arrays.copyOf(node256s[0], Math.min(N256_CHUNK, (node256s[0].length / N256_STRIDE) << 1) * N256_STRIDE);
            }
        } else if (node256s[c] == null) {
            node256s[c] = new byte[N256_CHUNK * N256_STRIDE];
        }
        return id;
    }

    private void freeNode256Id(int id) {
        INT_LE.set(node256s[id >>> N256_SHIFT], (id & N256_MASK) * N256_STRIDE, n256Free);
        n256Free = id;
    }

    private void replaceChild(int tag, int id, int b, int child) {
        switch (tag) {
            case TAG_NODE4 -> {
                byte[] s = node4s[id >>> N4_SHIFT];
                int base = (id & N4_MASK) * N4_STRIDE;
                int k = (int) INT_LE.get(s, base);
                if ((k & 0xFF) == b) INT_LE.set(s, base + 4, child);
                else if (((k >>> 8) & 0xFF) == b) INT_LE.set(s, base + 8, child);
                else if (((k >>> 16) & 0xFF) == b) INT_LE.set(s, base + 12, child);
                else INT_LE.set(s, base + 16, child);
            }
            case TAG_NODE16 -> {
                byte[] s = node16s[id >>> N16_SHIFT];
                int base = (id & N16_MASK) * N16_STRIDE;
                int cnt = node16Count(s, base);
                for (int i = 0; i < cnt; i++) {
                    if ((s[base + i] & 0xFF) == b) {
                        INT_LE.set(s, base + 16 + (i << 2), child);
                        return;
                    }
                }
            }
            case TAG_NODE48 -> {
                byte[] s = node48s[id >>> N48_SHIFT];
                int base = (id & N48_MASK) * N48_STRIDE;
                INT_LE.set(s, base + 264 + ((s[base + 8 + b] - 1) << 2), child);
            }
            case TAG_NODE256 -> {
                byte[] s = node256s[id >>> N256_SHIFT];
                INT_LE.set(s, (id & N256_MASK) * N256_STRIDE + 4 + (b << 2), child);
            }
            default -> {}
        }
    }

    private int addChild(int tag, int id, int b, int child) {
        return switch (tag) {
            case TAG_NODE4 -> addChildNode4(id, b, child);
            case TAG_NODE16 -> addChildNode16(id, b, child);
            case TAG_NODE48 -> addChildNode48(id, b, child);
            case TAG_NODE256 -> addChildNode256(id, b, child);
            default -> throw new IllegalStateException();
        };
    }

    private int addChildNode4(int id, int b, int child) {
        byte[] s = node4s[id >>> N4_SHIFT];
        int base = (id & N4_MASK) * N4_STRIDE;
        int cnt = node4Count(s, base);
        int k = (int) INT_LE.get(s, base);
        if (cnt < 4) {
            int pos = 0;
            while (pos < cnt && ((k >>> (pos << 3)) & 0xFF) < b) pos++;
            for (int i = cnt; i > pos; i--) {
                INT_LE.set(s, base + 4 + (i << 2), (int) INT_LE.get(s, base + 4 + ((i - 1) << 2)));
            }
            INT_LE.set(s, base + 4 + (pos << 2), child);
            int loMask = (pos == 0) ? 0 : (-1 >>> ((4 - pos) << 3));
            INT_LE.set(s, base, (k & loMask) | (b << (pos << 3)) | ((k & ~loMask) << 8));
            return makeHandle(TAG_NODE4, id);
        }
        int c0 = (int) INT_LE.get(s, base + 4);
        int c1 = (int) INT_LE.get(s, base + 8);
        int c2 = (int) INT_LE.get(s, base + 12);
        int c3 = (int) INT_LE.get(s, base + 16);
        freeNode4Id(id);
        int n16Id = allocNode16Id();
        byte[] d = node16s[n16Id >>> N16_SHIFT];
        int db = (n16Id & N16_MASK) * N16_STRIDE;
        LONG_LE.set(d, db, Integer.toUnsignedLong(k));
        INT_LE.set(d, db + 16, c0);
        INT_LE.set(d, db + 20, c1);
        INT_LE.set(d, db + 24, c2);
        INT_LE.set(d, db + 28, c3);
        return addChildNode16(n16Id, b, child);
    }

    private int addChildNode16(int id, int b, int child) {
        byte[] s = node16s[id >>> N16_SHIFT];
        int base = (id & N16_MASK) * N16_STRIDE;
        int cnt = node16Count(s, base);
        if (cnt < 16) {
            int pos = 0;
            while (pos < cnt && (s[base + pos] & 0xFF) < b) pos++;
            if (pos < cnt) {
                System.arraycopy(s, base + pos, s, base + pos + 1, cnt - pos);
                System.arraycopy(s, base + 16 + (pos << 2), s, base + 16 + ((pos + 1) << 2), (cnt - pos) << 2);
            }
            s[base + pos] = (byte) b;
            INT_LE.set(s, base + 16 + (pos << 2), child);
            return makeHandle(TAG_NODE16, id);
        }
        int n48Id = allocNode48Id();
        byte[] d = node48s[n48Id >>> N48_SHIFT];
        int db = (n48Id & N48_MASK) * N48_STRIDE;
        for (int i = 0; i < 16; i++) {
            int kb = s[base + i] & 0xFF;
            d[db + 8 + kb] = (byte) (i + 1);
            INT_LE.set(d, db + 264 + (i << 2), (int) INT_LE.get(s, base + 16 + (i << 2)));
        }
        LONG_LE.set(d, db, 0xFFFFL);
        freeNode16Id(id);
        return addChildNode48(n48Id, b, child);
    }

    private int addChildNode48(int id, int b, int child) {
        byte[] s = node48s[id >>> N48_SHIFT];
        int base = (id & N48_MASK) * N48_STRIDE;
        long occ = (long) LONG_LE.get(s, base);
        long freeBits = ~occ & 0xFFFF_FFFF_FFFFL;
        if (freeBits != 0L) {
            int slot = Long.numberOfTrailingZeros(freeBits);
            LONG_LE.set(s, base, occ | (1L << slot));
            s[base + 8 + b] = (byte) (slot + 1);
            INT_LE.set(s, base + 264 + (slot << 2), child);
            return makeHandle(TAG_NODE48, id);
        }
        int n256Id = allocNode256Id();
        byte[] d = node256s[n256Id >>> N256_SHIFT];
        int db = (n256Id & N256_MASK) * N256_STRIDE;
        for (int i = 0; i < 256; i++) {
            int slot = s[base + 8 + i];
            if (slot != 0) {
                INT_LE.set(d, db + 4 + (i << 2), (int) INT_LE.get(s, base + 264 + ((slot - 1) << 2)));
            }
        }
        INT_LE.set(d, db, 48);
        freeNode48Id(id);
        return addChildNode256(n256Id, b, child);
    }

    private int addChildNode256(int id, int b, int child) {
        byte[] s = node256s[id >>> N256_SHIFT];
        int base = (id & N256_MASK) * N256_STRIDE;
        INT_LE.set(s, base, ((int) INT_LE.get(s, base)) + 1);
        INT_LE.set(s, base + 4 + (b << 2), child);
        return makeHandle(TAG_NODE256, id);
    }

    private int removeChild(int tag, int id, int b) {
        return switch (tag) {
            case TAG_NODE4 -> removeChildNode4(id, b);
            case TAG_NODE16 -> removeChildNode16(id, b);
            case TAG_NODE48 -> removeChildNode48(id, b);
            case TAG_NODE256 -> removeChildNode256(id, b);
            default -> TAG_EMPTY;
        };
    }

    private int removeChildNode4(int id, int b) {
        byte[] s = node4s[id >>> N4_SHIFT];
        int base = (id & N4_MASK) * N4_STRIDE;
        int cnt = node4Count(s, base);
        int k = (int) INT_LE.get(s, base);
        int pos = -1;
        for (int i = 0; i < cnt; i++) {
            if (((k >>> (i << 3)) & 0xFF) == b) { pos = i; break; }
        }
        if (pos < 0) return makeHandle(TAG_NODE4, id);
        for (int i = pos; i < cnt - 1; i++) {
            INT_LE.set(s, base + 4 + (i << 2), (int) INT_LE.get(s, base + 4 + ((i + 1) << 2)));
        }
        INT_LE.set(s, base + 4 + ((cnt - 1) << 2), TAG_EMPTY);
        int loMask = (pos == 0) ? 0 : (-1 >>> ((4 - pos) << 3));
        int hiMask = (pos == 3) ? 0 : (-1 << ((pos + 1) << 3));
        int newK = (k & loMask) | ((k & hiMask) >>> 8);
        INT_LE.set(s, base, newK);
        if (cnt - 1 == 1) {
            int onlyByte = newK & 0xFF;
            int onlyChild = (int) INT_LE.get(s, base + 4);
            freeNode4Id(id);
            int cTag = onlyChild >>> TAG_SHIFT;
            int cId = onlyChild & ID_MASK;
            if (cTag == TAG_LEAF) {
                if (onlyByte != END_BYTE) prependByteToLeafSuffix(cId, onlyByte);
                return onlyChild;
            }
            if (cTag == TAG_NODE1) {
                byte[] cs = node1s[cId >>> N1_SHIFT];
                int cb = (cId & N1_MASK) * N1_STRIDE;
                int cLen = (int) INT_LE.get(cs, cb + 4);
                if (cLen < 16) {
                    System.arraycopy(cs, cb + 8, cs, cb + 9, cLen);
                    cs[cb + 8] = (byte) onlyByte;
                    INT_LE.set(cs, cb + 4, cLen + 1);
                    return onlyChild;
                }
            }
            return allocNode1Bytes(onlyChild, new byte[]{(byte) onlyByte}, 0, 1);
        }
        return makeHandle(TAG_NODE4, id);
    }

    private int removeChildNode16(int id, int b) {
        byte[] s = node16s[id >>> N16_SHIFT];
        int base = (id & N16_MASK) * N16_STRIDE;
        int cnt = node16Count(s, base);
        int pos = -1;
        for (int i = 0; i < cnt; i++) {
            if ((s[base + i] & 0xFF) == b) { pos = i; break; }
        }
        if (pos < 0) return makeHandle(TAG_NODE16, id);
        int last = cnt - 1;
        if (pos < last) {
            System.arraycopy(s, base + pos + 1, s, base + pos, last - pos);
            System.arraycopy(s, base + 16 + ((pos + 1) << 2), s, base + 16 + (pos << 2), (last - pos) << 2);
        }
        s[base + last] = 0;
        INT_LE.set(s, base + 16 + (last << 2), TAG_EMPTY);
        if (last <= SHRINK_16_TO_4) {
            int n4Id = allocNode4Id();
            byte[] d = node4s[n4Id >>> N4_SHIFT];
            int db = (n4Id & N4_MASK) * N4_STRIDE;
            int keys4 = 0;
            for (int i = 0; i < last; i++) {
                keys4 |= (s[base + i] & 0xFF) << (i << 3);
                INT_LE.set(d, db + 4 + (i << 2), (int) INT_LE.get(s, base + 16 + (i << 2)));
            }
            INT_LE.set(d, db, keys4);
            freeNode16Id(id);
            return makeHandle(TAG_NODE4, n4Id);
        }
        return makeHandle(TAG_NODE16, id);
    }

    private int removeChildNode48(int id, int b) {
        byte[] s = node48s[id >>> N48_SHIFT];
        int base = (id & N48_MASK) * N48_STRIDE;
        int slot1 = s[base + 8 + b];
        if (slot1 == 0) return makeHandle(TAG_NODE48, id);
        int slot = slot1 - 1;
        s[base + 8 + b] = 0;
        INT_LE.set(s, base + 264 + (slot << 2), TAG_EMPTY);
        long occ = ((long) LONG_LE.get(s, base)) & ~(1L << slot);
        LONG_LE.set(s, base, occ);
        if (Long.bitCount(occ) <= SHRINK_48_TO_16) {
            int n16Id = allocNode16Id();
            byte[] d = node16s[n16Id >>> N16_SHIFT];
            int db = (n16Id & N16_MASK) * N16_STRIDE;
            int idx = 0;
            for (int kb = 0; kb < 256; kb++) {
                int sl = s[base + 8 + kb];
                if (sl != 0) {
                    d[db + idx] = (byte) kb;
                    INT_LE.set(d, db + 16 + (idx << 2), (int) INT_LE.get(s, base + 264 + ((sl - 1) << 2)));
                    idx++;
                }
            }
            freeNode48Id(id);
            return makeHandle(TAG_NODE16, n16Id);
        }
        return makeHandle(TAG_NODE48, id);
    }

    private int removeChildNode256(int id, int b) {
        byte[] s = node256s[id >>> N256_SHIFT];
        int base = (id & N256_MASK) * N256_STRIDE;
        if ((int) INT_LE.get(s, base + 4 + (b << 2)) == TAG_EMPTY) return makeHandle(TAG_NODE256, id);
        INT_LE.set(s, base + 4 + (b << 2), TAG_EMPTY);
        int cnt = ((int) INT_LE.get(s, base)) - 1;
        INT_LE.set(s, base, cnt);
        if (cnt <= SHRINK_256_TO_48) {
            int n48Id = allocNode48Id();
            byte[] d = node48s[n48Id >>> N48_SHIFT];
            int db = (n48Id & N48_MASK) * N48_STRIDE;
            int slot = 0;
            for (int kb = 0; kb < 256; kb++) {
                int ch = (int) INT_LE.get(s, base + 4 + (kb << 2));
                if (ch != TAG_EMPTY) {
                    d[db + 8 + kb] = (byte) (slot + 1);
                    INT_LE.set(d, db + 264 + (slot << 2), ch);
                    slot++;
                }
            }
            LONG_LE.set(d, db, (1L << slot) - 1L);
            freeNode256Id(id);
            return makeHandle(TAG_NODE48, n48Id);
        }
        return makeHandle(TAG_NODE256, id);
    }

    private static int node4Count(byte[] s, int b) {
        int c = 0;
        while (c < 4 && (int) INT_LE.get(s, b + 4 + (c << 2)) != TAG_EMPTY) c++;
        return c;
    }

    private static int node16Count(byte[] s, int b) {
        int c = 0;
        while (c < 16 && (int) INT_LE.get(s, b + 16 + (c << 2)) != TAG_EMPTY) c++;
        return c;
    }
}

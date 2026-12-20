package io.github.maps.impl.art;

import io.github.maps.impl.art.ArtNode.InnerNode;
import io.github.maps.impl.art.ArtNode.Leaf;
import io.github.maps.impl.art.ArtNode.Node4;
import io.github.maps.impl.art.ArtNode.Node16;
import io.github.maps.impl.art.ArtNode.Node48;
import io.github.maps.impl.art.ArtNode.Node256;
import io.github.maps.impl.hot.KeyEncoder;

import java.util.AbstractMap;
import java.util.AbstractSet;
import java.util.Arrays;
import java.util.Iterator;
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.Set;
import java.util.function.BiConsumer;

/**
 * Adaptive Radix Tree ({@code ART}, Leis, Kemper &amp; Neumann, ICDE 2013) implementing {@link Map}.
 *
 * <p>Formally verified in Lean 4 ({@code formal/art/Art/{Key,Node,Ops}.lean}):
 * <ul>
 *   <li>Four adaptive inner node types ({@code Node4}/{@code Node16}/{@code Node48}/{@code Node256})
 *       with inline packed keys ({@code int} in {@code Node4}, 2&times;{@code long} SWAR in {@code Node16})
 *       and inline {@code c0..c3} children in {@code Node4} (single 48 B heap object).</li>
 *   <li>Hybrid / optimistic path compression ({@code art_optimisticLookup_eq_exact},
 *       {@code art_subtree_shares_prefix}): each inner node stores inline {@code long prefix8} +
 *       {@code int prefixLen} with zero {@code byte[]} prefix arrays.</li>
 *   <li>Lazy expansion on insert and 1-child O(1) bitwise path collapse on delete
 *       ({@code art_insert_preserves_wf}, {@code art_delete_preserves_wf}).</li>
 *   <li>Zero-allocation ordered {@link #forEach(BiConsumer)} matching {@link java.util.TreeMap}
 *       for {@link Integer}, {@link Long}, and ASCII {@link String} keys.</li>
 * </ul>
 */
public final class ArtMap<K, V> extends AbstractMap<K, V> {

    private static final byte KEY_CUSTOM = 0;
    private static final byte KEY_INT = 1;
    private static final byte KEY_LONG = 2;
    private static final byte KEY_STRING = 3;

    private KeyEncoder<K> encoder;
    private Object root;
    private int size;
    private byte keyKind;
    private boolean allFastKeys = true;

    // Reusable mutation-result carrier fields (single-threaded Map contract, zero per-op allocation)
    private V oldValue;
    private boolean found;

    public ArtMap() {
    }

    public ArtMap(KeyEncoder<K> encoder) {
        this.encoder = Objects.requireNonNull(encoder, "encoder");
    }

    @SuppressWarnings("unchecked")
    public static <K, V> ArtMap<K, V> fromArrays(K[] keys, V[] values) {
        if (keys.length != values.length) {
            throw new IllegalArgumentException("keys and values length mismatch");
        }
        ArtMap<K, V> map = new ArtMap<>();
        int n = keys.length;
        if (n == 0) {
            return map;
        }
        map.resolveEncoder(keys[0]);
        for (int i = 0; i < n; i++) {
            map.put(keys[i], values[i]);
        }
        return map;
    }

    @SuppressWarnings("unchecked")
    public static <K, V> ArtMap<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
        ArtMap<K, V> map = new ArtMap<>();
        int n = entries.length;
        if (n == 0) {
            return map;
        }
        map.resolveEncoder(entries[0].getKey());
        for (int i = 0; i < n; i++) {
            Map.Entry<K, V> e = entries[i];
            map.put(e.getKey(), e.getValue());
        }
        return map;
    }

    @SuppressWarnings("unchecked")
    private KeyEncoder<K> resolveEncoder(K sampleKey) {
        KeyEncoder<K> enc = this.encoder;
        if (enc != null) {
            return enc;
        }
        Objects.requireNonNull(sampleKey, "ArtMap does not support null keys");
        if (sampleKey instanceof Integer) {
            this.keyKind = KEY_INT;
            this.encoder = (KeyEncoder<K>) KeyEncoder.INTEGER;
        } else if (sampleKey instanceof Long) {
            this.keyKind = KEY_LONG;
            this.encoder = (KeyEncoder<K>) KeyEncoder.LONG;
        } else if (sampleKey instanceof String) {
            this.keyKind = KEY_STRING;
            this.encoder = (KeyEncoder<K>) KeyEncoder.STRING;
        } else {
            throw new IllegalArgumentException(
                    "No default KeyEncoder for key type " + sampleKey.getClass().getName()
                            + "; pass a custom KeyEncoder<K> to ArtMap(KeyEncoder)");
        }
        return this.encoder;
    }

    @Override
    public int size() {
        return size;
    }

    @Override
    public boolean isEmpty() {
        return size == 0;
    }

    @Override
    public V get(Object key) {
        Leaf<K, V> leaf = findLeaf(key);
        return leaf != null ? leaf.value : null;
    }

    @Override
    public boolean containsKey(Object key) {
        return findLeaf(key) != null;
    }

    /**
     * Zero-allocation optimistic ART lookup ({@code artLookupOptimistic} in Lean 4).
     *
     * <p>When {@code allFastKeys} is true, reads only the visited trie bytes via {@code loadBE64Fast}
     * and {@code byteAtFast} (skipping full-string ASCII scans on long prefixes!). Any non-ASCII
     * lookup key either misses in the trie or fails {@code leaf.key.equals(key)} since all stored
     * keys are fast ASCII.
     */
    private boolean isCompatibleKey(Object key) {
        return switch (keyKind) {
            case KEY_INT -> key instanceof Integer;
            case KEY_LONG -> key instanceof Long;
            case KEY_STRING -> key instanceof String;
            default -> true;
        };
    }

    @SuppressWarnings("unchecked")
    private Leaf<K, V> findLeaf(Object key) {
        Object cur = this.root;
        if (key == null || cur == null || !isCompatibleKey(key)) {
            return null;
        }
        KeyEncoder<K> enc = this.encoder;
        K k = (K) key;
        if (!this.allFastKeys) {
            return findLeafSlow(cur, k, enc);
        }
        int depth = 0;
        while (cur instanceof InnerNode inner) {
            int pLen = inner.prefixLen;
            if (pLen > 0) {
                long diff = enc.loadBE64Fast(k, depth) ^ inner.prefix8;
                int shift = (8 - Math.min(pLen, 8)) << 3;
                if ((diff >>> shift) != 0L) {
                    return null;
                }
                depth += pLen;
            }
            int b = enc.byteAtFast(k, depth) & 0xFF;
            cur = ArtNode.findChild(inner, b);
            if (cur == null) {
                return null;
            }
            depth++;
        }
        Leaf<K, V> leaf = (Leaf<K, V>) cur;
        return (leaf.key == k || leaf.key.equals(k)) ? leaf : null;
    }

    @SuppressWarnings("unchecked")
    private Leaf<K, V> findLeafSlow(Object cur, K k, KeyEncoder<K> enc) {
        int depth = 0;
        while (cur instanceof InnerNode inner) {
            int pLen = inner.prefixLen;
            if (pLen > 0) {
                long diff = enc.loadBE64(k, depth) ^ inner.prefix8;
                int shift = (8 - Math.min(pLen, 8)) << 3;
                if ((diff >>> shift) != 0L) {
                    return null;
                }
                depth += pLen;
            }
            int b = enc.byteAt(k, depth);
            cur = ArtNode.findChild(inner, b);
            if (cur == null) {
                return null;
            }
            depth++;
        }
        Leaf<K, V> leaf = (Leaf<K, V>) cur;
        return (leaf.key == k || leaf.key.equals(k)) ? leaf : null;
    }

    @Override
    public V put(K key, V value) {
        Objects.requireNonNull(key, "ArtMap does not support null keys");
        KeyEncoder<K> enc = resolveEncoder(key);
        if (allFastKeys && !enc.isFastKey(key)) {
            allFastKeys = false;
        }
        if (root == null) {
            root = new Leaf<>(key, value);
            size = 1;
            return null;
        }
        oldValue = null;
        found = false;
        root = insert(root, key, value, 0, enc, allFastKeys);
        if (!found) {
            size++;
            return null;
        }
        V prev = oldValue;
        oldValue = null;
        return prev;
    }

    @SuppressWarnings("unchecked")
    private Object insert(Object node, K key, V value, int depth, KeyEncoder<K> enc, boolean fast) {
        if (node instanceof Leaf<?, ?> rawLeaf) {
            Leaf<K, V> leaf = (Leaf<K, V>) rawLeaf;
            if (leaf.key == key || leaf.key.equals(key)) {
                oldValue = leaf.value;
                leaf.value = value;
                found = true;
                return leaf;
            }
            // Lazy expansion: split single leaf into a Node4 at the first differing byte d >= depth
            int d = firstDiffByte(enc, leaf.key, key, depth, fast);
            int pLen = d - depth;
            long pfx8 = loadPrefix8(enc, leaf.key, depth, pLen, fast);
            int bOld = byteAt(enc, leaf.key, d, fast);
            int bNew = byteAt(enc, key, d, fast);
            return Node4.ofPair(pfx8, pLen, bOld, leaf, bNew, new Leaf<>(key, value));
        }

        InnerNode inner = (InnerNode) node;
        int pLen = inner.prefixLen;
        if (pLen > 0) {
            int mismatch = checkPrefixForInsert(inner, key, depth, enc, fast);
            if (mismatch < pLen) {
                // Path-compression prefix split at offset `mismatch`
                long sharedPfx8 = maskTopBytes(inner.prefix8, mismatch);
                int bOld;
                int remLen = pLen - mismatch - 1;
                if (pLen <= 8) {
                    bOld = (int) ((inner.prefix8 >>> ((7 - mismatch) << 3)) & 0xFFL);
                    inner.prefix8 = remLen == 0 ? 0L : (inner.prefix8 << ((mismatch + 1) << 3));
                } else {
                    K rep = ArtNode.<K, V>anyLeaf(inner).key;
                    bOld = byteAt(enc, rep, depth + mismatch, fast);
                    inner.prefix8 = loadPrefix8(enc, rep, depth + mismatch + 1, remLen, fast);
                }
                inner.prefixLen = remLen;
                int bNew = byteAt(enc, key, depth + mismatch, fast);
                return Node4.ofPair(sharedPfx8, mismatch, bOld, inner, bNew, new Leaf<>(key, value));
            }
            depth += pLen;
        }

        int b = byteAt(enc, key, depth, fast);
        Object child = ArtNode.findChild(inner, b);
        if (child == null) {
            return ArtNode.addChild(inner, b, new Leaf<>(key, value));
        }
        Object updated = insert(child, key, value, depth + 1, enc, fast);
        if (updated != child) {
            ArtNode.replaceChild(inner, b, updated);
        }
        return inner;
    }

    /**
     * Checks {@code key} against {@code inner}'s full compressed prefix of length {@code pLen}.
     * Uses inline {@code prefix8} first; only fetches {@code anyLeaf(inner)} if {@code pLen > 8}
     * and the first 8 bytes match (justified by {@code art_subtree_shares_prefix}).
     */
    private int checkPrefixForInsert(InnerNode inner, K key, int depth, KeyEncoder<K> enc, boolean fast) {
        int pLen = inner.prefixLen;
        long keyWord = loadBE64(enc, key, depth, fast);
        long diff = keyWord ^ inner.prefix8;
        int checkBytes = Math.min(pLen, 8);
        int shift = (8 - checkBytes) << 3;
        if ((diff >>> shift) != 0L) {
            return Long.numberOfLeadingZeros(diff) >>> 3;
        }
        if (pLen <= 8) {
            return pLen;
        }
        K rep = ArtNode.<K, V>anyLeaf(inner).key;
        int i = 8;
        while (i + 8 <= pLen) {
            long d = loadBE64(enc, rep, depth + i, fast) ^ loadBE64(enc, key, depth + i, fast);
            if (d != 0L) {
                return i + (Long.numberOfLeadingZeros(d) >>> 3);
            }
            i += 8;
        }
        while (i < pLen) {
            if (byteAt(enc, rep, depth + i, fast) != byteAt(enc, key, depth + i, fast)) {
                return i;
            }
            i++;
        }
        return pLen;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V remove(Object key) {
        if (key == null || root == null || !isCompatibleKey(key)) {
            return null;
        }
        KeyEncoder<K> enc = this.encoder;
        K k = (K) key;
        boolean fast = this.allFastKeys;
        oldValue = null;
        found = false;
        root = delete(root, k, 0, enc, fast);
        if (!found) {
            return null;
        }
        size--;
        V prev = oldValue;
        oldValue = null;
        return prev;
    }

    /**
     * Optimistic delete with hysteresis node shrinking and 1-child bitwise path collapse.
     * By {@code optimistic_some_agrees} in {@code formal/art/Art/Ops.lean}, if optimistic descent
     * reaches a leaf with {@code leaf.key.equals(key)}, then {@code key} matched every compressed
     * prefix byte on the path from root to leaf.
     */
    @SuppressWarnings("unchecked")
    private Object delete(Object node, K key, int depth, KeyEncoder<K> enc, boolean fast) {
        if (node instanceof Leaf<?, ?> rawLeaf) {
            Leaf<K, V> leaf = (Leaf<K, V>) rawLeaf;
            if (leaf.key == key || leaf.key.equals(key)) {
                oldValue = leaf.value;
                found = true;
                return null;
            }
            return leaf;
        }
        InnerNode inner = (InnerNode) node;
        int pLen = inner.prefixLen;
        if (pLen > 0) {
            long diff = loadBE64(enc, key, depth, fast) ^ inner.prefix8;
            int shift = (8 - Math.min(pLen, 8)) << 3;
            if ((diff >>> shift) != 0L) {
                return inner;
            }
            depth += pLen;
        }
        int b = byteAt(enc, key, depth, fast);
        Object child = ArtNode.findChild(inner, b);
        if (child == null) {
            return inner;
        }
        Object updated = delete(child, key, depth + 1, enc, fast);
        if (!found) {
            return inner;
        }
        if (updated == null) {
            return ArtNode.removeChild(inner, b);
        }
        if (updated != child) {
            ArtNode.replaceChild(inner, b, updated);
        }
        return inner;
    }

    @Override
    public void clear() {
        root = null;
        size = 0;
        oldValue = null;
        found = false;
        allFastKeys = true;
    }

    @Override
    public void forEach(BiConsumer<? super K, ? super V> action) {
        Objects.requireNonNull(action, "action");
        ArtNode.forEach(root, action);
    }

    @Override
    public Set<Map.Entry<K, V>> entrySet() {
        return new EntrySet();
    }

    private static <K> int byteAt(KeyEncoder<K> enc, K key, int idx, boolean fast) {
        return fast ? (enc.byteAtFast(key, idx) & 0xFF) : enc.byteAt(key, idx);
    }

    private static <K> long loadBE64(KeyEncoder<K> enc, K key, int baseByte, boolean fast) {
        return fast ? enc.loadBE64Fast(key, baseByte) : enc.loadBE64(key, baseByte);
    }

    private static <K> long loadPrefix8(KeyEncoder<K> enc, K key, int depth, int pLen, boolean fast) {
        if (pLen <= 0) {
            return 0L;
        }
        long word = loadBE64(enc, key, depth, fast);
        return maskTopBytes(word, pLen);
    }

    private static long maskTopBytes(long word, int len) {
        if (len <= 0) {
            return 0L;
        }
        if (len >= 8) {
            return word;
        }
        return word & (-1L << ((8 - len) << 3));
    }

    private static <K> int firstDiffByte(KeyEncoder<K> enc, K k1, K k2, int depth, boolean fast) {
        if (fast) {
            int d = depth;
            while (true) {
                long diff = enc.loadBE64Fast(k1, d) ^ enc.loadBE64Fast(k2, d);
                if (diff != 0L) {
                    return d + (Long.numberOfLeadingZeros(diff) >>> 3);
                }
                d += 8;
            }
        }
        int diffBit = enc.firstDiffBit(k1, k2);
        return diffBit >>> 3;
    }

    private final class EntrySet extends AbstractSet<Map.Entry<K, V>> {
        @Override
        public int size() {
            return ArtMap.this.size;
        }

        @Override
        public boolean isEmpty() {
            return ArtMap.this.size == 0;
        }

        @Override
        public void clear() {
            ArtMap.this.clear();
        }

        @Override
        public boolean contains(Object o) {
            if (!(o instanceof Map.Entry<?, ?> e)) {
                return false;
            }
            Leaf<K, V> leaf = findLeaf(e.getKey());
            return leaf != null && Objects.equals(leaf.value, e.getValue());
        }

        @Override
        public boolean remove(Object o) {
            if (!(o instanceof Map.Entry<?, ?> e)) {
                return false;
            }
            Leaf<K, V> leaf = findLeaf(e.getKey());
            if (leaf != null && Objects.equals(leaf.value, e.getValue())) {
                ArtMap.this.remove(e.getKey());
                return true;
            }
            return false;
        }

        @Override
        public Iterator<Map.Entry<K, V>> iterator() {
            return new EntryIterator();
        }
    }

    private final class EntryIterator implements Iterator<Map.Entry<K, V>> {
        private InnerNode[] nodeStack = new InnerNode[16];
        private int[] cursorStack = new int[16];
        private int depth;
        private Leaf<K, V> nextLeaf;
        private Leaf<K, V> lastReturned;

        EntryIterator() {
            if (root != null) {
                descendLeft(root);
            }
        }

        @SuppressWarnings("unchecked")
        private void descendLeft(Object cur) {
            while (cur instanceof InnerNode inner) {
                if (depth == nodeStack.length) {
                    nodeStack = Arrays.copyOf(nodeStack, depth << 1);
                    cursorStack = Arrays.copyOf(cursorStack, depth << 1);
                }
                int idx = nextChildCursor(inner, 0);
                if (idx < 0) {
                    nextLeaf = null;
                    return;
                }
                nodeStack[depth] = inner;
                cursorStack[depth] = idx + 1;
                depth++;
                cur = childAtCursor(inner, idx);
            }
            nextLeaf = (Leaf<K, V>) cur;
        }

        private void advance() {
            nextLeaf = null;
            while (depth > 0) {
                InnerNode parent = nodeStack[depth - 1];
                int nextIdx = nextChildCursor(parent, cursorStack[depth - 1]);
                if (nextIdx >= 0) {
                    cursorStack[depth - 1] = nextIdx + 1;
                    descendLeft(childAtCursor(parent, nextIdx));
                    return;
                }
                nodeStack[--depth] = null;
            }
        }

        private int nextChildCursor(InnerNode node, int from) {
            return switch (node.kind) {
                case ArtNode.KIND_4, ArtNode.KIND_16 -> from < node.count ? from : -1;
                case ArtNode.KIND_48 -> {
                    byte[] idx = ((Node48) node).childIndex;
                    for (int b = from; b < 256; b++) {
                        if (idx[b] != 0) {
                            yield b;
                        }
                    }
                    yield -1;
                }
                default -> {
                    Object[] ch = ((Node256) node).children;
                    for (int b = from; b < 256; b++) {
                        if (ch[b] != null) {
                            yield b;
                        }
                    }
                    yield -1;
                }
            };
        }

        private Object childAtCursor(InnerNode node, int cursor) {
            return switch (node.kind) {
                case ArtNode.KIND_4 -> ((Node4) node).getChildAt(cursor);
                case ArtNode.KIND_16 -> ((Node16) node).children[cursor];
                case ArtNode.KIND_48 -> {
                    Node48 n = (Node48) node;
                    yield n.children[n.childIndex[cursor] - 1];
                }
                default -> ((Node256) node).children[cursor];
            };
        }

        @Override
        public boolean hasNext() {
            return nextLeaf != null;
        }

        @Override
        public Map.Entry<K, V> next() {
            Leaf<K, V> leaf = nextLeaf;
            if (leaf == null) {
                throw new NoSuchElementException();
            }
            lastReturned = leaf;
            advance();
            return new ArtEntry(leaf);
        }

        @Override
        public void remove() {
            if (lastReturned == null) {
                throw new IllegalStateException();
            }
            K removeKey = lastReturned.key;
            lastReturned = null;
            ArtMap.this.remove(removeKey);
            // Reposition iterator cleanly to the saved nextLeaf if still present
            if (nextLeaf != null) {
                K resumeKey = nextLeaf.key;
                depth = 0;
                nextLeaf = null;
                seekFrom(resumeKey);
            }
        }

        @SuppressWarnings("unchecked")
        private void seekFrom(K target) {
            if (root == null) {
                return;
            }
            KeyEncoder<K> enc = ArtMap.this.encoder;
            boolean fast = ArtMap.this.allFastKeys;
            Object cur = root;
            int byteDepth = 0;
            while (cur instanceof InnerNode inner) {
                if (depth == nodeStack.length) {
                    nodeStack = Arrays.copyOf(nodeStack, depth << 1);
                    cursorStack = Arrays.copyOf(cursorStack, depth << 1);
                }
                byteDepth += inner.prefixLen;
                int b = byteAt(enc, target, byteDepth, fast);
                int curPos = findCursorGe(inner, b);
                if (curPos < 0) {
                    advance();
                    return;
                }
                nodeStack[depth] = inner;
                cursorStack[depth] = curPos + 1;
                depth++;
                cur = childAtCursor(inner, curPos);
                byteDepth++;
            }
            nextLeaf = (Leaf<K, V>) cur;
        }

        private int findCursorGe(InnerNode node, int b) {
            return switch (node.kind) {
                case ArtNode.KIND_4 -> {
                    Node4 n = (Node4) node;
                    for (int i = 0; i < n.count; i++) {
                        if (n.keyAt(i) >= b) yield i;
                    }
                    yield -1;
                }
                case ArtNode.KIND_16 -> {
                    Node16 n = (Node16) node;
                    for (int i = 0; i < n.count; i++) {
                        if (n.keyAt(i) >= b) yield i;
                    }
                    yield -1;
                }
                default -> nextChildCursor(node, b);
            };
        }
    }

    private final class ArtEntry implements Map.Entry<K, V> {
        private final Leaf<K, V> leaf;

        ArtEntry(Leaf<K, V> leaf) {
            this.leaf = leaf;
        }

        @Override
        public K getKey() {
            return leaf.key;
        }

        @Override
        public V getValue() {
            return leaf.value;
        }

        @Override
        public V setValue(V value) {
            V old = leaf.value;
            leaf.value = value;
            return old;
        }

        @Override
        public boolean equals(Object o) {
            if (!(o instanceof Map.Entry<?, ?> e)) {
                return false;
            }
            return Objects.equals(leaf.key, e.getKey()) && Objects.equals(leaf.value, e.getValue());
        }

        @Override
        public int hashCode() {
            return Objects.hashCode(leaf.key) ^ Objects.hashCode(leaf.value);
        }

        @Override
        public String toString() {
            return leaf.key + "=" + leaf.value;
        }
    }
}

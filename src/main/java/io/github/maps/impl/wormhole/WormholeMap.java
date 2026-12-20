package io.github.maps.impl.wormhole;

import io.github.maps.impl.wormhole.WormholeMetaTrie.Leaf;
import io.github.maps.impl.wormhole.WormholeMetaTrie.MetaTrieHT;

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
 * Wormhole (Wu, Ni, Jiang — EuroSys 2019) implementation of {@link java.util.Map}, directly
 * translated from the machine-checked Lean 4 formal model in {@code formal/wormhole/}.
 *
 * <p>Key architectural highlights (Option B — strictly sorted 64-entry leaves + 8-way SWAR tags):
 * <ul>
 *   <li>Capped O(log L) longest-prefix binary search over a flat open-addressed {@link MetaTrieHT}
 *       ({@code longestPrefixLenCapped_eq}).</li>
 *   <li>Unified sibling-jump leaf routing using hardware LZCNT {@code prevSetBit}
 *       ({@code metaTrieRoute_eq_targetLeafIdx}).</li>
 *   <li>Zero per-{@code MetaNode} {@code byte[] prefix} allocation via shared
 *       {@code leftmost.anchorBytes[0..prefixLen)} ({@code leftmost_prefix_bytes}) and lazy
 *       4&times;64-bit child bitmaps (32 B exact per {@code MetaNode}).</li>
 *   <li>Zero-false-positive 8-way SWAR 1-byte hash-tag leaf scan ({@code swarEqByte8_correct})
 *       using {@link java.lang.invoke.VarHandle} little-endian 64-bit loads.</li>
 *   <li>O(L) incremental split and merge updates ({@code metaTrieInsertGet_matches},
 *       {@code metaTrieDeleteGet_matches}) with shortest distinguishing anchors ({@code shortestAnchor}).</li>
 *   <li>Zero-allocation strictly sorted {@link #forEach} leaf-to-leaf walk.</li>
 * </ul>
 *
 * <p>Null keys are not supported (consistent with ordered maps and {@code Map.of}).
 */
public final class WormholeMap<K, V> extends AbstractMap<K, V> {

    private WormholeKeyEncoder<K> encoder;
    private Leaf head;
    private MetaTrieHT metaTrie; // Lazily created only when leafCount >= 2
    private int size;
    private int leafCount;

    /** Creates an empty {@code WormholeMap} with an explicit zero-allocation encoder. */
    public WormholeMap(WormholeKeyEncoder<K> encoder) {
        this.encoder = Objects.requireNonNull(encoder, "encoder");
    }

    /**
     * Creates an empty {@code WormholeMap} that automatically infers the built-in
     * {@link WormholeKeyEncoder} ({@code String}, {@code Integer}, or {@code Long}) on first insert.
     */
    public WormholeMap() {
        this.encoder = null;
    }

    public static <V> WormholeMap<String, V> forStrings() {
        return new WormholeMap<>(WormholeKeyEncoder.STRING);
    }

    public static <V> WormholeMap<Integer, V> forIntegers() {
        return new WormholeMap<>(WormholeKeyEncoder.INTEGER);
    }

    public static <V> WormholeMap<Long, V> forLongs() {
        return new WormholeMap<>(WormholeKeyEncoder.LONG);
    }

    /**
     * Bulk-constructs a tightly packed {@code WormholeMap} from parallel key/value arrays
     * via O(N log N) primitive index sort + exact 64-entry sorted leaf packing + O(N_leaves * L)
     * pre-sized {@link MetaTrieHT} construction.
     */
    @SuppressWarnings("unchecked")
    public static <K, V> WormholeMap<K, V> fromArrays(K[] keys, V[] values) {
        if (keys.length != values.length) {
            throw new IllegalArgumentException("keys and values length mismatch");
        }
        int n = keys.length;
        WormholeMap<K, V> map = new WormholeMap<>();
        if (n == 0) {
            return map;
        }
        K k0 = Objects.requireNonNull(keys[0], "WormholeMap does not support null keys");
        WormholeKeyEncoder<K> enc = map.ensureEncoder(k0);
        if (n == 1) {
            Leaf leaf = new Leaf(WormholeMetaTrie.EMPTY_ANCHOR, 8);
            leaf.keys[0] = k0;
            leaf.vals[0] = values[0];
            leaf.tags[0] = enc.keyTag(k0);
            leaf.size = 1;
            map.head = leaf;
            map.size = 1;
            map.leafCount = 1;
            return map;
        }

        int[] order = new int[n];
        boolean fastAsciiStrings = (enc == WormholeKeyEncoder.STRING);
        for (int i = 0; i < n; i++) {
            K k = Objects.requireNonNull(keys[i], "WormholeMap does not support null keys");
            order[i] = i;
            if (fastAsciiStrings && !enc.isFastAscii(k)) {
                fastAsciiStrings = false;
            }
        }
        if (fastAsciiStrings) {
            sortStringIndices(order, 0, n - 1, keys);
        } else {
            sortIndices(order, 0, n - 1, keys, enc);
        }

        // Deduplicate keeping last original index (ties broken by ascending index in sort)
        Object[] sk = new Object[n];
        Object[] sv = new Object[n];
        int unique = 0;
        for (int i = 0; i < n; i++) {
            int idx = order[i];
            K k = keys[idx];
            V v = values[idx];
            if (unique == 0 || enc.compare((K) sk[unique - 1], k) != 0) {
                sk[unique] = k;
                sv[unique] = v;
                unique++;
            } else {
                sk[unique - 1] = k;
                sv[unique - 1] = v;
            }
        }
        return buildFromSorted(map, enc, sk, sv, unique);
    }

    /**
     * Bulk-constructs a tightly packed {@code WormholeMap} from an entry array.
     */
    @SuppressWarnings("unchecked")
    public static <K, V> WormholeMap<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
        int n = entries.length;
        WormholeMap<K, V> map = new WormholeMap<>();
        if (n == 0) {
            return map;
        }
        K k0 = Objects.requireNonNull(entries[0].getKey(), "WormholeMap does not support null keys");
        WormholeKeyEncoder<K> enc = map.ensureEncoder(k0);
        if (n == 1) {
            Leaf leaf = new Leaf(WormholeMetaTrie.EMPTY_ANCHOR, 8);
            leaf.keys[0] = k0;
            leaf.vals[0] = entries[0].getValue();
            leaf.tags[0] = enc.keyTag(k0);
            leaf.size = 1;
            map.head = leaf;
            map.size = 1;
            map.leafCount = 1;
            return map;
        }

        Map.Entry<K, V>[] sorted = entries.clone();
        boolean fastAsciiStrings = (enc == WormholeKeyEncoder.STRING);
        for (int i = 0; i < n; i++) {
            K k = Objects.requireNonNull(sorted[i].getKey(), "WormholeMap does not support null keys");
            if (fastAsciiStrings && !enc.isFastAscii(k)) {
                fastAsciiStrings = false;
            }
        }
        if (fastAsciiStrings) {
            Arrays.sort(sorted, (a, b) -> ((String) a.getKey()).compareTo((String) b.getKey()));
        } else {
            Arrays.sort(sorted, (a, b) -> enc.compare(a.getKey(), b.getKey()));
        }

        Object[] sk = new Object[n];
        Object[] sv = new Object[n];
        int unique = 0;
        for (int i = 0; i < n; i++) {
            K k = sorted[i].getKey();
            V v = sorted[i].getValue();
            if (unique == 0 || enc.compare((K) sk[unique - 1], k) != 0) {
                sk[unique] = k;
                sv[unique] = v;
                unique++;
            } else {
                sk[unique - 1] = k;
                sv[unique - 1] = v;
            }
        }
        return buildFromSorted(map, enc, sk, sv, unique);
    }

    @SuppressWarnings("unchecked")
    private static <K, V> WormholeMap<K, V> buildFromSorted(
            WormholeMap<K, V> map,
            WormholeKeyEncoder<K> enc,
            Object[] sk,
            Object[] sv,
            int unique) {
        final int leafCap = Leaf.MAX_LEAF_SIZE;
        int numLeaves = (unique + leafCap - 1) / leafCap;
        Leaf prevLeaf = null;
        Leaf firstLeaf = null;
        MetaTrieHT mt = null;

        int pos = 0;
        for (int li = 0; li < numLeaves; li++) {
            int chunk = Math.min(leafCap, unique - pos);
            int cap = (chunk == leafCap) ? leafCap : Leaf.roundUpCap(chunk);
            byte[] anchor = (li == 0)
                    ? WormholeMetaTrie.EMPTY_ANCHOR
                    : enc.shortestAnchor((K) sk[pos - 1], (K) sk[pos]);
            Leaf leaf = new Leaf(anchor, cap);
            System.arraycopy(sk, pos, leaf.keys, 0, chunk);
            System.arraycopy(sv, pos, leaf.vals, 0, chunk);
            byte[] tags = leaf.tags;
            for (int j = 0; j < chunk; j++) {
                tags[j] = enc.keyTag((K) sk[pos + j]);
            }
            leaf.size = chunk;
            if (prevLeaf == null) {
                firstLeaf = leaf;
                if (numLeaves > 1) {
                    mt = new MetaTrieHT(firstLeaf, numLeaves * 2);
                }
            } else {
                prevLeaf.next = leaf;
                leaf.prev = prevLeaf;
                mt.insertAnchor(prevLeaf, leaf, anchor);
            }
            prevLeaf = leaf;
            pos += chunk;
        }

        map.head = firstLeaf;
        map.metaTrie = mt;
        map.size = unique;
        map.leafCount = numLeaves;
        return map;
    }

    @Override
    public int size() {
        return size;
    }

    @Override
    public boolean isEmpty() {
        return size == 0;
    }

    /** Returns the number of linked leaves (useful for diagnostics and tests). */
    public int leafCount() {
        return leafCount;
    }

    /** Returns the current upper bound on anchor key lengths in the MetaTrie. */
    public int maxAnchorLen() {
        return metaTrie == null ? 0 : metaTrie.maxAnchorLen;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V get(Object key) {
        if (size == 0 || key == null) {
            return null;
        }
        WormholeKeyEncoder<K> enc = this.encoder;
        if (enc == null || !enc.supportsKey(key)) {
            return null;
        }
        K k = (K) key;
        MetaTrieHT mt = this.metaTrie;
        Leaf leaf = (mt == null) ? this.head : enc.route(k, mt);
        int idx = leaf.findIndexSwar(key, enc.keyTag(k));
        return idx >= 0 ? (V) leaf.vals[idx] : null;
    }

    @Override
    @SuppressWarnings("unchecked")
    public boolean containsKey(Object key) {
        if (size == 0 || key == null) {
            return false;
        }
        WormholeKeyEncoder<K> enc = this.encoder;
        if (enc == null || !enc.supportsKey(key)) {
            return false;
        }
        K k = (K) key;
        MetaTrieHT mt = this.metaTrie;
        Leaf leaf = (mt == null) ? this.head : enc.route(k, mt);
        return leaf.findIndexSwar(key, enc.keyTag(k)) >= 0;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V put(K key, V value) {
        Objects.requireNonNull(key, "WormholeMap does not support null keys");
        WormholeKeyEncoder<K> enc = ensureEncoder(key);
        byte tag = enc.keyTag(key);
        if (size == 0) {
            Leaf h = new Leaf(WormholeMetaTrie.EMPTY_ANCHOR, 8);
            h.keys[0] = key;
            h.vals[0] = value;
            h.tags[0] = tag;
            h.size = 1;
            this.head = h;
            this.size = 1;
            this.leafCount = 1;
            return null;
        }
        MetaTrieHT mt = this.metaTrie;
        Leaf leaf = (mt == null) ? this.head : enc.route(key, mt);
        int idx = leaf.findIndexSwar(key, tag);
        if (idx >= 0) {
            V old = (V) leaf.vals[idx];
            leaf.vals[idx] = value;
            return old;
        }
        int pos = leaf.findInsertionPoint(key, enc);
        if (leaf.size < Leaf.MAX_LEAF_SIZE) {
            leaf.insertAt(pos, key, value, tag);
        } else {
            Leaf right = leaf.splitAndInsert(pos, key, value, tag, enc);
            if (mt == null) {
                mt = new MetaTrieHT(this.head, 16);
                this.metaTrie = mt;
            }
            mt.insertAnchor(leaf, right, right.anchorBytes);
            this.leafCount++;
        }
        this.size++;
        return null;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V remove(Object key) {
        if (size == 0 || key == null) {
            return null;
        }
        WormholeKeyEncoder<K> enc = this.encoder;
        if (enc == null || !enc.supportsKey(key)) {
            return null;
        }
        K k = (K) key;
        MetaTrieHT mt = this.metaTrie;
        Leaf leaf = (mt == null) ? this.head : enc.route(k, mt);
        int idx = leaf.findIndexSwar(key, enc.keyTag(k));
        if (idx < 0) {
            return null;
        }
        V old = (V) leaf.vals[idx];
        leaf.removeAt(idx);
        this.size--;
        if (this.size == 0) {
            this.head = null;
            this.metaTrie = null;
            this.leafCount = 0;
            return old;
        }
        if (leaf.prev != null && leaf.prev.size + leaf.size <= Leaf.MERGE_THRESHOLD) {
            Leaf left = leaf.prev;
            Leaf oldNext = leaf.next;
            left.mergeFrom(leaf);
            mt.deleteAnchor(left, leaf, oldNext, leaf.anchorBytes);
            this.leafCount--;
            if (this.leafCount == 1) {
                this.metaTrie = null;
            }
        } else if (leaf == this.head && leaf.size == 0 && leaf.next != null) {
            Leaf right = leaf.next;
            Leaf oldNext = right.next;
            this.head.mergeFrom(right);
            mt.deleteAnchor(this.head, right, oldNext, right.anchorBytes);
            this.leafCount--;
            if (this.leafCount == 1) {
                this.metaTrie = null;
            }
        }
        return old;
    }

    @Override
    public void clear() {
        this.head = null;
        this.metaTrie = null;
        this.size = 0;
        this.leafCount = 0;
    }

    @Override
    @SuppressWarnings("unchecked")
    public void forEach(BiConsumer<? super K, ? super V> action) {
        Objects.requireNonNull(action);
        for (Leaf leaf = this.head; leaf != null; leaf = leaf.next) {
            Object[] ks = leaf.keys;
            Object[] vs = leaf.vals;
            int n = leaf.size;
            for (int i = 0; i < n; i++) {
                action.accept((K) ks[i], (V) vs[i]);
            }
        }
    }

    @Override
    public Set<Map.Entry<K, V>> entrySet() {
        return new EntrySet();
    }

    @SuppressWarnings("unchecked")
    private WormholeKeyEncoder<K> ensureEncoder(K sampleKey) {
        WormholeKeyEncoder<K> enc = this.encoder;
        if (enc != null) {
            return enc;
        }
        if (sampleKey instanceof String) {
            enc = (WormholeKeyEncoder<K>) WormholeKeyEncoder.STRING;
        } else if (sampleKey instanceof Integer) {
            enc = (WormholeKeyEncoder<K>) WormholeKeyEncoder.INTEGER;
        } else if (sampleKey instanceof Long) {
            enc = (WormholeKeyEncoder<K>) WormholeKeyEncoder.LONG;
        } else {
            throw new IllegalArgumentException(
                    "No default WormholeKeyEncoder for key type " + sampleKey.getClass().getName()
                            + "; pass a custom WormholeKeyEncoder to WormholeMap(encoder)");
        }
        this.encoder = enc;
        return enc;
    }

    private final class EntrySet extends AbstractSet<Map.Entry<K, V>> {
        @Override
        public int size() {
            return WormholeMap.this.size;
        }

        @Override
        public void clear() {
            WormholeMap.this.clear();
        }

        @Override
        public boolean contains(Object o) {
            if (!(o instanceof Map.Entry<?, ?> e)) {
                return false;
            }
            Object k = e.getKey();
            if (!WormholeMap.this.containsKey(k)) {
                return false;
            }
            return Objects.equals(WormholeMap.this.get(k), e.getValue());
        }

        @Override
        public boolean remove(Object o) {
            if (!(o instanceof Map.Entry<?, ?> e)) {
                return false;
            }
            Object k = e.getKey();
            if (!WormholeMap.this.containsKey(k)) {
                return false;
            }
            if (Objects.equals(WormholeMap.this.get(k), e.getValue())) {
                WormholeMap.this.remove(k);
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
        private Leaf curLeaf = WormholeMap.this.head;
        private int curIdx = 0;

        @Override
        public boolean hasNext() {
            return curLeaf != null && curIdx < curLeaf.size;
        }

        @Override
        @SuppressWarnings("unchecked")
        public Map.Entry<K, V> next() {
            Leaf l = this.curLeaf;
            if (l == null || curIdx >= l.size) {
                throw new NoSuchElementException();
            }
            K k = (K) l.keys[curIdx];
            V v = (V) l.vals[curIdx];
            int nextIdx = curIdx + 1;
            if (nextIdx < l.size) {
                curIdx = nextIdx;
            } else {
                curLeaf = l.next;
                curIdx = 0;
            }
            return new SimpleEntry<>(k, v);
        }
    }

    // --- Primitive index sorting for bulk construction (zero Integer[] boxing) ---

    private static void sortStringIndices(int[] order, int lo, int hi, Object[] keys) {
        while (hi - lo > 24) {
            int mid = (lo + hi) >>> 1;
            int pivotIdx = median3Str(order, lo, mid, hi, keys);
            String pivotKey = (String) keys[pivotIdx];
            int i = lo;
            int j = hi;
            while (i <= j) {
                while (compareStrIdx(order[i], pivotIdx, keys, pivotKey) < 0) {
                    i++;
                }
                while (compareStrIdx(order[j], pivotIdx, keys, pivotKey) > 0) {
                    j--;
                }
                if (i <= j) {
                    int t = order[i];
                    order[i] = order[j];
                    order[j] = t;
                    i++;
                    j--;
                }
            }
            if (j - lo < hi - i) {
                if (lo < j) {
                    sortStringIndices(order, lo, j, keys);
                }
                lo = i;
            } else {
                if (i < hi) {
                    sortStringIndices(order, i, hi, keys);
                }
                hi = j;
            }
        }
        for (int i = lo + 1; i <= hi; i++) {
            int cur = order[i];
            String curKey = (String) keys[cur];
            int j = i - 1;
            while (j >= lo && compareStrIdx(order[j], cur, keys, curKey) > 0) {
                order[j + 1] = order[j];
                j--;
            }
            order[j + 1] = cur;
        }
    }

    private static int median3Str(int[] order, int a, int b, int c, Object[] keys) {
        int oa = order[a];
        int ob = order[b];
        int oc = order[c];
        String sa = (String) keys[oa];
        String sb = (String) keys[ob];
        String sc = (String) keys[oc];
        if (compareStrIdx(oa, ob, keys, sb) < 0) {
            if (compareStrIdx(ob, oc, keys, sc) < 0) {
                return ob;
            }
            return compareStrIdx(oa, oc, keys, sc) < 0 ? oc : oa;
        } else {
            if (compareStrIdx(oa, oc, keys, sc) < 0) {
                return oa;
            }
            return compareStrIdx(ob, oc, keys, sc) < 0 ? oc : ob;
        }
    }

    private static int compareStrIdx(int a, int b, Object[] keys, String kb) {
        int c = ((String) keys[a]).compareTo(kb);
        return c != 0 ? c : Integer.compare(a, b);
    }

    private static <K> void sortIndices(int[] order, int lo, int hi, K[] keys, WormholeKeyEncoder<K> enc) {
        while (hi - lo > 24) {
            int mid = (lo + hi) >>> 1;
            int pivotIdx = median3(order, lo, mid, hi, keys, enc);
            int i = lo;
            int j = hi;
            while (i <= j) {
                while (compareIdx(order[i], pivotIdx, keys, enc) < 0) {
                    i++;
                }
                while (compareIdx(order[j], pivotIdx, keys, enc) > 0) {
                    j--;
                }
                if (i <= j) {
                    int t = order[i];
                    order[i] = order[j];
                    order[j] = t;
                    i++;
                    j--;
                }
            }
            if (j - lo < hi - i) {
                if (lo < j) {
                    sortIndices(order, lo, j, keys, enc);
                }
                lo = i;
            } else {
                if (i < hi) {
                    sortIndices(order, i, hi, keys, enc);
                }
                hi = j;
            }
        }
        for (int i = lo + 1; i <= hi; i++) {
            int cur = order[i];
            int j = i - 1;
            while (j >= lo && compareIdx(order[j], cur, keys, enc) > 0) {
                order[j + 1] = order[j];
                j--;
            }
            order[j + 1] = cur;
        }
    }

    private static <K> int median3(int[] order, int a, int b, int c, K[] keys, WormholeKeyEncoder<K> enc) {
        int oa = order[a];
        int ob = order[b];
        int oc = order[c];
        if (compareIdx(oa, ob, keys, enc) < 0) {
            if (compareIdx(ob, oc, keys, enc) < 0) {
                return ob;
            }
            return compareIdx(oa, oc, keys, enc) < 0 ? oc : oa;
        } else {
            if (compareIdx(oa, oc, keys, enc) < 0) {
                return oa;
            }
            return compareIdx(ob, oc, keys, enc) < 0 ? oc : ob;
        }
    }

    private static <K> int compareIdx(int a, int b, K[] keys, WormholeKeyEncoder<K> enc) {
        int c = enc.compare(keys[a], keys[b]);
        return c != 0 ? c : Integer.compare(a, b);
    }
}

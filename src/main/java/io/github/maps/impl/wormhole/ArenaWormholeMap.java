package io.github.maps.impl.wormhole;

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
 * Arena-packed Wormhole ({@code ArenaWormholeMap}) storing all leaves and {@code MetaTrieHT}
 * prefix nodes inside chunked primitive {@code byte[][]} slabs + flat {@code Object[][]}
 * key/value chunks.
 *
 * <p>Eliminates all per-leaf ({@code Leaf}, {@code keys[]}, {@code vals[]}, {@code tags[]},
 * {@code anchorBytes[]}) and per-{@code MetaNode} (80 B) heap object overhead, making the entire
 * {@code MetaTrieHT} invisible to GC tracing while preserving Wormhole's {@code ~40 µs} contiguous
 * leaf-to-leaf {@link #forEach} scans and {@code 0 B/op} steady-state churn.
 */
public final class ArenaWormholeMap<K, V> extends AbstractMap<K, V> {

    private static final byte KEY_CUSTOM = 0;
    private static final byte KEY_INT = 1;
    private static final byte KEY_LONG = 2;
    private static final byte KEY_STRING = 3;

    private WormholeKeyEncoder<K> encoder;
    private ArenaWormholeTrie trie;
    private int headLeafId = -1;
    private int size;
    private int leafCount;
    private byte keyKind;
    private boolean allFastAscii = true;

    public ArenaWormholeMap() {
    }

    public ArenaWormholeMap(WormholeKeyEncoder<K> encoder) {
        this.encoder = Objects.requireNonNull(encoder, "encoder");
        if (encoder == WormholeKeyEncoder.INTEGER) {
            this.keyKind = KEY_INT;
        } else if (encoder == WormholeKeyEncoder.LONG) {
            this.keyKind = KEY_LONG;
        } else if (encoder == WormholeKeyEncoder.STRING) {
            this.keyKind = KEY_STRING;
        }
    }

    public static <V> ArenaWormholeMap<Integer, V> forIntegers() {
        return new ArenaWormholeMap<>(WormholeKeyEncoder.INTEGER);
    }

    public static <V> ArenaWormholeMap<Long, V> forLongs() {
        return new ArenaWormholeMap<>(WormholeKeyEncoder.LONG);
    }

    public static <V> ArenaWormholeMap<String, V> forStrings() {
        return new ArenaWormholeMap<>(WormholeKeyEncoder.STRING);
    }

    int leafCount() {
        return leafCount;
    }

    int maxAnchorLen() {
        return trie == null ? 0 : trie.maxAnchorLen;
    }

    @SuppressWarnings("unchecked")
    public static <K, V> ArenaWormholeMap<K, V> fromArrays(K[] keys, V[] values) {
        if (keys.length != values.length) {
            throw new IllegalArgumentException("keys and values length mismatch");
        }
        int n = keys.length;
        ArenaWormholeMap<K, V> map = new ArenaWormholeMap<>();
        if (n == 0) {
            return map;
        }
        K k0 = Objects.requireNonNull(keys[0], "ArenaWormholeMap does not support null keys");
        WormholeKeyEncoder<K> enc = map.ensureEncoder(k0);
        if (n == 1) {
            map.put(k0, values[0]);
            return map;
        }

        int[] order = new int[n];
        boolean fastAsciiStrings = (map.keyKind == KEY_STRING);
        for (int i = 0; i < n; i++) {
            K k = Objects.requireNonNull(keys[i], "ArenaWormholeMap does not support null keys");
            order[i] = i;
            if (fastAsciiStrings && !enc.isFastAscii(k)) {
                fastAsciiStrings = false;
            }
        }
        if (map.keyKind == KEY_STRING && !fastAsciiStrings) {
            map.allFastAscii = false;
        }
        if (fastAsciiStrings) {
            sortStringIndices(order, 0, n - 1, keys);
        } else {
            sortIndices(order, 0, n - 1, keys, enc);
        }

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

    @SuppressWarnings("unchecked")
    public static <K, V> ArenaWormholeMap<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
        int n = entries.length;
        ArenaWormholeMap<K, V> map = new ArenaWormholeMap<>();
        if (n == 0) {
            return map;
        }
        K k0 = Objects.requireNonNull(entries[0].getKey(), "ArenaWormholeMap does not support null keys");
        WormholeKeyEncoder<K> enc = map.ensureEncoder(k0);
        if (n == 1) {
            map.put(k0, entries[0].getValue());
            return map;
        }

        Map.Entry<K, V>[] sorted = entries.clone();
        boolean fastAsciiStrings = (map.keyKind == KEY_STRING);
        for (int i = 0; i < n; i++) {
            K k = Objects.requireNonNull(sorted[i].getKey(), "ArenaWormholeMap does not support null keys");
            if (fastAsciiStrings && !enc.isFastAscii(k)) {
                fastAsciiStrings = false;
            }
        }
        if (map.keyKind == KEY_STRING && !fastAsciiStrings) {
            map.allFastAscii = false;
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
    private static <K, V> ArenaWormholeMap<K, V> buildFromSorted(
            ArenaWormholeMap<K, V> map,
            WormholeKeyEncoder<K> enc,
            Object[] sk,
            Object[] sv,
            int unique) {
        final int leafCap = ArenaWormholeTrie.MAX_LEAF_SIZE;
        int numLeaves = (unique + leafCap - 1) / leafCap;
        ArenaWormholeTrie t = new ArenaWormholeTrie();
        map.trie = t;

        // Pre-size leaf chunk arrays cleanly to avoid chunk-0 resize copies on bulk build
        int numChunks = (numLeaves + ArenaWormholeTrie.LEAF_CHUNK - 1) >>> ArenaWormholeTrie.LEAF_SHIFT;
        t.leafSlab = new byte[Math.max(4, numChunks)][];
        t.leafKeys = new Object[Math.max(4, numChunks)][];
        t.leafVals = new Object[Math.max(4, numChunks)][];
        if (numLeaves == 1) {
            t.leafSlab[0] = new byte[ArenaWormholeTrie.LEAF_STRIDE];
            int cap0 = unique <= 8 ? 8 : (unique <= 16 ? 16 : (unique <= 32 ? 32 : leafCap));
            t.leafKeys[0] = new Object[cap0];
            t.leafVals[0] = new Object[cap0];
        } else {
            for (int c = 0; c < numChunks; c++) {
                int leavesInChunk = (c == numChunks - 1)
                        ? (numLeaves - (c << ArenaWormholeTrie.LEAF_SHIFT))
                        : ArenaWormholeTrie.LEAF_CHUNK;
                t.leafSlab[c] = new byte[leavesInChunk * ArenaWormholeTrie.LEAF_STRIDE];
                t.leafKeys[c] = new Object[leavesInChunk << 6];
                t.leafVals[c] = new Object[leavesInChunk << 6];
            }
        }
        t.leafNext = numLeaves;

        int pos = 0;
        for (int li = 0; li < numLeaves; li++) {
            int chunk = Math.min(leafCap, unique - pos);
            int cIdx = li >>> ArenaWormholeTrie.LEAF_SHIFT;
            int local = li & ArenaWormholeTrie.LEAF_MASK;
            byte[] slab = t.leafSlab[cIdx];
            int base = local * ArenaWormholeTrie.LEAF_STRIDE;
            int kBase = local << 6;
            System.arraycopy(sk, pos, t.leafKeys[cIdx], kBase, chunk);
            System.arraycopy(sv, pos, t.leafVals[cIdx], kBase, chunk);
            int tBase = base + ArenaWormholeTrie.L_TAGS;
            for (int j = 0; j < chunk; j++) {
                slab[tBase + j] = enc.keyTag((K) sk[pos + j]);
            }
            ArenaWormholeTrie.INT_LE.set(slab, base + ArenaWormholeTrie.L_SIZE, chunk);
            ArenaWormholeTrie.INT_LE.set(slab, base + ArenaWormholeTrie.L_PREV, li - 1);
            ArenaWormholeTrie.INT_LE.set(slab, base + ArenaWormholeTrie.L_NEXT, (li + 1 < numLeaves) ? (li + 1) : -1);

            if (li == 0) {
                if (numLeaves > 1) {
                    t.initMetaTrie(0, numLeaves * 2);
                }
            } else {
                byte[] anchor = enc.shortestAnchor((K) sk[pos - 1], (K) sk[pos]);
                int aOff = t.appendAnchor(anchor);
                t.setLeafAnchor(li, aOff, anchor.length);
                t.insertAnchor(li - 1, li, aOff, anchor.length);
            }
            pos += chunk;
        }

        map.headLeafId = 0;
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
        ArenaWormholeTrie t = this.trie;
        int leafId = (t.table == null) ? this.headLeafId : routeKey(k, enc, t);
        int idx = t.findIndexSwar(leafId, key, enc.keyTag(k));
        if (idx < 0) {
            return null;
        }
        return (V) t.leafVals[leafId >>> ArenaWormholeTrie.LEAF_SHIFT][((leafId & ArenaWormholeTrie.LEAF_MASK) << 6) + idx];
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
        ArenaWormholeTrie t = this.trie;
        int leafId = (t.table == null) ? this.headLeafId : routeKey(k, enc, t);
        return t.findIndexSwar(leafId, key, enc.keyTag(k)) >= 0;
    }

    private int routeKey(K key, WormholeKeyEncoder<K> enc, ArenaWormholeTrie t) {
        return switch (keyKind) {
            case KEY_INT -> {
                long k0 = Integer.toUnsignedLong(((Integer) key).intValue() ^ 0x8000_0000) << 32;
                yield t.route8(k0, 4);
            }
            case KEY_LONG -> {
                long k0 = ((Long) key).longValue() ^ Long.MIN_VALUE;
                yield t.route8(k0, 8);
            }
            case KEY_STRING -> routeString((String) key, enc, t);
            default -> t.routeGeneral(key, enc);
        };
    }

    @SuppressWarnings("unchecked")
    private int routeString(String s, WormholeKeyEncoder<K> enc, ArenaWormholeTrie t) {
        if (!allFastAscii) {
            return t.routeGeneral((K) s, enc);
        }
        int maxA = t.maxAnchorLen;
        int slen = s.length();
        if (maxA < 8) {
            long k0 = packAscii8(s, 0, Math.min(slen, maxA + 1));
            return t.route8(k0, slen);
        }
        if (maxA < 16) {
            int limit = Math.min(slen, maxA + 1);
            long k0 = packAscii8(s, 0, Math.min(limit, 8));
            long k1 = limit > 8 ? packAscii8(s, 8, limit) : 0L;
            return t.route16(k0, k1, slen);
        }
        return routeLongAsciiString(s, slen, t);
    }

    private static int routeLongAsciiString(String s, int slen, ArenaWormholeTrie t) {
        long k0 = packAscii8(s, 0, Math.min(slen, 8));
        long k1 = slen > 8 ? packAscii8(s, 8, Math.min(slen, 16)) : 0L;
        int h16 = slen >= 16 ? WormholeKeyEncoder.hashPrefix16(k0, k1, 16) : 0;
        return t.routeLongAscii(s, slen, k0, k1, h16);
    }

    private static long packAscii8(String s, int from, int to) {
        long w = 0L;
        int shift = 56;
        for (int i = from; i < to; i++, shift -= 8) {
            w |= ((long) (s.charAt(i) & 0xFF)) << shift;
        }
        return w;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V put(K key, V value) {
        Objects.requireNonNull(key, "ArenaWormholeMap does not support null keys");
        WormholeKeyEncoder<K> enc = ensureEncoder(key);
        if (keyKind == KEY_STRING && allFastAscii && !enc.isFastAscii(key)) {
            allFastAscii = false;
        }
        byte tag = enc.keyTag(key);
        if (size == 0) {
            ArenaWormholeTrie t = this.trie;
            if (t == null) {
                t = new ArenaWormholeTrie();
                this.trie = t;
            }
            int hId = t.allocLeaf(8);
            t.leafInsertAt(hId, 0, key, value, tag);
            this.headLeafId = hId;
            this.size = 1;
            this.leafCount = 1;
            return null;
        }
        ArenaWormholeTrie t = this.trie;
        int leafId = (t.table == null) ? this.headLeafId : routeKey(key, enc, t);
        int idx = t.findIndexSwar(leafId, key, tag);
        if (idx >= 0) {
            Object[] vs = t.leafVals[leafId >>> ArenaWormholeTrie.LEAF_SHIFT];
            int vOff = ((leafId & ArenaWormholeTrie.LEAF_MASK) << 6) + idx;
            V old = (V) vs[vOff];
            vs[vOff] = value;
            return old;
        }
        int pos = t.findInsertionPoint(leafId, key, enc);
        if (t.leafSize(leafId) < ArenaWormholeTrie.MAX_LEAF_SIZE) {
            t.leafInsertAt(leafId, pos, key, value, tag);
        } else {
            int rightId = t.splitAndInsert(leafId, pos, key, value, tag, enc);
            if (t.table == null) {
                t.initMetaTrie(this.headLeafId, 16);
            }
            t.insertAnchor(leafId, rightId, t.leafAnchorOff(rightId), t.leafAnchorLen(rightId));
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
        ArenaWormholeTrie t = this.trie;
        int leafId = (t.table == null) ? this.headLeafId : routeKey(k, enc, t);
        int idx = t.findIndexSwar(leafId, key, enc.keyTag(k));
        if (idx < 0) {
            return null;
        }
        Object[] vs = t.leafVals[leafId >>> ArenaWormholeTrie.LEAF_SHIFT];
        V old = (V) vs[((leafId & ArenaWormholeTrie.LEAF_MASK) << 6) + idx];
        t.leafRemoveAt(leafId, idx);
        this.size--;
        if (this.size == 0) {
            t.freeLeaf(leafId);
            this.headLeafId = -1;
            this.leafCount = 0;
            t.table = null;
            t.rootHandle = 0;
            t.metaSize = 0;
            t.maxAnchorLen = 0;
            t.hintLen = 0;
            return old;
        }
        if (this.leafCount > 1) {
            maybeMerge(t, leafId);
        }
        return old;
    }

    private void maybeMerge(ArenaWormholeTrie t, int leafId) {
        int curSize = t.leafSize(leafId);
        int prevId = t.leafPrev(leafId);
        if (prevId >= 0 && t.leafSize(prevId) + curSize <= ArenaWormholeTrie.MERGE_THRESHOLD) {
            int oldNext = t.leafNext(leafId);
            int aOff = t.leafAnchorOff(leafId);
            int aLen = t.leafAnchorLen(leafId);
            t.deleteAnchor(prevId, leafId, oldNext, aOff, aLen);
            t.mergeLeaves(prevId, leafId);
            this.leafCount--;
            if (this.leafCount == 1) {
                t.table = null;
                t.rootHandle = 0;
                t.metaSize = 0;
                t.maxAnchorLen = 0;
                t.hintLen = 0;
            }
            return;
        }
        int nextId = t.leafNext(leafId);
        if (nextId >= 0 && curSize + t.leafSize(nextId) <= ArenaWormholeTrie.MERGE_THRESHOLD) {
            int oldNext = t.leafNext(nextId);
            int aOff = t.leafAnchorOff(nextId);
            int aLen = t.leafAnchorLen(nextId);
            t.deleteAnchor(leafId, nextId, oldNext, aOff, aLen);
            t.mergeLeaves(leafId, nextId);
            this.leafCount--;
            if (this.leafCount == 1) {
                t.table = null;
                t.rootHandle = 0;
                t.metaSize = 0;
                t.maxAnchorLen = 0;
                t.hintLen = 0;
            }
        }
    }

    @Override
    public void clear() {
        this.trie = null;
        this.headLeafId = -1;
        this.size = 0;
        this.leafCount = 0;
        this.allFastAscii = true;
    }

    @Override
    @SuppressWarnings("unchecked")
    public void forEach(BiConsumer<? super K, ? super V> action) {
        Objects.requireNonNull(action, "action");
        if (size == 0) {
            return;
        }
        ArenaWormholeTrie t = this.trie;
        int cur = this.headLeafId;
        while (cur >= 0) {
            int cIdx = cur >>> ArenaWormholeTrie.LEAF_SHIFT;
            int local = cur & ArenaWormholeTrie.LEAF_MASK;
            byte[] slab = t.leafSlab[cIdx];
            int base = local * ArenaWormholeTrie.LEAF_STRIDE;
            int n = (int) ArenaWormholeTrie.INT_LE.get(slab, base + ArenaWormholeTrie.L_SIZE);
            Object[] ks = t.leafKeys[cIdx];
            Object[] vs = t.leafVals[cIdx];
            int kBase = local << 6;
            for (int i = 0; i < n; i++) {
                action.accept((K) ks[kBase + i], (V) vs[kBase + i]);
            }
            cur = (int) ArenaWormholeTrie.INT_LE.get(slab, base + ArenaWormholeTrie.L_NEXT);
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
            this.keyKind = KEY_STRING;
            this.encoder = (WormholeKeyEncoder<K>) WormholeKeyEncoder.STRING;
        } else if (sampleKey instanceof Integer) {
            this.keyKind = KEY_INT;
            this.encoder = (WormholeKeyEncoder<K>) WormholeKeyEncoder.INTEGER;
        } else if (sampleKey instanceof Long) {
            this.keyKind = KEY_LONG;
            this.encoder = (WormholeKeyEncoder<K>) WormholeKeyEncoder.LONG;
        } else {
            throw new IllegalArgumentException(
                    "Unsupported key type " + sampleKey.getClass().getName()
                            + "; construct ArenaWormholeMap with an explicit WormholeKeyEncoder");
        }
        return this.encoder;
    }

    private final class EntrySet extends AbstractSet<Map.Entry<K, V>> {
        @Override
        public int size() {
            return ArenaWormholeMap.this.size;
        }

        @Override
        public void clear() {
            ArenaWormholeMap.this.clear();
        }

        @Override
        @SuppressWarnings("unchecked")
        public boolean contains(Object o) {
            if (!(o instanceof Map.Entry<?, ?> e) || size == 0 || e.getKey() == null) {
                return false;
            }
            WormholeKeyEncoder<K> enc = ArenaWormholeMap.this.encoder;
            if (enc == null || !enc.supportsKey(e.getKey())) {
                return false;
            }
            K k = (K) e.getKey();
            ArenaWormholeTrie t = ArenaWormholeMap.this.trie;
            int leafId = (t.table == null) ? headLeafId : routeKey(k, enc, t);
            int idx = t.findIndexSwar(leafId, k, enc.keyTag(k));
            if (idx < 0) {
                return false;
            }
            Object v = t.leafVals[leafId >>> ArenaWormholeTrie.LEAF_SHIFT][((leafId & ArenaWormholeTrie.LEAF_MASK) << 6) + idx];
            return Objects.equals(v, e.getValue());
        }

        @Override
        @SuppressWarnings("unchecked")
        public boolean remove(Object o) {
            if (!(o instanceof Map.Entry<?, ?> e) || size == 0 || e.getKey() == null) {
                return false;
            }
            WormholeKeyEncoder<K> enc = ArenaWormholeMap.this.encoder;
            if (enc == null || !enc.supportsKey(e.getKey())) {
                return false;
            }
            K k = (K) e.getKey();
            ArenaWormholeTrie t = ArenaWormholeMap.this.trie;
            int leafId = (t.table == null) ? headLeafId : routeKey(k, enc, t);
            int idx = t.findIndexSwar(leafId, k, enc.keyTag(k));
            if (idx < 0) {
                return false;
            }
            Object v = t.leafVals[leafId >>> ArenaWormholeTrie.LEAF_SHIFT][((leafId & ArenaWormholeTrie.LEAF_MASK) << 6) + idx];
            if (!Objects.equals(v, e.getValue())) {
                return false;
            }
            ArenaWormholeMap.this.remove(k);
            return true;
        }

        @Override
        public Iterator<Map.Entry<K, V>> iterator() {
            return new EntryIterator();
        }
    }

    private final class EntryIterator implements Iterator<Map.Entry<K, V>> {
        private int curLeaf;
        private int curIdx;
        private K lastKey;
        private boolean canRemove;

        EntryIterator() {
            this.curLeaf = headLeafId;
            this.curIdx = 0;
            advanceToValid();
        }

        private void advanceToValid() {
            ArenaWormholeTrie t = ArenaWormholeMap.this.trie;
            while (curLeaf >= 0 && curIdx >= t.leafSize(curLeaf)) {
                curLeaf = t.leafNext(curLeaf);
                curIdx = 0;
            }
        }

        @Override
        public boolean hasNext() {
            return curLeaf >= 0;
        }

        @Override
        @SuppressWarnings("unchecked")
        public Map.Entry<K, V> next() {
            if (curLeaf < 0) {
                throw new NoSuchElementException();
            }
            ArenaWormholeTrie t = ArenaWormholeMap.this.trie;
            int cIdx = curLeaf >>> ArenaWormholeTrie.LEAF_SHIFT;
            int off = ((curLeaf & ArenaWormholeTrie.LEAF_MASK) << 6) + curIdx;
            K k = (K) t.leafKeys[cIdx][off];
            V v = (V) t.leafVals[cIdx][off];
            lastKey = k;
            canRemove = true;
            curIdx++;
            advanceToValid();
            return new LeafEntry(k, v);
        }

        @Override
        public void remove() {
            if (!canRemove) {
                throw new IllegalStateException();
            }
            canRemove = false;
            K k = lastKey;
            lastKey = null;
            ArenaWormholeMap.this.remove(k);
            if (size == 0) {
                curLeaf = -1;
                curIdx = 0;
                return;
            }
            ArenaWormholeTrie t = ArenaWormholeMap.this.trie;
            WormholeKeyEncoder<K> enc = ArenaWormholeMap.this.encoder;
            int leaf = (t.table == null) ? headLeafId : routeKey(k, enc, t);
            int pos = t.findInsertionPoint(leaf, k, enc);
            this.curLeaf = leaf;
            this.curIdx = pos;
            advanceToValid();
        }
    }

    private final class LeafEntry implements Map.Entry<K, V> {
        private final K key;
        private V value;

        LeafEntry(K key, V value) {
            this.key = key;
            this.value = value;
        }

        @Override
        public K getKey() {
            return key;
        }

        @Override
        public V getValue() {
            return value;
        }

        @Override
        public V setValue(V newValue) {
            V old = ArenaWormholeMap.this.put(key, newValue);
            this.value = newValue;
            return old;
        }

        @Override
        public boolean equals(Object o) {
            if (!(o instanceof Map.Entry<?, ?> e)) {
                return false;
            }
            return Objects.equals(key, e.getKey()) && Objects.equals(value, e.getValue());
        }

        @Override
        public int hashCode() {
            return Objects.hashCode(key) ^ Objects.hashCode(value);
        }

        @Override
        public String toString() {
            return key + "=" + value;
        }
    }

    /* ===================== Bulk Sort Helpers ===================== */

    private static void sortStringIndices(int[] order, int lo, int hi, Object[] keys) {
        while (hi - lo > 16) {
            int mid = (lo + hi) >>> 1;
            if (compareStrIdx(order[mid], order[lo], keys) < 0) {
                int t = order[lo]; order[lo] = order[mid]; order[mid] = t;
            }
            if (compareStrIdx(order[hi], order[lo], keys) < 0) {
                int t = order[lo]; order[lo] = order[hi]; order[hi] = t;
            }
            if (compareStrIdx(order[hi], order[mid], keys) < 0) {
                int t = order[mid]; order[mid] = order[hi]; order[hi] = t;
            }
            int pivot = order[mid];
            int i = lo, j = hi;
            while (i <= j) {
                while (compareStrIdx(order[i], pivot, keys) < 0) i++;
                while (compareStrIdx(order[j], pivot, keys) > 0) j--;
                if (i <= j) {
                    int t = order[i]; order[i] = order[j]; order[j] = t;
                    i++;
                    j--;
                }
            }
            if (j - lo < hi - i) {
                if (lo < j) sortStringIndices(order, lo, j, keys);
                lo = i;
            } else {
                if (i < hi) sortStringIndices(order, i, hi, keys);
                hi = j;
            }
        }
        for (int i = lo + 1; i <= hi; i++) {
            int cur = order[i];
            int j = i - 1;
            while (j >= lo && compareStrIdx(order[j], cur, keys) > 0) {
                order[j + 1] = order[j];
                j--;
            }
            order[j + 1] = cur;
        }
    }

    private static int compareStrIdx(int a, int b, Object[] keys) {
        int c = ((String) keys[a]).compareTo((String) keys[b]);
        return c != 0 ? c : Integer.compare(a, b);
    }

    private static <K> void sortIndices(int[] order, int lo, int hi, K[] keys, WormholeKeyEncoder<K> enc) {
        while (hi - lo > 16) {
            int mid = (lo + hi) >>> 1;
            if (compareIdx(order[mid], order[lo], keys, enc) < 0) {
                int t = order[lo]; order[lo] = order[mid]; order[mid] = t;
            }
            if (compareIdx(order[hi], order[lo], keys, enc) < 0) {
                int t = order[lo]; order[lo] = order[hi]; order[hi] = t;
            }
            if (compareIdx(order[hi], order[mid], keys, enc) < 0) {
                int t = order[mid]; order[mid] = order[hi]; order[hi] = t;
            }
            int pivot = order[mid];
            int i = lo, j = hi;
            while (i <= j) {
                while (compareIdx(order[i], pivot, keys, enc) < 0) i++;
                while (compareIdx(order[j], pivot, keys, enc) > 0) j--;
                if (i <= j) {
                    int t = order[i]; order[i] = order[j]; order[j] = t;
                    i++;
                    j--;
                }
            }
            if (j - lo < hi - i) {
                if (lo < j) sortIndices(order, lo, j, keys, enc);
                lo = i;
            } else {
                if (i < hi) sortIndices(order, i, hi, keys, enc);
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

    private static <K> int compareIdx(int a, int b, K[] keys, WormholeKeyEncoder<K> enc) {
        int c = enc.compare(keys[a], keys[b]);
        return c != 0 ? c : Integer.compare(a, b);
    }
}

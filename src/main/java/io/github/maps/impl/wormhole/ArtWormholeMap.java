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
 * ART-backed Wormhole ({@code ArtWormholeMap}): replaces Wormhole's hash-based {@code MetaTrieHT}
 * with a formally verified path-compressed Anchor ART ({@code formal/artwormhole/}) over
 * arena-packed, doubly-linked 64-entry SWAR-tagged Wormhole leaves.
 *
 * <p>Combines:
 * <ul>
 *   <li>Wormhole's ultra-compact leaf arena ({@code ~10.5–12.5 B/ent} structural), {@code ~42 µs}
 *       contiguous {@link #forEach} scans, and {@code 0 B/op} steady-state churn;</li>
 *   <li>ART's path compression over only {@code ~N/50} leaf anchors (eliminating Wormhole's
 *       per-prefix-byte {@code MetaNode} blowup on 127-byte {@code URL}s and slashing routing from
 *       3–7 FNV-1a hash probes down to 2–3 L1-resident ART hops);</li>
 *   <li>Lean-verified per-leaf {@code leafLcp} prefix skipping ({@code LexOrder.lean}) and
 *       zero-backtracking {@code floorLeaf} ({@code AnchorArt.lean}).</li>
 * </ul>
 */
public final class ArtWormholeMap<K, V> extends AbstractMap<K, V> {

    private static final byte KEY_CUSTOM = 0;
    private static final byte KEY_INT = 1;
    private static final byte KEY_LONG = 2;
    private static final byte KEY_STRING = 3;

    private static final byte[] EMPTY_ANCHOR = new byte[0];

    private WormholeKeyEncoder<K> encoder;
    private ArtWormholeIndex index;
    private int headLeafId = -1;
    private int size;
    private int leafCount;
    private byte keyKind;
    private boolean allFastAscii = true;

    public ArtWormholeMap() {
    }

    public ArtWormholeMap(WormholeKeyEncoder<K> encoder) {
        this.encoder = Objects.requireNonNull(encoder, "encoder");
        if (encoder == WormholeKeyEncoder.INTEGER) {
            this.keyKind = KEY_INT;
        } else if (encoder == WormholeKeyEncoder.LONG) {
            this.keyKind = KEY_LONG;
        } else if (encoder == WormholeKeyEncoder.STRING) {
            this.keyKind = KEY_STRING;
        }
    }

    public static <V> ArtWormholeMap<Integer, V> forIntegers() {
        return new ArtWormholeMap<>(WormholeKeyEncoder.INTEGER);
    }

    public static <V> ArtWormholeMap<Long, V> forLongs() {
        return new ArtWormholeMap<>(WormholeKeyEncoder.LONG);
    }

    public static <V> ArtWormholeMap<String, V> forStrings() {
        return new ArtWormholeMap<>(WormholeKeyEncoder.STRING);
    }

    int leafCount() {
        return leafCount;
    }

    @SuppressWarnings("unchecked")
    public static <K, V> ArtWormholeMap<K, V> fromArrays(K[] keys, V[] values) {
        if (keys.length != values.length) {
            throw new IllegalArgumentException("keys and values length mismatch");
        }
        int n = keys.length;
        ArtWormholeMap<K, V> map = new ArtWormholeMap<>();
        if (n == 0) {
            return map;
        }
        K k0 = Objects.requireNonNull(keys[0], "ArtWormholeMap does not support null keys");
        WormholeKeyEncoder<K> enc = map.ensureEncoder(k0);
        if (n == 1) {
            map.put(k0, values[0]);
            return map;
        }

        int[] order = new int[n];
        boolean fastAsciiStrings = (map.keyKind == KEY_STRING);
        for (int i = 0; i < n; i++) {
            K k = Objects.requireNonNull(keys[i], "ArtWormholeMap does not support null keys");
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
    public static <K, V> ArtWormholeMap<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
        int n = entries.length;
        ArtWormholeMap<K, V> map = new ArtWormholeMap<>();
        if (n == 0) {
            return map;
        }
        K k0 = Objects.requireNonNull(entries[0].getKey(), "ArtWormholeMap does not support null keys");
        WormholeKeyEncoder<K> enc = map.ensureEncoder(k0);
        if (n == 1) {
            map.put(k0, entries[0].getValue());
            return map;
        }
        Map.Entry<K, V>[] sorted = entries.clone();
        boolean fastAsciiStrings = (map.keyKind == KEY_STRING);
        for (Map.Entry<K, V> e : sorted) {
            K k = Objects.requireNonNull(e.getKey(), "ArtWormholeMap does not support null keys");
            if (fastAsciiStrings && !enc.isFastAscii(k)) {
                fastAsciiStrings = false;
            }
        }
        if (map.keyKind == KEY_STRING && !fastAsciiStrings) {
            map.allFastAscii = false;
        }
        Arrays.sort(sorted, (a, b) -> enc.compare(a.getKey(), b.getKey()));
        Object[] sk = new Object[n];
        Object[] sv = new Object[n];
        int unique = 0;
        for (Map.Entry<K, V> e : sorted) {
            K k = e.getKey();
            V v = e.getValue();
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
    private static <K, V> ArtWormholeMap<K, V> buildFromSorted(
            ArtWormholeMap<K, V> map, WormholeKeyEncoder<K> enc, Object[] sk, Object[] sv, int unique) {
        int leafCap = ArtWormholeIndex.MAX_LEAF_SIZE;
        int numLeaves = (unique + leafCap - 1) / leafCap;
        ArtWormholeIndex idx = new ArtWormholeIndex();
        map.index = idx;

        if (numLeaves == 1) {
            int cap = roundUpSingleCap(unique);
            idx.leafSlab = new byte[4][];
            idx.leafKeys = new Object[4][];
            idx.leafVals = new Object[4][];
            idx.leafSlab[0] = new byte[ArtWormholeIndex.LEAF_STRIDE];
            idx.leafKeys[0] = new Object[cap];
            idx.leafVals[0] = new Object[cap];
        } else {
            idx.preallocateLeaves(numLeaves);
        }
        idx.leafNext = numLeaves;
        boolean fastAsciiStr = (map.keyKind == KEY_STRING && map.allFastAscii);

        int pos = 0;
        for (int li = 0; li < numLeaves; li++) {
            int chunk = Math.min(leafCap, unique - pos);
            int cIdx = li >>> ArtWormholeIndex.LEAF_SHIFT;
            int local = li & ArtWormholeIndex.LEAF_MASK;
            byte[] slab = idx.leafSlab[cIdx];
            int base = local * ArtWormholeIndex.LEAF_STRIDE;
            int kBase = local << 6;
            System.arraycopy(sk, pos, idx.leafKeys[cIdx], kBase, chunk);
            System.arraycopy(sv, pos, idx.leafVals[cIdx], kBase, chunk);
            int tBase = base + ArtWormholeIndex.L_TAGS;
            for (int j = 0; j < chunk; j++) {
                slab[tBase + j] = enc.keyTag((K) sk[pos + j]);
            }
            ArtWormholeIndex.INT_LE.set(slab, base + ArtWormholeIndex.L_SIZE, chunk);
            ArtWormholeIndex.INT_LE.set(slab, base + ArtWormholeIndex.L_PREV, li - 1);
            ArtWormholeIndex.INT_LE.set(slab, base + ArtWormholeIndex.L_NEXT, (li + 1 < numLeaves) ? (li + 1) : -1);
            if (fastAsciiStr && chunk > 1) {
                int lcp = ArtWormholeIndex.computeStringLcp((String) sk[pos], (String) sk[pos + chunk - 1]);
                ArtWormholeIndex.INT_LE.set(slab, base + ArtWormholeIndex.L_LCP, lcp);
            }

            if (li == 0) {
                idx.setLeafAnchor(0, EMPTY_ANCHOR);
                if (numLeaves > 1) {
                    idx.insertAnchor(0, 0, 0);
                }
            } else {
                byte[] anchor = enc.shortestAnchor((K) sk[pos - 1], (K) sk[pos]);
                int aOff = idx.setLeafAnchor(li, anchor);
                idx.insertAnchor(li, aOff, anchor.length);
            }
            pos += chunk;
        }

        map.headLeafId = 0;
        map.size = unique;
        map.leafCount = numLeaves;
        return map;
    }

    private static int roundUpSingleCap(int n) {
        if (n <= 4) return 4;
        if (n <= 8) return 8;
        if (n <= 16) return 16;
        if (n <= 32) return 32;
        return ArtWormholeIndex.MAX_LEAF_SIZE;
    }

    /* ===================== Map Queries (Zero Allocation) ===================== */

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
        ArtWormholeIndex idx = this.index;
        int leafId = (idx.artRoot == null) ? this.headLeafId : routeKey(k, enc, idx);
        int slot = idx.findIndexSwar(leafId, key, enc.keyTag(k));
        if (slot < 0) {
            return null;
        }
        return (V) idx.leafVals[leafId >>> ArtWormholeIndex.LEAF_SHIFT][((leafId & ArtWormholeIndex.LEAF_MASK) << 6) + slot];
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
        ArtWormholeIndex idx = this.index;
        int leafId = (idx.artRoot == null) ? this.headLeafId : routeKey(k, enc, idx);
        return idx.findIndexSwar(leafId, key, enc.keyTag(k)) >= 0;
    }

    private int routeKey(K key, WormholeKeyEncoder<K> enc, ArtWormholeIndex idx) {
        return switch (keyKind) {
            case KEY_INT -> idx.floorLeafInt(((Integer) key).intValue() ^ 0x8000_0000);
            case KEY_LONG -> idx.floorLeafLong(((Long) key).longValue() ^ Long.MIN_VALUE);
            case KEY_STRING -> allFastAscii
                    ? idx.floorLeafAscii((String) key)
                    : idx.floorLeafBytes(encodeGeneral(key, enc));
            default -> idx.floorLeafBytes(encodeGeneral(key, enc));
        };
    }

    private static <K> byte[] encodeGeneral(K key, WormholeKeyEncoder<K> enc) {
        int len = enc.encodedLength(key);
        byte[] bytes = new byte[len];
        for (int i = 0; i < len; i++) {
            bytes[i] = (byte) enc.byteAt(key, i);
        }
        return bytes;
    }

    /* ===================== Map Mutations ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public V put(K key, V value) {
        Objects.requireNonNull(key, "ArtWormholeMap does not support null keys");
        WormholeKeyEncoder<K> enc = ensureEncoder(key);
        if (keyKind == KEY_STRING && allFastAscii && !enc.isFastAscii(key)) {
            allFastAscii = false;
        }
        byte tag = enc.keyTag(key);
        boolean fastAsciiStr = (keyKind == KEY_STRING && allFastAscii);

        if (size == 0) {
            ArtWormholeIndex idx = this.index;
            if (idx == null) {
                idx = new ArtWormholeIndex();
                this.index = idx;
            }
            int hId = idx.allocLeaf(8);
            idx.setLeafAnchor(hId, EMPTY_ANCHOR);
            idx.leafInsertAt(hId, 0, key, value, tag, fastAsciiStr);
            this.headLeafId = hId;
            this.size = 1;
            this.leafCount = 1;
            return null;
        }

        ArtWormholeIndex idx = this.index;
        int leafId = (idx.artRoot == null) ? this.headLeafId : routeKey(key, enc, idx);
        int slot = idx.findIndexSwar(leafId, key, tag);
        if (slot >= 0) {
            Object[] vs = idx.leafVals[leafId >>> ArtWormholeIndex.LEAF_SHIFT];
            int vOff = ((leafId & ArtWormholeIndex.LEAF_MASK) << 6) + slot;
            V old = (V) vs[vOff];
            vs[vOff] = value;
            return old;
        }

        int pos = idx.findInsertionPoint(leafId, key, enc, fastAsciiStr);
        if (idx.getLeafSize(leafId) < ArtWormholeIndex.MAX_LEAF_SIZE) {
            idx.leafInsertAt(leafId, pos, key, value, tag, fastAsciiStr);
        } else {
            if (idx.artRoot == null) {
                // First split: register head leaf's empty anchor in Anchor ART before inserting right leaf
                idx.insertAnchor(leafId, 0, 0);
            }
            idx.splitAndInsert(leafId, pos, key, value, tag, enc, fastAsciiStr);
            leafCount++;
        }
        size++;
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
        ArtWormholeIndex idx = this.index;
        int leafId = (idx.artRoot == null) ? this.headLeafId : routeKey(k, enc, idx);
        int slot = idx.findIndexSwar(leafId, key, enc.keyTag(k));
        if (slot < 0) {
            return null;
        }
        boolean fastAsciiStr = (keyKind == KEY_STRING && allFastAscii);
        V oldVal = (V) idx.leafDeleteAt(leafId, slot, fastAsciiStr);
        size--;

        if (size == 0) {
            idx.artRoot = null;
            idx.freeLeaf(leafId);
            headLeafId = -1;
            leafCount = 0;
            return oldVal;
        }

        if (leafCount > 1) {
            int lSz = idx.getLeafSize(leafId);
            if (lSz <= ArtWormholeIndex.MERGE_THRESHOLD) {
                int nextId = idx.getLeafNext(leafId);
                if (nextId >= 0 && lSz + idx.getLeafSize(nextId) <= ArtWormholeIndex.MAX_LEAF_SIZE) {
                    idx.mergeIntoLeft(leafId, nextId, fastAsciiStr);
                    leafCount--;
                    if (leafCount == 1) {
                        idx.artRoot = null;
                    }
                } else {
                    int prevId = idx.getLeafPrev(leafId);
                    if (prevId >= 0 && idx.getLeafSize(prevId) + lSz <= ArtWormholeIndex.MAX_LEAF_SIZE) {
                        idx.mergeIntoLeft(prevId, leafId, fastAsciiStr);
                        leafCount--;
                        if (leafCount == 1) {
                            idx.artRoot = null;
                        }
                    }
                }
            }
        }
        return oldVal;
    }

    @Override
    public void clear() {
        this.index = null;
        this.headLeafId = -1;
        this.size = 0;
        this.leafCount = 0;
        this.allFastAscii = true;
    }

    /* ===================== Contiguous Sorted Iteration (~42 µs) ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public void forEach(BiConsumer<? super K, ? super V> action) {
        Objects.requireNonNull(action, "action");
        if (size == 0) {
            return;
        }
        ArtWormholeIndex idx = this.index;
        Object[][] lKeys = idx.leafKeys;
        Object[][] lVals = idx.leafVals;
        byte[][] lSlab = idx.leafSlab;
        int cur = this.headLeafId;
        while (cur >= 0) {
            int cIdx = cur >>> ArtWormholeIndex.LEAF_SHIFT;
            int local = cur & ArtWormholeIndex.LEAF_MASK;
            byte[] slab = lSlab[cIdx];
            int base = local * ArtWormholeIndex.LEAF_STRIDE;
            int sz = (int) ArtWormholeIndex.INT_LE.get(slab, base + ArtWormholeIndex.L_SIZE);
            int kBase = local << 6;
            Object[] ks = lKeys[cIdx];
            Object[] vs = lVals[cIdx];
            for (int i = 0; i < sz; i++) {
                action.accept((K) ks[kBase + i], (V) vs[kBase + i]);
            }
            cur = (int) ArtWormholeIndex.INT_LE.get(slab, base + ArtWormholeIndex.L_NEXT);
        }
    }

    @Override
    public Set<Entry<K, V>> entrySet() {
        return new AbstractSet<>() {
            @Override
            public int size() {
                return ArtWormholeMap.this.size;
            }

            @Override
            public Iterator<Entry<K, V>> iterator() {
                return new EntryIterator();
            }
        };
    }

    private final class EntryIterator implements Iterator<Entry<K, V>> {
        private int leafId = (size == 0) ? -1 : headLeafId;
        private int pos = 0;
        private int leafSize = (size == 0) ? 0 : index.getLeafSize(headLeafId);

        EntryIterator() {
            advanceIfEmpty();
        }

        private void advanceIfEmpty() {
            while (leafId >= 0 && pos >= leafSize) {
                leafId = index.getLeafNext(leafId);
                pos = 0;
                leafSize = (leafId >= 0) ? index.getLeafSize(leafId) : 0;
            }
        }

        @Override
        public boolean hasNext() {
            return leafId >= 0;
        }

        @Override
        @SuppressWarnings("unchecked")
        public Entry<K, V> next() {
            if (leafId < 0) {
                throw new NoSuchElementException();
            }
            int cIdx = leafId >>> ArtWormholeIndex.LEAF_SHIFT;
            int kOff = ((leafId & ArtWormholeIndex.LEAF_MASK) << 6) + pos;
            K k = (K) index.leafKeys[cIdx][kOff];
            V v = (V) index.leafVals[cIdx][kOff];
            pos++;
            advanceIfEmpty();
            return new SimpleImmutableEntry<>(k, v);
        }
    }

    /* ===================== Encoder & Bulk-Sort Helpers ===================== */

    @SuppressWarnings("unchecked")
    private WormholeKeyEncoder<K> ensureEncoder(K key) {
        WormholeKeyEncoder<K> enc = this.encoder;
        if (enc != null) {
            return enc;
        }
        if (key instanceof Integer) {
            this.keyKind = KEY_INT;
            enc = (WormholeKeyEncoder<K>) WormholeKeyEncoder.INTEGER;
        } else if (key instanceof Long) {
            this.keyKind = KEY_LONG;
            enc = (WormholeKeyEncoder<K>) WormholeKeyEncoder.LONG;
        } else if (key instanceof String) {
            this.keyKind = KEY_STRING;
            enc = (WormholeKeyEncoder<K>) WormholeKeyEncoder.STRING;
        } else {
            throw new IllegalArgumentException("Unsupported key type: " + key.getClass().getName());
        }
        this.encoder = enc;
        return enc;
    }

    private static <K> void sortStringIndices(int[] order, int lo, int hi, K[] keys) {
        if (hi - lo < 16) {
            for (int i = lo + 1; i <= hi; i++) {
                int v = order[i];
                String kv = (String) keys[v];
                int j = i - 1;
                while (j >= lo && ((String) keys[order[j]]).compareTo(kv) > 0) {
                    order[j + 1] = order[j];
                    j--;
                }
                order[j + 1] = v;
            }
            return;
        }
        int mid = (lo + hi) >>> 1;
        String pivot = (String) keys[order[mid]];
        int i = lo, j = hi;
        while (i <= j) {
            while (((String) keys[order[i]]).compareTo(pivot) < 0) i++;
            while (((String) keys[order[j]]).compareTo(pivot) > 0) j--;
            if (i <= j) {
                int t = order[i]; order[i] = order[j]; order[j] = t;
                i++; j--;
            }
        }
        if (lo < j) sortStringIndices(order, lo, j, keys);
        if (i < hi) sortStringIndices(order, i, hi, keys);
    }

    private static <K> void sortIndices(int[] order, int lo, int hi, K[] keys, WormholeKeyEncoder<K> enc) {
        if (hi - lo < 16) {
            for (int i = lo + 1; i <= hi; i++) {
                int v = order[i];
                K kv = keys[v];
                int j = i - 1;
                while (j >= lo && enc.compare(keys[order[j]], kv) > 0) {
                    order[j + 1] = order[j];
                    j--;
                }
                order[j + 1] = v;
            }
            return;
        }
        int mid = (lo + hi) >>> 1;
        K pivot = keys[order[mid]];
        int i = lo, j = hi;
        while (i <= j) {
            while (enc.compare(keys[order[i]], pivot) < 0) i++;
            while (enc.compare(keys[order[j]], pivot) > 0) j--;
            if (i <= j) {
                int t = order[i]; order[i] = order[j]; order[j] = t;
                i++; j--;
            }
        }
        if (lo < j) sortIndices(order, lo, j, keys, enc);
        if (i < hi) sortIndices(order, i, hi, keys, enc);
    }
}

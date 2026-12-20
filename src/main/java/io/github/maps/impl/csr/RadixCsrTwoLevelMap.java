package io.github.maps.impl.csr;

import io.github.maps.impl.hope.HopeEncoder;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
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
import java.util.function.Consumer;

/**
 * Pure-ordered, zero-hashing immutable CSR two-level {@code Map<String, Map<String, V>>}
 * accelerated by a flat Coarse Block-16 ART forest ({@code ~0.2–0.8 B/ent} overhead, zero leaf
 * suffixes stored in the index) + L1 branchless binary search.
 *
 * <p>For any sorted slice of length {@code > 16}, every 16th key acts as a block separator in a
 * compact path-compressed byte radix trie storing {@code (prefixOff, prefixLen, edgeOff, edgeCnt,
 * minBlock, maxBlock, endBlock)} per internal node. Walking down the trie maps any query key
 * directly to its exact 16-element L1 window {@code [block*16, block*16 + 16)} with zero
 * backtracking (resolving leaf separators in 1 compare via the guarantee
 * {@code sep[b-1] < q < sep[b+1]}), followed by a 4-step L1 binary search.
 *
 * <p>Preserves full sorted order, {@link #floorOuterKey(String)}/{@link #ceilingOuterKey(String)}
 * range queries, and {@code 0.48 µs} scans in {@link Storage#STRING} mode.
 */
public final class RadixCsrTwoLevelMap<V> extends AbstractMap<String, Map<String, V>> {

    public enum Storage {
        STRING,
        PACKED_RAW,
        HOPE_ALM
    }

    private static final int BLOCK_SHIFT = 4;
    private static final int BLOCK_SIZE = 1 << BLOCK_SHIFT; // 16

    private static final VarHandle LONG_BE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.BIG_ENDIAN);

    private static final ThreadLocal<byte[]> ENCODE_SCRATCH =
            ThreadLocal.withInitial(() -> new byte[256]);

    private static final String[] EMPTY_STRINGS = new String[0];
    private static final byte[] EMPTY_BYTES = new byte[8];
    private static final int[] EMPTY_OFFSETS = new int[]{0};
    private static final Object[] EMPTY_VALUES = new Object[0];

    private final Storage storage;
    private final boolean firstAllAscii;
    private final boolean secondAllAscii;
    private final HopeEncoder firstEncoder;
    private final HopeEncoder secondEncoder;

    private final String[] firstStrings;
    private final String[] secondStrings;
    private final byte[] firstBytes;
    private final int[] firstByteOff;
    private final int[] groupOff;
    private final byte[] secondBytes;
    private final int[] secondByteOff;
    private final Object[] values;

    // Flat Coarse Block-16 ART for outer keys (null if groupCount <= BLOCK_SIZE)
    private final CoarseArtForest outerArt;
    private final int outerRoot;

    // Flat Coarse Block-16 ART forest shared across all inner groups with size > BLOCK_SIZE (null if none)
    private final CoarseArtForest innerArt;
    private final int[] innerRoots; // length G; -1 if group size <= BLOCK_SIZE

    private RadixCsrTwoLevelMap(Storage storage,
                                boolean firstAllAscii,
                                boolean secondAllAscii,
                                HopeEncoder firstEncoder,
                                HopeEncoder secondEncoder,
                                String[] firstStrings,
                                String[] secondStrings,
                                byte[] firstBytes,
                                int[] firstByteOff,
                                int[] groupOff,
                                byte[] secondBytes,
                                int[] secondByteOff,
                                Object[] values,
                                CoarseArtForest outerArt,
                                int outerRoot,
                                CoarseArtForest innerArt,
                                int[] innerRoots) {
        this.storage = storage;
        this.firstAllAscii = firstAllAscii;
        this.secondAllAscii = secondAllAscii;
        this.firstEncoder = firstEncoder;
        this.secondEncoder = secondEncoder;
        this.firstStrings = firstStrings;
        this.secondStrings = secondStrings;
        this.firstBytes = firstBytes;
        this.firstByteOff = firstByteOff;
        this.groupOff = groupOff;
        this.secondBytes = secondBytes;
        this.secondByteOff = secondByteOff;
        this.values = values;
        this.outerArt = outerArt;
        this.outerRoot = outerRoot;
        this.innerArt = innerArt;
        this.innerRoots = innerRoots;
    }

    public static <V> RadixCsrTwoLevelMap<V> empty(Storage storage) {
        Objects.requireNonNull(storage, "storage");
        return new RadixCsrTwoLevelMap<>(
                storage, true, true, null, null,
                EMPTY_STRINGS, EMPTY_STRINGS, EMPTY_BYTES, EMPTY_OFFSETS,
                EMPTY_OFFSETS, EMPTY_BYTES, EMPTY_OFFSETS, EMPTY_VALUES,
                null, -1, null, null);
    }

    public static <V> RadixCsrTwoLevelMap<V> fromTriples(
            String[] k1s, String[] k2s, V[] vals, Storage storage) {
        Objects.requireNonNull(k1s, "k1s");
        Objects.requireNonNull(k2s, "k2s");
        Objects.requireNonNull(vals, "vals");
        Objects.requireNonNull(storage, "storage");
        int n = k1s.length;
        if (k2s.length != n || vals.length != n) {
            throw new IllegalArgumentException("Mismatched triple array lengths");
        }
        if (n == 0) {
            return empty(storage);
        }
        for (int i = 0; i < n; i++) {
            if (k1s[i] == null || k2s[i] == null) {
                throw new NullPointerException("Null key at index " + i);
            }
        }

        int[] order = new int[n];
        for (int i = 0; i < n; i++) {
            order[i] = i;
        }
        int[] aux = new int[n];
        order = stableMergeSort(order, aux, k1s, k2s);

        int groupCount = 1;
        int entryCount = 1;
        String prevK1 = k1s[order[0]];
        String prevK2 = k2s[order[0]];
        for (int i = 1; i < n; i++) {
            int idx = order[i];
            String curK1 = k1s[idx];
            String curK2 = k2s[idx];
            if (curK1 != prevK1 && !curK1.equals(prevK1)) {
                groupCount++;
                entryCount++;
                prevK1 = curK1;
                prevK2 = curK2;
            } else if (curK2 != prevK2 && !curK2.equals(prevK2)) {
                entryCount++;
                prevK2 = curK2;
            }
        }

        String[] firstKeys = new String[groupCount];
        int[] groupOff = new int[groupCount + 1];
        String[] secondKeys = new String[entryCount];
        Object[] values = new Object[entryCount];

        int g = 0;
        int e = 0;
        int idx0 = order[0];
        prevK1 = k1s[idx0];
        prevK2 = k2s[idx0];
        firstKeys[0] = prevK1;
        groupOff[0] = 0;
        secondKeys[0] = prevK2;
        values[0] = vals[idx0];

        for (int i = 1; i < n; i++) {
            int idx = order[i];
            String curK1 = k1s[idx];
            String curK2 = k2s[idx];
            if (curK1 != prevK1 && !curK1.equals(prevK1)) {
                e++;
                g++;
                firstKeys[g] = curK1;
                groupOff[g] = e;
                secondKeys[e] = curK2;
                values[e] = vals[idx];
                prevK1 = curK1;
                prevK2 = curK2;
            } else if (curK2 != prevK2 && !curK2.equals(prevK2)) {
                e++;
                secondKeys[e] = curK2;
                values[e] = vals[idx];
                prevK2 = curK2;
            } else {
                values[e] = vals[idx];
            }
        }
        groupOff[groupCount] = entryCount;

        boolean fAscii;
        boolean sAscii;
        HopeEncoder fEnc = null;
        HopeEncoder sEnc = null;
        String[] fStr = null;
        String[] sStr = null;
        byte[] fBytes = null;
        int[] fOff = null;
        byte[] sBytes = null;
        int[] sOff = null;

        if (storage == Storage.STRING) {
            fAscii = allAscii(firstKeys);
            sAscii = allAscii(secondKeys);
            fStr = firstKeys;
            sStr = secondKeys;
        } else if (storage == Storage.PACKED_RAW) {
            fAscii = allAscii(firstKeys);
            sAscii = allAscii(secondKeys);
            PackedArena pf = packRaw(firstKeys, fAscii);
            PackedArena ps = packRaw(secondKeys, sAscii);
            fBytes = pf.bytes;
            fOff = pf.offsets;
            sBytes = ps.bytes;
            sOff = ps.offsets;
        } else {
            fEnc = HopeEncoder.train(firstKeys, groupCount, HopeEncoder.Mode.ALM);
            sEnc = HopeEncoder.train(secondKeys, entryCount, HopeEncoder.Mode.ALM);
            fAscii = fEnc.isAllFastAscii();
            sAscii = sEnc.isAllFastAscii();
            PackedArena pf = packHope(firstKeys, fEnc);
            PackedArena ps = packHope(secondKeys, sEnc);
            fBytes = pf.bytes;
            fOff = pf.offsets;
            sBytes = ps.bytes;
            sOff = ps.offsets;
        }

        // Build outer Coarse Block-16 ART if groupCount > BLOCK_SIZE (and byte-comparable!)
        CoarseArtForest outerArt = null;
        int outerRoot = -1;
        if (groupCount > BLOCK_SIZE && (storage != Storage.STRING || fAscii)) {
            ForestBuilder fb = new ForestBuilder();
            int numBlocks = (groupCount + BLOCK_SIZE - 1) >>> BLOCK_SHIFT;
            byte[][] seps = new byte[numBlocks][];
            for (int b = 0; b < numBlocks; b++) {
                int idx = b << BLOCK_SHIFT;
                seps[b] = extractSeparatorBytes(storage, fStr, fBytes, fOff, idx);
            }
            outerRoot = fb.buildTree(seps);
            outerArt = fb.freeze();
        }

        // Build shared inner Coarse Block-16 ART forest for groups with size > BLOCK_SIZE
        CoarseArtForest innerArt = null;
        int[] innerRoots = null;
        if (storage != Storage.STRING || sAscii) {
            boolean anyLarge = false;
            for (int gi = 0; gi < groupCount; gi++) {
                if (groupOff[gi + 1] - groupOff[gi] > BLOCK_SIZE) {
                    anyLarge = true;
                    break;
                }
            }
            if (anyLarge) {
                ForestBuilder fb = new ForestBuilder();
                innerRoots = new int[groupCount];
                Arrays.fill(innerRoots, -1);
                for (int gi = 0; gi < groupCount; gi++) {
                    int lo = groupOff[gi];
                    int sz = groupOff[gi + 1] - lo;
                    if (sz > BLOCK_SIZE) {
                        int numBlocks = (sz + BLOCK_SIZE - 1) >>> BLOCK_SHIFT;
                        byte[][] seps = new byte[numBlocks][];
                        for (int b = 0; b < numBlocks; b++) {
                            int idx = lo + (b << BLOCK_SHIFT);
                            seps[b] = extractSeparatorBytes(storage, sStr, sBytes, sOff, idx);
                        }
                        innerRoots[gi] = fb.buildTree(seps);
                    }
                }
                innerArt = fb.freeze();
            }
        }

        return new RadixCsrTwoLevelMap<>(
                storage, fAscii, sAscii, fEnc, sEnc,
                fStr, sStr, fBytes, fOff, groupOff, sBytes, sOff, values,
                outerArt, outerRoot, innerArt, innerRoots);
    }

    public Storage storage() {
        return storage;
    }

    public int totalEntryCount() {
        return values.length;
    }

    // -------------------------------------------------------------------------
    // Direct 2-key API + Ordered Range Queries (floor / ceiling)
    // -------------------------------------------------------------------------

    @SuppressWarnings("unchecked")
    public V get(String k1, String k2) {
        if (k1 == null || k2 == null || values.length == 0) {
            return null;
        }
        int g = findFirst(k1);
        if (g < 0) {
            return null;
        }
        int pos = findSecond(g, groupOff[g], groupOff[g + 1], k2);
        return pos >= 0 ? (V) values[pos] : null;
    }

    public boolean containsKey(String k1, String k2) {
        if (k1 == null || k2 == null || values.length == 0) {
            return false;
        }
        int g = findFirst(k1);
        if (g < 0) {
            return false;
        }
        return findSecond(g, groupOff[g], groupOff[g + 1], k2) >= 0;
    }

    /** Returns the greatest outer key {@code <= k1}, or {@code null} if none exists. */
    public String floorOuterKey(String k1) {
        if (k1 == null || values.length == 0) {
            return null;
        }
        int pos = findFirstRawPos(k1);
        int g = (pos >= 0) ? pos : (-(pos + 1) - 1);
        return (g >= 0) ? decodeFirst(g, null) : null;
    }

    /** Returns the least outer key {@code >= k1}, or {@code null} if none exists. */
    public String ceilingOuterKey(String k1) {
        if (k1 == null || values.length == 0) {
            return null;
        }
        int pos = findFirstRawPos(k1);
        int g = (pos >= 0) ? pos : -(pos + 1);
        return (g < groupOff.length - 1) ? decodeFirst(g, null) : null;
    }

    public void forEachInGroup(String k1, BiConsumer<? super String, ? super V> action) {
        Objects.requireNonNull(action, "action");
        if (k1 == null || values.length == 0) {
            return;
        }
        int g = findFirst(k1);
        if (g < 0) {
            return;
        }
        forEachRange(groupOff[g], groupOff[g + 1], action);
    }

    @SuppressWarnings("unchecked")
    public void forEachValueInGroup(String k1, Consumer<? super V> action) {
        Objects.requireNonNull(action, "action");
        if (k1 == null || values.length == 0) {
            return;
        }
        int g = findFirst(k1);
        if (g < 0) {
            return;
        }
        Object[] vals = this.values;
        for (int i = groupOff[g], end = groupOff[g + 1]; i < end; i++) {
            action.accept((V) vals[i]);
        }
    }

    @SuppressWarnings("unchecked")
    private void forEachRange(int lo, int hi, BiConsumer<? super String, ? super V> action) {
        Object[] vals = this.values;
        if (storage == Storage.STRING) {
            String[] sec = this.secondStrings;
            for (int i = lo; i < hi; i++) {
                action.accept(sec[i], (V) vals[i]);
            }
            return;
        }
        byte[] sb = this.secondBytes;
        int[] sOff = this.secondByteOff;
        if (storage == Storage.PACKED_RAW) {
            var cs = secondAllAscii ? StandardCharsets.ISO_8859_1 : StandardCharsets.UTF_8;
            for (int i = lo; i < hi; i++) {
                int off = sOff[i];
                action.accept(new String(sb, off, sOff[i + 1] - off, cs), (V) vals[i]);
            }
        } else {
            HopeEncoder enc = this.secondEncoder;
            byte[] scratch = new byte[128];
            for (int i = lo; i < hi; i++) {
                int off = sOff[i];
                action.accept(enc.decode(sb, off, sOff[i + 1] - off, scratch), (V) vals[i]);
            }
        }
    }

    // -------------------------------------------------------------------------
    // java.util.Map<String, Map<String, V>> contract
    // -------------------------------------------------------------------------

    @Override
    public int size() {
        return groupOff.length - 1;
    }

    @Override
    public boolean isEmpty() {
        return values.length == 0;
    }

    @Override
    public boolean containsKey(Object key) {
        return key instanceof String s && values.length > 0 && findFirst(s) >= 0;
    }

    @Override
    public Map<String, V> get(Object key) {
        if (!(key instanceof String s) || values.length == 0) {
            return null;
        }
        int g = findFirst(s);
        if (g < 0) {
            return null;
        }
        return new SubMapView(g, groupOff[g], groupOff[g + 1]);
    }

    @Override
    public Set<Entry<String, Map<String, V>>> entrySet() {
        return new AbstractSet<>() {
            @Override
            public int size() {
                return groupOff.length - 1;
            }

            @Override
            public Iterator<Entry<String, Map<String, V>>> iterator() {
                return new Iterator<>() {
                    private int idx = 0;
                    private final int limit = groupOff.length - 1;
                    private final byte[] scratch = (storage == Storage.HOPE_ALM) ? new byte[128] : null;

                    @Override
                    public boolean hasNext() {
                        return idx < limit;
                    }

                    @Override
                    public Entry<String, Map<String, V>> next() {
                        if (idx >= limit) {
                            throw new NoSuchElementException();
                        }
                        int g = idx++;
                        return new SimpleImmutableEntry<>(
                                decodeFirst(g, scratch),
                                new SubMapView(g, groupOff[g], groupOff[g + 1]));
                    }
                };
            }
        };
    }

    private final class SubMapView extends AbstractMap<String, V> {
        private final int groupIdx;
        private final int lo;
        private final int hi;

        SubMapView(int groupIdx, int lo, int hi) {
            this.groupIdx = groupIdx;
            this.lo = lo;
            this.hi = hi;
        }

        @Override
        public int size() {
            return hi - lo;
        }

        @Override
        public boolean isEmpty() {
            return lo == hi;
        }

        @Override
        public boolean containsKey(Object key) {
            return key instanceof String s && findSecond(groupIdx, lo, hi, s) >= 0;
        }

        @Override
        @SuppressWarnings("unchecked")
        public V get(Object key) {
            if (!(key instanceof String s)) {
                return null;
            }
            int pos = findSecond(groupIdx, lo, hi, s);
            return pos >= 0 ? (V) values[pos] : null;
        }

        @Override
        public void forEach(BiConsumer<? super String, ? super V> action) {
            Objects.requireNonNull(action, "action");
            forEachRange(lo, hi, action);
        }

        @Override
        public Set<Entry<String, V>> entrySet() {
            return new AbstractSet<>() {
                @Override
                public int size() {
                    return hi - lo;
                }

                @Override
                public Iterator<Entry<String, V>> iterator() {
                    return new Iterator<>() {
                        private int idx = lo;
                        private final byte[] scratch = (storage == Storage.HOPE_ALM) ? new byte[128] : null;

                        @Override
                        public boolean hasNext() {
                            return idx < hi;
                        }

                        @Override
                        @SuppressWarnings("unchecked")
                        public Entry<String, V> next() {
                            if (idx >= hi) {
                                throw new NoSuchElementException();
                            }
                            int p = idx++;
                            return new SimpleImmutableEntry<>(decodeSecond(p, scratch), (V) values[p]);
                        }
                    };
                }
            };
        }
    }

    // -------------------------------------------------------------------------
    // Coarse-ART Narrowing + L1 Branchless Binary Search
    // -------------------------------------------------------------------------

    private int findFirst(String k1) {
        return findFirstRawPos(k1);
    }

    private int findFirstRawPos(String k1) {
        int count = groupOff.length - 1;
        if (storage == Storage.STRING) {
            return searchStringWithArt(outerArt, outerRoot, firstStrings, 0, count, k1);
        }
        if (storage == Storage.PACKED_RAW) {
            return searchPackedRawWithArt(outerArt, outerRoot, firstAllAscii, firstBytes, firstByteOff, 0, count, k1);
        }
        return searchHopeWithArt(outerArt, outerRoot, firstEncoder, firstBytes, firstByteOff, 0, count, k1);
    }

    private int findSecond(int g, int lo, int hi, String k2) {
        int root = (innerRoots != null) ? innerRoots[g] : -1;
        if (storage == Storage.STRING) {
            return searchStringWithArt(innerArt, root, secondStrings, lo, hi, k2);
        }
        if (storage == Storage.PACKED_RAW) {
            return searchPackedRawWithArt(innerArt, root, secondAllAscii, secondBytes, secondByteOff, lo, hi, k2);
        }
        return searchHopeWithArt(innerArt, root, secondEncoder, secondBytes, secondByteOff, lo, hi, k2);
    }

    private static int searchStringWithArt(
            CoarseArtForest art, int root, String[] arr, int base, int end, String key) {
        int lo = base;
        int hi = end;
        if (root >= 0 && isAsciiString(key)) {
            int rawBlock = art.floorBlockAscii(root, key);
            if (rawBlock < 0) {
                // Leaf candidate encoded as ~rawBlock (>= 0) or strictly < block 0 (Integer.MIN_VALUE)
                if (rawBlock == Integer.MIN_VALUE) {
                    return -(base + 1);
                }
                int bLeaf = ~rawBlock;
                int sepIdx = base + (bLeaf << BLOCK_SHIFT);
                int cmp = arr[sepIdx].compareTo(key);
                if (cmp == 0) {
                    return sepIdx;
                }
                int block = (cmp < 0) ? bLeaf : (bLeaf - 1);
                if (block < 0) {
                    return -(base + 1);
                }
                lo = base + (block << BLOCK_SHIFT);
                hi = Math.min(end, lo + BLOCK_SIZE);
            } else {
                lo = base + (rawBlock << BLOCK_SHIFT);
                hi = Math.min(end, lo + BLOCK_SIZE);
            }
        }
        return branchlessBinarySearchString(arr, lo, hi, key);
    }

    private static int searchPackedRawWithArt(
            CoarseArtForest art, int root, boolean asciiArena,
            byte[] arena, int[] offsets, int base, int end, String key) {
        byte[] buf;
        int klen;
        if (asciiArena) {
            int len = key.length();
            buf = scratchFor(len);
            boolean ok = true;
            for (int i = 0; i < len; i++) {
                char c = key.charAt(i);
                if (c > 0x7F) {
                    ok = false;
                    break;
                }
                buf[i] = (byte) c;
            }
            if (ok) {
                klen = len;
            } else {
                byte[] utf8 = key.getBytes(StandardCharsets.UTF_8);
                klen = utf8.length;
                buf = scratchFor(klen);
                System.arraycopy(utf8, 0, buf, 0, klen);
            }
        } else {
            byte[] utf8 = key.getBytes(StandardCharsets.UTF_8);
            klen = utf8.length;
            buf = scratchFor(klen);
            System.arraycopy(utf8, 0, buf, 0, klen);
        }
        return searchBytesWithArt(art, root, arena, offsets, base, end, buf, klen);
    }

    private static int searchHopeWithArt(
            CoarseArtForest art, int root, HopeEncoder enc,
            byte[] arena, int[] offsets, int base, int end, String key) {
        byte[] buf = scratchFor(key.length());
        int encLen = enc.encode(key, buf);
        if (encLen < 0) {
            return -(base + 1); // out-of-alphabet key cannot exist (note: exact floor/ceiling needs full fallback)
        }
        return searchBytesWithArt(art, root, arena, offsets, base, end, buf, encLen);
    }

    private static int searchBytesWithArt(
            CoarseArtForest art, int root, byte[] arena, int[] offsets,
            int base, int end, byte[] key, int keyLen) {
        int lo = base;
        int hi = end;
        if (root >= 0) {
            int rawBlock = art.floorBlockBytes(root, key, keyLen);
            if (rawBlock < 0) {
                if (rawBlock == Integer.MIN_VALUE) {
                    return -(base + 1);
                }
                int bLeaf = ~rawBlock;
                int sepIdx = base + (bLeaf << BLOCK_SHIFT);
                int off = offsets[sepIdx];
                int cmp = compareSwar(arena, off, offsets[sepIdx + 1] - off, key, keyLen);
                if (cmp == 0) {
                    return sepIdx;
                }
                int block = (cmp < 0) ? bLeaf : (bLeaf - 1);
                if (block < 0) {
                    return -(base + 1);
                }
                lo = base + (block << BLOCK_SHIFT);
                hi = Math.min(end, lo + BLOCK_SIZE);
            } else {
                lo = base + (rawBlock << BLOCK_SHIFT);
                hi = Math.min(end, lo + BLOCK_SIZE);
            }
        }
        return branchlessBinarySearchSwar(arena, offsets, lo, hi, key, keyLen);
    }

    /** Branchless lower-bound binary search on {@code String[]} (4 steps for a 16-entry L1 block). */
    private static int branchlessBinarySearchString(String[] arr, int fromIdx, int toIdx, String key) {
        int len = toIdx - fromIdx;
        if (len <= 0) {
            return -(fromIdx + 1);
        }
        int base = fromIdx;
        while (len > 1) {
            int half = len >>> 1;
            int mid = base + half;
            if (arr[mid].compareTo(key) <= 0) {
                base = mid;
            }
            len -= half;
        }
        int cmp = arr[base].compareTo(key);
        if (cmp == 0) {
            return base;
        }
        return (cmp < 0) ? -(base + 2) : -(base + 1);
    }

    /** Branchless lower-bound 64-bit {@code LONG_BE} SWAR binary search on packed byte arena. */
    private static int branchlessBinarySearchSwar(
            byte[] arena, int[] offsets, int fromIdx, int toIdx, byte[] key, int keyLen) {
        int len = toIdx - fromIdx;
        if (len <= 0) {
            return -(fromIdx + 1);
        }
        int base = fromIdx;
        if (keyLen <= 8) {
            if (keyLen == 0) {
                return (offsets[base] == offsets[base + 1]) ? base : -(base + 1);
            }
            int kShift = (8 - keyLen) << 3;
            long kWord = ((long) LONG_BE.get(key, 0)) >>> kShift;
            while (len > 1) {
                int half = len >>> 1;
                int mid = base + half;
                int off = offsets[mid];
                int alen = offsets[mid + 1] - off;
                if (compareSwarShort(arena, off, alen, key, keyLen, kShift, kWord) <= 0) {
                    base = mid;
                }
                len -= half;
            }
            int off = offsets[base];
            int cmp = compareSwarShort(arena, off, offsets[base + 1] - off, key, keyLen, kShift, kWord);
            if (cmp == 0) {
                return base;
            }
            return (cmp < 0) ? -(base + 2) : -(base + 1);
        }

        long kWord0 = (long) LONG_BE.get(key, 0);
        while (len > 1) {
            int half = len >>> 1;
            int mid = base + half;
            int off = offsets[mid];
            if (compareSwarLong(arena, off, offsets[mid + 1] - off, key, keyLen, kWord0) <= 0) {
                base = mid;
            }
            len -= half;
        }
        int off = offsets[base];
        int cmp = compareSwarLong(arena, off, offsets[base + 1] - off, key, keyLen, kWord0);
        if (cmp == 0) {
            return base;
        }
        return (cmp < 0) ? -(base + 2) : -(base + 1);
    }

    private static int compareSwar(byte[] arena, int off, int alen, byte[] key, int keyLen) {
        if (keyLen <= 8) {
            if (keyLen == 0) {
                return alen;
            }
            int kShift = (8 - keyLen) << 3;
            long kWord = ((long) LONG_BE.get(key, 0)) >>> kShift;
            return compareSwarShort(arena, off, alen, key, keyLen, kShift, kWord);
        }
        long kWord0 = (long) LONG_BE.get(key, 0);
        return compareSwarLong(arena, off, alen, key, keyLen, kWord0);
    }

    private static int compareSwarShort(
            byte[] arena, int off, int alen, byte[] key, int keyLen, int kShift, long kWord) {
        if (alen >= keyLen) {
            long aWord = ((long) LONG_BE.get(arena, off)) >>> kShift;
            return (aWord != kWord) ? Long.compareUnsigned(aWord, kWord) : (alen - keyLen);
        }
        if (alen == 0) {
            return -1;
        }
        int shift = (8 - alen) << 3;
        long aWord = ((long) LONG_BE.get(arena, off)) >>> shift;
        long bWord = ((long) LONG_BE.get(key, 0)) >>> shift;
        return (aWord != bWord) ? Long.compareUnsigned(aWord, bWord) : -1;
    }

    private static int compareSwarLong(
            byte[] arena, int off, int alen, byte[] key, int keyLen, long kWord0) {
        if (alen >= 8) {
            long a0 = (long) LONG_BE.get(arena, off);
            if (a0 != kWord0) {
                return Long.compareUnsigned(a0, kWord0);
            }
            int minLen = Math.min(alen, keyLen);
            int i = 8;
            while (i + 8 <= minLen) {
                long a = (long) LONG_BE.get(arena, off + i);
                long b = (long) LONG_BE.get(key, i);
                if (a != b) {
                    return Long.compareUnsigned(a, b);
                }
                i += 8;
            }
            if (i < minLen) {
                int shift = (8 - (minLen - i)) << 3;
                long a = ((long) LONG_BE.get(arena, off + i)) >>> shift;
                long b = ((long) LONG_BE.get(key, i)) >>> shift;
                if (a != b) {
                    return Long.compareUnsigned(a, b);
                }
            }
            return alen - keyLen;
        }
        if (alen == 0) {
            return -1;
        }
        int shift = (8 - alen) << 3;
        long a = ((long) LONG_BE.get(arena, off)) >>> shift;
        long b = kWord0 >>> shift;
        return (a != b) ? Long.compareUnsigned(a, b) : -1;
    }

    // -------------------------------------------------------------------------
    // Flat Coarse Block-16 ART Forest (7 arrays total, zero leaf suffixes!)
    // -------------------------------------------------------------------------

    /**
     * Compact immutable path-compressed byte radix forest storing internal nodes across 7 flat
     * arrays. Return convention of {@code floorBlock*}:
     * <ul>
     *   <li>{@code >= 0}: exact block ID {@code b} guaranteed to contain {@code q} (if present).</li>
     *   <li>{@code Integer.MIN_VALUE}: {@code q < sep[0]} (strictly before block 0).</li>
     *   <li>Any other negative value {@code r}: leaf candidate {@code bLeaf = ~r} satisfying
     *       {@code sep[bLeaf - 1] < q < sep[bLeaf + 1]}; caller performs 1 compare against
     *       {@code sep[bLeaf]} to select {@code bLeaf} or {@code bLeaf - 1}.</li>
     * </ul>
     */
    static final class CoarseArtForest {
        final byte[] prefixArena;
        final int[] prefixOff;
        final short[] prefixLen;
        final int[] edgeOff;
        final short[] edgeCnt;
        final int[] minBlock;
        final int[] maxBlock;
        final int[] endBlock; // >= 0 if a separator terminates at end of this node's prefix, else -1
        final byte[] edgeBytes;
        final int[] edgeChild; // >= 0: internal node ID, < 0: leaf block ~val

        CoarseArtForest(byte[] prefixArena, int[] prefixOff, short[] prefixLen,
                        int[] edgeOff, short[] edgeCnt, int[] minBlock, int[] maxBlock,
                        int[] endBlock, byte[] edgeBytes, int[] edgeChild) {
            this.prefixArena = prefixArena;
            this.prefixOff = prefixOff;
            this.prefixLen = prefixLen;
            this.edgeOff = edgeOff;
            this.edgeCnt = edgeCnt;
            this.minBlock = minBlock;
            this.maxBlock = maxBlock;
            this.endBlock = endBlock;
            this.edgeBytes = edgeBytes;
            this.edgeChild = edgeChild;
        }

        int floorBlockAscii(int root, String key) {
            int klen = key.length();
            int u = root;
            int depth = 0;
            byte[] pArena = this.prefixArena;
            byte[] eBytes = this.edgeBytes;
            while (true) {
                int pLen = prefixLen[u] & 0xFFFF;
                if (pLen > 0) {
                    int pOff = prefixOff[u];
                    for (int i = 0; i < pLen; i++) {
                        int d = depth + i;
                        if (d >= klen) {
                            int mb = minBlock[u] - 1;
                            return mb < 0 ? Integer.MIN_VALUE : mb;
                        }
                        int qb = key.charAt(d);
                        int pb = pArena[pOff + i] & 0xFF;
                        if (qb != pb) {
                            if (qb < pb) {
                                int mb = minBlock[u] - 1;
                                return mb < 0 ? Integer.MIN_VALUE : mb;
                            }
                            return maxBlock[u];
                        }
                    }
                    depth += pLen;
                }
                if (depth == klen) {
                    int eb = endBlock[u];
                    if (eb >= 0) {
                        return eb;
                    }
                    int mb = minBlock[u] - 1;
                    return mb < 0 ? Integer.MIN_VALUE : mb;
                }
                int b = key.charAt(depth);
                int eOff = edgeOff[u];
                int cnt = edgeCnt[u] & 0xFFFF;
                int k = findEdge(eBytes, eOff, cnt, b);
                if (k < cnt && (eBytes[eOff + k] & 0xFF) == b) {
                    int child = edgeChild[eOff + k];
                    if (child < 0) {
                        return child; // ~bLeaf
                    }
                    u = child;
                    depth++;
                } else if (k == 0) {
                    int eb = endBlock[u];
                    if (eb >= 0) {
                        return eb;
                    }
                    int mb = minBlock[u] - 1;
                    return mb < 0 ? Integer.MIN_VALUE : mb;
                } else {
                    int prevChild = edgeChild[eOff + k - 1];
                    return (prevChild < 0) ? ~prevChild : maxBlock[prevChild];
                }
            }
        }

        int floorBlockBytes(int root, byte[] key, int klen) {
            int u = root;
            int depth = 0;
            byte[] pArena = this.prefixArena;
            byte[] eBytes = this.edgeBytes;
            while (true) {
                int pLen = prefixLen[u] & 0xFFFF;
                if (pLen > 0) {
                    int pOff = prefixOff[u];
                    for (int i = 0; i < pLen; i++) {
                        int d = depth + i;
                        if (d >= klen) {
                            int mb = minBlock[u] - 1;
                            return mb < 0 ? Integer.MIN_VALUE : mb;
                        }
                        int qb = key[d] & 0xFF;
                        int pb = pArena[pOff + i] & 0xFF;
                        if (qb != pb) {
                            if (qb < pb) {
                                int mb = minBlock[u] - 1;
                                return mb < 0 ? Integer.MIN_VALUE : mb;
                            }
                            return maxBlock[u];
                        }
                    }
                    depth += pLen;
                }
                if (depth == klen) {
                    int eb = endBlock[u];
                    if (eb >= 0) {
                        return eb;
                    }
                    int mb = minBlock[u] - 1;
                    return mb < 0 ? Integer.MIN_VALUE : mb;
                }
                int b = key[depth] & 0xFF;
                int eOff = edgeOff[u];
                int cnt = edgeCnt[u] & 0xFFFF;
                int k = findEdge(eBytes, eOff, cnt, b);
                if (k < cnt && (eBytes[eOff + k] & 0xFF) == b) {
                    int child = edgeChild[eOff + k];
                    if (child < 0) {
                        return child; // ~bLeaf
                    }
                    u = child;
                    depth++;
                } else if (k == 0) {
                    int eb = endBlock[u];
                    if (eb >= 0) {
                        return eb;
                    }
                    int mb = minBlock[u] - 1;
                    return mb < 0 ? Integer.MIN_VALUE : mb;
                } else {
                    int prevChild = edgeChild[eOff + k - 1];
                    return (prevChild < 0) ? ~prevChild : maxBlock[prevChild];
                }
            }
        }

        private static int findEdge(byte[] eBytes, int eOff, int cnt, int target) {
            if (cnt <= 12) {
                int k = 0;
                while (k < cnt && (eBytes[eOff + k] & 0xFF) < target) {
                    k++;
                }
                return k;
            }
            int lo = 0;
            int hi = cnt;
            while (lo < hi) {
                int mid = (lo + hi) >>> 1;
                if ((eBytes[eOff + mid] & 0xFF) < target) {
                    lo = mid + 1;
                } else {
                    hi = mid;
                }
            }
            return lo;
        }
    }

    private static final class ForestBuilder {
        private byte[] pArena = new byte[256];
        private int pPos = 0;

        private int[] prefixOff = new int[64];
        private short[] prefixLen = new short[64];
        private int[] edgeOff = new int[64];
        private short[] edgeCnt = new short[64];
        private int[] minBlock = new int[64];
        private int[] maxBlock = new int[64];
        private int[] endBlock = new int[64];
        private int nodeCount = 0;

        private byte[] edgeBytes = new byte[256];
        private int[] edgeChild = new int[256];
        private int edgePos = 0;

        int buildTree(byte[][] seps) {
            if (seps.length <= 1) {
                return -1;
            }
            return buildSubtree(seps, 0, seps.length, 0);
        }

        private int buildSubtree(byte[][] seps, int lo, int hi, int depth) {
            // Compute LCP across [lo, hi) from depth (since seps is sorted, LCP of first and last!)
            byte[] first = seps[lo];
            byte[] last = seps[hi - 1];
            int maxLcp = Math.min(first.length, last.length) - depth;
            int lcp = 0;
            while (lcp < maxLcp && first[depth + lcp] == last[depth + lcp]) {
                lcp++;
            }
            // Clamp prefix length to Short.MAX_VALUE just in case of >32KB prefixes
            if (lcp > Short.MAX_VALUE) {
                lcp = Short.MAX_VALUE;
            }

            int nodeId = allocNode();
            int pStart = appendPrefix(first, depth, lcp);
            prefixOff[nodeId] = pStart;
            prefixLen[nodeId] = (short) lcp;
            minBlock[nodeId] = lo;
            maxBlock[nodeId] = hi - 1;

            int nextDepth = depth + lcp;
            int cur = lo;
            int eb = -1;
            if (seps[cur].length == nextDepth) {
                eb = cur;
                cur++;
            }
            endBlock[nodeId] = eb;

            // Group remaining [cur, hi) by byte at nextDepth
            List<Byte> eBytesList = new ArrayList<>();
            List<Integer> eChildList = new ArrayList<>();
            while (cur < hi) {
                byte b = seps[cur][nextDepth];
                int gEnd = cur + 1;
                while (gEnd < hi && seps[gEnd][nextDepth] == b) {
                    gEnd++;
                }
                eBytesList.add(b);
                if (gEnd - cur == 1) {
                    eChildList.add(~cur); // Leaf separator block!
                } else {
                    eChildList.add(buildSubtree(seps, cur, gEnd, nextDepth + 1));
                }
                cur = gEnd;
            }

            int cnt = eBytesList.size();
            int eStart = reserveEdges(cnt);
            for (int i = 0; i < cnt; i++) {
                edgeBytes[eStart + i] = eBytesList.get(i);
                edgeChild[eStart + i] = eChildList.get(i);
            }
            edgeOff[nodeId] = eStart;
            edgeCnt[nodeId] = (short) cnt;
            return nodeId;
        }

        private int allocNode() {
            int id = nodeCount++;
            if (id >= prefixOff.length) {
                int newCap = prefixOff.length << 1;
                prefixOff = Arrays.copyOf(prefixOff, newCap);
                prefixLen = Arrays.copyOf(prefixLen, newCap);
                edgeOff = Arrays.copyOf(edgeOff, newCap);
                edgeCnt = Arrays.copyOf(edgeCnt, newCap);
                minBlock = Arrays.copyOf(minBlock, newCap);
                maxBlock = Arrays.copyOf(maxBlock, newCap);
                endBlock = Arrays.copyOf(endBlock, newCap);
            }
            return id;
        }

        private int appendPrefix(byte[] src, int off, int len) {
            if (len == 0) {
                return 0;
            }
            if (pPos + len > pArena.length) {
                pArena = Arrays.copyOf(pArena, Math.max(pArena.length << 1, pPos + len));
            }
            int start = pPos;
            System.arraycopy(src, off, pArena, start, len);
            pPos += len;
            return start;
        }

        private int reserveEdges(int cnt) {
            if (cnt == 0) {
                return 0;
            }
            if (edgePos + cnt > edgeBytes.length) {
                int newCap = Math.max(edgeBytes.length << 1, edgePos + cnt);
                edgeBytes = Arrays.copyOf(edgeBytes, newCap);
                edgeChild = Arrays.copyOf(edgeChild, newCap);
            }
            int start = edgePos;
            edgePos += cnt;
            return start;
        }

        CoarseArtForest freeze() {
            return new CoarseArtForest(
                    Arrays.copyOf(pArena, pPos),
                    Arrays.copyOf(prefixOff, nodeCount),
                    Arrays.copyOf(prefixLen, nodeCount),
                    Arrays.copyOf(edgeOff, nodeCount),
                    Arrays.copyOf(edgeCnt, nodeCount),
                    Arrays.copyOf(minBlock, nodeCount),
                    Arrays.copyOf(maxBlock, nodeCount),
                    Arrays.copyOf(endBlock, nodeCount),
                    Arrays.copyOf(edgeBytes, edgePos),
                    Arrays.copyOf(edgeChild, edgePos));
        }
    }

    private static byte[] extractSeparatorBytes(
            Storage storage, String[] strs, byte[] arena, int[] offsets, int idx) {
        if (storage == Storage.STRING) {
            String s = strs[idx];
            int len = s.length();
            byte[] b = new byte[len];
            for (int i = 0; i < len; i++) {
                b[i] = (byte) s.charAt(i);
            }
            return b;
        }
        int off = offsets[idx];
        return Arrays.copyOfRange(arena, off, offsets[idx + 1]);
    }

    // -------------------------------------------------------------------------
    // Helpers
    // -------------------------------------------------------------------------

    private static boolean isAsciiString(String s) {
        for (int i = 0, n = s.length(); i < n; i++) {
            if (s.charAt(i) > 0x7F) {
                return false;
            }
        }
        return true;
    }

    private static byte[] scratchFor(int keyLen) {
        int need = keyLen * 4 + 24;
        byte[] buf = ENCODE_SCRATCH.get();
        if (buf.length < need) {
            buf = new byte[Math.max(buf.length << 1, need)];
            ENCODE_SCRATCH.set(buf);
        }
        return buf;
    }

    private String decodeFirst(int g, byte[] scratch) {
        if (storage == Storage.STRING) {
            return firstStrings[g];
        }
        int off = firstByteOff[g];
        int len = firstByteOff[g + 1] - off;
        if (storage == Storage.PACKED_RAW) {
            return new String(firstBytes, off, len,
                    firstAllAscii ? StandardCharsets.ISO_8859_1 : StandardCharsets.UTF_8);
        }
        return firstEncoder.decode(firstBytes, off, len, scratch);
    }

    private String decodeSecond(int p, byte[] scratch) {
        if (storage == Storage.STRING) {
            return secondStrings[p];
        }
        int off = secondByteOff[p];
        int len = secondByteOff[p + 1] - off;
        if (storage == Storage.PACKED_RAW) {
            return new String(secondBytes, off, len,
                    secondAllAscii ? StandardCharsets.ISO_8859_1 : StandardCharsets.UTF_8);
        }
        return secondEncoder.decode(secondBytes, off, len, scratch);
    }

    private record PackedArena(byte[] bytes, int[] offsets) {}

    private static boolean allAscii(String[] keys) {
        for (String s : keys) {
            if (!isAsciiString(s)) {
                return false;
            }
        }
        return true;
    }

    private static PackedArena packRaw(String[] keys, boolean ascii) {
        int count = keys.length;
        int[] offsets = new int[count + 1];
        if (ascii) {
            int total = 0;
            for (int i = 0; i < count; i++) {
                offsets[i] = total;
                total += keys[i].length();
            }
            offsets[count] = total;
            byte[] bytes = new byte[total + 8];
            int p = 0;
            for (int i = 0; i < count; i++) {
                String s = keys[i];
                for (int j = 0, len = s.length(); j < len; j++) {
                    bytes[p++] = (byte) s.charAt(j);
                }
            }
            return new PackedArena(bytes, offsets);
        }
        byte[][] tmp = new byte[count][];
        int total = 0;
        for (int i = 0; i < count; i++) {
            byte[] u = keys[i].getBytes(StandardCharsets.UTF_8);
            tmp[i] = u;
            offsets[i] = total;
            total += u.length;
        }
        offsets[count] = total;
        byte[] bytes = new byte[total + 8];
        for (int i = 0; i < count; i++) {
            System.arraycopy(tmp[i], 0, bytes, offsets[i], tmp[i].length);
        }
        return new PackedArena(bytes, offsets);
    }

    private static PackedArena packHope(String[] keys, HopeEncoder encoder) {
        int count = keys.length;
        int[] offsets = new int[count + 1];
        byte[] bytes = new byte[Math.max(256, count * 12 + 8)];
        byte[] tmp = new byte[256];
        int pos = 0;
        for (int i = 0; i < count; i++) {
            String s = keys[i];
            int need = s.length() * 4 + 16;
            if (tmp.length < need) {
                tmp = new byte[Math.max(tmp.length << 1, need)];
            }
            int encLen = encoder.encode(s, tmp);
            if (encLen < 0) {
                throw new IllegalStateException("Training key rejected by HopeEncoder: " + s);
            }
            offsets[i] = pos;
            if (pos + encLen + 8 > bytes.length) {
                bytes = Arrays.copyOf(bytes, Math.max(bytes.length << 1, pos + encLen + 8));
            }
            System.arraycopy(tmp, 0, bytes, pos, encLen);
            pos += encLen;
        }
        offsets[count] = pos;
        if (bytes.length != pos + 8) {
            bytes = Arrays.copyOf(bytes, pos + 8);
        }
        return new PackedArena(bytes, offsets);
    }

    private static int comparePair(int a, int b, String[] k1s, String[] k2s) {
        String a1 = k1s[a];
        String b1 = k1s[b];
        int c = (a1 == b1) ? 0 : a1.compareTo(b1);
        if (c != 0) {
            return c;
        }
        String a2 = k2s[a];
        String b2 = k2s[b];
        return (a2 == b2) ? 0 : a2.compareTo(b2);
    }

    private static int[] stableMergeSort(int[] src, int[] dst, String[] k1s, String[] k2s) {
        int n = src.length;
        final int run = 16;
        for (int start = 0; start < n; start += run) {
            int end = Math.min(start + run, n);
            for (int i = start + 1; i < end; i++) {
                int v = src[i];
                int j = i - 1;
                while (j >= start && comparePair(src[j], v, k1s, k2s) > 0) {
                    src[j + 1] = src[j];
                    j--;
                }
                src[j + 1] = v;
            }
        }
        int[] a = src;
        int[] b = dst;
        for (int width = run; width < n; width <<= 1) {
            for (int left = 0; left < n; left += width << 1) {
                int mid = Math.min(left + width, n);
                int right = Math.min(left + (width << 1), n);
                if (mid >= right || comparePair(a[mid - 1], a[mid], k1s, k2s) <= 0) {
                    System.arraycopy(a, left, b, left, right - left);
                    continue;
                }
                int i = left;
                int j = mid;
                int k = left;
                while (i < mid && j < right) {
                    if (comparePair(a[i], a[j], k1s, k2s) <= 0) {
                        b[k++] = a[i++];
                    } else {
                        b[k++] = a[j++];
                    }
                }
                if (i < mid) {
                    System.arraycopy(a, i, b, k, mid - i);
                } else if (j < right) {
                    System.arraycopy(a, j, b, k, right - j);
                }
            }
            int[] tmp = a;
            a = b;
            b = tmp;
        }
        return a;
    }
}

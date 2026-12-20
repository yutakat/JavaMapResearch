package io.github.maps.impl.csr;

import io.github.maps.impl.hope.HopeEncoder;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.util.AbstractMap;
import java.util.AbstractSet;
import java.util.Arrays;
import java.util.Iterator;
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.Set;
import java.util.function.BiConsumer;
import java.util.function.Consumer;

/**
 * Immutable CSR two-level {@code Map<String, Map<String, V>>} accelerated by flat global
 * SwissTable indices (zero per-group hash tables).
 *
 * <p>Preserves CSR's sorted contiguous row layout (keeping {@code 0.48 µs} scans in
 * {@link Storage#STRING} mode and ultra-low memory in {@link Storage#PACKED_RAW} /
 * {@link Storage#HOPE_ALM} modes), while replacing {@code O(log G + log M)} binary search with
 * O(1) 8-way SWAR Swiss probes ({@code ~5.7 B/ent} at exact 87.5% load, zero power-of-2 sawtooth):
 * <ul>
 *   <li>Outer index ({@code byte[] outerCtrl} + {@code int[] outerSlots}): maps {@code k1 -> g}.</li>
 *   <li>Inner index ({@code byte[] innerCtrl} + {@code int[] innerSlots}): single global table
 *       keyed by {@code mix64(g, k2.hashCode()) -> slotIdx} (omitted completely when
 *       {@code maxGroupSize <= 8}, where a 1-cache-line scan over {@code [lo, hi)} is faster and
 *       saves all {@code 5.7 B/ent}).</li>
 *   <li>In {@link Storage#HOPE_ALM} mode, HOPE encoding is triggered lazily only when a Swiss
 *       7-bit control tag matches — so misses return in {@code ~15–25 ns} with ZERO encoding.</li>
 * </ul>
 */
public final class SwissCsrTwoLevelMap<V> extends AbstractMap<String, Map<String, V>> {

    public enum Storage {
        STRING,
        PACKED_RAW,
        HOPE_ALM
    }

    private static final int SMALL_GROUP_THRESHOLD = 8;

    private static final long SWAR_ONES = 0x0101_0101_0101_0101L;
    private static final long SWAR_HIGH = 0x8080_8080_8080_8080L;

    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LONG_BE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.BIG_ENDIAN);

    private static final ThreadLocal<byte[]> ENCODE_SCRATCH =
            ThreadLocal.withInitial(() -> new byte[256]);

    private static final String[] EMPTY_STRINGS = new String[0];
    private static final byte[] EMPTY_BYTES = new byte[8];
    private static final int[] EMPTY_OFFSETS = new int[]{0};
    private static final Object[] EMPTY_VALUES = new Object[0];
    private static final byte[] EMPTY_CTRL = new byte[8];
    private static final int[] EMPTY_SLOTS = new int[8];

    private final Storage storage;
    private final boolean firstAllAscii;
    private final boolean secondAllAscii;
    private final HopeEncoder firstEncoder;
    private final HopeEncoder secondEncoder;

    // CSR payload (STRING mode uses firstStrings/secondStrings; PACKED_RAW & HOPE_ALM use byte arenas)
    private final String[] firstStrings;
    private final String[] secondStrings;
    private final byte[] firstBytes;
    private final int[] firstByteOff;
    private final int[] groupOff;
    private final byte[] secondBytes;
    private final int[] secondByteOff;
    private final Object[] values;

    // Flat global Swiss indices (exact 87.5% load, group-aligned 8-slot buckets)
    private final byte[] outerCtrl;
    private final int[] outerSlots;
    private final int outerNumGroups;

    private final byte[] innerCtrl;   // null if maxGroupSize <= SMALL_GROUP_THRESHOLD
    private final int[] innerSlots;
    private final int innerNumGroups;

    private SwissCsrTwoLevelMap(Storage storage,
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
                                byte[] outerCtrl,
                                int[] outerSlots,
                                int outerNumGroups,
                                byte[] innerCtrl,
                                int[] innerSlots,
                                int innerNumGroups) {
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
        this.outerCtrl = outerCtrl;
        this.outerSlots = outerSlots;
        this.outerNumGroups = outerNumGroups;
        this.innerCtrl = innerCtrl;
        this.innerSlots = innerSlots;
        this.innerNumGroups = innerNumGroups;
    }

    public static <V> SwissCsrTwoLevelMap<V> empty(Storage storage) {
        Objects.requireNonNull(storage, "storage");
        return new SwissCsrTwoLevelMap<>(
                storage, true, true, null, null,
                EMPTY_STRINGS, EMPTY_STRINGS, EMPTY_BYTES, EMPTY_OFFSETS,
                EMPTY_OFFSETS, EMPTY_BYTES, EMPTY_OFFSETS, EMPTY_VALUES,
                EMPTY_CTRL, EMPTY_SLOTS, 1, null, null, 0);
    }

    public static <V> SwissCsrTwoLevelMap<V> fromTriples(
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

        // Build outer Swiss index (always exact <= 87.5% load: (G + 6) / 7 groups of 8 slots)
        int outerNumGroups = Math.max(1, (groupCount + 6) / 7);
        int outerCap = outerNumGroups << 3;
        byte[] outerCtrl = new byte[outerCap];
        int[] outerSlots = new int[outerCap];
        for (int gi = 0; gi < groupCount; gi++) {
            long h = mix64(firstKeys[gi].hashCode());
            insertSwiss(outerCtrl, outerSlots, outerNumGroups, h, gi);
        }

        // Build global inner Swiss index only if any group exceeds SMALL_GROUP_THRESHOLD
        int maxGroupSize = 0;
        for (int gi = 0; gi < groupCount; gi++) {
            int sz = groupOff[gi + 1] - groupOff[gi];
            if (sz > maxGroupSize) {
                maxGroupSize = sz;
            }
        }
        byte[] innerCtrl = null;
        int[] innerSlots = null;
        int innerNumGroups = 0;
        if (maxGroupSize > SMALL_GROUP_THRESHOLD) {
            innerNumGroups = Math.max(1, (entryCount + 6) / 7);
            int innerCap = innerNumGroups << 3;
            innerCtrl = new byte[innerCap];
            innerSlots = new int[innerCap];
            for (int gi = 0; gi < groupCount; gi++) {
                long gMix = ((long) gi) << 32;
                for (int p = groupOff[gi], end = groupOff[gi + 1]; p < end; p++) {
                    long h = mix64(gMix ^ (secondKeys[p].hashCode() & 0xFFFF_FFFFL));
                    insertSwiss(innerCtrl, innerSlots, innerNumGroups, h, p);
                }
            }
        }

        if (storage == Storage.STRING) {
            return new SwissCsrTwoLevelMap<>(
                    Storage.STRING, true, true, null, null,
                    firstKeys, secondKeys, null, null, groupOff, null, null, values,
                    outerCtrl, outerSlots, outerNumGroups, innerCtrl, innerSlots, innerNumGroups);
        }
        if (storage == Storage.PACKED_RAW) {
            boolean fAscii = allAscii(firstKeys);
            boolean sAscii = allAscii(secondKeys);
            PackedArena pf = packRaw(firstKeys, fAscii);
            PackedArena ps = packRaw(secondKeys, sAscii);
            return new SwissCsrTwoLevelMap<>(
                    Storage.PACKED_RAW, fAscii, sAscii, null, null,
                    null, null, pf.bytes, pf.offsets, groupOff, ps.bytes, ps.offsets, values,
                    outerCtrl, outerSlots, outerNumGroups, innerCtrl, innerSlots, innerNumGroups);
        }
        HopeEncoder fEnc = HopeEncoder.train(firstKeys, groupCount, HopeEncoder.Mode.ALM);
        HopeEncoder sEnc = HopeEncoder.train(secondKeys, entryCount, HopeEncoder.Mode.ALM);
        PackedArena pf = packHope(firstKeys, fEnc);
        PackedArena ps = packHope(secondKeys, sEnc);
        return new SwissCsrTwoLevelMap<>(
                Storage.HOPE_ALM, fEnc.isAllFastAscii(), sEnc.isAllFastAscii(), fEnc, sEnc,
                null, null, pf.bytes, pf.offsets, groupOff, ps.bytes, ps.offsets, values,
                outerCtrl, outerSlots, outerNumGroups, innerCtrl, innerSlots, innerNumGroups);
    }

    public Storage storage() {
        return storage;
    }

    public int totalEntryCount() {
        return values.length;
    }

    // -------------------------------------------------------------------------
    // Direct 2-key API (zero view allocation)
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
    // Swiss SWAR Probes (Outer & Global Inner / Small-Group L1 Scan)
    // -------------------------------------------------------------------------

    private int findFirst(String k1) {
        if (storage == Storage.STRING) {
            return probeOuterString(k1);
        }
        if (storage == Storage.PACKED_RAW) {
            return probeOuterRaw(k1);
        }
        return probeOuterHope(k1);
    }

    private int findSecond(int g, int lo, int hi, String k2) {
        if (innerCtrl == null) {
            return scanSmallGroup(lo, hi, k2);
        }
        if (storage == Storage.STRING) {
            return probeInnerString(g, lo, hi, k2);
        }
        if (storage == Storage.PACKED_RAW) {
            return probeInnerRaw(g, lo, hi, k2);
        }
        return probeInnerHope(g, lo, hi, k2);
    }

    private int probeOuterString(String k1) {
        long h = mix64(k1.hashCode());
        int numGroups = this.outerNumGroups;
        int grp = (int) (((h & 0xFFFF_FFFFL) * numGroups) >>> 32);
        long tagMask = ((h >>> 57) | 0x80L) * SWAR_ONES;
        byte[] ctrl = this.outerCtrl;
        int[] slots = this.outerSlots;
        String[] keys = this.firstStrings;
        while (true) {
            int base = grp << 3;
            long word = (long) LONG_LE.get(ctrl, base);
            long x = word ^ tagMask;
            long m = (x - SWAR_ONES) & ~x & SWAR_HIGH;
            while (m != 0L) {
                int lane = Long.numberOfTrailingZeros(m) >>> 3;
                m &= m - 1L;
                int g = slots[base + lane];
                if (keys[g].equals(k1)) {
                    return g;
                }
            }
            if (((word - SWAR_ONES) & ~word & SWAR_HIGH) != 0L) {
                return -1;
            }
            if (++grp == numGroups) {
                grp = 0;
            }
        }
    }

    private int probeOuterRaw(String k1) {
        long h = mix64(k1.hashCode());
        int numGroups = this.outerNumGroups;
        int grp = (int) (((h & 0xFFFF_FFFFL) * numGroups) >>> 32);
        long tagMask = ((h >>> 57) | 0x80L) * SWAR_ONES;
        byte[] ctrl = this.outerCtrl;
        int[] slots = this.outerSlots;
        byte[] arena = this.firstBytes;
        int[] off = this.firstByteOff;
        boolean ascii = this.firstAllAscii;
        byte[] utf8 = ascii ? null : k1.getBytes(StandardCharsets.UTF_8);
        while (true) {
            int base = grp << 3;
            long word = (long) LONG_LE.get(ctrl, base);
            long x = word ^ tagMask;
            long m = (x - SWAR_ONES) & ~x & SWAR_HIGH;
            while (m != 0L) {
                int lane = Long.numberOfTrailingZeros(m) >>> 3;
                m &= m - 1L;
                int g = slots[base + lane];
                int s = off[g];
                int len = off[g + 1] - s;
                if (ascii ? equalsAscii(arena, s, len, k1) : equalsBytes(arena, s, len, utf8, utf8.length)) {
                    return g;
                }
            }
            if (((word - SWAR_ONES) & ~word & SWAR_HIGH) != 0L) {
                return -1;
            }
            if (++grp == numGroups) {
                grp = 0;
            }
        }
    }

    private int probeOuterHope(String k1) {
        long h = mix64(k1.hashCode());
        int numGroups = this.outerNumGroups;
        int grp = (int) (((h & 0xFFFF_FFFFL) * numGroups) >>> 32);
        long tagMask = ((h >>> 57) | 0x80L) * SWAR_ONES;
        byte[] ctrl = this.outerCtrl;
        int[] slots = this.outerSlots;
        byte[] arena = this.firstBytes;
        int[] off = this.firstByteOff;
        byte[] buf = null;
        int encLen = -2; // lazy: -2 = not yet encoded, -1 = out-of-alphabet miss
        while (true) {
            int base = grp << 3;
            long word = (long) LONG_LE.get(ctrl, base);
            long x = word ^ tagMask;
            long m = (x - SWAR_ONES) & ~x & SWAR_HIGH;
            while (m != 0L) {
                int lane = Long.numberOfTrailingZeros(m) >>> 3;
                m &= m - 1L;
                if (encLen == -2) {
                    buf = scratchFor(k1.length());
                    encLen = firstEncoder.encode(k1, buf);
                    if (encLen < 0) {
                        return -1;
                    }
                }
                int g = slots[base + lane];
                int s = off[g];
                if (equalsBytes(arena, s, off[g + 1] - s, buf, encLen)) {
                    return g;
                }
            }
            if (((word - SWAR_ONES) & ~word & SWAR_HIGH) != 0L) {
                return -1;
            }
            if (++grp == numGroups) {
                grp = 0;
            }
        }
    }

    private int probeInnerString(int g, int lo, int hi, String k2) {
        long h = mix64((((long) g) << 32) ^ (k2.hashCode() & 0xFFFF_FFFFL));
        int numGroups = this.innerNumGroups;
        int grp = (int) (((h & 0xFFFF_FFFFL) * numGroups) >>> 32);
        long tagMask = ((h >>> 57) | 0x80L) * SWAR_ONES;
        byte[] ctrl = this.innerCtrl;
        int[] slots = this.innerSlots;
        String[] keys = this.secondStrings;
        while (true) {
            int base = grp << 3;
            long word = (long) LONG_LE.get(ctrl, base);
            long x = word ^ tagMask;
            long m = (x - SWAR_ONES) & ~x & SWAR_HIGH;
            while (m != 0L) {
                int lane = Long.numberOfTrailingZeros(m) >>> 3;
                m &= m - 1L;
                int p = slots[base + lane];
                if (p >= lo && p < hi && keys[p].equals(k2)) {
                    return p;
                }
            }
            if (((word - SWAR_ONES) & ~word & SWAR_HIGH) != 0L) {
                return -1;
            }
            if (++grp == numGroups) {
                grp = 0;
            }
        }
    }

    private int probeInnerRaw(int g, int lo, int hi, String k2) {
        long h = mix64((((long) g) << 32) ^ (k2.hashCode() & 0xFFFF_FFFFL));
        int numGroups = this.innerNumGroups;
        int grp = (int) (((h & 0xFFFF_FFFFL) * numGroups) >>> 32);
        long tagMask = ((h >>> 57) | 0x80L) * SWAR_ONES;
        byte[] ctrl = this.innerCtrl;
        int[] slots = this.innerSlots;
        byte[] arena = this.secondBytes;
        int[] off = this.secondByteOff;
        boolean ascii = this.secondAllAscii;
        byte[] utf8 = ascii ? null : k2.getBytes(StandardCharsets.UTF_8);
        while (true) {
            int base = grp << 3;
            long word = (long) LONG_LE.get(ctrl, base);
            long x = word ^ tagMask;
            long m = (x - SWAR_ONES) & ~x & SWAR_HIGH;
            while (m != 0L) {
                int lane = Long.numberOfTrailingZeros(m) >>> 3;
                m &= m - 1L;
                int p = slots[base + lane];
                if (p >= lo && p < hi) {
                    int s = off[p];
                    int len = off[p + 1] - s;
                    if (ascii ? equalsAscii(arena, s, len, k2) : equalsBytes(arena, s, len, utf8, utf8.length)) {
                        return p;
                    }
                }
            }
            if (((word - SWAR_ONES) & ~word & SWAR_HIGH) != 0L) {
                return -1;
            }
            if (++grp == numGroups) {
                grp = 0;
            }
        }
    }

    private int probeInnerHope(int g, int lo, int hi, String k2) {
        long h = mix64((((long) g) << 32) ^ (k2.hashCode() & 0xFFFF_FFFFL));
        int numGroups = this.innerNumGroups;
        int grp = (int) (((h & 0xFFFF_FFFFL) * numGroups) >>> 32);
        long tagMask = ((h >>> 57) | 0x80L) * SWAR_ONES;
        byte[] ctrl = this.innerCtrl;
        int[] slots = this.innerSlots;
        byte[] arena = this.secondBytes;
        int[] off = this.secondByteOff;
        byte[] buf = null;
        int encLen = -2;
        while (true) {
            int base = grp << 3;
            long word = (long) LONG_LE.get(ctrl, base);
            long x = word ^ tagMask;
            long m = (x - SWAR_ONES) & ~x & SWAR_HIGH;
            while (m != 0L) {
                int lane = Long.numberOfTrailingZeros(m) >>> 3;
                m &= m - 1L;
                int p = slots[base + lane];
                if (p >= lo && p < hi) {
                    if (encLen == -2) {
                        buf = scratchFor(k2.length());
                        encLen = secondEncoder.encode(k2, buf);
                        if (encLen < 0) {
                            return -1;
                        }
                    }
                    int s = off[p];
                    if (equalsBytes(arena, s, off[p + 1] - s, buf, encLen)) {
                        return p;
                    }
                }
            }
            if (((word - SWAR_ONES) & ~word & SWAR_HIGH) != 0L) {
                return -1;
            }
            if (++grp == numGroups) {
                grp = 0;
            }
        }
    }

    private int scanSmallGroup(int lo, int hi, String k2) {
        if (storage == Storage.STRING) {
            String[] sec = this.secondStrings;
            for (int i = lo; i < hi; i++) {
                if (sec[i].equals(k2)) {
                    return i;
                }
            }
            return -1;
        }
        byte[] arena = this.secondBytes;
        int[] off = this.secondByteOff;
        if (storage == Storage.PACKED_RAW) {
            if (secondAllAscii) {
                for (int i = lo; i < hi; i++) {
                    int s = off[i];
                    if (equalsAscii(arena, s, off[i + 1] - s, k2)) {
                        return i;
                    }
                }
                return -1;
            }
            byte[] utf8 = k2.getBytes(StandardCharsets.UTF_8);
            for (int i = lo; i < hi; i++) {
                int s = off[i];
                if (equalsBytes(arena, s, off[i + 1] - s, utf8, utf8.length)) {
                    return i;
                }
            }
            return -1;
        }
        byte[] buf = scratchFor(k2.length());
        int encLen = secondEncoder.encode(k2, buf);
        if (encLen < 0) {
            return -1;
        }
        for (int i = lo; i < hi; i++) {
            int s = off[i];
            if (equalsBytes(arena, s, off[i + 1] - s, buf, encLen)) {
                return i;
            }
        }
        return -1;
    }

    private static boolean equalsAscii(byte[] arena, int off, int len, String key) {
        if (len != key.length()) {
            return false;
        }
        for (int i = 0; i < len; i++) {
            if ((arena[off + i] & 0xFF) != key.charAt(i)) {
                return false;
            }
        }
        return true;
    }

    private static boolean equalsBytes(byte[] arena, int off, int alen, byte[] key, int klen) {
        if (alen != klen) {
            return false;
        }
        if (alen <= 8 && key.length >= 8) {
            if (alen == 0) {
                return true;
            }
            int shift = (8 - alen) << 3;
            long a = ((long) LONG_BE.get(arena, off)) >>> shift;
            long b = ((long) LONG_BE.get(key, 0)) >>> shift;
            return a == b;
        }
        int i = 0;
        while (i + 8 <= alen) {
            if ((long) LONG_BE.get(arena, off + i) != (long) LONG_BE.get(key, i)) {
                return false;
            }
            i += 8;
        }
        if (i < alen) {
            if (key.length >= i + 8) {
                int shift = (8 - (alen - i)) << 3;
                return (((long) LONG_BE.get(arena, off + i)) >>> shift)
                        == (((long) LONG_BE.get(key, i)) >>> shift);
            }
            for (; i < alen; i++) {
                if (arena[off + i] != key[i]) {
                    return false;
                }
            }
        }
        return true;
    }

    private static void insertSwiss(byte[] ctrl, int[] slots, int numGroups, long h, int valueSlot) {
        int grp = (int) (((h & 0xFFFF_FFFFL) * numGroups) >>> 32);
        byte tag = (byte) ((h >>> 57) | 0x80L);
        while (true) {
            int base = grp << 3;
            long word = (long) LONG_LE.get(ctrl, base);
            long empty = (word - SWAR_ONES) & ~word & SWAR_HIGH;
            if (empty != 0L) {
                int lane = Long.numberOfTrailingZeros(empty) >>> 3;
                ctrl[base + lane] = tag;
                slots[base + lane] = valueSlot;
                return;
            }
            if (++grp == numGroups) {
                grp = 0;
            }
        }
    }

    private static long mix64(long z) {
        z = (z ^ (z >>> 30)) * 0xBF58_476D_1CE4_E5B9L;
        z = (z ^ (z >>> 27)) * 0x94D0_49BB_1331_11EBL;
        return z ^ (z >>> 31);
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

    // -------------------------------------------------------------------------
    // Packing & Sorting Helpers
    // -------------------------------------------------------------------------

    private record PackedArena(byte[] bytes, int[] offsets) {}

    private static boolean allAscii(String[] keys) {
        for (String s : keys) {
            for (int i = 0, n = s.length(); i < n; i++) {
                if (s.charAt(i) > 0x7F) {
                    return false;
                }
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

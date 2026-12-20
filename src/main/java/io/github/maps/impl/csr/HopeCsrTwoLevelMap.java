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
 * Key-absorbing, byte-packed / HOPE-compressed immutable CSR two-level
 * {@code Map<String, Map<String, V>>}.
 *
 * <p>Eliminates ALL {@code String} key objects by packing sorted outer and inner keys into flat
 * contiguous byte arenas indexed by {@code int[]} offsets:
 * <ul>
 *   <li>{@code byte[] firstBytes} + {@code int[] firstByteOff} (length {@code G + 1})</li>
 *   <li>{@code int[] groupOff} (length {@code G + 1}): CSR group row boundaries</li>
 *   <li>{@code byte[] secondBytes} + {@code int[] secondByteOff} (length {@code N + 1})</li>
 *   <li>{@code Object[] values} (length {@code N})</li>
 * </ul>
 *
 * <p>Supports three key encodings via {@link Encoding}:
 * <ul>
 *   <li>{@link Encoding#RAW}: packed raw ASCII/UTF-8 bytes (zero codebook, direct charAt binary
 *       search on ASCII, 7 total map+key heap objects).</li>
 *   <li>{@link Encoding#HOPE_SINGLE_CHAR}: per-level Hu-Tucker single-char order-preserving
 *       encoding + AVX2 {@code Arrays.compareUnsigned} binary search.</li>
 *   <li>{@link Encoding#HOPE_ALM}: per-level HOPE ALM multi-char order-preserving encoding +
 *       AVX2 {@code Arrays.compareUnsigned} binary search.</li>
 * </ul>
 */
public final class HopeCsrTwoLevelMap<V> extends AbstractMap<String, Map<String, V>> {

    public enum Encoding {
        RAW,
        HOPE_SINGLE_CHAR,
        HOPE_ALM
    }

    private static final byte[] EMPTY_BYTES = new byte[8];
    private static final int[] EMPTY_OFFSETS = new int[]{0};
    private static final Object[] EMPTY_VALUES = new Object[0];

    private static final VarHandle LONG_BE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.BIG_ENDIAN);

    private static final ThreadLocal<byte[]> ENCODE_SCRATCH =
            ThreadLocal.withInitial(() -> new byte[256]);

    private final Encoding encoding;
    private final boolean firstAllAscii;
    private final boolean secondAllAscii;
    private final HopeEncoder firstEncoder;   // null in RAW mode
    private final HopeEncoder secondEncoder;  // null in RAW mode

    private final byte[] firstBytes;
    private final int[] firstByteOff;         // length G + 1
    private final int[] groupOff;             // length G + 1
    private final byte[] secondBytes;
    private final int[] secondByteOff;        // length N + 1
    private final Object[] values;            // length N

    private HopeCsrTwoLevelMap(Encoding encoding,
                               boolean firstAllAscii,
                               boolean secondAllAscii,
                               HopeEncoder firstEncoder,
                               HopeEncoder secondEncoder,
                               byte[] firstBytes,
                               int[] firstByteOff,
                               int[] groupOff,
                               byte[] secondBytes,
                               int[] secondByteOff,
                               Object[] values) {
        this.encoding = encoding;
        this.firstAllAscii = firstAllAscii;
        this.secondAllAscii = secondAllAscii;
        this.firstEncoder = firstEncoder;
        this.secondEncoder = secondEncoder;
        this.firstBytes = firstBytes;
        this.firstByteOff = firstByteOff;
        this.groupOff = groupOff;
        this.secondBytes = secondBytes;
        this.secondByteOff = secondByteOff;
        this.values = values;
    }

    public static <V> HopeCsrTwoLevelMap<V> empty(Encoding encoding) {
        Objects.requireNonNull(encoding, "encoding");
        return new HopeCsrTwoLevelMap<>(
                encoding, true, true, null, null,
                EMPTY_BYTES, EMPTY_OFFSETS, EMPTY_OFFSETS, EMPTY_BYTES, EMPTY_OFFSETS, EMPTY_VALUES);
    }

    /**
     * Builds an immutable packed / HOPE-compressed CSR two-level map from unsorted
     * {@code (k1, k2, value)} triples. Duplicates follow last-write-wins semantics.
     */
    public static <V> HopeCsrTwoLevelMap<V> fromTriples(
            String[] k1s, String[] k2s, V[] vals, Encoding encoding) {
        Objects.requireNonNull(k1s, "k1s");
        Objects.requireNonNull(k2s, "k2s");
        Objects.requireNonNull(vals, "vals");
        Objects.requireNonNull(encoding, "encoding");
        int n = k1s.length;
        if (k2s.length != n || vals.length != n) {
            throw new IllegalArgumentException("Mismatched triple array lengths");
        }
        if (n == 0) {
            return empty(encoding);
        }
        for (int i = 0; i < n; i++) {
            if (k1s[i] == null || k2s[i] == null) {
                throw new NullPointerException("Null key at index " + i);
            }
        }

        // Stable primitive-index merge sort so duplicates stay in insertion order (last-write-wins)
        int[] order = new int[n];
        for (int i = 0; i < n; i++) {
            order[i] = i;
        }
        int[] aux = new int[n];
        order = stableMergeSort(order, aux, k1s, k2s);

        // Pass 1: count distinct outer groups G and distinct (k1, k2) entries M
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

        // Pass 2: materialize deduplicated sorted String slices (dropped immediately after packing)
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

        if (encoding == Encoding.RAW) {
            boolean fAscii = allAscii(firstKeys);
            boolean sAscii = allAscii(secondKeys);
            PackedArena packedFirst = packRaw(firstKeys, fAscii);
            PackedArena packedSecond = packRaw(secondKeys, sAscii);
            return new HopeCsrTwoLevelMap<>(
                    Encoding.RAW, fAscii, sAscii, null, null,
                    packedFirst.bytes, packedFirst.offsets, groupOff,
                    packedSecond.bytes, packedSecond.offsets, values);
        }

        HopeEncoder.Mode hopeMode = (encoding == Encoding.HOPE_SINGLE_CHAR)
                ? HopeEncoder.Mode.SINGLE_CHAR
                : HopeEncoder.Mode.ALM;
        HopeEncoder firstEnc = HopeEncoder.train(firstKeys, groupCount, hopeMode);
        HopeEncoder secondEnc = HopeEncoder.train(secondKeys, entryCount, hopeMode);

        PackedArena packedFirst = packHope(firstKeys, firstEnc);
        PackedArena packedSecond = packHope(secondKeys, secondEnc);
        return new HopeCsrTwoLevelMap<>(
                encoding, firstEnc.isAllFastAscii(), secondEnc.isAllFastAscii(),
                firstEnc, secondEnc,
                packedFirst.bytes, packedFirst.offsets, groupOff,
                packedSecond.bytes, packedSecond.offsets, values);
    }

    public Encoding encoding() {
        return encoding;
    }

    public int groupCount() {
        return groupOff.length - 1;
    }

    public int totalEntryCount() {
        return values.length;
    }

    public int firstBytesLength() {
        return firstByteOff[firstByteOff.length - 1];
    }

    public int secondBytesLength() {
        return secondByteOff[secondByteOff.length - 1];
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
        int pos = findSecond(groupOff[g], groupOff[g + 1], k2);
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
        return findSecond(groupOff[g], groupOff[g + 1], k2) >= 0;
    }

    /**
     * Iterates all {@code (k2, value)} entries in group {@code k1} in sorted {@code k2} order,
     * decoding each {@code k2} lazily from {@code secondBytes}.
     */
    @SuppressWarnings("unchecked")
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

    /**
     * Zero-allocation scan over all values in group {@code k1} (no {@code String} decoding).
     */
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
        byte[] sb = this.secondBytes;
        int[] sOff = this.secondByteOff;
        Object[] vals = this.values;
        if (encoding == Encoding.RAW) {
            if (secondAllAscii) {
                for (int i = lo; i < hi; i++) {
                    int off = sOff[i];
                    action.accept(
                            new String(sb, off, sOff[i + 1] - off, StandardCharsets.ISO_8859_1),
                            (V) vals[i]);
                }
            } else {
                for (int i = lo; i < hi; i++) {
                    int off = sOff[i];
                    action.accept(
                            new String(sb, off, sOff[i + 1] - off, StandardCharsets.UTF_8),
                            (V) vals[i]);
                }
            }
        } else {
            HopeEncoder enc = this.secondEncoder;
            byte[] scratch = new byte[128];
            for (int i = lo; i < hi; i++) {
                int off = sOff[i];
                String k2 = enc.decode(sb, off, sOff[i + 1] - off, scratch);
                action.accept(k2, (V) vals[i]);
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
        return new SubMapView(groupOff[g], groupOff[g + 1]);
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
                    private final byte[] scratch = new byte[128];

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
                        String k1 = decodeFirst(g, scratch);
                        return new SimpleImmutableEntry<>(
                                k1, new SubMapView(groupOff[g], groupOff[g + 1]));
                    }
                };
            }
        };
    }

    // -------------------------------------------------------------------------
    // Immutable SubMapView (24 B; scalar-replaced to 0 B/op by HotSpot C2)
    // -------------------------------------------------------------------------

    private final class SubMapView extends AbstractMap<String, V> {
        private final int lo;
        private final int hi;

        SubMapView(int lo, int hi) {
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
            return key instanceof String s && findSecond(lo, hi, s) >= 0;
        }

        @Override
        @SuppressWarnings("unchecked")
        public V get(Object key) {
            if (!(key instanceof String s)) {
                return null;
            }
            int pos = findSecond(lo, hi, s);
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
                        private final byte[] scratch = new byte[128];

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
    // Zero-allocation Binary Search (RAW ASCII / RAW UTF-8 / HOPE Unsigned)
    // -------------------------------------------------------------------------

    private int findFirst(String k1) {
        int count = groupOff.length - 1;
        if (encoding == Encoding.RAW) {
            if (firstAllAscii) {
                return findRawAscii(firstBytes, firstByteOff, 0, count, k1);
            }
            return findRawUtf8(firstBytes, firstByteOff, 0, count, k1);
        }
        return findHope(firstEncoder, firstBytes, firstByteOff, 0, count, k1);
    }

    private int findSecond(int fromIdx, int toIdx, String k2) {
        if (encoding == Encoding.RAW) {
            if (secondAllAscii) {
                return findRawAscii(secondBytes, secondByteOff, fromIdx, toIdx, k2);
            }
            return findRawUtf8(secondBytes, secondByteOff, fromIdx, toIdx, k2);
        }
        return findHope(secondEncoder, secondBytes, secondByteOff, fromIdx, toIdx, k2);
    }

    private static int findRawAscii(byte[] arena, int[] offsets, int fromIdx, int toIdx, String key) {
        int klen = key.length();
        byte[] buf = scratchFor(klen);
        for (int i = 0; i < klen; i++) {
            char c = key.charAt(i);
            if (c > 0x7F) {
                return findRawUtf8(arena, offsets, fromIdx, toIdx, key);
            }
            buf[i] = (byte) c;
        }
        return binarySearchSwar(arena, offsets, fromIdx, toIdx, buf, klen);
    }

    private static int findRawUtf8(byte[] arena, int[] offsets, int fromIdx, int toIdx, String key) {
        byte[] utf8 = key.getBytes(StandardCharsets.UTF_8);
        int klen = utf8.length;
        byte[] buf = scratchFor(klen);
        System.arraycopy(utf8, 0, buf, 0, klen);
        return binarySearchSwar(arena, offsets, fromIdx, toIdx, buf, klen);
    }

    private static int findHope(HopeEncoder enc, byte[] arena, int[] offsets,
                                int fromIdx, int toIdx, String key) {
        byte[] buf = scratchFor(key.length());
        int encLen = enc.encode(key, buf);
        if (encLen < 0) {
            return -1;
        }
        return binarySearchSwar(arena, offsets, fromIdx, toIdx, buf, encLen);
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

    /**
     * 64-bit big-endian SWAR binary search. Hoists the first 8 bytes of {@code key} into a register
     * (fast path for 1..8 byte HOPE keys avoids loops completely; >8 byte keys compare 8 bytes per
     * iteration). Both {@code arena} and {@code key} carry at least 8 trailing padding bytes.
     */
    private static int binarySearchSwar(
            byte[] arena, int[] offsets, int fromIdx, int toIdx, byte[] key, int keyLen) {
        if (keyLen <= 8) {
            if (keyLen == 0) {
                return (fromIdx < toIdx && offsets[fromIdx] == offsets[fromIdx + 1]) ? fromIdx : -(fromIdx + 1);
            }
            int kShift = (8 - keyLen) << 3;
            long kWord = ((long) LONG_BE.get(key, 0)) >>> kShift;
            int lo = fromIdx;
            int hi = toIdx - 1;
            while (lo <= hi) {
                int mid = (lo + hi) >>> 1;
                int off = offsets[mid];
                int alen = offsets[mid + 1] - off;
                int cmp;
                if (alen >= keyLen) {
                    long aWord = ((long) LONG_BE.get(arena, off)) >>> kShift;
                    cmp = (aWord != kWord) ? Long.compareUnsigned(aWord, kWord) : (alen - keyLen);
                } else if (alen == 0) {
                    cmp = -1;
                } else {
                    int shift = (8 - alen) << 3;
                    long aWord = ((long) LONG_BE.get(arena, off)) >>> shift;
                    long bWord = ((long) LONG_BE.get(key, 0)) >>> shift;
                    cmp = (aWord != bWord) ? Long.compareUnsigned(aWord, bWord) : -1;
                }
                if (cmp < 0) {
                    lo = mid + 1;
                } else if (cmp > 0) {
                    hi = mid - 1;
                } else {
                    return mid;
                }
            }
            return -(lo + 1);
        }

        // General > 8 byte keys: hoist first 8 bytes in a register, then 8-byte SWAR chunks
        long kWord0 = (long) LONG_BE.get(key, 0);
        int lo = fromIdx;
        int hi = toIdx - 1;
        while (lo <= hi) {
            int mid = (lo + hi) >>> 1;
            int off = offsets[mid];
            int alen = offsets[mid + 1] - off;
            int cmp = compareSwarLong(arena, off, alen, key, keyLen, kWord0);
            if (cmp < 0) {
                lo = mid + 1;
            } else if (cmp > 0) {
                hi = mid - 1;
            } else {
                return mid;
            }
        }
        return -(lo + 1);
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

    private String decodeFirst(int g, byte[] scratch) {
        int off = firstByteOff[g];
        int len = firstByteOff[g + 1] - off;
        if (encoding == Encoding.RAW) {
            return new String(firstBytes, off, len,
                    firstAllAscii ? StandardCharsets.ISO_8859_1 : StandardCharsets.UTF_8);
        }
        return firstEncoder.decode(firstBytes, off, len, scratch);
    }

    private String decodeSecond(int p, byte[] scratch) {
        int off = secondByteOff[p];
        int len = secondByteOff[p + 1] - off;
        if (encoding == Encoding.RAW) {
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
        // Estimate initial buffer conservatively (~12 B/key) and grow if needed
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

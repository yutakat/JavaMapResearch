package io.github.maps.impl.openaddr;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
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
 * **Optimized Funnel Hashing** implementation of {@link java.util.Map} from Farach-Colton, Krapivin,
 * and Kuszmaul (arXiv:2501.02305, Section 3 — *"Optimal Bounds for Open Addressing Without Reordering"*),
 * backed by the machine-checked Lean 4 proofs in {@code formal/openaddr/}.
 *
 * <p>Key optimizations over the {@code β = 8} baseline:
 * <ul>
 *   <li>**{@code β = 16} (2&times;64-bit SWAR in a single cache line)**: 16 contiguous control bytes
 *       fit in 16 B (1/4 of a 64 B cache line) and are scanned in parallel with two 64-bit
 *       {@link VarHandle} loads ({@code word0, word1}), slashing bucket-overflow probability at 90% load
 *       from {@code 0.90^8 = 43%} down to {@code 0.90^16 = 18.5%}!</li>
 *   <li>**Shallower 3/4-shrinking funnel** (~6–9 levels instead of 16, Level 0 holds ~35% of buckets)
 *       with Lemire's division-free fast range reduction ({@code fastRange32_lt}) and power-of-2
 *       special overflow array {@code A_α} ({@code oddStride_bijective}).</li>
 *   <li>**Zero-tombstone fast path** in {@link #put}: skips the tombstone SWAR mask entirely whenever
 *       {@code size == occupiedAndTombstones} (e.g., during construction and read-heavy workloads).</li>
 *   <li>Preserves **strict No-Reordering** ({@code funnel_insert_noReordering}) and **immediate
 *       {@code EMPTY} early-exit** ({@code funnel_lookup_eq_flatLookup}) at ~90% load (~10.0 B/entry).</li>
 * </ul>
 */
public final class FunnelHashMap<K, V> extends AbstractMap<K, V> {

    private static final int BETA = 16;
    private static final int BETA_SHIFT = 4;
    private static final byte CTRL_EMPTY = 0;
    private static final byte CTRL_TOMBSTONE = 1;
    public static final double DEFAULT_TARGET_LOAD = 0.90;
    public static final double DEFAULT_LEVEL0_SHARE = 0.375;
    public static final int DEFAULT_MAX_FUNNEL_LEVELS = 10;

    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private final double targetLoadFactor;
    private final double rehashLoadFactor;
    private final double level0Share;
    private final int maxFunnelLevels;

    /** Flat interleaved key/value storage: kv[2*s] = key, kv[2*s+1] = val. */
    private Object[] kv;
    /** 1-byte SWAR control tags per slot (0=EMPTY, 1=TOMBSTONE, 2..255=H2 tag). */
    private byte[] ctrl;
    private int[] levelOffsets;
    private int[] bucketCounts;
    private int bucketCount0; // cached bucketCounts[0] for zero-indirection Level-0 fast path
    private int specialOffset;
    private int specialMask;
    private int totalCap;
    private int maxLoad;
    private int specialMaxLoad;
    private int size;
    private int occupiedAndTombstones;
    private int specialUsed;

    public FunnelHashMap() {
        this(0, DEFAULT_TARGET_LOAD, DEFAULT_LEVEL0_SHARE, DEFAULT_MAX_FUNNEL_LEVELS);
    }

    public FunnelHashMap(int expectedSize) {
        this(expectedSize, DEFAULT_TARGET_LOAD, DEFAULT_LEVEL0_SHARE, DEFAULT_MAX_FUNNEL_LEVELS);
    }

    /**
     * Creates a {@code FunnelHashMap} with a custom {@code targetLoadFactor} in {@code [0.25, 0.95]}.
     * Automatically widens Level 0 and shrinks the maximum funnel depth to match {@code δ = 1 - load}.
     */
    public FunnelHashMap(int expectedSize, double targetLoadFactor) {
        this(expectedSize,
                targetLoadFactor,
                deriveLevel0Share(targetLoadFactor),
                deriveMaxFunnelLevels(targetLoadFactor));
    }

    /**
     * Full-control constructor for tuning fill factor, Level-0 bucket share, and maximum funnel levels.
     */
    public FunnelHashMap(int expectedSize, double targetLoadFactor, double level0Share, int maxFunnelLevels) {
        if (!Double.isFinite(targetLoadFactor) || targetLoadFactor < 0.25 || targetLoadFactor > 0.95) {
            throw new IllegalArgumentException(
                    "targetLoadFactor must be in [0.25, 0.95], got " + targetLoadFactor);
        }
        if (!Double.isFinite(level0Share) || level0Share <= 0.10 || level0Share > 0.95) {
            throw new IllegalArgumentException(
                    "level0Share must be in (0.10, 0.95], got " + level0Share);
        }
        if (maxFunnelLevels < 1 || maxFunnelLevels > 16) {
            throw new IllegalArgumentException(
                    "maxFunnelLevels must be in [1, 16], got " + maxFunnelLevels);
        }
        this.targetLoadFactor = targetLoadFactor;
        this.rehashLoadFactor = Math.min(0.96, targetLoadFactor + 0.01);
        this.level0Share = level0Share;
        this.maxFunnelLevels = maxFunnelLevels;
        if (expectedSize <= 0) {
            initLayout(32);
        } else {
            int minCap = Math.max(32, (int) Math.ceil(expectedSize / targetLoadFactor) + BETA);
            initLayout(minCap);
        }
    }

    private static double deriveLevel0Share(double targetLoadFactor) {
        if (targetLoadFactor >= 0.88) {
            return DEFAULT_LEVEL0_SHARE;
        }
        double delta = 1.0 - targetLoadFactor;
        return Math.min(0.85, Math.max(DEFAULT_LEVEL0_SHARE, 0.25 + 1.8 * delta));
    }

    private static int deriveMaxFunnelLevels(double targetLoadFactor) {
        if (targetLoadFactor >= 0.88) {
            return DEFAULT_MAX_FUNNEL_LEVELS;
        }
        double delta = Math.max(0.05, 1.0 - targetLoadFactor);
        return Math.max(3, Math.min(DEFAULT_MAX_FUNNEL_LEVELS,
                (int) Math.ceil(2.0 * Math.log(1.0 / delta) / Math.log(2.0))));
    }

    public static <K, V> FunnelHashMap<K, V> fromArrays(K[] keys, V[] values) {
        return fromArrays(keys, values, DEFAULT_TARGET_LOAD);
    }

    public static <K, V> FunnelHashMap<K, V> fromArrays(K[] keys, V[] values, double targetLoadFactor) {
        if (keys.length != values.length) {
            throw new IllegalArgumentException("keys and values length mismatch");
        }
        FunnelHashMap<K, V> map = new FunnelHashMap<>(keys.length, targetLoadFactor);
        for (int i = 0; i < keys.length; i++) {
            map.put(keys[i], values[i]);
        }
        return map;
    }

    public static <K, V> FunnelHashMap<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
        return fromEntryArray(entries, DEFAULT_TARGET_LOAD);
    }

    public static <K, V> FunnelHashMap<K, V> fromEntryArray(Map.Entry<K, V>[] entries, double targetLoadFactor) {
        FunnelHashMap<K, V> map = new FunnelHashMap<>(entries.length, targetLoadFactor);
        for (Map.Entry<K, V> e : entries) {
            map.put(e.getKey(), e.getValue());
        }
        return map;
    }

    /**
     * Constructs a shallow {@code β = 16} Funnel layout: up to {@code maxFunnelLevels} geometrically
     * shrinking levels of 16-slot buckets plus a power-of-2 special overflow array {@code A_α}.
     */
    private void initLayout(int minCap) {
        int cap = Math.max(32, (minCap + 15) & ~15);
        int spDivisor = (targetLoadFactor >= 0.88) ? 12 : 20;
        int spTarget = Math.max(16, cap / spDivisor);
        int spCap = Integer.highestOneBit(spTarget - 1) << 1;
        if (spCap >= cap - BETA) {
            spCap = Math.max(16, Integer.highestOneBit(cap >>> 1));
        }

        int mainSlots = Math.max(BETA, ((cap - spCap) & ~15));
        int mainBuckets = mainSlots >>> BETA_SHIFT;

        int maxLvls = this.maxFunnelLevels;
        int[] tmpBuckets = new int[maxLvls];
        int alpha = 0;
        int rem = mainBuckets;
        int cur = (targetLoadFactor >= 0.88 && level0Share == DEFAULT_LEVEL0_SHARE)
                ? Math.max(1, (mainBuckets * 3 + 7) >>> 3)
                : Math.max(1, Math.min(mainBuckets, (int) Math.round(mainBuckets * level0Share)));
        int shrinkNum = (level0Share >= 0.55) ? 1 : 3;
        int shrinkShift = (level0Share >= 0.55) ? 1 : 2; // 1/2 shrink when L0 is wide, 3/4 when narrow
        while (rem > 0) {
            if (alpha == maxLvls - 1 || rem <= cur || cur <= 1) {
                tmpBuckets[alpha++] = rem;
                rem = 0;
            } else {
                tmpBuckets[alpha++] = cur;
                rem -= cur;
                cur = Math.max(1, (cur * shrinkNum) >>> shrinkShift);
            }
        }

        int[] offs = new int[alpha];
        int[] bcs = new int[alpha];
        int slotSum = 0;
        for (int i = 0; i < alpha; i++) {
            offs[i] = slotSum;
            bcs[i] = tmpBuckets[i];
            slotSum += tmpBuckets[i] << BETA_SHIFT;
        }

        this.levelOffsets = offs;
        this.bucketCounts = bcs;
        this.bucketCount0 = bcs[0];
        this.specialOffset = slotSum;
        this.specialMask = spCap - 1;
        this.totalCap = slotSum + spCap;
        this.maxLoad = Math.max(1, (int) (this.totalCap * this.rehashLoadFactor));
        this.specialMaxLoad = Math.max(1, (spCap * 3) >>> 2);
        this.kv = new Object[this.totalCap << 1];
        this.ctrl = new byte[this.totalCap];
        this.size = 0;
        this.occupiedAndTombstones = 0;
        this.specialUsed = 0;
    }

    /** Lemire's division-free fast range reduction (verified by {@code fastRange32_lt}). */
    private static int fastRange32(int hash, int bound) {
        return (int) ((Integer.toUnsignedLong(hash) * bound) >>> 32);
    }

    @Override
    public int size() {
        return size;
    }

    @Override
    public boolean isEmpty() {
        return size == 0;
    }

    public int capacity() {
        return totalCap;
    }

    public int numFunnelLevels() {
        return bucketCounts.length;
    }

    public double targetLoadFactor() {
        return targetLoadFactor;
    }

    public double level0Share() {
        return level0Share;
    }

    public int maxFunnelLevels() {
        return maxFunnelLevels;
    }

    public int specialUsed() {
        return specialUsed;
    }

    /** Non-sentinel 1-byte H2 fingerprint in {@code [2, 255]} (0=EMPTY, 1=TOMBSTONE). */
    private static byte h2Tag(long h64) {
        int t = (int) (h64 >>> 56);
        if (t < 2) {
            t += 2;
        }
        return (byte) t;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V get(Object key) {
        if (size == 0 || key == null) {
            return null;
        }
        long h64 = ElasticHashMap.mix64(key.hashCode());
        int hA = (int) h64;
        byte tag = h2Tag(h64);
        long bcast = (tag & 0xFFL) * 0x0101_0101_0101_0101L;

        // C2-inlinable Level-0 fast path (offs[0] == 0, zero levelOffsets/bucketCounts loads)
        byte[] ct = this.ctrl;
        int base = fastRange32(hA, this.bucketCount0) << BETA_SHIFT;
        long w0 = (long) LONG_LE.get(ct, base);
        long w1 = (long) LONG_LE.get(ct, base + 8);
        long x0 = w0 ^ bcast;
        long x1 = w1 ^ bcast;
        long eq0 = ~(((x0 & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | x0)
                & 0x8080_8080_8080_8080L;
        long eq1 = ~(((x1 & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | x1)
                & 0x8080_8080_8080_8080L;
        if ((eq0 | eq1) != 0L) {
            Object[] tab = this.kv;
            while (eq0 != 0L) {
                int slot = base + (Long.numberOfTrailingZeros(eq0) >>> 3);
                Object k = tab[slot << 1];
                if (k == key || key.equals(k)) {
                    return (V) tab[(slot << 1) | 1];
                }
                eq0 &= eq0 - 1L;
            }
            while (eq1 != 0L) {
                int slot = base + 8 + (Long.numberOfTrailingZeros(eq1) >>> 3);
                Object k = tab[slot << 1];
                if (k == key || key.equals(k)) {
                    return (V) tab[(slot << 1) | 1];
                }
                eq1 &= eq1 - 1L;
            }
        }
        long em0 = ~(((w0 & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | w0);
        long em1 = ~(((w1 & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | w1);
        if (((em0 | em1) & 0x8080_8080_8080_8080L) != 0L) {
            return null;
        }
        return getSlow(key, h64, hA, tag, bcast);
    }

    @SuppressWarnings("unchecked")
    private V getSlow(Object key, long h64, int hA, byte tag, long bcast) {
        byte[] ct = this.ctrl;
        Object[] tab = this.kv;
        int[] offs = this.levelOffsets;
        int[] bcs = this.bucketCounts;
        int alpha = bcs.length;

        for (int lvl = 1; lvl < alpha; lvl++) {
            int lh = hA ^ (lvl * 0x9E3779B9);
            int bucket = fastRange32(lh, bcs[lvl]);
            int base = offs[lvl] + (bucket << BETA_SHIFT);

            long w0 = (long) LONG_LE.get(ct, base);
            long w1 = (long) LONG_LE.get(ct, base + 8);
            long x0 = w0 ^ bcast;
            long x1 = w1 ^ bcast;
            long eq0 = ~(((x0 & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | x0)
                    & 0x8080_8080_8080_8080L;
            long eq1 = ~(((x1 & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | x1)
                    & 0x8080_8080_8080_8080L;
            if ((eq0 | eq1) != 0L) {
                while (eq0 != 0L) {
                    int slot = base + (Long.numberOfTrailingZeros(eq0) >>> 3);
                    Object k = tab[slot << 1];
                    if (k == key || key.equals(k)) {
                        return (V) tab[(slot << 1) | 1];
                    }
                    eq0 &= eq0 - 1L;
                }
                while (eq1 != 0L) {
                    int slot = base + 8 + (Long.numberOfTrailingZeros(eq1) >>> 3);
                    Object k = tab[slot << 1];
                    if (k == key || key.equals(k)) {
                        return (V) tab[(slot << 1) | 1];
                    }
                    eq1 &= eq1 - 1L;
                }
            }
            long em0 = ~(((w0 & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | w0);
            long em1 = ~(((w1 & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | w1);
            if (((em0 | em1) & 0x8080_8080_8080_8080L) != 0L) {
                return null;
            }
        }

        // Special overflow array A_α (power-of-2 odd-stride double hashing)
        int spOff = this.specialOffset;
        int spMask = this.specialMask;
        int hB = (int) (h64 >>> 32);
        int pos = (hA ^ hB) & spMask;
        int step = ((hB * 0x85EBCA6B) | 1) & spMask;
        for (int p = 0; p <= spMask; p++) {
            int slot = spOff + pos;
            byte c = ct[slot];
            if (c == CTRL_EMPTY) {
                return null;
            }
            if (c == tag) {
                Object k = tab[slot << 1];
                if (k == key || key.equals(k)) {
                    return (V) tab[(slot << 1) | 1];
                }
            }
            pos = (pos + step) & spMask;
        }
        return null;
    }

    @Override
    public boolean containsKey(Object key) {
        if (size == 0 || key == null) {
            return false;
        }
        return findSlot(key, ElasticHashMap.mix64(key.hashCode())) >= 0;
    }

    private int findSlot(Object key, long h64) {
        int hA = (int) h64;
        byte tag = h2Tag(h64);
        long bcast = (tag & 0xFFL) * 0x0101_0101_0101_0101L;

        byte[] ct = this.ctrl;
        Object[] tab = this.kv;
        int[] offs = this.levelOffsets;
        int[] bcs = this.bucketCounts;
        int alpha = bcs.length;

        for (int lvl = 0; lvl < alpha; lvl++) {
            int lh = hA ^ (lvl * 0x9E3779B9);
            int bucket = fastRange32(lh, bcs[lvl]);
            int base = offs[lvl] + (bucket << BETA_SHIFT);

            long w0 = (long) LONG_LE.get(ct, base);
            long w1 = (long) LONG_LE.get(ct, base + 8);
            long x0 = w0 ^ bcast;
            long x1 = w1 ^ bcast;
            long eq0 = ~(((x0 & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | x0)
                    & 0x8080_8080_8080_8080L;
            long eq1 = ~(((x1 & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | x1)
                    & 0x8080_8080_8080_8080L;
            if ((eq0 | eq1) != 0L) {
                while (eq0 != 0L) {
                    int slot = base + (Long.numberOfTrailingZeros(eq0) >>> 3);
                    Object k = tab[slot << 1];
                    if (k == key || key.equals(k)) {
                        return slot;
                    }
                    eq0 &= eq0 - 1L;
                }
                while (eq1 != 0L) {
                    int slot = base + 8 + (Long.numberOfTrailingZeros(eq1) >>> 3);
                    Object k = tab[slot << 1];
                    if (k == key || key.equals(k)) {
                        return slot;
                    }
                    eq1 &= eq1 - 1L;
                }
            }
            long em0 = ~(((w0 & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | w0);
            long em1 = ~(((w1 & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | w1);
            if (((em0 | em1) & 0x8080_8080_8080_8080L) != 0L) {
                return -1;
            }
        }

        int spOff = this.specialOffset;
        int spMask = this.specialMask;
        int hB = (int) (h64 >>> 32);
        int pos = (hA ^ hB) & spMask;
        int step = ((hB * 0x85EBCA6B) | 1) & spMask;
        for (int p = 0; p <= spMask; p++) {
            int slot = spOff + pos;
            byte c = ct[slot];
            if (c == CTRL_EMPTY) {
                return -1;
            }
            if (c == tag) {
                Object k = tab[slot << 1];
                if (k == key || key.equals(k)) {
                    return slot;
                }
            }
            pos = (pos + step) & spMask;
        }
        return -1;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V put(K key, V value) {
        Objects.requireNonNull(key, "FunnelHashMap does not support null keys");
        long h64 = ElasticHashMap.mix64(key.hashCode());
        int hA = (int) h64;
        byte tag = h2Tag(h64);
        long bcast = (tag & 0xFFL) * 0x0101_0101_0101_0101L;

        byte[] ct = this.ctrl;
        Object[] tab = this.kv;
        int[] offs = this.levelOffsets;
        int[] bcs = this.bucketCounts;
        int alpha = bcs.length;
        boolean hasTombstones = (occupiedAndTombstones != size);

        int firstTomb = -1;
        int insertSlot = -1;
        boolean inSpecial = false;

        for (int lvl = 0; lvl < alpha; lvl++) {
            int lh = hA ^ (lvl * 0x9E3779B9);
            int bucket = fastRange32(lh, bcs[lvl]);
            int base = offs[lvl] + (bucket << BETA_SHIFT);

            long w0 = (long) LONG_LE.get(ct, base);
            long w1 = (long) LONG_LE.get(ct, base + 8);
            long x0 = w0 ^ bcast;
            long x1 = w1 ^ bcast;
            long eq0 = ~(((x0 & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | x0)
                    & 0x8080_8080_8080_8080L;
            long eq1 = ~(((x1 & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | x1)
                    & 0x8080_8080_8080_8080L;
            if ((eq0 | eq1) != 0L) {
                while (eq0 != 0L) {
                    int slot = base + (Long.numberOfTrailingZeros(eq0) >>> 3);
                    Object k = tab[slot << 1];
                    if (k == key || key.equals(k)) {
                        int vi = (slot << 1) | 1;
                        V old = (V) tab[vi];
                        tab[vi] = value;
                        return old;
                    }
                    eq0 &= eq0 - 1L;
                }
                while (eq1 != 0L) {
                    int slot = base + 8 + (Long.numberOfTrailingZeros(eq1) >>> 3);
                    Object k = tab[slot << 1];
                    if (k == key || key.equals(k)) {
                        int vi = (slot << 1) | 1;
                        V old = (V) tab[vi];
                        tab[vi] = value;
                        return old;
                    }
                    eq1 &= eq1 - 1L;
                }
            }
            if (hasTombstones && firstTomb < 0) {
                long xt0 = w0 ^ 0x0101_0101_0101_0101L;
                long t0 = ~(((xt0 & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | xt0)
                        & 0x8080_8080_8080_8080L;
                if (t0 != 0L) {
                    firstTomb = base + (Long.numberOfTrailingZeros(t0) >>> 3);
                } else {
                    long xt1 = w1 ^ 0x0101_0101_0101_0101L;
                    long t1 = ~(((xt1 & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | xt1)
                            & 0x8080_8080_8080_8080L;
                    if (t1 != 0L) {
                        firstTomb = base + 8 + (Long.numberOfTrailingZeros(t1) >>> 3);
                    }
                }
            }
            long em0 = ~(((w0 & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | w0)
                    & 0x8080_8080_8080_8080L;
            if (em0 != 0L) {
                insertSlot = (firstTomb >= 0) ? firstTomb : (base + (Long.numberOfTrailingZeros(em0) >>> 3));
                break;
            }
            long em1 = ~(((w1 & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | w1)
                    & 0x8080_8080_8080_8080L;
            if (em1 != 0L) {
                insertSlot = (firstTomb >= 0) ? firstTomb : (base + 8 + (Long.numberOfTrailingZeros(em1) >>> 3));
                break;
            }
        }

        if (insertSlot < 0) {
            int spOff = this.specialOffset;
            int spMask = this.specialMask;
            int hB = (int) (h64 >>> 32);
            int pos = (hA ^ hB) & spMask;
            int step = ((hB * 0x85EBCA6B) | 1) & spMask;
            for (int p = 0; p <= spMask; p++) {
                int slot = spOff + pos;
                byte c = ct[slot];
                if (c == CTRL_EMPTY) {
                    insertSlot = (firstTomb >= 0) ? firstTomb : slot;
                    inSpecial = (firstTomb < 0);
                    break;
                }
                if (c == tag) {
                    Object k = tab[slot << 1];
                    if (k == key || key.equals(k)) {
                        int vi = (slot << 1) | 1;
                        V old = (V) tab[vi];
                        tab[vi] = value;
                        return old;
                    }
                } else if (c == CTRL_TOMBSTONE && firstTomb < 0) {
                    firstTomb = slot;
                }
                pos = (pos + step) & spMask;
            }
            if (insertSlot < 0 && firstTomb >= 0) {
                insertSlot = firstTomb;
                inSpecial = (firstTomb >= spOff);
            }
        }

        boolean reusingTomb = (insertSlot >= 0 && ct[insertSlot] == CTRL_TOMBSTONE);
        if (insertSlot < 0
                || (!reusingTomb && occupiedAndTombstones >= maxLoad)
                || (inSpecial && !reusingTomb && specialUsed >= specialMaxLoad)) {
            int tombstones = occupiedAndTombstones - size;
            int nextCap = (tombstones > (totalCap >>> 3)) ? totalCap : (totalCap << 1);
            rehash(nextCap);
            return put(key, value);
        }

        ct[insertSlot] = tag;
        int idx = insertSlot << 1;
        tab[idx] = key;
        tab[idx | 1] = value;
        if (!reusingTomb) {
            occupiedAndTombstones++;
            if (inSpecial) {
                specialUsed++;
            }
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
        int slot = findSlot(key, ElasticHashMap.mix64(key.hashCode()));
        if (slot < 0) {
            return null;
        }
        ctrl[slot] = CTRL_TOMBSTONE;
        int idx = slot << 1;
        V old = (V) kv[idx | 1];
        kv[idx] = null;
        kv[idx | 1] = null;
        size--;
        return old;
    }

    @Override
    public void clear() {
        Arrays.fill(kv, null);
        Arrays.fill(ctrl, CTRL_EMPTY);
        size = 0;
        occupiedAndTombstones = 0;
        specialUsed = 0;
    }

    @SuppressWarnings("unchecked")
    private void rehash(int newMinCap) {
        Object[] oldKv = this.kv;
        byte[] oldCtrl = this.ctrl;
        int oldCap = oldCtrl.length;
        initLayout(newMinCap);
        for (int s = 0; s < oldCap; s++) {
            if ((oldCtrl[s] & 0xFF) >= 2) {
                int idx = s << 1;
                put((K) oldKv[idx], (V) oldKv[idx | 1]);
            }
        }
    }

    @Override
    @SuppressWarnings("unchecked")
    public void forEach(BiConsumer<? super K, ? super V> action) {
        Objects.requireNonNull(action);
        Object[] tab = this.kv;
        byte[] ct = this.ctrl;
        int cap = ct.length;
        for (int s = 0; s < cap; s++) {
            if ((ct[s] & 0xFF) >= 2) {
                int idx = s << 1;
                action.accept((K) tab[idx], (V) tab[idx | 1]);
            }
        }
    }

    @Override
    public Set<Map.Entry<K, V>> entrySet() {
        return new EntrySet();
    }

    private final class EntrySet extends AbstractSet<Map.Entry<K, V>> {
        @Override
        public int size() {
            return FunnelHashMap.this.size;
        }

        @Override
        public void clear() {
            FunnelHashMap.this.clear();
        }

        @Override
        public boolean contains(Object o) {
            if (!(o instanceof Map.Entry<?, ?> e)) {
                return false;
            }
            Object k = e.getKey();
            if (k == null) {
                return false;
            }
            int slot = FunnelHashMap.this.findSlot(k, ElasticHashMap.mix64(k.hashCode()));
            return slot >= 0 && Objects.equals(FunnelHashMap.this.kv[(slot << 1) | 1], e.getValue());
        }

        @Override
        public boolean remove(Object o) {
            if (!(o instanceof Map.Entry<?, ?> e)) {
                return false;
            }
            Object k = e.getKey();
            if (k == null) {
                return false;
            }
            int slot = FunnelHashMap.this.findSlot(k, ElasticHashMap.mix64(k.hashCode()));
            if (slot >= 0 && Objects.equals(FunnelHashMap.this.kv[(slot << 1) | 1], e.getValue())) {
                FunnelHashMap.this.remove(k);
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
        private int slot;

        EntryIterator() {
            advance();
        }

        private void advance() {
            byte[] ct = FunnelHashMap.this.ctrl;
            int cap = ct.length;
            while (slot < cap && (ct[slot] & 0xFF) < 2) {
                slot++;
            }
        }

        @Override
        public boolean hasNext() {
            return slot < FunnelHashMap.this.ctrl.length;
        }

        @Override
        @SuppressWarnings("unchecked")
        public Map.Entry<K, V> next() {
            byte[] ct = FunnelHashMap.this.ctrl;
            if (slot >= ct.length) {
                throw new NoSuchElementException();
            }
            int idx = slot << 1;
            K k = (K) FunnelHashMap.this.kv[idx];
            V v = (V) FunnelHashMap.this.kv[idx | 1];
            slot++;
            advance();
            return new SimpleEntry<>(k, v);
        }
    }
}

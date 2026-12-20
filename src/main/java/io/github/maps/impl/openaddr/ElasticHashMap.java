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
 * **Optimized Elastic Hashing** implementation of {@link java.util.Map} from Farach-Colton, Krapivin,
 * and Kuszmaul (arXiv:2501.02305, Section 2 — *"Optimal Bounds for Open Addressing Without Reordering"*),
 * backed by the machine-checked Lean 4 proofs in {@code formal/openaddr/}.
 *
 * <p>Key optimizations over the naive scalar baseline:
 * <ul>
 *   <li>**Tombstone-free deletion with 8-slot SWAR control-byte groups** ({@code 0=EMPTY}, {@code 1..255=H2}):
 *       because Elastic lookup scans up to {@code maxGroupProbe[lvl]} without stopping on {@code EMPTY},
 *       {@code remove()} clears slots directly to {@code CTRL_EMPTY} (zero tombstones, 0 B/op churn).
 *       Each Elastic probe scans 8 contiguous slots with 1 aligned 64-bit {@link VarHandle} load
 *       ({@code swar_no_carry_between_lanes}), skipping 99.6% of {@code kv[]}/{@code equals} dereferences.</li>
 *   <li>**Power-of-2 group-count subarrays** with odd-stride double hashing ({@code oddStride_bijective})
 *       and active-level cutoff ({@code elastic_activeLevels_equiv}).</li>
 *   <li>**Bounded per-level group-probe cap** ({@code MAX_GROUP_PROBES = 4}, i.e. 32 slots per level
 *       in 4 SWAR loads) overflowing rare tail outliers to the next level so a single unlucky key
 *       never inflates {@code maxGroupProbe[lvl]} across future misses!</li>
 *   <li>Preserves **strict No-Reordering** ({@code elastic_insert_noReordering}) at **~90% load factor**
 *       (~10.0 B/entry JOL structural overhead).</li>
 * </ul>
 */
public final class ElasticHashMap<K, V> extends AbstractMap<K, V> {

    private static final int GROUP_SIZE = 8;
    private static final int GROUP_SHIFT = 3;
    private static final byte CTRL_EMPTY = 0;
    public static final double DEFAULT_TARGET_LOAD = 0.90;
    public static final int DEFAULT_DELTA_INV = 12; // δ ≈ 1/12 ≈ 0.083
    public static final int DEFAULT_MAX_UPPER_GROUP_PROBES = 4;

    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private final double targetLoadFactor;
    private final double rehashLoadFactor;
    private final int deltaInv;
    private final int log2DeltaInv;
    /** Caps non-greedy group-probe horizon on upper levels so getMiss stays bounded in L2. */
    private final int maxUpperGroupProbes;

    /** Flat interleaved key/value storage: kv[2*s] = key, kv[2*s+1] = val. */
    private Object[] kv;
    /** 1-byte SWAR control tags per slot (0=EMPTY, 1..255=H2 tag; tombstone-free). */
    private byte[] ctrl;
    private int[] levelOffsets; // slot offset (multiple of 8)
    private int[] groupMasks;   // (numGroups[lvl] - 1), exact power of 2
    private int groupMask0;     // cached groupMasks[0] for zero-indirection L0/P0 fast path
    private int[] maxGroupProbe;
    private int[] used;
    private int totalCap;
    private int maxLoad;
    private int size;
    private int batchIdx;
    private int activeLevels;

    public ElasticHashMap() {
        this(0, DEFAULT_TARGET_LOAD, DEFAULT_DELTA_INV, DEFAULT_MAX_UPPER_GROUP_PROBES);
    }

    public ElasticHashMap(int expectedSize) {
        this(expectedSize, DEFAULT_TARGET_LOAD, DEFAULT_DELTA_INV, DEFAULT_MAX_UPPER_GROUP_PROBES);
    }

    /**
     * Creates an {@code ElasticHashMap} with a custom {@code targetLoadFactor} in {@code [0.25, 0.95]}.
     * Automatically derives Section 2 {@code deltaInv} (&approx; {@code 1 / (1 - targetLoadFactor)})
     * and {@code maxUpperGroupProbes} to match the chosen fill factor.
     */
    public ElasticHashMap(int expectedSize, double targetLoadFactor) {
        this(expectedSize,
                targetLoadFactor,
                deriveDeltaInv(targetLoadFactor),
                deriveMaxUpperGroupProbes(targetLoadFactor));
    }

    /**
     * Full-control constructor for tuning fill factor, Section 2 {@code deltaInv}, and
     * per-level upper-probe horizon cap.
     */
    public ElasticHashMap(int expectedSize, double targetLoadFactor, int deltaInv, int maxUpperGroupProbes) {
        if (!Double.isFinite(targetLoadFactor) || targetLoadFactor < 0.25 || targetLoadFactor > 0.95) {
            throw new IllegalArgumentException(
                    "targetLoadFactor must be in [0.25, 0.95], got " + targetLoadFactor);
        }
        if (deltaInv < 2) {
            throw new IllegalArgumentException("deltaInv must be >= 2, got " + deltaInv);
        }
        if (maxUpperGroupProbes < 1) {
            throw new IllegalArgumentException("maxUpperGroupProbes must be >= 1, got " + maxUpperGroupProbes);
        }
        this.targetLoadFactor = targetLoadFactor;
        this.rehashLoadFactor = Math.min(0.96, targetLoadFactor + 0.01);
        this.deltaInv = deltaInv;
        this.log2DeltaInv = Math.max(1, log2Ceil(deltaInv));
        this.maxUpperGroupProbes = maxUpperGroupProbes;
        if (expectedSize <= 0) {
            initLayout(32);
        } else {
            int minCap = Math.max(32, (int) Math.ceil(expectedSize / targetLoadFactor) + 8);
            initLayout(minCap);
        }
    }

    private static int deriveDeltaInv(double targetLoadFactor) {
        if (targetLoadFactor >= 0.895 && targetLoadFactor <= 0.905) {
            return DEFAULT_DELTA_INV;
        }
        double delta = Math.max(0.04, 1.0 - targetLoadFactor);
        return Math.max(2, (int) Math.round(1.0 / delta));
    }

    private static int deriveMaxUpperGroupProbes(double targetLoadFactor) {
        if (targetLoadFactor >= 0.895 && targetLoadFactor <= 0.905) {
            return DEFAULT_MAX_UPPER_GROUP_PROBES;
        }
        int dInv = deriveDeltaInv(targetLoadFactor);
        return Math.max(2, Math.min(4, log2Ceil(dInv)));
    }

    public static <K, V> ElasticHashMap<K, V> fromArrays(K[] keys, V[] values) {
        return fromArrays(keys, values, DEFAULT_TARGET_LOAD);
    }

    public static <K, V> ElasticHashMap<K, V> fromArrays(K[] keys, V[] values, double targetLoadFactor) {
        if (keys.length != values.length) {
            throw new IllegalArgumentException("keys and values length mismatch");
        }
        ElasticHashMap<K, V> map = new ElasticHashMap<>(keys.length, targetLoadFactor);
        for (int i = 0; i < keys.length; i++) {
            map.put(keys[i], values[i]);
        }
        return map;
    }

    public static <K, V> ElasticHashMap<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
        return fromEntryArray(entries, DEFAULT_TARGET_LOAD);
    }

    public static <K, V> ElasticHashMap<K, V> fromEntryArray(Map.Entry<K, V>[] entries, double targetLoadFactor) {
        ElasticHashMap<K, V> map = new ElasticHashMap<>(entries.length, targetLoadFactor);
        for (Map.Entry<K, V> e : entries) {
            map.put(e.getKey(), e.getValue());
        }
        return map;
    }

    /**
     * Partitions {@code >= minCap} slots into geometrically halving exact power-of-2 subarrays
     * (each a multiple of {@code GROUP_SIZE = 8} with power-of-2 group count) plus a comfortable
     * tail level for bounded-cap outliers, achieving ~90% load factor even on power-of-2 sizes.
     */
    private void initLayout(int minCap) {
        int minGroups = Math.max(4, (minCap + GROUP_SIZE - 1) >>> GROUP_SHIFT);
        int[] tmpGroups = new int[32];
        int numLevels = 0;
        int rem = minGroups;
        int cur = Math.max(2, Integer.highestOneBit(rem >>> 1));
        int minLevelGroups = Math.max(2, cur >>> 5);

        while (rem > 0) {
            if (cur <= minLevelGroups || rem <= minLevelGroups) {
                int g = (rem <= minLevelGroups) ? minLevelGroups : (Integer.highestOneBit(rem - 1) << 1);
                tmpGroups[numLevels++] = g;
                rem = 0;
            } else if (rem >= (cur << 1)) {
                tmpGroups[numLevels++] = cur;
                rem -= cur;
                if (rem < cur) {
                    cur >>>= 1;
                }
            } else if (rem >= cur) {
                tmpGroups[numLevels++] = cur;
                rem -= cur;
                cur >>>= 1;
            } else {
                cur >>>= 1;
            }
        }

        int[] offs = new int[numLevels];
        int[] gMasks = new int[numLevels];
        int slotSum = 0;
        for (int i = 0; i < numLevels; i++) {
            offs[i] = slotSum;
            gMasks[i] = tmpGroups[i] - 1;
            slotSum += tmpGroups[i] << GROUP_SHIFT;
        }

        this.levelOffsets = offs;
        this.groupMasks = gMasks;
        this.groupMask0 = gMasks[0];
        this.maxGroupProbe = new int[numLevels];
        this.used = new int[numLevels];
        this.totalCap = slotSum;
        this.maxLoad = Math.max(1, (int) (slotSum * this.rehashLoadFactor));
        this.kv = new Object[slotSum << 1];
        this.ctrl = new byte[slotSum];
        this.size = 0;
        this.batchIdx = 0;
        this.activeLevels = 0;
    }

    /** Fast 1-multiply 64-bit Fibonacci mixer with pre-fold and full cross-half avalanche. */
    static long mix64(int hashCode) {
        long z = (hashCode ^ (hashCode >>> 16)) * 0x9E3779B97F4A7C15L;
        return z ^ (z >>> 29);
    }

    /** Non-zero 1-byte H2 fingerprint in {@code [1, 255]} (0=EMPTY). */
    static byte h2Tag(long h64) {
        int t = (int) (h64 >>> 56);
        return (byte) (t == 0 ? 1 : t);
    }

    private static int log2Ceil(int n) {
        return n <= 1 ? 0 : 32 - Integer.numberOfLeadingZeros(n - 1);
    }

    /** Section 2 load-dependent group-probe budget (in 8-slot groups), capped at {@code maxUpperGroupProbes}. */
    private int elasticGroupBudget(int sz, int free) {
        int invEps = (free <= 0) ? deltaInv : (sz + free - 1) / free;
        int lg = log2Ceil(invEps);
        int b = Math.min(lg, log2DeltaInv);
        return Math.max(1, Math.min(b, maxUpperGroupProbes));
    }

    public double targetLoadFactor() {
        return targetLoadFactor;
    }

    public int deltaInv() {
        return deltaInv;
    }

    public int maxUpperGroupProbes() {
        return maxUpperGroupProbes;
    }

    public int activeLevels() {
        return activeLevels;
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

    public int numLevels() {
        return groupMasks.length;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V get(Object key) {
        if (size == 0 || key == null) {
            return null;
        }
        long h64 = mix64(key.hashCode());
        int hA = (int) h64;
        byte tag = h2Tag(h64);
        long bcast = (tag & 0xFFL) * 0x0101_0101_0101_0101L;

        // C2-inlinable Level-0, Probe-0 fast path (offs[0] == 0, zero metadata array loads)
        byte[] ct = this.ctrl;
        int g0 = (hA ^ (hA >>> 16)) & this.groupMask0;
        int base = g0 << GROUP_SHIFT;
        long word = (long) LONG_LE.get(ct, base);
        long x = word ^ bcast;
        long eq = ~(((x & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | x)
                & 0x8080_8080_8080_8080L;
        if (eq != 0L) {
            Object[] tab = this.kv;
            do {
                int slot = base + (Long.numberOfTrailingZeros(eq) >>> 3);
                Object k = tab[slot << 1];
                if (k == key || key.equals(k)) {
                    return (V) tab[(slot << 1) | 1];
                }
                eq &= eq - 1L;
            } while (eq != 0L);
        }
        return getSlow(key, h64, hA, bcast, g0);
    }

    @SuppressWarnings("unchecked")
    private V getSlow(Object key, long h64, int hA, long bcast, int g0) {
        int hB = (int) (h64 >>> 32);
        byte[] ct = this.ctrl;
        Object[] tab = this.kv;
        int[] offs = this.levelOffsets;
        int[] gMasks = this.groupMasks;
        int[] mps = this.maxGroupProbe;
        int active = this.activeLevels;

        // Finish Level 0 probes p = 1 .. mps[0] - 1 (p = 0 already checked in get)
        int lim0 = mps[0];
        if (lim0 > 1) {
            int gMask0 = this.groupMask0;
            int step0 = (hB | 1) & gMask0;
            int g = (g0 + step0) & gMask0;
            for (int p = 1; p < lim0; p++) {
                int base = g << GROUP_SHIFT;
                long word = (long) LONG_LE.get(ct, base);
                long x = word ^ bcast;
                long eq = ~(((x & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | x)
                        & 0x8080_8080_8080_8080L;
                while (eq != 0L) {
                    int slot = base + (Long.numberOfTrailingZeros(eq) >>> 3);
                    Object k = tab[slot << 1];
                    if (k == key || key.equals(k)) {
                        return (V) tab[(slot << 1) | 1];
                    }
                    eq &= eq - 1L;
                }
                g = (g + step0) & gMask0;
            }
        }

        for (int lvl = 1; lvl < active; lvl++) {
            int limit = mps[lvl];
            if (limit == 0) {
                continue;
            }
            int gMask = gMasks[lvl];
            int off = offs[lvl];
            int lh = hA ^ (lvl * 0x9E3779B9);
            int g = (lh ^ (lh >>> 16)) & gMask;
            int step = ((hB + lvl * 0x85EBCA6B) | 1) & gMask;
            for (int p = 0; p < limit; p++) {
                int base = off + (g << GROUP_SHIFT);
                long word = (long) LONG_LE.get(ct, base);
                long x = word ^ bcast;
                long eq = ~(((x & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | x)
                        & 0x8080_8080_8080_8080L;
                while (eq != 0L) {
                    int slot = base + (Long.numberOfTrailingZeros(eq) >>> 3);
                    Object k = tab[slot << 1];
                    if (k == key || key.equals(k)) {
                        return (V) tab[(slot << 1) | 1];
                    }
                    eq &= eq - 1L;
                }
                g = (g + step) & gMask;
            }
        }
        return null;
    }

    @Override
    public boolean containsKey(Object key) {
        if (size == 0 || key == null) {
            return false;
        }
        return findSlot(key, mix64(key.hashCode())) >= 0;
    }

    private int findSlot(Object key, long h64) {
        int hA = (int) h64;
        int hB = (int) (h64 >>> 32);
        byte tag = h2Tag(h64);
        long bcast = (tag & 0xFFL) * 0x0101_0101_0101_0101L;

        byte[] ct = this.ctrl;
        Object[] tab = this.kv;
        int[] offs = this.levelOffsets;
        int[] gMasks = this.groupMasks;
        int[] mps = this.maxGroupProbe;
        int active = this.activeLevels;

        for (int lvl = 0; lvl < active; lvl++) {
            int limit = mps[lvl];
            if (limit == 0) {
                continue;
            }
            int gMask = gMasks[lvl];
            int off = offs[lvl];
            int lh = hA ^ (lvl * 0x9E3779B9);
            int g = (lh ^ (lh >>> 16)) & gMask;
            int step = ((hB + lvl * 0x85EBCA6B) | 1) & gMask;
            for (int p = 0; p < limit; p++) {
                int base = off + (g << GROUP_SHIFT);
                long word = (long) LONG_LE.get(ct, base);
                long x = word ^ bcast;
                long eq = ~(((x & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | x)
                        & 0x8080_8080_8080_8080L;
                while (eq != 0L) {
                    int slot = base + (Long.numberOfTrailingZeros(eq) >>> 3);
                    Object k = tab[slot << 1];
                    if (k == key || key.equals(k)) {
                        return slot;
                    }
                    eq &= eq - 1L;
                }
                g = (g + step) & gMask;
            }
        }
        return -1;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V put(K key, V value) {
        Objects.requireNonNull(key, "ElasticHashMap does not support null keys");
        long h64 = mix64(key.hashCode());
        int existing = findSlot(key, h64);
        if (existing >= 0) {
            int vi = (existing << 1) | 1;
            V old = (V) kv[vi];
            kv[vi] = value;
            return old;
        }
        if (size >= maxLoad) {
            rehash(totalCap << 1);
        }
        insertFresh(key, value, h64);
        return null;
    }

    /**
     * Exact Section 2 non-greedy 3-case batch insertion over 8-slot SWAR groups with bounded
     * upper-level group-probe horizon ({@code MAX_UPPER_GROUP_PROBES}).
     */
    private void insertFresh(K key, V value, long h64) {
        int hA = (int) h64;
        int hB = (int) (h64 >>> 32);
        byte tag = h2Tag(h64);
        int numLevels = groupMasks.length;
        int i = this.batchIdx;

        int dInv = this.deltaInv;
        int capProbes = this.maxUpperGroupProbes;

        while (i + 1 < numLevels) {
            int sz1 = (groupMasks[i] + 1) << GROUP_SHIFT;
            int free1 = sz1 - used[i];
            int sz2 = (groupMasks[i + 1] + 1) << GROUP_SHIFT;
            int free2 = sz2 - used[i + 1];
            if (2 * dInv * free1 <= sz1 && 4 * free2 <= sz2) {
                i++;
            } else {
                break;
            }
        }
        this.batchIdx = i;

        if (i + 1 < numLevels) {
            int sz1 = (groupMasks[i] + 1) << GROUP_SHIFT;
            int free1 = sz1 - used[i];
            int sz2 = (groupMasks[i + 1] + 1) << GROUP_SHIFT;
            int free2 = sz2 - used[i + 1];
            boolean c1 = 2 * dInv * free1 > sz1; // ε₁ > δ/2
            boolean c2 = 4 * free2 > sz2;        // ε₂ > 1/4

            if (c1 && c2) {
                // Case 1: probe up to f(ε₁) groups in A_i; if full, overflow to A_{i+1}
                int budget = elasticGroupBudget(sz1, free1);
                if (tryPlaceInLevel(i, key, value, hA, hB, tag, budget)) {
                    return;
                }
                if (tryPlaceInLevel(i + 1, key, value, hA, hB, tag, capProbes)) {
                    return;
                }
            } else if (!c1 && c2) {
                // Case 2: A_i at target density; skip straight to A_{i+1}
                if (tryPlaceInLevel(i + 1, key, value, hA, hB, tag, capProbes)) {
                    return;
                }
            } else if (c1) {
                // Case 3: A_{i+1} at 75%; fill A_i within capped horizon, overflowing rare outliers!
                if (tryPlaceInLevel(i, key, value, hA, hB, tag, capProbes)) {
                    return;
                }
            }
        }

        // First try remaining levels within the capped horizon to keep maxGroupProbe tiny!
        for (int lvl = 0; lvl < numLevels; lvl++) {
            if (tryPlaceInLevel(lvl, key, value, hA, hB, tag, capProbes)) {
                return;
            }
        }

        // Rare fallback: lift cap on tail level first, then other levels
        for (int lvl = numLevels - 1; lvl >= 0; lvl--) {
            if (tryPlaceInLevel(lvl, key, value, hA, hB, tag, groupMasks[lvl] + 1)) {
                return;
            }
        }

        rehash(totalCap << 1);
        insertFresh(key, value, h64);
    }

    private boolean tryPlaceInLevel(int lvl, K key, V value, int hA, int hB, byte tag, int groupBudget) {
        byte[] ct = this.ctrl;
        Object[] tab = this.kv;
        int gMask = groupMasks[lvl];
        int off = levelOffsets[lvl];
        int lh = hA ^ (lvl * 0x9E3779B9);
        int g = (lh ^ (lh >>> 16)) & gMask;
        int step = ((hB + lvl * 0x85EBCA6B) | 1) & gMask;
        int limit = Math.min(groupBudget, gMask + 1);

        for (int p = 0; p < limit; p++) {
            int base = off + (g << GROUP_SHIFT);
            long word = (long) LONG_LE.get(ct, base);
            long empty = ~(((word & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | word)
                    & 0x8080_8080_8080_8080L;
            if (empty != 0L) {
                int slot = base + (Long.numberOfTrailingZeros(empty) >>> 3);
                ct[slot] = tag;
                int idx = slot << 1;
                tab[idx] = key;
                tab[idx | 1] = value;
                if (p + 1 > maxGroupProbe[lvl]) {
                    maxGroupProbe[lvl] = p + 1;
                }
                if (lvl + 1 > activeLevels) {
                    activeLevels = lvl + 1;
                }
                used[lvl]++;
                size++;
                return true;
            }
            g = (g + step) & gMask;
        }
        return false;
    }

    private int levelOfSlot(int slot) {
        int[] offs = this.levelOffsets;
        int lvl = offs.length - 1;
        while (lvl > 0 && slot < offs[lvl]) {
            lvl--;
        }
        return lvl;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V remove(Object key) {
        if (size == 0 || key == null) {
            return null;
        }
        int slot = findSlot(key, mix64(key.hashCode()));
        if (slot < 0) {
            return null;
        }
        ctrl[slot] = CTRL_EMPTY;
        int idx = slot << 1;
        V old = (V) kv[idx | 1];
        kv[idx] = null;
        kv[idx | 1] = null;
        int lvl = levelOfSlot(slot);
        used[lvl]--;
        if (lvl < batchIdx) {
            batchIdx = lvl;
        }
        size--;
        return old;
    }

    @Override
    public void clear() {
        Arrays.fill(kv, null);
        Arrays.fill(ctrl, CTRL_EMPTY);
        Arrays.fill(maxGroupProbe, 0);
        Arrays.fill(used, 0);
        size = 0;
        batchIdx = 0;
        activeLevels = 0;
    }

    @SuppressWarnings("unchecked")
    private void rehash(int newMinCap) {
        Object[] oldKv = this.kv;
        byte[] oldCtrl = this.ctrl;
        int oldCap = oldCtrl.length;
        initLayout(newMinCap);
        for (int s = 0; s < oldCap; s++) {
            if (oldCtrl[s] != CTRL_EMPTY) {
                int idx = s << 1;
                K k = (K) oldKv[idx];
                insertFresh(k, (V) oldKv[idx | 1], mix64(k.hashCode()));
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
            if (ct[s] != CTRL_EMPTY) {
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
            return ElasticHashMap.this.size;
        }

        @Override
        public void clear() {
            ElasticHashMap.this.clear();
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
            int slot = ElasticHashMap.this.findSlot(k, mix64(k.hashCode()));
            return slot >= 0 && Objects.equals(ElasticHashMap.this.kv[(slot << 1) | 1], e.getValue());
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
            int slot = ElasticHashMap.this.findSlot(k, mix64(k.hashCode()));
            if (slot >= 0 && Objects.equals(ElasticHashMap.this.kv[(slot << 1) | 1], e.getValue())) {
                ElasticHashMap.this.remove(k);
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
            byte[] ct = ElasticHashMap.this.ctrl;
            int cap = ct.length;
            while (slot < cap && ct[slot] == CTRL_EMPTY) {
                slot++;
            }
        }

        @Override
        public boolean hasNext() {
            return slot < ElasticHashMap.this.ctrl.length;
        }

        @Override
        @SuppressWarnings("unchecked")
        public Map.Entry<K, V> next() {
            byte[] ct = ElasticHashMap.this.ctrl;
            if (slot >= ct.length) {
                throw new NoSuchElementException();
            }
            int idx = slot << 1;
            K k = (K) ElasticHashMap.this.kv[idx];
            V v = (V) ElasticHashMap.this.kv[idx | 1];
            slot++;
            advance();
            return new SimpleEntry<>(k, v);
        }
    }
}

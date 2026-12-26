package io.github.maps.impl.art;

import io.github.maps.impl.art.PopcntBurstArtMap.TierMode;

import java.nio.charset.StandardCharsets;
import java.util.AbstractMap;
import java.util.AbstractSet;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Iterator;
import java.util.List;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.Set;
import java.util.function.BiConsumer;

/**
 * **Delta–Main Hybrid Burst-ART ({@code DeltaMainBurstArtMap<V>})** — An in-memory two-tier
 * ordered {@code Map<String, V>} combining:
 * <ul>
 *   <li><b>Main (Base)</b>: exact-fit flat-arena {@link ImmutableBurstArtMap} (**4 structural heap
 *       objects**, {@code 29.8–44.3 B/ent} on {@code INT}/{@code URL}, zero dead bytes).</li>
 *   <li><b>Delta (Write Buffer)</b>: mutable {@link PopcntBurstArtMap} ({@code SWAR8_VARP}) absorbing
 *       live {@link #put} / {@link #remove} mutations (using a {@code TOMBSTONE} sentinel for deletes).</li>
 *   <li><b>Register-Blocked 64-Bit Bloom Filter</b>: guards {@code delta} so ~97%+ of {@code main}
 *       lookups reject {@code delta} in a single L1/L2 64-bit word load ({@code 0 B/op}, ~5 ns)
 *       without touching the Delta trie.</li>
 *   <li><b>Single-Pass {@code O(N)} 2-Way Merge ({@link #compact()})</b>: streams {@code main} and
 *       {@code delta} in exact ascending unsigned-byte order, resolves overwrites and tombstones,
 *       and builds a fresh exact-fit {@link ImmutableBurstArtMap} with zero sorting.</li>
 * </ul>
 */
public final class DeltaMainBurstArtMap<V> extends AbstractMap<String, V> {

    private static final Object TOMBSTONE = new Object();
    private static final int MIN_BLOOM_WORDS = 64; // 512 B (4,096 bits)

    private final int leafCap;
    private final double autoCompactRatio;
    private final boolean useBloom;

    private ImmutableBurstArtMap<V> main;
    private PopcntBurstArtMap<Object> delta;
    private long[] bloom;
    private int bloomMask;
    private int deltaOps; // count of entries in delta (live + tombstones)
    private int size;
    private int mergeCount;
    private boolean allFastAscii = true;

    public DeltaMainBurstArtMap() {
        this(ImmutableBurstArtMap.DEFAULT_LEAF_CAP, 0.10, true);
    }

    public DeltaMainBurstArtMap(int leafCap, double autoCompactRatio, boolean useBloom) {
        this.leafCap = leafCap;
        this.autoCompactRatio = autoCompactRatio;
        this.useBloom = useBloom;
        this.main = ImmutableBurstArtMap.empty(leafCap);
        this.delta = new PopcntBurstArtMap<>(TierMode.SWAR8_VARP, leafCap, false);
        initBloom(MIN_BLOOM_WORDS);
    }

    /** Creates a Delta–Main map initialized with an exact-fit {@link ImmutableBurstArtMap} base. */
    public static <V> DeltaMainBurstArtMap<V> fromImmutableBase(
            ImmutableBurstArtMap<V> base, double autoCompactRatio, boolean useBloom) {
        DeltaMainBurstArtMap<V> m = new DeltaMainBurstArtMap<>(ImmutableBurstArtMap.DEFAULT_LEAF_CAP, autoCompactRatio, useBloom);
        m.main = Objects.requireNonNull(base, "base");
        m.size = base.size();
        m.resizeBloomForDeltaCap(Math.max(256, (int) (base.size() * Math.max(0.05, autoCompactRatio))));
        return m;
    }

    public static <V> DeltaMainBurstArtMap<V> fromObjectArrays(
            Object[] keys, Object[] values, double autoCompactRatio, boolean useBloom) {
        ImmutableBurstArtMap<V> base = ImmutableBurstArtMap.fromObjectArrays(keys, values);
        return fromImmutableBase(base, autoCompactRatio, useBloom);
    }

    private void initBloom(int words) {
        int w = Integer.highestOneBit(Math.max(MIN_BLOOM_WORDS, words));
        if (w < words) w <<= 1;
        this.bloom = new long[w];
        this.bloomMask = w - 1;
    }

    private void resizeBloomForDeltaCap(int expectedDeltaKeys) {
        // ~16 bits per expected delta key => ~2.5% FPR with 3 hash bits per 64-bit register block
        int words = Math.max(MIN_BLOOM_WORDS, (expectedDeltaKeys + 3) >>> 2);
        initBloom(words);
    }

    @Override public int size() { return size; }
    @Override public boolean isEmpty() { return size == 0; }
    public int mainSize() { return main.size(); }
    public int deltaSize() { return deltaOps; }
    public int mergeCount() { return mergeCount; }

    @Override
    public void clear() {
        this.main = ImmutableBurstArtMap.empty(leafCap);
        this.delta = new PopcntBurstArtMap<>(TierMode.SWAR8_VARP, leafCap, false);
        Arrays.fill(bloom, 0L);
        this.deltaOps = 0;
        this.size = 0;
        this.allFastAscii = true;
    }

    /* ===================== Hot-Path Lookup (0 B/op) ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public V get(Object key) {
        if (!(key instanceof String s) || size == 0) return null;
        if (deltaOps > 0) {
            if (!useBloom || bloomMightContain(s)) {
                Object dv = delta.get(s);
                if (dv != null) {
                    return (dv == TOMBSTONE) ? null : (V) dv;
                }
            }
        }
        return main.get(s);
    }

    @Override
    public boolean containsKey(Object key) {
        if (!(key instanceof String s) || size == 0) return false;
        if (deltaOps > 0) {
            if (!useBloom || bloomMightContain(s)) {
                Object dv = delta.get(s);
                if (dv != null) return dv != TOMBSTONE;
            }
        }
        return main.get(s) != null;
    }

    /* ===================== Mutations (Delta + Auto-Compact) ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public V put(String key, V value) {
        Objects.requireNonNull(key, "null keys are not supported");
        Objects.requireNonNull(value, "null values are not supported");
        if (allFastAscii) {
            for (int i = 0, len = key.length(); i < len; i++) {
                if (key.charAt(i) > 0x7F) { allFastAscii = false; break; }
            }
        }
        Object prevDelta = delta.put(key, value);
        if (prevDelta == null) {
            deltaOps++;
            if (useBloom) bloomAdd(key);
            V prevMain = main.get(key);
            if (prevMain == null) {
                size++;
            }
            maybeAutoCompact();
            return prevMain;
        }
        if (prevDelta == TOMBSTONE) {
            size++;
            return null;
        }
        return (V) prevDelta;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V remove(Object key) {
        if (!(key instanceof String s) || size == 0) return null;
        Object curDelta = (deltaOps > 0) ? delta.get(s) : null;
        if (curDelta == TOMBSTONE) return null;
        if (curDelta != null) {
            // Key existed in delta: if also in main, write TOMBSTONE; else remove from delta
            if (main.get(s) != null) {
                delta.put(s, TOMBSTONE);
            } else {
                delta.remove(s);
                deltaOps--;
            }
            size--;
            return (V) curDelta;
        }
        V curMain = main.get(s);
        if (curMain == null) return null;
        delta.put(s, TOMBSTONE);
        deltaOps++;
        if (useBloom) bloomAdd(s);
        size--;
        maybeAutoCompact();
        return curMain;
    }

    private void maybeAutoCompact() {
        if (autoCompactRatio <= 0.0) return;
        int threshold = Math.max(1024, (int) (main.size() * autoCompactRatio));
        if (deltaOps >= threshold) {
            compact();
        }
    }

    /* ===================== Single-Pass O(N) 2-Way Merge ===================== */

    /**
     * Merges all live entries and tombstones from {@code delta} into {@code main} in a single
     * {@code O(N_main + N_delta)} streaming pass (zero sorting), producing a fresh exact-fit
     * 4-object {@link ImmutableBurstArtMap} base and clearing {@code delta}.
     */
    public void compact() {
        if (deltaOps == 0) return;
        mergeCount++;
        int dCount = delta.size();
        byte[][] dKeys = new byte[dCount][];
        Object[] dVals = new Object[dCount];
        int[] dPos = {0};
        boolean[] ascii = {allFastAscii};
        delta.forEach((k, v) -> {
            byte[] kb = k.getBytes(StandardCharsets.UTF_8);
            if (ascii[0]) {
                for (int i = 0; i < kb.length; i++) {
                    if ((kb[i] & 0x80) != 0) { ascii[0] = false; break; }
                }
            }
            int p = dPos[0]++;
            dKeys[p] = kb;
            dVals[p] = v;
        });
        int dLen = dPos[0];

        int maxOut = main.size() + dLen;
        byte[][] outKeys = new byte[maxOut][];
        Object[] outVals = new Object[maxOut];
        int[] outPos = {0};
        int[] di = {0};

        main.forEachRawBytes((buf, len, mainVal) -> {
            int p = di[0];
            while (p < dLen) {
                byte[] dk = dKeys[p];
                int cmp = Arrays.compareUnsigned(dk, 0, dk.length, buf, 0, len);
                if (cmp < 0) {
                    if (dVals[p] != TOMBSTONE) {
                        int o = outPos[0]++;
                        outKeys[o] = dk;
                        outVals[o] = dVals[p];
                    }
                    p++;
                } else if (cmp == 0) {
                    if (dVals[p] != TOMBSTONE) {
                        int o = outPos[0]++;
                        outKeys[o] = dk;
                        outVals[o] = dVals[p];
                    }
                    di[0] = p + 1;
                    return;
                } else {
                    break;
                }
            }
            di[0] = p;
            int o = outPos[0]++;
            outKeys[o] = Arrays.copyOf(buf, len);
            outVals[o] = mainVal;
        });

        for (int p = di[0]; p < dLen; p++) {
            if (dVals[p] != TOMBSTONE) {
                int o = outPos[0]++;
                outKeys[o] = dKeys[p];
                outVals[o] = dVals[p];
            }
        }

        int finalCount = outPos[0];
        this.main = ImmutableBurstArtMap.buildFromSorted(outKeys, outVals, finalCount, leafCap, ascii[0]);
        this.delta = new PopcntBurstArtMap<>(TierMode.SWAR8_VARP, leafCap, false);
        this.deltaOps = 0;
        this.size = finalCount;
        this.allFastAscii = ascii[0];
        resizeBloomForDeltaCap(Math.max(256, (int) (finalCount * Math.max(0.05, autoCompactRatio))));
    }

    /* ===================== Ordered 2-Way Merge Iteration ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public void forEach(BiConsumer<? super String, ? super V> action) {
        Objects.requireNonNull(action);
        if (size == 0) return;
        if (deltaOps == 0) {
            main.forEach(action);
            return;
        }
        int dCount = delta.size();
        String[] dStrs = new String[dCount];
        byte[][] dKeys = new byte[dCount][];
        Object[] dVals = new Object[dCount];
        int[] dPos = {0};
        delta.forEach((k, v) -> {
            int p = dPos[0]++;
            dStrs[p] = k;
            dKeys[p] = k.getBytes(StandardCharsets.UTF_8);
            dVals[p] = v;
        });
        int dLen = dPos[0];
        int[] di = {0};

        main.forEachRawBytes((buf, len, mainVal) -> {
            int p = di[0];
            while (p < dLen) {
                byte[] dk = dKeys[p];
                int cmp = Arrays.compareUnsigned(dk, 0, dk.length, buf, 0, len);
                if (cmp < 0) {
                    if (dVals[p] != TOMBSTONE) action.accept(dStrs[p], (V) dVals[p]);
                    p++;
                } else if (cmp == 0) {
                    if (dVals[p] != TOMBSTONE) action.accept(dStrs[p], (V) dVals[p]);
                    di[0] = p + 1;
                    return;
                } else {
                    break;
                }
            }
            di[0] = p;
            String ms = allFastAscii ? new String(buf, 0, len, StandardCharsets.ISO_8859_1)
                    : new String(buf, 0, len, StandardCharsets.UTF_8);
            action.accept(ms, mainVal);
        });

        for (int p = di[0]; p < dLen; p++) {
            if (dVals[p] != TOMBSTONE) action.accept(dStrs[p], (V) dVals[p]);
        }
    }

    @Override
    public Set<Entry<String, V>> entrySet() {
        return new AbstractSet<>() {
            @Override public int size() { return DeltaMainBurstArtMap.this.size; }
            @Override public Iterator<Entry<String, V>> iterator() {
                List<Entry<String, V>> list = new ArrayList<>(DeltaMainBurstArtMap.this.size);
                DeltaMainBurstArtMap.this.forEach((k, v) -> list.add(new AbstractMap.SimpleImmutableEntry<>(k, v)));
                Iterator<Entry<String, V>> it = list.iterator();
                return new Iterator<>() {
                    private Entry<String, V> last;
                    @Override public boolean hasNext() { return it.hasNext(); }
                    @Override public Entry<String, V> next() {
                        if (!it.hasNext()) throw new NoSuchElementException();
                        last = it.next();
                        return last;
                    }
                    @Override public void remove() {
                        if (last == null) throw new IllegalStateException();
                        DeltaMainBurstArtMap.this.remove(last.getKey());
                        last = null;
                    }
                };
            }
        };
    }

    /* ===================== Register-Blocked 64-Bit Bloom Filter (0 B/op) ===================== */

    private static long hashString64(String s) {
        // O(1) mix over Java's cached String.hashCode() + length (0 B/op, avoids O(L) char scan on long URLs)
        long h = ((long) s.hashCode() << 32) ^ (s.length() * 0x9E3779B97F4A7C15L);
        h = (h ^ (h >>> 30)) * 0xBF58476D1CE4E5B9L;
        h = (h ^ (h >>> 27)) * 0x94D049BB133111EBL;
        return h ^ (h >>> 31);
    }

    private void bloomAdd(String s) {
        long h = hashString64(s);
        int idx = (int) h & bloomMask;
        long mask = (1L << (h >>> 32)) | (1L << (h >>> 38)) | (1L << (h >>> 44));
        bloom[idx] |= mask;
    }

    private boolean bloomMightContain(String s) {
        long h = hashString64(s);
        long w = bloom[(int) h & bloomMask];
        long mask = (1L << (h >>> 32)) | (1L << (h >>> 38)) | (1L << (h >>> 44));
        return (w & mask) == mask;
    }
}

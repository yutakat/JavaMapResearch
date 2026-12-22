package io.github.maps.dataset;

import java.util.HashSet;
import java.util.Map;
import java.util.Set;
import java.util.SplittableRandom;

/**
 * Deterministic, pre-generated dataset for JMH benchmarks and JOL memory analysis.
 *
 * <p>Probe sequences have power-of-two lengths so hot benchmark loops can index with
 * {@code seq[i++ & mask]} without modulo overhead or predictable sequential traversal.
 */
public final class Dataset {

    public static final long DEFAULT_SEED = 0x5EED_CAFE_BABE_1234L;
    private static final int MIN_PROBE_SEQUENCE_LENGTH = 4096;

    public final KeyType keyType;
    public final int size;
    public final Object[] presentKeys;
    public final Object[] missingKeys;
    public final Object[] values;
    public final Map.Entry<Object, Object>[] entries;

    /** Shuffled power-of-two sequence of 100% present keys (uniform access). */
    public final Object[] hitProbeKeys;
    /** Shuffled power-of-two sequence of 100% absent keys (default KeyType miss). */
    public final Object[] missProbeKeys;
    /** Shuffled power-of-two sequence of 50% present / 50% absent keys. */
    public final Object[] mixedProbeKeys;
    /** Power-of-two sequence of 100% present keys sampled under Zipf(&theta; = 0.99) access skew. */
    public final Object[] zipfHitProbeKeys;
    /**
     * Power-of-two sequence of 100% absent keys diverging near byte 0..4 (e.g. {@code "key-m-..."} /
     * {@code "!miss-..."} — early root/prefix rejection).
     */
    public final Object[] earlyMissProbeKeys;
    /**
     * Power-of-two sequence of 100% absent keys formed by mutating only the final character/bit of
     * real {@code presentKeys} (e.g. {@code "key-p-...f"} &rarr; {@code "key-p-...g"} — late leaf
     * rejection forcing full prefix/trie traversal).
     */
    public final Object[] lateMissProbeKeys;
    /** Bitmask {@code hitProbeKeys.length - 1} for fast wrap-around indexing. */
    public final int probeMask;

    @SuppressWarnings("unchecked")
    private Dataset(
            KeyType keyType,
            int size,
            Object[] presentKeys,
            Object[] missingKeys,
            Object[] values,
            Map.Entry<Object, Object>[] entries,
            Object[] hitProbeKeys,
            Object[] missProbeKeys,
            Object[] mixedProbeKeys,
            Object[] zipfHitProbeKeys,
            Object[] earlyMissProbeKeys,
            Object[] lateMissProbeKeys) {
        this.keyType = keyType;
        this.size = size;
        this.presentKeys = presentKeys;
        this.missingKeys = missingKeys;
        this.values = values;
        this.entries = entries;
        this.hitProbeKeys = hitProbeKeys;
        this.missProbeKeys = missProbeKeys;
        this.mixedProbeKeys = mixedProbeKeys;
        this.zipfHitProbeKeys = zipfHitProbeKeys;
        this.earlyMissProbeKeys = earlyMissProbeKeys;
        this.lateMissProbeKeys = lateMissProbeKeys;
        this.probeMask = hitProbeKeys.length - 1;
    }

    public static Dataset generate(KeyType keyType, int size) {
        return generate(keyType, size, DEFAULT_SEED);
    }

    @SuppressWarnings("unchecked")
    public static Dataset generate(KeyType keyType, int size, long seed) {
        if (size < 0) {
            throw new IllegalArgumentException("size must be >= 0: " + size);
        }
        SplittableRandom rng = new SplittableRandom(seed ^ (size * 0x9E3779B97F4A7C15L));

        Object[] presentKeys = new Object[size];
        Object[] missingKeys = new Object[size];
        Object[] values = new Object[size];
        Map.Entry<Object, Object>[] entries = new Map.Entry[size];

        for (int i = 0; i < size; i++) {
            Object key = keyType.makeKey(i, true, rng);
            Object missKey = keyType.makeKey(i, false, rng);
            // Distinct Integer values outside IntegerCache (-128..127) so JOL sees realistic distinct objects
            Object val = Integer.valueOf(1_000_000 + i);
            presentKeys[i] = key;
            missingKeys[i] = missKey;
            values[i] = val;
            entries[i] = Map.entry(key, val);
        }

        // Shuffle insertion order so keys aren't inserted in trivial monotonic order
        shufflePairs(presentKeys, values, entries, rng);
        shuffle(missingKeys, rng);

        int probeLen = nextPowerOfTwo(Math.max(size, MIN_PROBE_SEQUENCE_LENGTH));
        Object[] hitProbe = new Object[probeLen];
        Object[] missProbe = new Object[probeLen];
        Object[] mixedProbe = new Object[probeLen];
        Object[] zipfHitProbe = new Object[probeLen];
        Object[] earlyMissProbe = new Object[probeLen];
        Object[] lateMissProbe = new Object[probeLen];

        if (size > 0) {
            for (int i = 0; i < probeLen; i++) {
                hitProbe[i] = presentKeys[rng.nextInt(size)];
                missProbe[i] = missingKeys[rng.nextInt(size)];
                mixedProbe[i] = ((i & 1) == 0)
                        ? presentKeys[rng.nextInt(size)]
                        : missingKeys[rng.nextInt(size)];
            }
            shuffle(mixedProbe, rng);

            // Zipf(theta = 0.99) skewed access over presentKeys (presentKeys is already shuffled)
            double[] zipfCdf = buildZipfCdf(size, 0.99);
            for (int i = 0; i < probeLen; i++) {
                zipfHitProbe[i] = presentKeys[sampleZipf(zipfCdf, rng.nextDouble())];
            }

            // Build guaranteed-absent early-mismatch and late-mismatch (last-char/bit mutated) probe sets
            Set<Object> presentSet = new HashSet<>(size * 2);
            for (Object pk : presentKeys) {
                presentSet.add(pk);
            }
            Object[] earlyPool = new Object[size];
            Object[] latePool = new Object[size];
            for (int i = 0; i < size; i++) {
                earlyPool[i] = makeEarlyMiss(keyType, presentKeys[i], missingKeys[i], presentSet, i);
                latePool[i] = makeLateMiss(keyType, presentKeys[i], presentSet, i);
            }
            for (int i = 0; i < probeLen; i++) {
                earlyMissProbe[i] = earlyPool[rng.nextInt(size)];
                lateMissProbe[i] = latePool[rng.nextInt(size)];
            }
        } else {
            // For size == 0, still populate miss probes with synthetic missing keys
            for (int i = 0; i < probeLen; i++) {
                Object mk = keyType.makeKey(i, false, rng);
                missProbe[i] = mk;
                mixedProbe[i] = mk;
                earlyMissProbe[i] = mk;
                lateMissProbe[i] = mk;
            }
        }

        return new Dataset(keyType, size, presentKeys, missingKeys, values, entries,
                hitProbe, missProbe, mixedProbe, zipfHitProbe, earlyMissProbe, lateMissProbe);
    }

    private static Object makeEarlyMiss(KeyType kt, Object presentKey, Object defaultMiss,
                                        Set<Object> presentSet, int idx) {
        if (kt == KeyType.STRING) {
            // Original STRING missing key ("key-m-...") already diverges at byte 4
            return defaultMiss;
        }
        if (kt == KeyType.INTEGER) {
            int base = ((Integer) defaultMiss);
            int cand = base ^ 0x8000_0000;
            while (presentSet.contains(cand)) {
                cand += 0x0100_0001;
            }
            return Integer.valueOf(cand);
        }
        String s = (String) presentKey;
        // Mutate byte 0 to a prefix char never produced by present keys ('~') -> instant root miss
        String cand = "~" + (s.length() > 1 ? s.substring(1) : Integer.toHexString(idx));
        while (presentSet.contains(cand)) {
            cand = "~" + cand;
        }
        cand.hashCode();
        return cand;
    }

    private static Object makeLateMiss(KeyType kt, Object presentKey, Set<Object> presentSet, int idx) {
        if (kt == KeyType.INTEGER) {
            int base = (Integer) presentKey;
            // Mutate only LSBs (XOR 1, 2, 3...) so MSB-first radix tries descend all 4 bytes!
            for (int delta = 1; delta < 1024; delta++) {
                int cand = base ^ delta;
                if (!presentSet.contains(cand)) {
                    return Integer.valueOf(cand);
                }
            }
            int cand = base + 1;
            while (presentSet.contains(cand)) cand++;
            return Integer.valueOf(cand);
        }
        String s = (String) presentKey;
        if (s.isEmpty()) {
            String cand = "z";
            cand.hashCode();
            return cand;
        }
        // Mutate ONLY the final character (e.g. "key-p-...f" -> "key-p-...g"), preserving len-1 prefix bytes!
        char[] chars = s.toCharArray();
        int last = chars.length - 1;
        char orig = chars[last];
        for (int step = 1; step <= 26; step++) {
            char next = (orig >= 'a' && orig <= 'z') ? (char) ('a' + ((orig - 'a' + step) % 26))
                    : (orig >= '0' && orig <= '9') ? (char) ('0' + ((orig - '0' + step) % 10))
                    : (char) (33 + ((orig + step) % 90));
            if (next == orig) continue;
            chars[last] = next;
            String cand = new String(chars);
            if (!presentSet.contains(cand)) {
                cand.hashCode();
                return cand;
            }
        }
        // Fallback: append single suffix char (still shares 100% of original key as prefix!)
        String cand = s + "!";
        while (presentSet.contains(cand)) {
            cand = cand + "!";
        }
        cand.hashCode();
        return cand;
    }

    private static double[] buildZipfCdf(int n, double theta) {
        double[] cdf = new double[n];
        double sum = 0.0;
        for (int i = 0; i < n; i++) {
            sum += 1.0 / Math.pow(i + 1.0, theta);
            cdf[i] = sum;
        }
        for (int i = 0; i < n; i++) {
            cdf[i] /= sum;
        }
        cdf[n - 1] = 1.0;
        return cdf;
    }

    private static int sampleZipf(double[] cdf, double u) {
        int lo = 0;
        int hi = cdf.length - 1;
        while (lo < hi) {
            int mid = (lo + hi) >>> 1;
            if (cdf[mid] < u) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        return lo;
    }

    private static int nextPowerOfTwo(int n) {
        int highest = Integer.highestOneBit(n - 1);
        return (n <= 1) ? 1 : highest << 1;
    }

    private static void shuffle(Object[] arr, SplittableRandom rng) {
        for (int i = arr.length - 1; i > 0; i--) {
            int j = rng.nextInt(i + 1);
            Object tmp = arr[i];
            arr[i] = arr[j];
            arr[j] = tmp;
        }
    }

    private static void shufflePairs(
            Object[] keys,
            Object[] values,
            Map.Entry<Object, Object>[] entries,
            SplittableRandom rng) {
        for (int i = keys.length - 1; i > 0; i--) {
            int j = rng.nextInt(i + 1);
            Object tk = keys[i];
            keys[i] = keys[j];
            keys[j] = tk;

            Object tv = values[i];
            values[i] = values[j];
            values[j] = tv;

            Map.Entry<Object, Object> te = entries[i];
            entries[i] = entries[j];
            entries[j] = te;
        }
    }
}

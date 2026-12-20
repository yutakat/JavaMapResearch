package io.github.maps.dataset;

import java.util.Map;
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

    /** Shuffled power-of-two sequence of 100% present keys. */
    public final Object[] hitProbeKeys;
    /** Shuffled power-of-two sequence of 100% absent keys. */
    public final Object[] missProbeKeys;
    /** Shuffled power-of-two sequence of 50% present / 50% absent keys. */
    public final Object[] mixedProbeKeys;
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
            Object[] mixedProbeKeys) {
        this.keyType = keyType;
        this.size = size;
        this.presentKeys = presentKeys;
        this.missingKeys = missingKeys;
        this.values = values;
        this.entries = entries;
        this.hitProbeKeys = hitProbeKeys;
        this.missProbeKeys = missProbeKeys;
        this.mixedProbeKeys = mixedProbeKeys;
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

        if (size > 0) {
            for (int i = 0; i < probeLen; i++) {
                hitProbe[i] = presentKeys[rng.nextInt(size)];
                missProbe[i] = missingKeys[rng.nextInt(size)];
                mixedProbe[i] = ((i & 1) == 0)
                        ? presentKeys[rng.nextInt(size)]
                        : missingKeys[rng.nextInt(size)];
            }
            shuffle(mixedProbe, rng);
        } else {
            // For size == 0, still populate missProbe with synthetic missing keys
            for (int i = 0; i < probeLen; i++) {
                Object mk = keyType.makeKey(i, false, rng);
                missProbe[i] = mk;
                mixedProbe[i] = mk;
            }
        }

        return new Dataset(keyType, size, presentKeys, missingKeys, values, entries, hitProbe, missProbe, mixedProbe);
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

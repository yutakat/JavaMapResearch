package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.variant.MapVariant;
import org.openjdk.jmh.annotations.Benchmark;
import org.openjdk.jmh.annotations.BenchmarkMode;
import org.openjdk.jmh.annotations.Fork;
import org.openjdk.jmh.annotations.Level;
import org.openjdk.jmh.annotations.Measurement;
import org.openjdk.jmh.annotations.Mode;
import org.openjdk.jmh.annotations.OutputTimeUnit;
import org.openjdk.jmh.annotations.Param;
import org.openjdk.jmh.annotations.Scope;
import org.openjdk.jmh.annotations.Setup;
import org.openjdk.jmh.annotations.State;
import org.openjdk.jmh.annotations.Warmup;

import java.util.Map;
import java.util.concurrent.TimeUnit;

/**
 * Measures steady-state mutation costs (update, remove+reinsert) for mutable {@link MapVariant}s.
 * Add new mutable variants to {@code @Param} as they are implemented.
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 3, time = 1, timeUnit = TimeUnit.SECONDS)
@Measurement(iterations = 5, time = 1, timeUnit = TimeUnit.SECONDS)
@Fork(value = 2, jvmArgsAppend = {"-Xms1g", "-Xmx1g"})
@State(Scope.Thread)
public class MapMutationBenchmark {

    @Param({"JDK_HASH_MAP", "JDK_TREE_MAP", "HOT_MAP", "WORMHOLE_MAP", "ARENA_WORMHOLE_MAP", "ART_WORMHOLE_MAP", "ART_MAP", "ARENA_ART_MAP", "ELASTIC_HASH_MAP", "FUNNEL_HASH_MAP", "SWISS_HASH_MAP", "CUCKOO_HASH_MAP"})
    public MapVariant variant;

    @Param({"INTEGER", "STRING"})
    public KeyType keyType;

    @Param({"16", "1024", "65536"})
    public int size;

    private Map<Object, Object> map;
    private Object[] hitProbeKeys;
    private Object[] replacementValues;
    private int probeMask;
    private int probeIndex;

    @Setup(Level.Trial)
    public void setup() {
        Dataset dataset = Dataset.generate(keyType, size);
        this.map = variant.fromArrays(dataset.presentKeys, dataset.values);
        this.hitProbeKeys = dataset.hitProbeKeys;
        this.probeMask = dataset.probeMask;
        this.replacementValues = new Object[hitProbeKeys.length];
        for (int i = 0; i < replacementValues.length; i++) {
            replacementValues[i] = Integer.valueOf(2_000_000 + i);
        }
        this.probeIndex = 0;
    }

    @Benchmark
    public Object putUpdateExisting() {
        int idx = probeIndex++ & probeMask;
        return map.put(hitProbeKeys[idx], replacementValues[idx]);
    }

    @Benchmark
    public Object removeAndReinsert() {
        int idx = probeIndex++ & probeMask;
        Object key = hitProbeKeys[idx];
        Object removed = map.remove(key);
        map.put(key, removed != null ? removed : replacementValues[idx]);
        return removed;
    }
}

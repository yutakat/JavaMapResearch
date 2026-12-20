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
 * Measures random-access lookup latency (ns/op) across map variants, key types, and map sizes.
 * Run with {@code -prof gc} to verify zero-allocation lookup behavior.
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 3, time = 1, timeUnit = TimeUnit.SECONDS)
@Measurement(iterations = 5, time = 1, timeUnit = TimeUnit.SECONDS)
@Fork(value = 2, jvmArgsAppend = {"-Xms1g", "-Xmx1g"})
@State(Scope.Thread)
public class MapAccessBenchmark {

    @Param({"JDK_HASH_MAP", "JDK_IMMUTABLE_MAP", "JDK_TREE_MAP", "HOT_MAP", "WORMHOLE_MAP", "ARENA_WORMHOLE_MAP", "ART_WORMHOLE_MAP", "ART_MAP", "ARENA_ART_MAP", "ELASTIC_HASH_MAP", "FUNNEL_HASH_MAP", "SWISS_HASH_MAP", "CUCKOO_HASH_MAP"})
    public MapVariant variant;

    @Param({"INTEGER", "STRING"})
    public KeyType keyType;

    @Param({"16", "1024", "65536"})
    public int size;

    private Map<Object, Object> map;
    private Object[] hitProbeKeys;
    private Object[] missProbeKeys;
    private Object[] mixedProbeKeys;
    private int probeMask;
    private int probeIndex;

    @Setup(Level.Trial)
    public void setup() {
        Dataset dataset = Dataset.generate(keyType, size);
        this.map = variant.fromArrays(dataset.presentKeys, dataset.values);
        this.hitProbeKeys = dataset.hitProbeKeys;
        this.missProbeKeys = dataset.missProbeKeys;
        this.mixedProbeKeys = dataset.mixedProbeKeys;
        this.probeMask = dataset.probeMask;
        this.probeIndex = 0;
    }

    @Benchmark
    public Object getHit() {
        return map.get(hitProbeKeys[probeIndex++ & probeMask]);
    }

    @Benchmark
    public Object getMiss() {
        return map.get(missProbeKeys[probeIndex++ & probeMask]);
    }

    @Benchmark
    public Object getMixed() {
        return map.get(mixedProbeKeys[probeIndex++ & probeMask]);
    }

    @Benchmark
    public boolean containsKeyHit() {
        return map.containsKey(hitProbeKeys[probeIndex++ & probeMask]);
    }

    @Benchmark
    public boolean containsKeyMiss() {
        return map.containsKey(missProbeKeys[probeIndex++ & probeMask]);
    }
}

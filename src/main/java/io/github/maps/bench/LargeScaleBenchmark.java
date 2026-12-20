package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.openaddr.CuckooHashMap;
import io.github.maps.impl.openaddr.ElasticHashMap;
import io.github.maps.impl.openaddr.FunnelHashMap;
import io.github.maps.impl.openaddr.SwissHashMap;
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
 * Large-scale (512K and 1M entries) lookup benchmark probing the L3-to-DRAM crossover where
 * {@code java.util.HashMap}'s 40 B/entry node graph spills the 12 MiB L3 cache while compact
 * flat open-addressed maps (~10-11 B/entry) remain far more cache-resident.
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 500, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 1, timeUnit = TimeUnit.SECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms3g", "-Xmx3g"})
@State(Scope.Thread)
public class LargeScaleBenchmark {

    @Param({"JDK_HASH_MAP", "JDK_IMMUTABLE_MAP", "ELASTIC_090", "ELASTIC_080", "FUNNEL_090", "FUNNEL_080", "SWISS_HASH_MAP", "CUCKOO_090", "CUCKOO_080"})
    public String variant;

    @Param({"INTEGER", "STRING"})
    public KeyType keyType;

    @Param({"524288", "1048576"})
    public int size;

    private Map<Object, Object> map;
    private Object[] hitProbeKeys;
    private Object[] missProbeKeys;
    private int probeMask;
    private int probeIndex;

    @Setup(Level.Trial)
    public void setup() {
        Dataset dataset = Dataset.generate(keyType, size);
        this.map = buildMap(variant, dataset);
        this.hitProbeKeys = dataset.hitProbeKeys;
        this.missProbeKeys = dataset.missProbeKeys;
        this.probeMask = dataset.probeMask;
        this.probeIndex = 0;
    }

    private static Map<Object, Object> buildMap(String v, Dataset ds) {
        return switch (v) {
            case "JDK_HASH_MAP" -> MapVariant.JDK_HASH_MAP.fromArrays(ds.presentKeys, ds.values);
            case "JDK_IMMUTABLE_MAP" -> MapVariant.JDK_IMMUTABLE_MAP.fromArrays(ds.presentKeys, ds.values);
            case "ELASTIC_090" -> ElasticHashMap.fromArrays(ds.presentKeys, ds.values, 0.90);
            case "ELASTIC_080" -> ElasticHashMap.fromArrays(ds.presentKeys, ds.values, 0.80);
            case "FUNNEL_090" -> FunnelHashMap.fromArrays(ds.presentKeys, ds.values, 0.90);
            case "FUNNEL_080" -> FunnelHashMap.fromArrays(ds.presentKeys, ds.values, 0.80);
            case "SWISS_HASH_MAP" -> SwissHashMap.fromArrays(ds.presentKeys, ds.values);
            case "CUCKOO_090" -> CuckooHashMap.fromArrays(ds.presentKeys, ds.values, 0.90);
            case "CUCKOO_080" -> CuckooHashMap.fromArrays(ds.presentKeys, ds.values, 0.80);
            default -> throw new IllegalArgumentException("Unknown variant: " + v);
        };
    }

    @Benchmark
    public Object getHit() {
        return map.get(hitProbeKeys[probeIndex++ & probeMask]);
    }

    @Benchmark
    public Object getMiss() {
        return map.get(missProbeKeys[probeIndex++ & probeMask]);
    }
}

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
 * Measures map construction time and JMH GC allocation cost ({@code gc.alloc.rate.norm}, B/op)
 * when run with {@code -prof gc}.
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.MICROSECONDS)
@Warmup(iterations = 3, time = 1, timeUnit = TimeUnit.SECONDS)
@Measurement(iterations = 5, time = 1, timeUnit = TimeUnit.SECONDS)
@Fork(value = 2, jvmArgsAppend = {"-Xms2g", "-Xmx2g"})
@State(Scope.Thread)
public class MapConstructionAndAllocationBenchmark {

    @Param({"JDK_HASH_MAP", "JDK_IMMUTABLE_MAP", "JDK_TREE_MAP", "HOT_MAP", "WORMHOLE_MAP", "ARENA_WORMHOLE_MAP", "ART_WORMHOLE_MAP", "ART_MAP", "ARENA_ART_MAP", "ELASTIC_HASH_MAP", "FUNNEL_HASH_MAP", "SWISS_HASH_MAP", "CUCKOO_HASH_MAP"})
    public MapVariant variant;

    @Param({"INTEGER", "STRING"})
    public KeyType keyType;

    @Param({"16", "1024", "65536"})
    public int size;

    private Dataset dataset;
    private Map<Object, Object> sourceMap;

    @Setup(Level.Trial)
    public void setup() {
        this.dataset = Dataset.generate(keyType, size);
        this.sourceMap = MapVariant.JDK_HASH_MAP.fromArrays(dataset.presentKeys, dataset.values);
    }

    @Benchmark
    public Map<Object, Object> buildFromEntryArray() {
        return variant.fromEntryArray(dataset.entries);
    }

    @Benchmark
    public Map<Object, Object> buildFromArraysPresized() {
        return variant.fromArrays(dataset.presentKeys, dataset.values);
    }

    @Benchmark
    public Map<Object, Object> buildFromArraysDynamic() {
        return variant.fromArraysDynamic(dataset.presentKeys, dataset.values);
    }

    @Benchmark
    public Map<Object, Object> copyOfMap() {
        return variant.copyOf(sourceMap);
    }
}

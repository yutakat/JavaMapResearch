package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.openaddr.ByteVectorSwissHashMap;
import io.github.maps.impl.openaddr.SwissHashMap;
import io.github.maps.impl.openaddr.VectorSwissHashMap;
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
 * Controlled A/B/C/D benchmark comparing 64-byte-aligned {@code MemorySegment} + Vector API
 * SwissTable variants against 8-slot SWAR {@link SwissHashMap} and {@code JDK_HASH_MAP} across
 * L1/L2 ({@code 1k, 56k, 65k}) and L3/DRAM ({@code 512k, 900k, 1M}) scales.
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 500, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 1, timeUnit = TimeUnit.SECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms3g", "-Xmx3g", "--add-modules", "jdk.incubator.vector"})
@State(Scope.Thread)
public class VectorSwissBenchmark {

    @Param({"JDK_HASH_MAP", "SWISS_SWAR_8", "SWISS_BYTEVEC_128", "SWISS_SHORTVEC_256"})
    public String variant;

    @Param({"INTEGER", "STRING"})
    public KeyType keyType;

    @Param({"1024", "56000", "65536", "900000", "1048576"})
    public int size;

    private Map<Object, Object> map;
    private Object[] hitProbeKeys;
    private Object[] missProbeKeys;
    private int probeMask;
    private int probeIndex;

    @Setup(Level.Trial)
    public void setup() {
        Dataset ds = Dataset.generate(keyType, size);
        this.map = switch (variant) {
            case "JDK_HASH_MAP" -> MapVariant.JDK_HASH_MAP.fromArrays(ds.presentKeys, ds.values);
            case "SWISS_SWAR_8" -> SwissHashMap.fromArrays(ds.presentKeys, ds.values);
            case "SWISS_BYTEVEC_128" -> ByteVectorSwissHashMap.fromArrays(ds.presentKeys, ds.values);
            case "SWISS_SHORTVEC_256" -> VectorSwissHashMap.fromArrays(ds.presentKeys, ds.values);
            default -> throw new IllegalArgumentException("Unknown variant: " + variant);
        };
        this.hitProbeKeys = ds.hitProbeKeys;
        this.missProbeKeys = ds.missProbeKeys;
        this.probeMask = ds.probeMask;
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
}

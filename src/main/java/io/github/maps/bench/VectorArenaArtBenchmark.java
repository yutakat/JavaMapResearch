package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.ArenaArtMap;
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

import java.util.concurrent.TimeUnit;

/**
 * Controlled A/B benchmark for {@link ArenaArtMap} comparing 128-bit SIMD ({@code ByteVector.SPECIES_128},
 * default when {@code --add-modules jdk.incubator.vector} is present) vs. the zero-flag branchless
 * 16-bit SWAR fallback ({@code -Dio.github.maps.art.disableVector=true}).
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 500, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 1, timeUnit = TimeUnit.SECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms1g", "-Xmx1g", "--add-modules", "jdk.incubator.vector"})
@State(Scope.Thread)
public class VectorArenaArtBenchmark {

    @Param({"INTEGER", "STRING", "UUID", "SFDC_ID18", "URL"})
    public KeyType keyType;

    @Param({"65536"})
    public int size;

    private ArenaArtMap<Object, Object> map;
    private Object[] hitProbeKeys;
    private Object[] missProbeKeys;
    private int probeMask;
    private int probeIndex;

    @Setup(Level.Trial)
    public void setup() {
        Dataset ds = Dataset.generate(keyType, size);
        this.map = ArenaArtMap.fromArrays(ds.presentKeys, ds.values);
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

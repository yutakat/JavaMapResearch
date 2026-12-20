package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.hope.HopeEncoder;
import io.github.maps.impl.hope.HopeImmutableArtMap;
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
import org.openjdk.jmh.infra.Blackhole;

import java.util.concurrent.TimeUnit;

/**
 * JMH benchmark suite comparing {@link HopeImmutableArtMap} in {@code SINGLE_CHAR} and {@code ALM}
 * modes across {@code STRING}, {@code UUID}, {@code SFDC_ID18}, and {@code URL} at {@code N = 65,536}.
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 500, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 1, timeUnit = TimeUnit.SECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms1g", "-Xmx1g", "--add-modules", "jdk.incubator.vector"})
@State(Scope.Thread)
public class HopeImmutableArtBenchmark {

    @Param({"SINGLE_CHAR", "ALM"})
    public HopeEncoder.Mode mode;

    @Param({"STRING", "UUID", "SFDC_ID18", "URL"})
    public KeyType keyType;

    @Param({"65536"})
    public int size;

    private Dataset dataset;
    private HopeImmutableArtMap<Object> map;
    private Object[] hitProbeKeys;
    private Object[] missProbeKeys;
    private int probeMask;
    private int probeIndex;

    @Setup(Level.Trial)
    public void setup() {
        this.dataset = Dataset.generate(keyType, size);
        this.map = HopeImmutableArtMap.fromObjectArrays(dataset.presentKeys, dataset.values, mode);
        this.hitProbeKeys = dataset.hitProbeKeys;
        this.missProbeKeys = dataset.missProbeKeys;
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
    @OutputTimeUnit(TimeUnit.MICROSECONDS)
    public void iterateForEach(Blackhole bh) {
        map.forEach((k, v) -> {
            bh.consume(k);
            bh.consume(v);
        });
    }

    @Benchmark
    @OutputTimeUnit(TimeUnit.MICROSECONDS)
    public Object buildFromArraysPresized() {
        return HopeImmutableArtMap.fromObjectArrays(dataset.presentKeys, dataset.values, mode);
    }
}

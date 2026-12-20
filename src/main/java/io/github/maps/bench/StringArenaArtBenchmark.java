package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.StringArenaArtMap;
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
 * JMH benchmark suite for key-absorbing {@link StringArenaArtMap} across {@code STRING},
 * {@code UUID}, {@code SFDC_ID18}, and {@code URL} at {@code N = 65,536}.
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 500, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 1, timeUnit = TimeUnit.SECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms1g", "-Xmx1g", "--add-modules", "jdk.incubator.vector"})
@State(Scope.Thread)
public class StringArenaArtBenchmark {

    @Param({"STRING", "UUID", "SFDC_ID18", "URL"})
    public KeyType keyType;

    @Param({"65536"})
    public int size;

    private Dataset dataset;
    private StringArenaArtMap<Object> map;
    private Object[] hitProbeKeys;
    private Object[] missProbeKeys;
    private int probeMask;
    private int probeIndex;
    private int updateCounter;

    @Setup(Level.Trial)
    public void setup() {
        this.dataset = Dataset.generate(keyType, size);
        this.map = StringArenaArtMap.fromObjectArrays(dataset.presentKeys, dataset.values);
        this.hitProbeKeys = dataset.hitProbeKeys;
        this.missProbeKeys = dataset.missProbeKeys;
        this.probeMask = dataset.probeMask;
        this.probeIndex = 0;
        this.updateCounter = 0;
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
    public Object putUpdateExisting() {
        String k = (String) hitProbeKeys[probeIndex++ & probeMask];
        return map.put(k, dataset.values[updateCounter++ & (dataset.values.length - 1)]);
    }

    @Benchmark
    public Object removeAndReinsert() {
        String k = (String) hitProbeKeys[probeIndex++ & probeMask];
        Object prev = map.remove(k);
        return map.put(k, prev);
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
        return StringArenaArtMap.fromObjectArrays(dataset.presentKeys, dataset.values);
    }
}

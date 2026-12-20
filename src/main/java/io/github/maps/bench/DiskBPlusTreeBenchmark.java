package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.disk.Codec;
import io.github.maps.disk.Codecs;
import io.github.maps.disk.DiskMap;
import io.github.maps.disk.DiskMapVariant;
import io.github.maps.disk.StorageMode;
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
import org.openjdk.jmh.annotations.TearDown;
import org.openjdk.jmh.annotations.Warmup;
import org.openjdk.jmh.infra.Blackhole;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Arrays;
import java.util.concurrent.TimeUnit;

/**
 * Benchmarks on-disk {@link DiskMap} implementations across storage backends
 * ({@code FILE_CHANNEL}, {@code MMAP}, {@code IN_MEMORY}), buffer-pool regimes
 * (warm resident vs. constrained evicting cache), and key distributions.
 *
 * <p>Run with {@code -prof gc} to measure heap allocation per operation.
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 1, timeUnit = TimeUnit.SECONDS)
@Measurement(iterations = 3, time = 1, timeUnit = TimeUnit.SECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms1g", "-Xmx1g"})
@State(Scope.Thread)
public class DiskBPlusTreeBenchmark {

    @Param({"BPLUS_TREE", "ROART", "HYBRID_ART", "LSM_TREE"})
    public DiskMapVariant variant;

    @Param({"FILE_CHANNEL", "MMAP", "IN_MEMORY"})
    public StorageMode storageMode;

    @Param({"4096", "64"})
    public int bufferPoolPages;

    @Param({"INTEGER", "STRING"})
    public KeyType keyType;

    @Param({"65536"})
    public int size;

    private Path tempFile;
    private DiskMap<Object, Integer> map;
    private Object[] hitProbeKeys;
    private Object[] missProbeKeys;
    private Object[] rangeStarts;
    private Object[] rangeEnds;
    private int probeMask;
    private int probeIndex;
    private int rangeIndex;

    @Setup(Level.Trial)
    @SuppressWarnings("unchecked")
    public void setup() throws IOException {
        Dataset ds = Dataset.generate(keyType, size);
        this.tempFile = Files.createTempFile("bptree-bench-", ".db");
        Files.deleteIfExists(this.tempFile);

        Codec<Object> keyCodec = (keyType == KeyType.INTEGER)
                ? (Codec<Object>) (Codec<?>) Codecs.intOrderPreserving()
                : (Codec<Object>) (Codec<?>) Codecs.utf8String();

        this.map = variant.open(
                tempFile,
                keyCodec,
                Codecs.int32(),
                4096,
                bufferPoolPages,
                storageMode);

        for (int i = 0; i < ds.size; i++) {
            map.put(ds.presentKeys[i], i);
        }
        map.sync();

        this.hitProbeKeys = ds.hitProbeKeys;
        this.missProbeKeys = ds.missProbeKeys;
        this.probeMask = ds.probeMask;
        this.probeIndex = 0;

        // Precompute 1024 sorted 64-entry range bounds for rangeScan64
        Object[] sorted = Arrays.copyOf(ds.presentKeys, ds.size);
        Arrays.sort(sorted);
        int rangeCount = 1024;
        this.rangeStarts = new Object[rangeCount];
        this.rangeEnds = new Object[rangeCount];
        int maxStart = Math.max(1, ds.size - 65);
        for (int i = 0; i < rangeCount; i++) {
            int startIdx = (int) (((long) i * maxStart) / rangeCount);
            this.rangeStarts[i] = sorted[startIdx];
            this.rangeEnds[i] = sorted[Math.min(ds.size - 1, startIdx + 64)];
        }
        this.rangeIndex = 0;
    }

    @TearDown(Level.Trial)
    public void tearDown() throws IOException {
        if (map != null) {
            map.close();
        }
        if (tempFile != null) {
            Files.deleteIfExists(tempFile);
        }
    }

    @Benchmark
    public Integer getHit() {
        return map.get(hitProbeKeys[probeIndex++ & probeMask]);
    }

    @Benchmark
    public Integer getMiss() {
        return map.get(missProbeKeys[probeIndex++ & probeMask]);
    }

    @Benchmark
    public Integer putUpdate() {
        int idx = probeIndex++ & probeMask;
        return map.put(hitProbeKeys[idx], idx);
    }

    @Benchmark
    public void rangeScan64(Blackhole bh) {
        int idx = rangeIndex++ & 1023;
        map.scanRange(rangeStarts[idx], rangeEnds[idx], (k, v) -> {
            bh.consume(k);
            bh.consume(v);
        });
    }
}

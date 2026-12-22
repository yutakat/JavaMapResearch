package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.disk.Codecs;
import io.github.maps.disk.StorageMode;
import io.github.maps.impl.lsm.LsmConfig;
import io.github.maps.impl.lsm.LsmDiskMap;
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
 * Benchmarks LSM-Tree SSTable filters ({@code BLOOM} vs. path-compressed {@code SURF_BASE},
 * {@code SURF_HASH}, {@code SURF_REAL}, {@code SURF_MIXED}) and bottom-level archive compression
 * modes ({@code RAW}, {@code SUFFIX_HOPE_SC}, {@code SUFFIX_HOPE_ALM}, {@code SUFFIX_OPT_HOPE},
 * {@code SUFFIX_OPT_HOPE_12}, {@code SUFFIX_ONPAIR16_HOPE}) on hierarchical {@code URL} keys.
 *
 * <p>Includes {@link #emptyRangeScan} (querying all revisions of a non-existent document ID),
 * directly showcasing SuRF's range-filtering advantage over Bloom filters.
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 500, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 500, timeUnit = TimeUnit.MILLISECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms1g", "-Xmx1g"})
@State(Scope.Thread)
public class DiskLsmSurfHopeBenchmark {

    @Param({"BLOOM", "SURF_BASE", "SURF_HASH", "SURF_REAL", "SURF_MIXED"})
    public LsmConfig.FilterType filterType;

    @Param({"RAW", "SUFFIX_HOPE_SC", "SUFFIX_HOPE_ALM", "SUFFIX_OPT_HOPE", "SUFFIX_OPT_HOPE_12", "SUFFIX_ONPAIR16_HOPE"})
    public LsmConfig.ArchiveCompression archiveCompression;

    @Param({"MMAP"})
    public StorageMode storageMode;

    @Param({"4096", "64"})
    public int bufferPoolPages;

    @Param({"65536"})
    public int size;

    private Path tempFile;
    private LsmDiskMap<String, Integer> map;
    private String[] hitProbeKeys;
    private String[] missProbeKeys;
    private String[] emptyRangeStarts;
    private String[] emptyRangeEnds;
    private String[] rangeStarts;
    private String[] rangeEnds;
    private int probeMask;
    private int probeIndex;
    private int rangeIndex;

    @Setup(Level.Trial)
    public void setup() throws IOException {
        Dataset ds = Dataset.generate(KeyType.URL, size);
        String[] present = Arrays.copyOf(ds.presentKeys, ds.size, String[].class);

        this.tempFile = Files.createTempFile("lsm-surf-bench-", ".db");
        Files.deleteIfExists(this.tempFile);

        LsmConfig cfg = new LsmConfig(4096, bufferPoolPages, storageMode)
                .withArchiveCompression(archiveCompression)
                .withFilterType(filterType);
        this.map = LsmDiskMap.open(tempFile, Codecs.utf8String(), Codecs.int32(), cfg);

        for (int i = 0; i < present.length; i++) {
            map.put(present[i], i);
        }
        map.compactAll();
        map.sync();

        this.hitProbeKeys = Arrays.copyOf(ds.hitProbeKeys, ds.hitProbeKeys.length, String[].class);
        this.missProbeKeys = Arrays.copyOf(ds.missProbeKeys, ds.missProbeKeys.length, String[].class);
        this.probeMask = ds.probeMask;
        this.probeIndex = 0;

        // Build guaranteed-empty document-revision range queries:
        // Each missing URL has a unique 8-hex document ID <seg1> absent from present URLs,
        // so [<prefix><seg1>-0000, <prefix><seg1>-ffff) is a realistic empty range query.
        int emptyCount = 1024;
        this.emptyRangeStarts = new String[emptyCount];
        this.emptyRangeEnds = new String[emptyCount];
        for (int i = 0; i < emptyCount; i++) {
            String mk = missProbeKeys[i & probeMask];
            int dashIdx = mk.lastIndexOf('-');
            // ".../<seg1>-<seg2>/rev-NN": lastIndexOf('-') is "rev-NN", find the '-' before <seg2>
            int slashRev = mk.lastIndexOf("/rev-");
            int docDash = mk.lastIndexOf('-', slashRev);
            String docPrefix = mk.substring(0, docDash + 1);
            this.emptyRangeStarts[i] = docPrefix + "0000/rev-00";
            this.emptyRangeEnds[i] = docPrefix + "ffff/rev-99";
        }

        String[] sorted = Arrays.copyOf(present, present.length);
        Arrays.sort(sorted);
        int rangeCount = 1024;
        this.rangeStarts = new String[rangeCount];
        this.rangeEnds = new String[rangeCount];
        int maxStart = Math.max(1, sorted.length - 65);
        for (int i = 0; i < rangeCount; i++) {
            int startIdx = (int) (((long) i * maxStart) / rangeCount);
            this.rangeStarts[i] = sorted[startIdx];
            this.rangeEnds[i] = sorted[Math.min(sorted.length - 1, startIdx + 64)];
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
    public void emptyRangeScan(Blackhole bh) {
        int idx = rangeIndex++ & 1023;
        map.scanRange(emptyRangeStarts[idx], emptyRangeEnds[idx], (k, v) -> {
            bh.consume(k);
            bh.consume(v);
        });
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

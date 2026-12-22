package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.disk.Codec;
import io.github.maps.disk.Codecs;
import io.github.maps.disk.DiskMap;
import io.github.maps.disk.DiskMapVariant;
import io.github.maps.disk.HopeStringCodec;
import io.github.maps.disk.StorageMode;
import io.github.maps.impl.hope.HopeEncoder;
import io.github.maps.impl.hybridart.HybridArtConfig;
import io.github.maps.impl.hybridart.HybridArtDiskMap;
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
 * 9-way benchmark evaluating HOPE order-preserving key compression ({@code RAW_UTF8},
 * {@code HOPE_SINGLE_CHAR}, {@code HOPE_ALM}) across all on-disk ordered map variants
 * ({@code BPLUS_TREE}, {@code ROART}, {@code HYBRID_ART}) on long hierarchical {@code URL} keys.
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 1, timeUnit = TimeUnit.SECONDS)
@Measurement(iterations = 3, time = 1, timeUnit = TimeUnit.SECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms1g", "-Xmx1g"})
@State(Scope.Thread)
public class DiskUrlHopeBenchmark {

    public enum KeyCompression {
        RAW_UTF8,
        HOPE_SINGLE_CHAR,
        HOPE_ALM,
        SUFFIX_HOPE_SC,
        SUFFIX_HOPE_ALM,
        SUFFIX_OPT_HOPE,
        SUFFIX_OPT_HOPE_12,
        SUFFIX_ONPAIR16_HOPE
    }

    @Param({"BPLUS_TREE", "ROART", "HYBRID_ART", "LSM_TREE"})
    public DiskMapVariant variant;

    @Param({"RAW_UTF8", "HOPE_SINGLE_CHAR", "HOPE_ALM"})
    public KeyCompression compression;

    @Param({"MMAP"})
    public StorageMode storageMode;

    @Param({"4096", "64"})
    public int bufferPoolPages;

    @Param({"65536"})
    public int size;

    private Path tempFile;
    private DiskMap<String, Integer> map;
    private String[] hitProbeKeys;
    private String[] missProbeKeys;
    private String[] rangeStarts;
    private String[] rangeEnds;
    private int probeMask;
    private int probeIndex;
    private int rangeIndex;

    @Setup(Level.Trial)
    public void setup() throws IOException {
        Dataset ds = Dataset.generate(KeyType.URL, size);
        String[] present = Arrays.copyOf(ds.presentKeys, ds.size, String[].class);

        this.tempFile = Files.createTempFile("url-hope-bench-", ".db");
        Files.deleteIfExists(this.tempFile);

        if (variant == DiskMapVariant.LSM_TREE) {
            LsmConfig.ArchiveCompression archComp = switch (compression) {
                case RAW_UTF8 -> LsmConfig.ArchiveCompression.RAW;
                case SUFFIX_HOPE_SC, HOPE_SINGLE_CHAR -> LsmConfig.ArchiveCompression.SUFFIX_HOPE_SC;
                case SUFFIX_HOPE_ALM, HOPE_ALM -> LsmConfig.ArchiveCompression.SUFFIX_HOPE_ALM;
                case SUFFIX_OPT_HOPE -> LsmConfig.ArchiveCompression.SUFFIX_OPT_HOPE;
                case SUFFIX_OPT_HOPE_12 -> LsmConfig.ArchiveCompression.SUFFIX_OPT_HOPE_12;
                case SUFFIX_ONPAIR16_HOPE -> LsmConfig.ArchiveCompression.SUFFIX_ONPAIR16_HOPE;
            };
            LsmConfig cfg = new LsmConfig(4096, bufferPoolPages, storageMode)
                    .withArchiveCompression(archComp);
            this.map = LsmDiskMap.open(tempFile, Codecs.utf8String(), Codecs.int32(), cfg);
        } else if (compression == KeyCompression.SUFFIX_HOPE_SC
                || compression == KeyCompression.SUFFIX_HOPE_ALM
                || compression == KeyCompression.SUFFIX_OPT_HOPE
                || compression == KeyCompression.SUFFIX_OPT_HOPE_12
                || compression == KeyCompression.SUFFIX_ONPAIR16_HOPE) {
            HopeEncoder.Mode m = switch (compression) {
                case SUFFIX_HOPE_SC -> HopeEncoder.Mode.SINGLE_CHAR;
                case SUFFIX_HOPE_ALM -> HopeEncoder.Mode.ALM;
                case SUFFIX_OPT_HOPE -> HopeEncoder.Mode.OPT_HOPE;
                case SUFFIX_OPT_HOPE_12 -> HopeEncoder.Mode.OPT_HOPE_12;
                case SUFFIX_ONPAIR16_HOPE -> HopeEncoder.Mode.ONPAIR16_HOPE;
                default -> throw new IllegalStateException();
            };
            HopeEncoder sufEnc = HopeEncoder.trainSuffixes(present, present.length, m, true);
            HybridArtConfig cfg = new HybridArtConfig(4096, bufferPoolPages, storageMode, sufEnc);
            this.map = HybridArtDiskMap.open(tempFile, Codecs.utf8String(), Codecs.int32(), cfg);
        } else {
            Codec<String> keyCodec = switch (compression) {
                case RAW_UTF8 -> Codecs.utf8String();
                case HOPE_SINGLE_CHAR -> HopeStringCodec.train(present, present.length, HopeEncoder.Mode.SINGLE_CHAR, true);
                case HOPE_ALM -> HopeStringCodec.train(present, present.length, HopeEncoder.Mode.ALM, true);
                default -> throw new IllegalStateException();
            };
            this.map = variant.open(
                    tempFile,
                    keyCodec,
                    Codecs.int32(),
                    4096,
                    bufferPoolPages,
                    storageMode);
        }

        for (int i = 0; i < present.length; i++) {
            map.put(present[i], i);
        }
        if (map instanceof LsmDiskMap<?, ?> lsm) {
            lsm.compactAll();
        }
        map.sync();

        this.hitProbeKeys = Arrays.copyOf(ds.hitProbeKeys, ds.hitProbeKeys.length, String[].class);
        this.missProbeKeys = Arrays.copyOf(ds.missProbeKeys, ds.missProbeKeys.length, String[].class);
        this.probeMask = ds.probeMask;
        this.probeIndex = 0;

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

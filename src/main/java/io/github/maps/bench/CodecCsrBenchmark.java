package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.StringArenaArtMap;
import io.github.maps.impl.csr.SwissCsrStringMap;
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
import org.openjdk.jol.info.GraphLayout;

import java.util.concurrent.TimeUnit;

/**
 * Head-to-head JOL &amp; JMH ({@code -prof gc}) benchmark comparing string compression codecs
 * inside 1-level {@link SwissCsrStringMap}:
 * {@code PACKED_RAW}, {@code HOPE_ALM}, {@code BLOCK_PREFIX_RAW}, {@code BLOCK_PREFIX_SC},
 * {@code FSST}, {@code FSST12}, {@code BLOCK_PREFIX_FSST}, and {@code BLOCK_PREFIX_FSST12}.
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 400, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 600, timeUnit = TimeUnit.MILLISECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms2g", "-Xmx2g", "--add-modules", "jdk.incubator.vector"})
public class CodecCsrBenchmark {

    @State(Scope.Benchmark)
    public static class BenchState {
        @Param({"HOPE_ALM", "BLOCK_PREFIX_SC", "FSST", "FSST12", "BLOCK_PREFIX_FSST", "BLOCK_PREFIX_FSST12"})
        public SwissCsrStringMap.Mode mode;

        @Param({"STRING", "UUID", "SFDC_ID18", "URL"})
        public KeyType keyType;

        @Param({"65536"})
        public int size;

        StringArenaArtMap<Object> sourceArt;
        SwissCsrStringMap<Object> csrMap;
        String[] hitKeys;
        String[] missKeys;
        int probeMask;
        int hitCursor;
        int missCursor;

        @Setup(Level.Trial)
        public void setup() {
            Dataset ds = Dataset.generate(keyType, size);
            StringArenaArtMap<Object> art = new StringArenaArtMap<>();
            for (int i = 0; i < ds.presentKeys.length; i++) {
                art.put((String) ds.presentKeys[i], ds.values[i]);
            }
            this.sourceArt = art;
            this.csrMap = SwissCsrStringMap.fromStringArenaArt(art, mode);
            this.hitKeys = new String[ds.hitProbeKeys.length];
            for (int i = 0; i < hitKeys.length; i++) {
                hitKeys[i] = (String) ds.hitProbeKeys[i];
            }
            this.missKeys = new String[ds.missProbeKeys.length];
            for (int i = 0; i < missKeys.length; i++) {
                missKeys[i] = (String) ds.missProbeKeys[i];
            }
            this.probeMask = ds.probeMask;
        }
    }

    @Benchmark
    public Object getHit(BenchState s) {
        return s.csrMap.get(s.hitKeys[s.hitCursor++ & s.probeMask]);
    }

    @Benchmark
    public Object getMiss(BenchState s) {
        return s.csrMap.get(s.missKeys[s.missCursor++ & s.probeMask]);
    }

    @Benchmark
    @OutputTimeUnit(TimeUnit.MILLISECONDS)
    public void iterateForEach(BenchState s, Blackhole bh) {
        s.csrMap.forEach((k, v) -> {
            bh.consume(k);
            bh.consume(v);
        });
    }

    @Benchmark
    @OutputTimeUnit(TimeUnit.MILLISECONDS)
    public Object freezeFromArt(BenchState s) {
        return SwissCsrStringMap.fromStringArenaArt(s.sourceArt, s.mode);
    }

    /** Prints OpenJDK JOL total-heap, no-val heap, object count, and freeze latency for all modes. */
    public static void main(String[] args) {
        int n = 65536;
        KeyType[] keyTypes = {KeyType.STRING, KeyType.UUID, KeyType.SFDC_ID18, KeyType.URL};
        SwissCsrStringMap.Mode[] modes = SwissCsrStringMap.Mode.values();

        for (KeyType kt : keyTypes) {
            Dataset ds = Dataset.generate(kt, n);
            StringArenaArtMap<Object> art = new StringArenaArtMap<>();
            long rawBytes = 0;
            for (int i = 0; i < n; i++) {
                String k = (String) ds.presentKeys[i];
                rawBytes += k.length();
                art.put(k, ds.values[i]);
            }
            GraphLayout valsOnly = GraphLayout.parseInstance((Object) ds.values);

            System.out.printf("%n=== 1-Level SwissCsr Codec JOL (KeyType: %s, N=%d, avgRaw=%.1f B) ===%n",
                    kt, n, rawBytes / (double) n);
            System.out.printf("%-22s %10s %10s %10s %9s %9s%n",
                    "Mode", "Tot(B/ent)", "NoVal(B/e)", "Map+Key(B)", "Objs", "Freeze(ms)");
            System.out.println("-".repeat(76));

            for (SwissCsrStringMap.Mode m : modes) {
                // Warm once then time
                SwissCsrStringMap.fromStringArenaArt(art, m);
                long t0 = System.nanoTime();
                SwissCsrStringMap<Object> map = SwissCsrStringMap.fromStringArenaArt(art, m);
                double ms = (System.nanoTime() - t0) / 1e6;

                GraphLayout total = GraphLayout.parseInstance(map);
                GraphLayout vals = GraphLayout.parseInstance((Object) ds.values);
                GraphLayout noVal = total.subtract(vals);
                System.out.printf("%-22s %10.2f %10.2f %10d %9d %9.1f%n",
                        m.name(),
                        total.totalSize() / (double) n,
                        noVal.totalSize() / (double) n,
                        noVal.totalSize(),
                        noVal.totalCount(),
                        ms);
            }
        }
    }
}

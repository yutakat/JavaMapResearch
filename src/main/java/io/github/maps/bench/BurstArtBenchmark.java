package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.BurstArtMap;
import io.github.maps.impl.art.BurstArtMap.SuffixMode;
import io.github.maps.impl.art.StringArenaArtMap;
import io.github.maps.impl.csr.SwissCsrStringMap;
import io.github.maps.impl.wormhole.StringArtWormholeMap;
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

import java.util.Arrays;
import java.util.Map;
import java.util.TreeMap;
import java.util.concurrent.TimeUnit;

/**
 * Head-to-head JOL memory, dynamic build/compact time, and JMH ({@code -prof gc}) benchmark
 * for {@link BurstArtMap} ({@code StringArenaArtMap} + {@code TAG_NODEWH} burst leaf) against
 * {@link StringArenaArtMap}, {@link StringArtWormholeMap}, {@link SwissCsrStringMap}, and {@link TreeMap}.
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 250, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 400, timeUnit = TimeUnit.MILLISECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms2g", "-Xmx2g", "--add-modules", "jdk.incubator.vector"})
public class BurstArtBenchmark {

    public enum Subject {
        STRING_ARENA_ART,
        BURST_32_DYN,
        BURST_64_DYN,
        BURST_32_COMPACT,
        BURST_64_COMPACT,
        BURST_64_COMPACT_HOPE,
        SAW_ART_RAW,
        SWISS_CSR_ONPAIR
    }

    @State(Scope.Benchmark)
    public static class BenchState {
        @Param({
                "STRING_ARENA_ART",
                "BURST_32_DYN", "BURST_64_DYN",
                "BURST_32_COMPACT", "BURST_64_COMPACT", "BURST_64_COMPACT_HOPE",
                "SAW_ART_RAW", "SWISS_CSR_ONPAIR"
        })
        public Subject subject;

        @Param({"UUID", "URL", "ZIPF_TEXT", "ZIPF_URL"})
        public KeyType keyType;

        @Param({"65536"})
        public int size;

        Map<String, Object> map;
        String[] uniformHits;
        String[] zipfHits;
        String[] lateMisses;
        int probeMask;
        int c0, c1, c2;

        @Setup(Level.Trial)
        public void setup() {
            Dataset ds = Dataset.generate(keyType, size);
            StringArenaArtMap<Object> art = new StringArenaArtMap<>();
            for (int i = 0; i < ds.presentKeys.length; i++) {
                art.put((String) ds.presentKeys[i], ds.values[i]);
            }
            this.map = switch (subject) {
                case STRING_ARENA_ART -> art;
                case BURST_32_DYN -> BurstArtMap.fromObjectArrays(ds.presentKeys, ds.values, 32);
                case BURST_64_DYN -> BurstArtMap.fromObjectArrays(ds.presentKeys, ds.values, 64);
                case BURST_32_COMPACT -> BurstArtMap.fromStringArenaArt(art, 32, SuffixMode.RAW);
                case BURST_64_COMPACT -> BurstArtMap.fromStringArenaArt(art, 64, SuffixMode.RAW);
                case BURST_64_COMPACT_HOPE -> BurstArtMap.fromStringArenaArt(art, 64, SuffixMode.SUFFIX_ONPAIR16_HOPE);
                case SAW_ART_RAW -> StringArtWormholeMap.fromStringArenaArt(art, StringArtWormholeMap.SuffixMode.RAW);
                case SWISS_CSR_ONPAIR -> SwissCsrStringMap.fromStringArenaArt(art, SwissCsrStringMap.Mode.ONPAIR);
            };
            this.uniformHits = toStrings(ds.hitProbeKeys);
            this.zipfHits = toStrings(ds.zipfHitProbeKeys);
            this.lateMisses = toStrings(ds.lateMissProbeKeys);
            this.probeMask = ds.probeMask;
        }

        private static String[] toStrings(Object[] src) {
            String[] out = new String[src.length];
            for (int i = 0; i < src.length; i++) out[i] = (String) src[i];
            return out;
        }
    }

    @Benchmark
    public Object getHitUniform(BenchState s) {
        return s.map.get(s.uniformHits[s.c0++ & s.probeMask]);
    }

    @Benchmark
    public Object getHitZipf(BenchState s) {
        return s.map.get(s.zipfHits[s.c1++ & s.probeMask]);
    }

    @Benchmark
    public Object getMissLate(BenchState s) {
        return s.map.get(s.lateMisses[s.c2++ & s.probeMask]);
    }

    @Benchmark
    @OutputTimeUnit(TimeUnit.MILLISECONDS)
    public long iterateForEach(BenchState s, Blackhole bh) {
        long[] sum = new long[1];
        s.map.forEach((k, v) -> sum[0] += k.length() + ((Integer) v));
        bh.consume(sum[0]);
        return sum[0];
    }

    /* ===================== Standalone JOL Memory + Build Time Report ===================== */

    public static void main(String[] args) {
        int n = args.length > 0 ? Integer.parseInt(args[0]) : 65536;
        KeyType[] keyTypes = {KeyType.STRING, KeyType.UUID, KeyType.URL, KeyType.ZIPF_TEXT, KeyType.ZIPF_URL};

        System.out.printf("=== BurstArtMap JOL Memory & Build-Time Report (N = %,d) ===%n", n);
        System.out.println("Format: Total B/ent (No-Val B/ent) | Objects | Build/Compact ms | NodeStats [wh,leaf,n1,n4,n16,n48,n256]");

        for (KeyType kt : keyTypes) {
            Dataset ds = Dataset.generate(kt, n);
            double avgKeyBytes = 0;
            for (Object k : ds.presentKeys) avgKeyBytes += ((String) k).length();
            avgKeyBytes /= n;
            System.out.printf("%n--- KeyType = %s (avg raw key = %.1f B) ---%n", kt, avgKeyBytes);

            // Warmup JIT once on first key type
            if (kt == KeyType.STRING) {
                BurstArtMap.fromObjectArrays(ds.presentKeys, ds.values, 32).compact();
            }

            long t0 = System.nanoTime();
            TreeMap<String, Object> tm = new TreeMap<>();
            for (int i = 0; i < n; i++) tm.put((String) ds.presentKeys[i], ds.values[i]);
            report("TREE_MAP (ref)", tm, n, (System.nanoTime() - t0) / 1e6, null);

            t0 = System.nanoTime();
            StringArenaArtMap<Object> art = StringArenaArtMap.fromObjectArrays(ds.presentKeys, ds.values);
            report("STRING_ARENA_ART", art, n, (System.nanoTime() - t0) / 1e6, null);

            for (int b : new int[]{16, 32, 64}) {
                t0 = System.nanoTime();
                BurstArtMap<Object> dyn = BurstArtMap.fromObjectArrays(ds.presentKeys, ds.values, b);
                double dynMs = (System.nanoTime() - t0) / 1e6;
                report("BURST_" + b + "_DYN (RAW)", dyn, n, dynMs, dyn.nodeStats());
            }

            for (int b : new int[]{32, 64}) {
                BurstArtMap<Object> m = BurstArtMap.fromObjectArrays(ds.presentKeys, ds.values, b);
                t0 = System.nanoTime();
                m.compact(SuffixMode.RAW);
                double cMs = (System.nanoTime() - t0) / 1e6;
                report("BURST_" + b + "_COMPACT (RAW)", m, n, cMs, m.nodeStats());
            }

            t0 = System.nanoTime();
            BurstArtMap<Object> cSc = BurstArtMap.fromStringArenaArt(art, 64, SuffixMode.SUFFIX_HOPE_SC);
            report("BURST_64_ART:HOPE_SC", cSc, n, (System.nanoTime() - t0) / 1e6, cSc.nodeStats());

            t0 = System.nanoTime();
            BurstArtMap<Object> cOp = BurstArtMap.fromStringArenaArt(art, 64, SuffixMode.SUFFIX_ONPAIR16_HOPE);
            report("BURST_64_ART:ONPAIR16_HOPE", cOp, n, (System.nanoTime() - t0) / 1e6, cOp.nodeStats());

            t0 = System.nanoTime();
            StringArtWormholeMap<Object> sawRaw = StringArtWormholeMap.fromStringArenaArt(
                    art, StringArtWormholeMap.SuffixMode.RAW);
            report("SAW_ART:RAW (ref)", sawRaw, n, (System.nanoTime() - t0) / 1e6, null);

            t0 = System.nanoTime();
            StringArtWormholeMap<Object> sawOp = StringArtWormholeMap.fromStringArenaArt(
                    art, StringArtWormholeMap.SuffixMode.SUFFIX_ONPAIR16_HOPE);
            report("SAW_ART:ONPAIR16_HOPE (ref)", sawOp, n, (System.nanoTime() - t0) / 1e6, null);
        }
    }

    private static void report(String label, Object map, int n, double ms, int[] stats) {
        GraphLayout gl = GraphLayout.parseInstance(map);
        double total = (double) gl.totalSize() / n;
        double noVal = total - 16.0;
        String st = (stats != null) ? Arrays.toString(stats) : "-";
        System.out.printf("  %-28s : %6.2f B/ent (%6.2f no-val) | %7d objs | %6.1f ms | %s%n",
                label, total, noVal, gl.totalCount(), ms, st);
    }
}

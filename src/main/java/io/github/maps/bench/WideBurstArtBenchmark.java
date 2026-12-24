package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.BurstArtMap;
import io.github.maps.impl.art.BurstArtMap.SuffixMode;
import io.github.maps.impl.art.StringArenaArtMap;
import io.github.maps.impl.art.WideBurstArtMap;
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
import java.util.HashSet;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.concurrent.TimeUnit;

/**
 * Head-to-head JOL + JMH ({@code -prof gc}) comparison of {@link WideBurstArtMap}
 * ({@code Node8/32/128P/256 + TAG_NODEWH}) vs. {@link BurstArtMap}
 * ({@code Node4/16/48/256 + TAG_NODEWH}) vs. {@link StringArenaArtMap}.
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 250, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 400, timeUnit = TimeUnit.MILLISECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms2g", "-Xmx2g", "--add-modules", "jdk.incubator.vector"})
public class WideBurstArtBenchmark {

    public enum Subject {
        STRING_ARENA_ART,
        BURST_64_DYN,
        WIDE_BURST_64_DYN,
        BURST_64_COMPACT,
        WIDE_BURST_64_COMPACT
    }

    public enum BenchDataset {
        UUID,
        ZIPF_TEXT,
        ZIPF_URL,
        DENSE_ASCII94
    }

    private record LoadedData(
            Object[] keys, Object[] vals,
            String[] uniformHits, String[] zipfHits, String[] lateMisses, int probeMask
    ) {
        static LoadedData load(BenchDataset dsType, int n) {
            if (dsType != BenchDataset.DENSE_ASCII94) {
                Dataset ds = Dataset.generate(KeyType.valueOf(dsType.name()), n);
                return new LoadedData(ds.presentKeys, ds.values,
                        toStrings(ds.hitProbeKeys), toStrings(ds.zipfHitProbeKeys),
                        toStrings(ds.lateMissProbeKeys), ds.probeMask);
            }
            return generateDenseAscii94(n);
        }

        static LoadedData generateDenseAscii94(int n) {
            Random rng = new Random(0xD3A5E94L ^ n);
            Object[] keys = new Object[n];
            Object[] vals = new Object[n];
            Set<String> seen = new HashSet<>(n * 2);
            char[] alpha = new char[94];
            for (int i = 0; i < 94; i++) alpha[i] = (char) (33 + i);
            char[] buf = new char[20];
            int idx = 0;
            while (idx < n) {
                int c0 = rng.nextInt(56);
                buf[0] = alpha[c0];
                buf[1] = alpha[rng.nextInt(c0 < 28 ? 56 : 80)];
                buf[2] = alpha[rng.nextInt(56)];
                for (int j = 3; j < 20; j++) buf[j] = alpha[rng.nextInt(94)];
                String k = new String(buf);
                if (seen.add(k)) { keys[idx] = k; vals[idx] = idx; idx++; }
            }
            int probeLen = 1 << 16;
            int mask = probeLen - 1;
            String[] uHits = new String[probeLen];
            String[] zHits = new String[probeLen];
            String[] lMiss = new String[probeLen];
            double[] cdf = new double[n];
            double sum = 0;
            for (int i = 0; i < n; i++) { sum += 1.0 / Math.pow(i + 1, 0.99); cdf[i] = sum; }
            for (int i = 0; i < n; i++) cdf[i] /= sum;
            for (int i = 0; i < probeLen; i++) {
                uHits[i] = (String) keys[rng.nextInt(n)];
                double u = rng.nextDouble();
                int lo = 0, hi = n - 1;
                while (lo < hi) { int mid = (lo + hi) >>> 1; if (cdf[mid] < u) lo = mid + 1; else hi = mid; }
                zHits[i] = (String) keys[lo];
                String base = (String) keys[rng.nextInt(n)];
                char last = base.charAt(base.length() - 1);
                char mut = (last == '~') ? '!' : (char) (last + 1);
                String cand = base.substring(0, base.length() - 1) + mut;
                while (seen.contains(cand)) { mut = (mut == '~') ? '!' : (char) (mut + 1); cand = base.substring(0, base.length() - 1) + mut; }
                lMiss[i] = cand;
            }
            return new LoadedData(keys, vals, uHits, zHits, lMiss, mask);
        }

        private static String[] toStrings(Object[] src) {
            String[] out = new String[src.length];
            for (int i = 0; i < src.length; i++) out[i] = (String) src[i];
            return out;
        }
    }

    @State(Scope.Benchmark)
    public static class BenchState {
        @Param({"STRING_ARENA_ART", "BURST_64_DYN", "WIDE_BURST_64_DYN", "BURST_64_COMPACT", "WIDE_BURST_64_COMPACT"})
        public Subject subject;

        @Param({"UUID", "ZIPF_TEXT", "ZIPF_URL", "DENSE_ASCII94"})
        public BenchDataset dataset;

        @Param({"65536"})
        public int size;

        Map<String, Object> map;
        Object[] buildKeys;
        Object[] buildVals;
        String[] uniformHits;
        String[] zipfHits;
        String[] lateMisses;
        int probeMask;
        int c0, c1, c2;

        @Setup(Level.Trial)
        public void setup() {
            LoadedData ld = LoadedData.load(dataset, size);
            this.buildKeys = ld.keys();
            this.buildVals = ld.vals();
            StringArenaArtMap<Object> art = StringArenaArtMap.fromObjectArrays(ld.keys(), ld.vals());
            this.map = switch (subject) {
                case STRING_ARENA_ART -> art;
                case BURST_64_DYN -> BurstArtMap.fromObjectArrays(ld.keys(), ld.vals(), 64);
                case WIDE_BURST_64_DYN -> WideBurstArtMap.fromObjectArrays(ld.keys(), ld.vals(), 64);
                case BURST_64_COMPACT -> BurstArtMap.fromStringArenaArt(art, 64, SuffixMode.RAW);
                case WIDE_BURST_64_COMPACT -> WideBurstArtMap.fromStringArenaArt(art, 64, SuffixMode.RAW);
            };
            this.uniformHits = ld.uniformHits();
            this.zipfHits = ld.zipfHits();
            this.lateMisses = ld.lateMisses();
            this.probeMask = ld.probeMask();
        }
    }

    @Benchmark public Object getHitUniform(BenchState s) { return s.map.get(s.uniformHits[s.c0++ & s.probeMask]); }
    @Benchmark public Object getHitZipf(BenchState s) { return s.map.get(s.zipfHits[s.c1++ & s.probeMask]); }
    @Benchmark public Object getMissLate(BenchState s) { return s.map.get(s.lateMisses[s.c2++ & s.probeMask]); }

    @Benchmark
    @OutputTimeUnit(TimeUnit.MILLISECONDS)
    public long iterateForEach(BenchState s, Blackhole bh) {
        long[] sum = new long[1];
        s.map.forEach((k, v) -> sum[0] += k.length() + ((Integer) v));
        bh.consume(sum[0]);
        return sum[0];
    }

    @Benchmark
    @OutputTimeUnit(TimeUnit.MILLISECONDS)
    public int buildDynamic(BenchState s, Blackhole bh) {
        Map<String, Object> m = switch (s.subject) {
            case STRING_ARENA_ART -> StringArenaArtMap.fromObjectArrays(s.buildKeys, s.buildVals);
            case BURST_64_DYN -> BurstArtMap.fromObjectArrays(s.buildKeys, s.buildVals, 64, false);
            case WIDE_BURST_64_DYN -> WideBurstArtMap.fromObjectArrays(s.buildKeys, s.buildVals, 64, false);
            case BURST_64_COMPACT -> BurstArtMap.fromObjectArrays(s.buildKeys, s.buildVals, 64, true);
            case WIDE_BURST_64_COMPACT -> WideBurstArtMap.fromObjectArrays(s.buildKeys, s.buildVals, 64, true);
        };
        bh.consume(m);
        return m.size();
    }

    @Benchmark
    @OutputTimeUnit(TimeUnit.MILLISECONDS)
    public int buildAndCompact(BenchState s, Blackhole bh) {
        Map<String, Object> m = switch (s.subject) {
            case STRING_ARENA_ART -> StringArenaArtMap.fromObjectArrays(s.buildKeys, s.buildVals);
            case BURST_64_DYN -> {
                BurstArtMap<Object> b = BurstArtMap.fromObjectArrays(s.buildKeys, s.buildVals, 64, false);
                b.compact();
                yield b;
            }
            case WIDE_BURST_64_DYN -> {
                WideBurstArtMap<Object> w = WideBurstArtMap.fromObjectArrays(s.buildKeys, s.buildVals, 64, false);
                w.compact();
                yield w;
            }
            case BURST_64_COMPACT -> {
                BurstArtMap<Object> b = BurstArtMap.fromObjectArrays(s.buildKeys, s.buildVals, 64, true);
                b.compact();
                yield b;
            }
            case WIDE_BURST_64_COMPACT -> {
                WideBurstArtMap<Object> w = WideBurstArtMap.fromObjectArrays(s.buildKeys, s.buildVals, 64, true);
                w.compact();
                yield w;
            }
        };
        bh.consume(m);
        return m.size();
    }

    public static void main(String[] args) {
        int n = args.length > 0 ? Integer.parseInt(args[0]) : 65536;
        System.out.printf("=== WideBurstArtMap vs. BurstArtMap JOL Memory & Node Report (N = %,d) ===%n", n);
        String[] labels = {"UUID", "URL", "ZIPF_TEXT", "ZIPF_URL", "DENSE_ASCII94"};

        for (String label : labels) {
            Object[] keys, vals;
            if (label.equals("DENSE_ASCII94")) {
                LoadedData ld = LoadedData.generateDenseAscii94(n);
                keys = ld.keys(); vals = ld.vals();
            } else {
                Dataset ds = Dataset.generate(KeyType.valueOf(label), n);
                keys = ds.presentKeys; vals = ds.values;
            }
            if (label.equals("UUID")) {
                BurstArtMap.fromObjectArrays(keys, vals, 64);
                WideBurstArtMap.fromObjectArrays(keys, vals, 64);
            }
            System.out.printf("%n--- Dataset = %s ---%n", label);
            StringArenaArtMap<Object> art = StringArenaArtMap.fromObjectArrays(keys, vals);
            report("STRING_ARENA_ART", art, n, "-");

            BurstArtMap<Object> bDyn = BurstArtMap.fromObjectArrays(keys, vals, 64);
            report("BURST_64_DYN", bDyn, n, "4/16/48/256 " + Arrays.toString(bDyn.nodeStats()));

            WideBurstArtMap<Object> wDyn = WideBurstArtMap.fromObjectArrays(keys, vals, 64);
            report("WIDE_BURST_64_DYN", wDyn, n, "8/32/128P/256 " + Arrays.toString(wDyn.nodeStats()));

            BurstArtMap<Object> bCmp = BurstArtMap.fromStringArenaArt(art, 64, SuffixMode.RAW);
            report("BURST_64_COMPACT (RAW)", bCmp, n, "4/16/48/256 " + Arrays.toString(bCmp.nodeStats()));

            WideBurstArtMap<Object> wCmp = WideBurstArtMap.fromStringArenaArt(art, 64, SuffixMode.RAW);
            report("WIDE_BURST_64_COMPACT", wCmp, n, "8/32/128P/256 " + Arrays.toString(wCmp.nodeStats()));

            BurstArtMap<Object> bOp = BurstArtMap.fromStringArenaArt(art, 64, SuffixMode.SUFFIX_ONPAIR16_HOPE);
            report("BURST_64_HOPE_OP16", bOp, n, "-");

            WideBurstArtMap<Object> wOp = WideBurstArtMap.fromStringArenaArt(art, 64, SuffixMode.SUFFIX_ONPAIR16_HOPE);
            report("WIDE_BURST_64_HOPE_OP16", wOp, n, "-");
        }
    }

    private static void report(String label, Object map, int n, String info) {
        GraphLayout gl = GraphLayout.parseInstance(map);
        double total = (double) gl.totalSize() / n;
        System.out.printf("  %-24s : %6.2f B/ent (%6.2f no-val) | %6d objs | %s%n",
                label, total, total - 16.0, gl.totalCount(), info);
    }
}

package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.StringArenaArtMap;
import io.github.maps.impl.art.WideArenaArtMap;
import io.github.maps.impl.art.WideArenaArtMap.NodeProfile;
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

import java.util.HashSet;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.concurrent.TimeUnit;

/**
 * Pure-arena ART internal node-geometry A/B benchmark ({@link WideArenaArtMap}):
 * compares classic {@code Node4/16/48/256} against {@code Node8 (SWAR)}, {@code Node32 (256b AVX2)},
 * {@code Node64P / Node128P (Bitmap + 1 POPCNT)}, {@code Node64V (2×256b AVX2)}, and 5-tier
 * {@code Node4/8/32/128P/256} across {@code UUID}, {@code URL}, {@code ZIPF_TEXT}, {@code ZIPF_URL},
 * and high-fanout {@code DENSE_ASCII94}.
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 250, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 400, timeUnit = TimeUnit.MILLISECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms2g", "-Xmx2g", "--add-modules", "jdk.incubator.vector"})
public class WideArenaArtBenchmark {

    public enum Subject {
        STRING_ARENA_ART,
        CLASSIC_4_16_48_256,
        WIDE_8_32_64P_256,
        WIDE_8_32_128P_256,
        WIDE_8_32_64V_256,
        HYBRID_4_8_32_128P_256
    }

    public enum BenchDataset {
        UUID,
        ZIPF_TEXT,
        ZIPF_URL,
        DENSE_ASCII94
    }

    private record LoadedData(
            Object[] keys,
            Object[] vals,
            String[] uniformHits,
            String[] zipfHits,
            String[] lateMisses,
            int probeMask
    ) {
        static LoadedData load(BenchDataset dsType, int n) {
            if (dsType != BenchDataset.DENSE_ASCII94) {
                KeyType kt = KeyType.valueOf(dsType.name());
                Dataset ds = Dataset.generate(kt, n);
                return new LoadedData(
                        ds.presentKeys, ds.values,
                        toStrings(ds.hitProbeKeys),
                        toStrings(ds.zipfHitProbeKeys),
                        toStrings(ds.lateMissProbeKeys),
                        ds.probeMask
                );
            }
            return generateDenseAscii94(n);
        }

        /**
         * Deterministic 94-character printable ASCII ({@code 0x21..0x7E}) keys of length 20 with
         * structured 2-level 80-way prefixes so internal nodes densely populate 33..94 fanout
         * (directly exercising {@code Node48} vs. {@code Node64P} vs. {@code Node64V} vs.
         * {@code Node128P} vs. {@code Node256}).
         */
        static LoadedData generateDenseAscii94(int n) {
            Random rng = new Random(0xD3A5E94L ^ n);
            Object[] keys = new Object[n];
            Object[] vals = new Object[n];
            Set<String> seen = new HashSet<>(n * 2);
            // 1024 dense 2-char prefixes (32 x 32) plus ~64 distinct next chars per prefix -> hits 50..80 fanout!
            char[] alpha = new char[94];
            for (int i = 0; i < 94; i++) alpha[i] = (char) (33 + i);
            char[] buf = new char[20];
            int idx = 0;
            while (idx < n) {
                // Level-0 has 56 children (Node64P/V vs Node128P vs Node256);
                // Level-1 has 28 nodes of fanout 56 (Node64P/V) + 28 nodes of fanout 80 (Node128P vs Node256);
                // Level-2 averages ~17 children (Node32 vs Node48)!
                int c0 = rng.nextInt(56);
                buf[0] = alpha[c0];
                buf[1] = alpha[rng.nextInt(c0 < 28 ? 56 : 80)];
                buf[2] = alpha[rng.nextInt(56)];
                for (int j = 3; j < 20; j++) {
                    buf[j] = alpha[rng.nextInt(94)];
                }
                String k = new String(buf);
                if (seen.add(k)) {
                    keys[idx] = k;
                    vals[idx] = idx;
                    idx++;
                }
            }
            int probeLen = 1 << 16;
            int mask = probeLen - 1;
            String[] uHits = new String[probeLen];
            String[] zHits = new String[probeLen];
            String[] lMiss = new String[probeLen];
            // Precompute Zipf(0.99) CDF
            double[] cdf = new double[n];
            double sum = 0;
            for (int i = 0; i < n; i++) {
                sum += 1.0 / Math.pow(i + 1, 0.99);
                cdf[i] = sum;
            }
            for (int i = 0; i < n; i++) cdf[i] /= sum;
            for (int i = 0; i < probeLen; i++) {
                uHits[i] = (String) keys[rng.nextInt(n)];
                double u = rng.nextDouble();
                int lo = 0, hi = n - 1;
                while (lo < hi) {
                    int mid = (lo + hi) >>> 1;
                    if (cdf[mid] < u) lo = mid + 1;
                    else hi = mid;
                }
                zHits[i] = (String) keys[lo];
                String base = (String) keys[rng.nextInt(n)];
                char last = base.charAt(base.length() - 1);
                char mut = (last == '~') ? '!' : (char) (last + 1);
                String cand = base.substring(0, base.length() - 1) + mut;
                while (seen.contains(cand)) {
                    mut = (mut == '~') ? '!' : (char) (mut + 1);
                    cand = base.substring(0, base.length() - 1) + mut;
                }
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
        @Param({
                "STRING_ARENA_ART",
                "CLASSIC_4_16_48_256",
                "WIDE_8_32_64P_256",
                "WIDE_8_32_128P_256",
                "WIDE_8_32_64V_256",
                "HYBRID_4_8_32_128P_256"
        })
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
        int c0, c1, c2, c3, c4;

        @Setup(Level.Trial)
        public void setup() {
            LoadedData ld = LoadedData.load(dataset, size);
            this.buildKeys = ld.keys();
            this.buildVals = ld.vals();
            this.map = buildMap(subject, ld.keys(), ld.vals());
            this.uniformHits = ld.uniformHits();
            this.zipfHits = ld.zipfHits();
            this.lateMisses = ld.lateMisses();
            this.probeMask = ld.probeMask();
        }

        static Map<String, Object> buildMap(Subject subject, Object[] keys, Object[] vals) {
            return switch (subject) {
                case STRING_ARENA_ART -> StringArenaArtMap.fromObjectArrays(keys, vals);
                case CLASSIC_4_16_48_256 -> WideArenaArtMap.fromObjectArrays(keys, vals, NodeProfile.CLASSIC_4_16_48_256);
                case WIDE_8_32_64P_256 -> WideArenaArtMap.fromObjectArrays(keys, vals, NodeProfile.WIDE_8_32_64P_256);
                case WIDE_8_32_128P_256 -> WideArenaArtMap.fromObjectArrays(keys, vals, NodeProfile.WIDE_8_32_128P_256);
                case WIDE_8_32_64V_256 -> WideArenaArtMap.fromObjectArrays(keys, vals, NodeProfile.WIDE_8_32_64V_256);
                case HYBRID_4_8_32_128P_256 -> WideArenaArtMap.fromObjectArrays(keys, vals, NodeProfile.HYBRID_4_8_32_128P_256);
            };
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

    @Benchmark
    @OutputTimeUnit(TimeUnit.MILLISECONDS)
    public int buildDynamic(BenchState s, Blackhole bh) {
        Map<String, Object> m = BenchState.buildMap(s.subject, s.buildKeys, s.buildVals);
        bh.consume(m);
        return m.size();
    }

    @Benchmark
    public Object putUpdateExisting(BenchState s) {
        String k = s.uniformHits[s.c3++ & s.probeMask];
        return s.map.put(k, s.c3);
    }

    @Benchmark
    public Object removeAndReinsert(BenchState s) {
        String k = s.uniformHits[s.c4++ & s.probeMask];
        Object old = s.map.remove(k);
        return s.map.put(k, old);
    }

    /* ===================== Standalone JOL Memory + Node Distribution Report ===================== */

    public static void main(String[] args) {
        int n = args.length > 0 ? Integer.parseInt(args[0]) : 65536;
        System.out.printf("=== WideArenaArtMap Node-Geometry JOL & Build Report (N = %,d) ===%n", n);
        String[] labels = {"UUID", "URL", "ZIPF_TEXT", "ZIPF_URL", "DENSE_ASCII94"};

        for (String label : labels) {
            Object[] keys;
            Object[] vals;
            if (label.equals("DENSE_ASCII94")) {
                LoadedData ld = LoadedData.generateDenseAscii94(n);
                keys = ld.keys();
                vals = ld.vals();
            } else {
                Dataset ds = Dataset.generate(KeyType.valueOf(label), n);
                keys = ds.presentKeys;
                vals = ds.values;
            }
            if (label.equals("UUID")) {
                // Warmup JIT
                for (NodeProfile p : NodeProfile.values()) {
                    WideArenaArtMap.fromObjectArrays(keys, vals, p);
                }
            }
            System.out.printf("%n--- Dataset = %s ---%n", label);
            long t0 = System.nanoTime();
            StringArenaArtMap<Object> base = StringArenaArtMap.fromObjectArrays(keys, vals);
            report("STRING_ARENA_ART (ref)", base, n, (System.nanoTime() - t0) / 1e6, "-");

            for (NodeProfile p : NodeProfile.values()) {
                t0 = System.nanoTime();
                WideArenaArtMap<Object> m = WideArenaArtMap.fromObjectArrays(keys, vals, p);
                double ms = (System.nanoTime() - t0) / 1e6;
                report(p.name(), m, n, ms, m.nodeBreakdown());
            }
        }
    }

    private static void report(String label, Object map, int n, double ms, String breakdown) {
        GraphLayout gl = GraphLayout.parseInstance(map);
        double total = (double) gl.totalSize() / n;
        double noVal = total - 16.0;
        System.out.printf("  %-24s : %6.2f B/ent (%6.2f no-val) | %6d objs | %5.1f ms | %s%n",
                label, total, noVal, gl.totalCount(), ms, breakdown);
    }
}

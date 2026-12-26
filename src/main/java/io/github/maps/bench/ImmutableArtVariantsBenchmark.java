package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.BurstArtMap;
import io.github.maps.impl.art.BurstArtMap.SuffixMode;
import io.github.maps.impl.art.ImmutableBurstArtMap;
import io.github.maps.impl.art.ImmutablePopArtMap;
import io.github.maps.impl.art.PopcntBurstArtMap;
import io.github.maps.impl.art.PopcntBurstArtMap.TierMode;
import io.github.maps.impl.art.StringArenaArtMap;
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
import org.openjdk.jol.info.GraphLayout;

import java.util.HashSet;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.concurrent.TimeUnit;

/**
 * Head-to-head JOL + JMH ({@code -prof gc}) benchmark of exact-fit flat-arena
 * {@link ImmutablePopArtMap} and {@link ImmutableBurstArtMap} ({@code B=64}, {@code B=32})
 * vs. {@link HopeImmutableArtMap} ({@code RAW}, {@code ALM}), mutable {@link PopcntBurstArtMap}
 * ({@code SWAR8_VARP_COMPACT}), mutable {@link BurstArtMap} ({@code BURST_64_COMPACT}), and
 * mutable {@link StringArenaArtMap}.
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 250, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 400, timeUnit = TimeUnit.MILLISECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms2g", "-Xmx2g", "--add-modules", "jdk.incubator.vector"})
public class ImmutableArtVariantsBenchmark {

    public enum Subject {
        IMM_POPART,
        IMM_BURST_64,
        IMM_BURST_32,
        HOPE_IMM_ART_SC,
        HOPE_IMM_ART_ALM,
        SWAR8_VARP_COMPACT,
        BURST_64_COMPACT,
        STRING_ARENA_ART
    }

    public enum BenchDataset {
        UUID,
        URL,
        INTEGER,
        DENSE_ASCII94,
        ZIPF_TEXT
    }

    private record LoadedData(
            String[] keys, Integer[] vals,
            String[] hits, String[] misses,
            int probeMask
    ) {
        static LoadedData load(BenchDataset dsType, int n) {
            if (dsType == BenchDataset.DENSE_ASCII94) return generateDenseAscii94(n);
            if (dsType == BenchDataset.INTEGER) return generateIntStrings(n);
            Dataset ds = Dataset.generate(KeyType.valueOf(dsType.name()), n);
            return new LoadedData(toStrings(ds.presentKeys), toInts(ds.values),
                    toStrings(ds.hitProbeKeys), toStrings(ds.lateMissProbeKeys), ds.probeMask);
        }

        static LoadedData generateIntStrings(int n) {
            Random rng = new Random(0x14736E7L ^ n);
            String[] ks = new String[n];
            Integer[] vs = new Integer[n];
            Set<Integer> seen = new HashSet<>(n * 2);
            int idx = 0;
            while (idx < n) {
                int v = rng.nextInt(Integer.MAX_VALUE);
                if (seen.add(v)) { ks[idx] = String.format("%010d", v); vs[idx] = idx; idx++; }
            }
            int probeLen = 1 << 16;
            String[] hs = new String[probeLen];
            String[] ms = new String[probeLen];
            for (int i = 0; i < probeLen; i++) {
                hs[i] = ks[rng.nextInt(n)];
                int m = rng.nextInt(Integer.MAX_VALUE);
                while (seen.contains(m)) m = (m + 1) & Integer.MAX_VALUE;
                ms[i] = String.format("%010d", m);
            }
            return new LoadedData(ks, vs, hs, ms, probeLen - 1);
        }

        static LoadedData generateDenseAscii94(int n) {
            Random rng = new Random(0xD3A5E94L ^ n);
            String[] ks = new String[n];
            Integer[] vs = new Integer[n];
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
                if (seen.add(k)) { ks[idx] = k; vs[idx] = idx; idx++; }
            }
            int probeLen = 1 << 16;
            String[] hs = new String[probeLen];
            String[] ms = new String[probeLen];
            for (int i = 0; i < probeLen; i++) {
                hs[i] = ks[rng.nextInt(n)];
                String base = ks[rng.nextInt(n)];
                char last = base.charAt(base.length() - 1);
                char mut = (last == '~') ? '!' : (char) (last + 1);
                String cand = base.substring(0, base.length() - 1) + mut;
                while (seen.contains(cand)) { mut = (mut == '~') ? '!' : (char) (mut + 1); cand = base.substring(0, base.length() - 1) + mut; }
                ms[i] = cand;
            }
            return new LoadedData(ks, vs, hs, ms, probeLen - 1);
        }

        private static String[] toStrings(Object[] src) {
            String[] out = new String[src.length];
            for (int i = 0; i < src.length; i++) out[i] = (String) src[i];
            return out;
        }

        private static Integer[] toInts(Object[] src) {
            Integer[] out = new Integer[src.length];
            for (int i = 0; i < src.length; i++) out[i] = (Integer) src[i];
            return out;
        }
    }

    @State(Scope.Benchmark)
    public static class BenchState {
        @Param({"IMM_POPART", "IMM_BURST_64", "IMM_BURST_32", "HOPE_IMM_ART_SC", "HOPE_IMM_ART_ALM", "SWAR8_VARP_COMPACT", "BURST_64_COMPACT", "STRING_ARENA_ART"})
        public Subject subject;

        @Param({"UUID", "URL", "INTEGER", "DENSE_ASCII94", "ZIPF_TEXT"})
        public BenchDataset dataset;

        @Param({"65536"})
        public int size;

        Map<String, Integer> map;
        String[] hits;
        String[] misses;
        int probeMask;
        int c0, c1;

        @Setup(Level.Trial)
        public void setup() {
            LoadedData ld = LoadedData.load(dataset, size);
            this.hits = ld.hits();
            this.misses = ld.misses();
            this.probeMask = ld.probeMask();

            StringArenaArtMap<Integer> art = StringArenaArtMap.fromObjectArrays(ld.keys(), ld.vals());
            this.map = switch (subject) {
                case IMM_POPART -> ImmutablePopArtMap.fromStringArenaArt(art);
                case IMM_BURST_64 -> ImmutableBurstArtMap.fromStringArenaArt(art, 64);
                case IMM_BURST_32 -> ImmutableBurstArtMap.fromStringArenaArt(art, 32);
                case HOPE_IMM_ART_SC -> HopeImmutableArtMap.fromStringArenaArt(art, HopeEncoder.Mode.SINGLE_CHAR);
                case HOPE_IMM_ART_ALM -> HopeImmutableArtMap.fromStringArenaArt(art, HopeEncoder.Mode.ALM);
                case SWAR8_VARP_COMPACT -> PopcntBurstArtMap.fromStringArenaArt(art, TierMode.SWAR8_VARP, 64, SuffixMode.RAW);
                case BURST_64_COMPACT -> BurstArtMap.fromStringArenaArt(art, 64, SuffixMode.RAW);
                case STRING_ARENA_ART -> art;
            };
        }
    }

    @Benchmark
    public Integer getHit(BenchState s) {
        return s.map.get(s.hits[s.c0++ & s.probeMask]);
    }

    @Benchmark
    public Integer getMiss(BenchState s) {
        return s.map.get(s.misses[s.c1++ & s.probeMask]);
    }

    @Benchmark
    @OutputTimeUnit(TimeUnit.MILLISECONDS)
    public long iterateForEach(BenchState s, Blackhole bh) {
        long[] sum = new long[1];
        s.map.forEach((k, v) -> sum[0] += k.length() + v);
        bh.consume(sum[0]);
        return sum[0];
    }

    public static void main(String[] args) {
        if (args.length > 0 && "sweep".equals(args[0])) {
            runFillSweep();
            return;
        }
        int n = args.length > 0 ? Integer.parseInt(args[0]) : 65536;
        System.out.printf("=== Immutable PopART & Burst-ART vs HopeImmutableArtMap & Mutable Variants JOL Report (N = %,d) ===%n", n);
        for (BenchDataset ds : BenchDataset.values()) {
            LoadedData ld = LoadedData.load(ds, n);
            StringArenaArtMap<Integer> art = StringArenaArtMap.fromObjectArrays(ld.keys(), ld.vals());
            System.out.printf("%n--- Dataset = %s ---%n", ds);

            long t0 = System.nanoTime();
            ImmutablePopArtMap<Integer> immPop = ImmutablePopArtMap.fromStringArenaArt(art);
            double ms = (System.nanoTime() - t0) / 1e6;
            GraphLayout gl = GraphLayout.parseInstance(immPop);
            int[] ps = immPop.nodeStats();
            System.out.printf("  %-20s : %6.2f B/ent | %6d objs | freeze=%5.1f ms | N8=%d NP=%d na=%dB sa=%dB%n",
                    "IMM_POPART", (double) gl.totalSize() / n, gl.totalCount(), ms, ps[0], ps[1], ps[2], ps[3]);

            t0 = System.nanoTime();
            ImmutableBurstArtMap<Integer> immB64 = ImmutableBurstArtMap.fromStringArenaArt(art, 64);
            ms = (System.nanoTime() - t0) / 1e6;
            gl = GraphLayout.parseInstance(immB64);
            int[] bs64 = immB64.nodeStats();
            System.out.printf("  %-20s : %6.2f B/ent | %6d objs | freeze=%5.1f ms | WH=%d N8=%d NP=%d na=%dB la=%dB%n",
                    "IMM_BURST_64", (double) gl.totalSize() / n, gl.totalCount(), ms, bs64[0], bs64[1], bs64[2], bs64[3], bs64[4]);

            t0 = System.nanoTime();
            ImmutableBurstArtMap<Integer> immB32 = ImmutableBurstArtMap.fromStringArenaArt(art, 32);
            ms = (System.nanoTime() - t0) / 1e6;
            gl = GraphLayout.parseInstance(immB32);
            int[] bs32 = immB32.nodeStats();
            System.out.printf("  %-20s : %6.2f B/ent | %6d objs | freeze=%5.1f ms | WH=%d N8=%d NP=%d na=%dB la=%dB%n",
                    "IMM_BURST_32", (double) gl.totalSize() / n, gl.totalCount(), ms, bs32[0], bs32[1], bs32[2], bs32[3], bs32[4]);

            t0 = System.nanoTime();
            HopeImmutableArtMap<Integer> hopeSc = HopeImmutableArtMap.fromStringArenaArt(art, HopeEncoder.Mode.SINGLE_CHAR);
            ms = (System.nanoTime() - t0) / 1e6;
            gl = GraphLayout.parseInstance(hopeSc);
            System.out.printf("  %-20s : %6.2f B/ent | %6d objs | freeze=%5.1f ms%n",
                    "HOPE_IMM_ART_SC", (double) gl.totalSize() / n, gl.totalCount(), ms);

            t0 = System.nanoTime();
            HopeImmutableArtMap<Integer> hopeAlm = HopeImmutableArtMap.fromStringArenaArt(art, HopeEncoder.Mode.ALM);
            ms = (System.nanoTime() - t0) / 1e6;
            gl = GraphLayout.parseInstance(hopeAlm);
            System.out.printf("  %-20s : %6.2f B/ent | %6d objs | freeze=%5.1f ms%n",
                    "HOPE_IMM_ART_ALM", (double) gl.totalSize() / n, gl.totalCount(), ms);

            t0 = System.nanoTime();
            PopcntBurstArtMap<Integer> swCmp = PopcntBurstArtMap.fromStringArenaArt(art, TierMode.SWAR8_VARP, 64, SuffixMode.RAW);
            ms = (System.nanoTime() - t0) / 1e6;
            gl = GraphLayout.parseInstance(swCmp);
            System.out.printf("  %-20s : %6.2f B/ent | %6d objs | freeze=%5.1f ms | WH=%d%n",
                    "SWAR8_VARP_COMPACT", (double) gl.totalSize() / n, gl.totalCount(), ms, swCmp.nodeStats()[0]);

            t0 = System.nanoTime();
            BurstArtMap<Integer> bCmp = BurstArtMap.fromStringArenaArt(art, 64, SuffixMode.RAW);
            ms = (System.nanoTime() - t0) / 1e6;
            gl = GraphLayout.parseInstance(bCmp);
            System.out.printf("  %-20s : %6.2f B/ent | %6d objs | freeze=%5.1f ms | WH=%d%n",
                    "BURST_64_COMPACT", (double) gl.totalSize() / n, gl.totalCount(), ms, bCmp.nodeStats()[0]);

            gl = GraphLayout.parseInstance(art);
            System.out.printf("  %-20s : %6.2f B/ent | %6d objs%n",
                    "STRING_ARENA_ART", (double) gl.totalSize() / n, gl.totalCount());
        }
    }

    private static void runFillSweep() {
        int[] ns = {10_000, 20_000, 40_000, 65_536, 100_000, 150_000, 200_000, 524_288};
        System.out.println("=== ImmutableBurstArtMap (B=64) Fill Ratio & Exact-Fit Memory Sweep ===");
        for (BenchDataset ds : BenchDataset.values()) {
            System.out.printf("%n--- Dataset = %s ---%n", ds);
            System.out.printf("  %7s | %7s | %8s | %8s | %9s | %9s | %8s%n",
                    "N", "fill%", "WH cnt", "keys/WH", "nodeArena", "leafArena", "B/ent*");
            for (int n : ns) {
                LoadedData ld = LoadedData.load(ds, n);
                StringArenaArtMap<Integer> art = StringArenaArtMap.fromObjectArrays(ld.keys(), ld.vals());
                ImmutableBurstArtMap<Integer> imm = ImmutableBurstArtMap.fromStringArenaArt(art, 64);
                int[] st = imm.nodeStats(); // [wh, n8, np, naBytes, laBytes]
                int wh = st[0];
                double kPerWh = (double) n / wh;
                double fill = 100.0 * kPerWh / 64.0;
                // Exact total B/ent incl. 16B Integer vals + 4B Object[] ref + nodeArena + leafArena
                double bPerEnt = 20.0 + (double) (st[3] + st[4]) / n;
                System.out.printf("  %6dK | %6.1f%% | %8d | %8.1f | %8dK | %8dK | %7.2f B%n",
                        n / 1000, fill, wh, kPerWh, st[3] / 1024, st[4] / 1024, bPerEnt);
            }
        }
    }
}

package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.BurstArtMap.SuffixMode;
import io.github.maps.impl.art.DeltaMainBurstArtMap;
import io.github.maps.impl.art.ImmutableBurstArtMap;
import io.github.maps.impl.art.PopcntBurstArtMap;
import io.github.maps.impl.art.PopcntBurstArtMap.TierMode;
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
import org.openjdk.jol.info.GraphLayout;

import java.util.HashSet;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.concurrent.TimeUnit;

/**
 * Head-to-head JOL + JMH ({@code -prof gc}) benchmark of {@link DeltaMainBurstArtMap}
 * (clean 0% delta, 5% live delta with Bloom filter, 5% live delta without Bloom filter, and
 * {@code compact()} 2-way merge time) vs. {@link ImmutableBurstArtMap} and mutable
 * {@link PopcntBurstArtMap} ({@code SWAR8_VARP_COMPACT}).
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 250, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 400, timeUnit = TimeUnit.MILLISECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms2g", "-Xmx2g", "--add-modules", "jdk.incubator.vector"})
public class DeltaMainBenchmark {

    public enum Subject {
        DELTA_MAIN_CLEAN,
        DELTA_MAIN_5PCT_BLOOM,
        DELTA_MAIN_5PCT_NOBLOOM,
        IMM_BURST_64,
        SWAR8_VARP_COMPACT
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

    private static DeltaMainBurstArtMap<Integer> buildWith5PctDelta(
            ImmutableBurstArtMap<Integer> base, LoadedData ld, boolean useBloom) {
        // 5% live delta: ~2.5% updates + ~2% new inserts + ~0.5% deletes (disable auto-compact during bench)
        DeltaMainBurstArtMap<Integer> dm = DeltaMainBurstArtMap.fromImmutableBase(base, 0.0, useBloom);
        int n = ld.keys().length;
        int nUpd = (int) (n * 0.025);
        int nDel = (int) (n * 0.005);
        int nIns = (int) (n * 0.020);
        for (int i = 0; i < nUpd; i++) dm.put(ld.keys()[i], i + 1_000_000);
        for (int i = nUpd; i < nUpd + nDel; i++) dm.remove(ld.keys()[i]);
        for (int i = 0; i < nIns; i++) dm.put(ld.keys()[i] + "#d", i + 2_000_000);
        return dm;
    }

    @State(Scope.Benchmark)
    public static class BenchState {
        @Param({"DELTA_MAIN_CLEAN", "DELTA_MAIN_5PCT_BLOOM", "DELTA_MAIN_5PCT_NOBLOOM", "IMM_BURST_64", "SWAR8_VARP_COMPACT"})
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
            ImmutableBurstArtMap<Integer> base = ImmutableBurstArtMap.fromStringArenaArt(art, 64);
            this.map = switch (subject) {
                case DELTA_MAIN_CLEAN -> DeltaMainBurstArtMap.fromImmutableBase(base, 0.10, true);
                case DELTA_MAIN_5PCT_BLOOM -> buildWith5PctDelta(base, ld, true);
                case DELTA_MAIN_5PCT_NOBLOOM -> buildWith5PctDelta(base, ld, false);
                case IMM_BURST_64 -> base;
                case SWAR8_VARP_COMPACT -> PopcntBurstArtMap.fromStringArenaArt(art, TierMode.SWAR8_VARP, 64, SuffixMode.RAW);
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
        int n = args.length > 0 ? Integer.parseInt(args[0]) : 65536;
        System.out.printf("=== DeltaMainBurstArtMap (5%% Live Delta + 2-Way Merge) JOL & Merge Report (N = %,d) ===%n", n);
        for (BenchDataset ds : BenchDataset.values()) {
            LoadedData ld = LoadedData.load(ds, n);
            StringArenaArtMap<Integer> art = StringArenaArtMap.fromObjectArrays(ld.keys(), ld.vals());
            ImmutableBurstArtMap<Integer> base = ImmutableBurstArtMap.fromStringArenaArt(art, 64);
            System.out.printf("%n--- Dataset = %s ---%n", ds);

            DeltaMainBurstArtMap<Integer> clean = DeltaMainBurstArtMap.fromImmutableBase(base, 0.10, true);
            GraphLayout gl = GraphLayout.parseInstance(clean);
            System.out.printf("  %-24s : %6.2f B/ent | %6d objs%n",
                    "DELTA_MAIN_CLEAN", (double) gl.totalSize() / clean.size(), gl.totalCount());

            DeltaMainBurstArtMap<Integer> live = buildWith5PctDelta(base, ld, true);
            gl = GraphLayout.parseInstance(live);
            System.out.printf("  %-24s : %6.2f B/ent | %6d objs | delta=%d%n",
                    "DELTA_MAIN_5PCT_BLOOM", (double) gl.totalSize() / live.size(), gl.totalCount(), live.deltaSize());

            long t0 = System.nanoTime();
            live.compact();
            double mergeMs = (System.nanoTime() - t0) / 1e6;
            gl = GraphLayout.parseInstance(live);
            System.out.printf("  %-24s : %6.2f B/ent | %6d objs | 2-way merge=%5.1f ms%n",
                    "DELTA_MAIN_POST_MERGE", (double) gl.totalSize() / live.size(), gl.totalCount(), mergeMs);

            PopcntBurstArtMap<Integer> swCmp = PopcntBurstArtMap.fromStringArenaArt(art, TierMode.SWAR8_VARP, 64, SuffixMode.RAW);
            gl = GraphLayout.parseInstance(swCmp);
            System.out.printf("  %-24s : %6.2f B/ent | %6d objs%n",
                    "SWAR8_VARP_COMPACT", (double) gl.totalSize() / n, gl.totalCount());
        }
    }
}

package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.BitmapBTreeMap;
import io.github.maps.impl.art.BurstArtMap;
import io.github.maps.impl.art.BurstArtMap.SuffixMode;
import io.github.maps.impl.art.PopcntBurstArtMap;
import io.github.maps.impl.art.PopcntBurstArtMap.TierMode;
import io.github.maps.impl.art.StringArenaArtMap;
import io.github.maps.impl.masstree.MasstreeMap;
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

import java.nio.charset.StandardCharsets;
import java.util.Arrays;
import java.util.HashSet;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.TreeMap;
import java.util.concurrent.TimeUnit;

/**
 * Pure in-memory head-to-head JOL + JMH ({@code -prof gc}) benchmark of {@link MasstreeMap}
 * vs. {@link BurstArtMap}, {@link PopcntBurstArtMap} ({@code SWAR8_VARP}), {@link BitmapBTreeMap}
 * (B-ARTrie), and {@link TreeMap}.
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 250, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 400, timeUnit = TimeUnit.MILLISECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms2g", "-Xmx2g", "--add-modules", "jdk.incubator.vector"})
public class MasstreeBenchmark {

    public enum Subject {
        MASSTREE,
        BURST_64_DYN,
        BURST_64_COMPACT,
        SWAR8_VARP_COMPACT,
        BITMAP_BTREE_64,
        TREE_MAP
    }

    public enum BenchDataset {
        UUID,
        URL,
        INTEGER,
        DENSE_ASCII94,
        ZIPF_TEXT
    }

    private record LoadedData(
            String[] keys, byte[][] byteKeys, Integer[] vals,
            String[] hits, String[] misses,
            String[] rangeStarts, byte[][] rangeStartBytes,
            int probeMask
    ) {
        static LoadedData load(BenchDataset dsType, int n) {
            if (dsType == BenchDataset.DENSE_ASCII94) return generateDenseAscii94(n);
            if (dsType == BenchDataset.INTEGER) return generateIntStrings(n);
            Dataset ds = Dataset.generate(KeyType.valueOf(dsType.name()), n);
            String[] ks = toStrings(ds.presentKeys);
            Integer[] vs = toInts(ds.values);
            String[] hs = toStrings(ds.hitProbeKeys);
            String[] ms = toStrings(ds.lateMissProbeKeys);
            return buildRanges(ks, vs, hs, ms, ds.probeMask);
        }

        static LoadedData generateIntStrings(int n) {
            Random rng = new Random(0x14736E7L ^ n);
            String[] ks = new String[n];
            Integer[] vs = new Integer[n];
            Set<Integer> seen = new HashSet<>(n * 2);
            int idx = 0;
            while (idx < n) {
                int v = rng.nextInt(Integer.MAX_VALUE);
                if (seen.add(v)) {
                    ks[idx] = String.format("%010d", v);
                    vs[idx] = idx;
                    idx++;
                }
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
            return buildRanges(ks, vs, hs, ms, probeLen - 1);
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
            return buildRanges(ks, vs, hs, ms, probeLen - 1);
        }

        private static LoadedData buildRanges(String[] ks, Integer[] vs, String[] hs, String[] ms, int mask) {
            String[] sorted = ks.clone();
            Arrays.sort(sorted);
            int rCount = 1024;
            String[] rStarts = new String[rCount];
            byte[][] rStartBytes = new byte[rCount][];
            Random rng = new Random(0x5CA464L);
            for (int i = 0; i < rCount; i++) {
                int sIdx = rng.nextInt(Math.max(1, sorted.length - 65));
                rStarts[i] = sorted[sIdx];
                rStartBytes[i] = rStarts[i].getBytes(StandardCharsets.UTF_8);
            }
            return new LoadedData(ks, toBytes(ks), vs, hs, ms, rStarts, rStartBytes, mask);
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

        private static byte[][] toBytes(String[] src) {
            byte[][] out = new byte[src.length][];
            for (int i = 0; i < src.length; i++) out[i] = src[i].getBytes(StandardCharsets.UTF_8);
            return out;
        }
    }

    @State(Scope.Benchmark)
    public static class BenchState {
        @Param({"MASSTREE", "BURST_64_DYN", "BURST_64_COMPACT", "SWAR8_VARP_COMPACT", "BITMAP_BTREE_64", "TREE_MAP"})
        public Subject subject;

        @Param({"UUID", "URL", "INTEGER", "DENSE_ASCII94", "ZIPF_TEXT"})
        public BenchDataset dataset;

        @Param({"65536"})
        public int size;

        MasstreeMap<Integer> mass;
        BurstArtMap<Integer> burst;
        PopcntBurstArtMap<Integer> swar;
        BitmapBTreeMap<Integer> bbt;
        TreeMap<String, Integer> tm;

        String[] hits;
        String[] misses;
        String[] rangeStarts;
        byte[][] rangeStartBytes;
        int probeMask;
        int c0, c1, c2;

        @Setup(Level.Trial)
        public void setup() {
            LoadedData ld = LoadedData.load(dataset, size);
            this.hits = ld.hits();
            this.misses = ld.misses();
            this.rangeStarts = ld.rangeStarts();
            this.rangeStartBytes = ld.rangeStartBytes();
            this.probeMask = ld.probeMask();

            switch (subject) {
                case MASSTREE -> {
                    mass = new MasstreeMap<>();
                    for (int i = 0; i < ld.keys().length; i++) mass.put(ld.keys()[i], ld.vals()[i]);
                }
                case BURST_64_DYN -> {
                    burst = new BurstArtMap<>(64);
                    for (int i = 0; i < ld.keys().length; i++) burst.put(ld.keys()[i], ld.vals()[i]);
                }
                case BURST_64_COMPACT -> {
                    StringArenaArtMap<Integer> art = StringArenaArtMap.fromObjectArrays(ld.keys(), ld.vals());
                    burst = BurstArtMap.fromStringArenaArt(art, 64, SuffixMode.RAW);
                }
                case SWAR8_VARP_COMPACT -> {
                    StringArenaArtMap<Integer> art = StringArenaArtMap.fromObjectArrays(ld.keys(), ld.vals());
                    swar = PopcntBurstArtMap.fromStringArenaArt(art, TierMode.SWAR8_VARP, 64, SuffixMode.RAW);
                }
                case BITMAP_BTREE_64 -> {
                    bbt = new BitmapBTreeMap<>(64);
                    for (int i = 0; i < ld.keys().length; i++) bbt.putBytes(ld.byteKeys()[i], ld.vals()[i]);
                }
                case TREE_MAP -> {
                    tm = new TreeMap<>();
                    for (int i = 0; i < ld.keys().length; i++) tm.put(ld.keys()[i], ld.vals()[i]);
                }
            }
        }
    }

    @Benchmark
    public Integer getHit(BenchState s) {
        String k = s.hits[s.c0++ & s.probeMask];
        return switch (s.subject) {
            case MASSTREE -> s.mass.get(k);
            case BURST_64_DYN, BURST_64_COMPACT -> s.burst.get(k);
            case SWAR8_VARP_COMPACT -> s.swar.get(k);
            case BITMAP_BTREE_64 -> s.bbt.get(k);
            case TREE_MAP -> s.tm.get(k);
        };
    }

    @Benchmark
    public Integer getMiss(BenchState s) {
        String k = s.misses[s.c1++ & s.probeMask];
        return switch (s.subject) {
            case MASSTREE -> s.mass.get(k);
            case BURST_64_DYN, BURST_64_COMPACT -> s.burst.get(k);
            case SWAR8_VARP_COMPACT -> s.swar.get(k);
            case BITMAP_BTREE_64 -> s.bbt.get(k);
            case TREE_MAP -> s.tm.get(k);
        };
    }

    @Benchmark
    @OutputTimeUnit(TimeUnit.MILLISECONDS)
    public long iterateForEach(BenchState s, Blackhole bh) {
        long[] sum = new long[1];
        switch (s.subject) {
            case MASSTREE -> s.mass.forEach((k, v) -> sum[0] += k.length() + v);
            case BURST_64_DYN, BURST_64_COMPACT -> s.burst.forEach((k, v) -> sum[0] += k.length() + v);
            case SWAR8_VARP_COMPACT -> s.swar.forEach((k, v) -> sum[0] += k.length() + v);
            case BITMAP_BTREE_64 -> s.bbt.rangeScan(null, (k, v) -> sum[0] += k.length + v);
            case TREE_MAP -> s.tm.forEach((k, v) -> sum[0] += k.length() + v);
        }
        bh.consume(sum[0]);
        return sum[0];
    }

    @Benchmark
    public long rangeScan64(BenchState s, Blackhole bh) {
        int idx = s.c2++ & 1023;
        long[] sum = new long[1];
        switch (s.subject) {
            case MASSTREE ->
                    s.mass.rangeScan(s.rangeStartBytes[idx], 64, (k, v) -> sum[0] += k.length + v);
            case BITMAP_BTREE_64 ->
                    s.bbt.rangeScan(s.rangeStartBytes[idx], 64, (k, v) -> sum[0] += k.length + v);
            case TREE_MAP -> {
                int cnt = 0;
                for (Map.Entry<String, Integer> e : s.tm.tailMap(s.rangeStarts[idx], true).entrySet()) {
                    sum[0] += e.getKey().length() + e.getValue();
                    if (++cnt == 64) break;
                }
            }
            default -> sum[0] = -1L;
        }
        bh.consume(sum[0]);
        return sum[0];
    }

    public static void main(String[] args) {
        int n = args.length > 0 ? Integer.parseInt(args[0]) : 65536;
        System.out.printf("=== Pure In-Memory MasstreeMap vs Burst-ART / PopART / B-ARTrie / TreeMap JOL Report (N = %,d) ===%n", n);
        for (BenchDataset ds : BenchDataset.values()) {
            LoadedData ld = LoadedData.load(ds, n);
            System.out.printf("%n--- Dataset = %s ---%n", ds);

            long t0 = System.nanoTime();
            MasstreeMap<Integer> mass = new MasstreeMap<>();
            for (int i = 0; i < n; i++) mass.put(ld.keys()[i], ld.vals()[i]);
            double buildMs = (System.nanoTime() - t0) / 1e6;
            int[] st = mass.treeStats();
            GraphLayout glMass = GraphLayout.parseInstance(mass);
            System.out.printf("  %-20s : %6.2f B/ent | %7d objs | build=%5.1f ms | int=%d leaf=%d layers=%d maxL=%d%n",
                    "MASSTREE", (double) glMass.totalSize() / n, glMass.totalCount(), buildMs,
                    st[0], st[1], st[2], st[3]);

            t0 = System.nanoTime();
            BurstArtMap<Integer> burst = new BurstArtMap<>(64);
            for (int i = 0; i < n; i++) burst.put(ld.keys()[i], ld.vals()[i]);
            buildMs = (System.nanoTime() - t0) / 1e6;
            GraphLayout glBurst = GraphLayout.parseInstance(burst);
            System.out.printf("  %-20s : %6.2f B/ent | %7d objs | build=%5.1f ms | WH=%d%n",
                    "BURST_64_DYN", (double) glBurst.totalSize() / n, glBurst.totalCount(), buildMs, burst.nodeStats()[0]);

            t0 = System.nanoTime();
            StringArenaArtMap<Integer> art = StringArenaArtMap.fromObjectArrays(ld.keys(), ld.vals());
            BurstArtMap<Integer> burstCmp = BurstArtMap.fromStringArenaArt(art, 64, SuffixMode.RAW);
            buildMs = (System.nanoTime() - t0) / 1e6;
            GraphLayout glBurstCmp = GraphLayout.parseInstance(burstCmp);
            System.out.printf("  %-20s : %6.2f B/ent | %7d objs | build=%5.1f ms | WH=%d%n",
                    "BURST_64_COMPACT", (double) glBurstCmp.totalSize() / n, glBurstCmp.totalCount(), buildMs, burstCmp.nodeStats()[0]);

            t0 = System.nanoTime();
            PopcntBurstArtMap<Integer> swCmp = PopcntBurstArtMap.fromStringArenaArt(art, TierMode.SWAR8_VARP, 64, SuffixMode.RAW);
            buildMs = (System.nanoTime() - t0) / 1e6;
            GraphLayout glCmp = GraphLayout.parseInstance(swCmp);
            System.out.printf("  %-20s : %6.2f B/ent | %7d objs | build=%5.1f ms | WH=%d%n",
                    "SWAR8_VARP_COMPACT", (double) glCmp.totalSize() / n, glCmp.totalCount(), buildMs, swCmp.nodeStats()[0]);

            t0 = System.nanoTime();
            BitmapBTreeMap<Integer> b64 = new BitmapBTreeMap<>(64);
            for (int i = 0; i < n; i++) b64.putBytes(ld.byteKeys()[i], ld.vals()[i]);
            buildMs = (System.nanoTime() - t0) / 1e6;
            BitmapBTreeMap.Stats s64 = b64.validate();
            GraphLayout gl64 = GraphLayout.parseInstance(b64);
            System.out.printf("  %-20s : %6.2f B/ent | %7d objs | build=%5.1f ms | PR=%d WH=%d fill=%.1f%%%n",
                    "BITMAP_BTREE_64", (double) gl64.totalSize() / n, gl64.totalCount(), buildMs,
                    s64.nodePRCount(), s64.nodeWHCount(), 100.0 * s64.avgLeafFill() / 64.0);

            t0 = System.nanoTime();
            TreeMap<String, Integer> tm = new TreeMap<>();
            for (int i = 0; i < n; i++) tm.put(ld.keys()[i], ld.vals()[i]);
            buildMs = (System.nanoTime() - t0) / 1e6;
            GraphLayout glTm = GraphLayout.parseInstance(tm);
            System.out.printf("  %-20s : %6.2f B/ent | %7d objs | build=%5.1f ms%n",
                    "TREE_MAP", (double) glTm.totalSize() / n, glTm.totalCount(), buildMs);
        }
    }
}

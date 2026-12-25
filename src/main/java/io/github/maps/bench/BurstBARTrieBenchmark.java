package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.BitmapBTreeMap;
import io.github.maps.impl.art.BurstArtMap;
import io.github.maps.impl.art.BurstArtMap.SuffixMode;
import io.github.maps.impl.art.BurstBARTrieMap;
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

import java.nio.charset.StandardCharsets;
import java.util.Arrays;
import java.util.HashSet;
import java.util.Random;
import java.util.Set;
import java.util.concurrent.TimeUnit;

/**
 * Pure in-memory head-to-head JOL + JMH ({@code -prof gc}) benchmark of {@link BurstBARTrieMap}
 * ({@code Node8R} + {@code NodePR} + {@code NodeWH}, {@code B=64} &amp; {@code B=32}) vs.
 * {@link BitmapBTreeMap} (B-ARTrie), {@link PopcntBurstArtMap} ({@code SWAR8_VARP} dynamic &amp; compact),
 * and {@link BurstArtMap}.
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 250, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 400, timeUnit = TimeUnit.MILLISECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms2g", "-Xmx2g", "--add-modules", "jdk.incubator.vector"})
public class BurstBARTrieBenchmark {

    public enum Subject {
        BURST_BARTRIE_64,
        BURST_BARTRIE_32,
        BITMAP_BTREE_64,
        SWAR8_VARP_DYN,
        SWAR8_VARP_COMPACT,
        BURST_64_DYN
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
            byte[][] rangeStartBytes,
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
            byte[][] rStartBytes = new byte[rCount][];
            Random rng = new Random(0x5CA464L);
            for (int i = 0; i < rCount; i++) {
                int sIdx = rng.nextInt(Math.max(1, sorted.length - 65));
                rStartBytes[i] = sorted[sIdx].getBytes(StandardCharsets.UTF_8);
            }
            return new LoadedData(ks, toBytes(ks), vs, hs, ms, rStartBytes, mask);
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
        @Param({"BURST_BARTRIE_64", "BURST_BARTRIE_32", "BITMAP_BTREE_64", "SWAR8_VARP_DYN", "SWAR8_VARP_COMPACT", "BURST_64_DYN"})
        public Subject subject;

        @Param({"UUID", "URL", "INTEGER", "DENSE_ASCII94", "ZIPF_TEXT"})
        public BenchDataset dataset;

        @Param({"65536"})
        public int size;

        BurstBARTrieMap<Integer> bbar;
        BitmapBTreeMap<Integer> bbt;
        PopcntBurstArtMap<Integer> swar;
        BurstArtMap<Integer> burst;

        String[] hits;
        String[] misses;
        byte[][] rangeStartBytes;
        int probeMask;
        int c0, c1, c2;

        @Setup(Level.Trial)
        public void setup() {
            LoadedData ld = LoadedData.load(dataset, size);
            this.hits = ld.hits();
            this.misses = ld.misses();
            this.rangeStartBytes = ld.rangeStartBytes();
            this.probeMask = ld.probeMask();

            switch (subject) {
                case BURST_BARTRIE_64 -> {
                    bbar = new BurstBARTrieMap<>(64);
                    for (int i = 0; i < ld.keys().length; i++) bbar.putBytes(ld.byteKeys()[i], ld.vals()[i]);
                }
                case BURST_BARTRIE_32 -> {
                    bbar = new BurstBARTrieMap<>(32);
                    for (int i = 0; i < ld.keys().length; i++) bbar.putBytes(ld.byteKeys()[i], ld.vals()[i]);
                }
                case BITMAP_BTREE_64 -> {
                    bbt = new BitmapBTreeMap<>(64);
                    for (int i = 0; i < ld.keys().length; i++) bbt.putBytes(ld.byteKeys()[i], ld.vals()[i]);
                }
                case SWAR8_VARP_DYN -> {
                    swar = new PopcntBurstArtMap<>(TierMode.SWAR8_VARP, 64, false);
                    for (int i = 0; i < ld.keys().length; i++) swar.put(ld.keys()[i], ld.vals()[i]);
                }
                case SWAR8_VARP_COMPACT -> {
                    StringArenaArtMap<Integer> art = StringArenaArtMap.fromObjectArrays(ld.keys(), ld.vals());
                    swar = PopcntBurstArtMap.fromStringArenaArt(art, TierMode.SWAR8_VARP, 64, SuffixMode.RAW);
                }
                case BURST_64_DYN -> {
                    burst = new BurstArtMap<>(64);
                    for (int i = 0; i < ld.keys().length; i++) burst.put(ld.keys()[i], ld.vals()[i]);
                }
            }
        }
    }

    @Benchmark
    public Integer getHit(BenchState s) {
        String k = s.hits[s.c0++ & s.probeMask];
        return switch (s.subject) {
            case BURST_BARTRIE_64, BURST_BARTRIE_32 -> s.bbar.get(k);
            case BITMAP_BTREE_64 -> s.bbt.get(k);
            case SWAR8_VARP_DYN, SWAR8_VARP_COMPACT -> s.swar.get(k);
            case BURST_64_DYN -> s.burst.get(k);
        };
    }

    @Benchmark
    public Integer getMiss(BenchState s) {
        String k = s.misses[s.c1++ & s.probeMask];
        return switch (s.subject) {
            case BURST_BARTRIE_64, BURST_BARTRIE_32 -> s.bbar.get(k);
            case BITMAP_BTREE_64 -> s.bbt.get(k);
            case SWAR8_VARP_DYN, SWAR8_VARP_COMPACT -> s.swar.get(k);
            case BURST_64_DYN -> s.burst.get(k);
        };
    }

    @Benchmark
    @OutputTimeUnit(TimeUnit.MILLISECONDS)
    public long iterateForEach(BenchState s, Blackhole bh) {
        long[] sum = new long[1];
        switch (s.subject) {
            case BURST_BARTRIE_64, BURST_BARTRIE_32 -> s.bbar.rangeScan(null, (k, v) -> sum[0] += k.length + v);
            case BITMAP_BTREE_64 -> s.bbt.rangeScan(null, (k, v) -> sum[0] += k.length + v);
            case SWAR8_VARP_DYN, SWAR8_VARP_COMPACT -> s.swar.forEach((k, v) -> sum[0] += k.length() + v);
            case BURST_64_DYN -> s.burst.forEach((k, v) -> sum[0] += k.length() + v);
        }
        bh.consume(sum[0]);
        return sum[0];
    }

    public static void main(String[] args) {
        int n = args.length > 0 ? Integer.parseInt(args[0]) : 65536;
        System.out.printf("=== BurstBARTrieMap (Node8R+NodePR+NodeWH) vs B-ARTrie / PopART / Burst-ART JOL Report (N = %,d) ===%n", n);
        for (BenchDataset ds : BenchDataset.values()) {
            LoadedData ld = LoadedData.load(ds, n);
            System.out.printf("%n--- Dataset = %s ---%n", ds);

            BurstBARTrieMap<Integer> bbar64 = new BurstBARTrieMap<>(64);
            for (int i = 0; i < n; i++) bbar64.putBytes(ld.byteKeys()[i], ld.vals()[i]);
            BurstBARTrieMap.Stats st64 = bbar64.validate();
            GraphLayout gl64 = GraphLayout.parseInstance(bbar64);
            System.out.printf("  %-20s : %6.2f B/ent | %6d objs | N8R=%d PR=%d WH=%d fill=%.1f%% | liveInt=%dB%n",
                    "BURST_BARTRIE_64", (double) gl64.totalSize() / n, gl64.totalCount(),
                    st64.node8RCount(), st64.nodePRCount(), st64.nodeWHCount(),
                    100.0 * st64.avgLeafFill() / 64.0, st64.liveInternalBytes());

            BurstBARTrieMap<Integer> bbar32 = new BurstBARTrieMap<>(32);
            for (int i = 0; i < n; i++) bbar32.putBytes(ld.byteKeys()[i], ld.vals()[i]);
            BurstBARTrieMap.Stats st32 = bbar32.validate();
            GraphLayout gl32 = GraphLayout.parseInstance(bbar32);
            System.out.printf("  %-20s : %6.2f B/ent | %6d objs | N8R=%d PR=%d WH=%d fill=%.1f%% | liveInt=%dB%n",
                    "BURST_BARTRIE_32", (double) gl32.totalSize() / n, gl32.totalCount(),
                    st32.node8RCount(), st32.nodePRCount(), st32.nodeWHCount(),
                    100.0 * st32.avgLeafFill() / 32.0, st32.liveInternalBytes());

            BitmapBTreeMap<Integer> bbt64 = new BitmapBTreeMap<>(64);
            for (int i = 0; i < n; i++) bbt64.putBytes(ld.byteKeys()[i], ld.vals()[i]);
            BitmapBTreeMap.Stats sbb = bbt64.validate();
            GraphLayout glBbt = GraphLayout.parseInstance(bbt64);
            System.out.printf("  %-20s : %6.2f B/ent | %6d objs | PR=%d WH=%d fill=%.1f%% | liveInt=%dB%n",
                    "BITMAP_BTREE_64", (double) glBbt.totalSize() / n, glBbt.totalCount(),
                    sbb.nodePRCount(), sbb.nodeWHCount(), 100.0 * sbb.avgLeafFill() / 64.0, sbb.liveNodePRBytes());

            PopcntBurstArtMap<Integer> swDyn = new PopcntBurstArtMap<>(TierMode.SWAR8_VARP, 64, false);
            for (int i = 0; i < n; i++) swDyn.put(ld.keys()[i], ld.vals()[i]);
            GraphLayout glDyn = GraphLayout.parseInstance(swDyn);
            System.out.printf("  %-20s : %6.2f B/ent | %6d objs | WH=%d%n",
                    "SWAR8_VARP_DYN", (double) glDyn.totalSize() / n, glDyn.totalCount(), swDyn.nodeStats()[0]);

            StringArenaArtMap<Integer> art = StringArenaArtMap.fromObjectArrays(ld.keys(), ld.vals());
            PopcntBurstArtMap<Integer> swCmp = PopcntBurstArtMap.fromStringArenaArt(art, TierMode.SWAR8_VARP, 64, SuffixMode.RAW);
            GraphLayout glCmp = GraphLayout.parseInstance(swCmp);
            System.out.printf("  %-20s : %6.2f B/ent | %6d objs | WH=%d%n",
                    "SWAR8_VARP_COMPACT", (double) glCmp.totalSize() / n, glCmp.totalCount(), swCmp.nodeStats()[0]);
        }
    }
}

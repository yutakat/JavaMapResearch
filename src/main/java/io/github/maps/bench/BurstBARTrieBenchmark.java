package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.BitmapBTreeMap;
import io.github.maps.impl.art.BurstArtMap.SuffixMode;
import io.github.maps.impl.art.BurstBARTrieMap;
import io.github.maps.impl.art.CritBitBurstArtMap;
import io.github.maps.impl.art.LpcBurstArtMap;
import io.github.maps.impl.art.LpcBurstTrieMap;
import io.github.maps.impl.art.PopcntBurstArtMap;
import io.github.maps.impl.art.PopcntBurstArtMap.TierMode;
import io.github.maps.impl.art.StringArenaArtMap;
import io.github.maps.impl.hot.ArenaHotMap;
import io.github.maps.impl.hot.BurstHotMap;
import io.github.maps.impl.hot.HotMap;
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
 * (PopART {@code Node8}/{@code NodeP} on top + Virtual Wormhole {@code NodePR}/{@code NodeWH} at bottom,
 * bursting at {@code T = 8, 12, 16}) vs. {@link BitmapBTreeMap} (B-ARTrie) and {@link PopcntBurstArtMap}
 * ({@code SWAR8_VARP} dynamic &amp; compacted).
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 250, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 400, timeUnit = TimeUnit.MILLISECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms2g", "-Xmx2g", "--add-modules", "jdk.incubator.vector"})
public class BurstBARTrieBenchmark {

    public enum Subject {
        BURST_BARTRIE_T8,
        BURST_BARTRIE_T12,
        BURST_BARTRIE_T16,
        CRITBIT_T12,
        LPC_VW_T12,
        LPC_BURST,
        HOT_CLASSIC,
        ARENA_HOT,
        BURST_HOT,
        BURST_HOT_AVX2,
        BITMAP_BTREE_64,
        SWAR8_VARP_DYN,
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
            String[] keys, byte[][] byteKeys, Integer[] vals,
            String[] hits, String[] misses,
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
            return new LoadedData(ks, toBytes(ks), vs, hs, ms, ds.probeMask);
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
            return new LoadedData(ks, toBytes(ks), vs, hs, ms, probeLen - 1);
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
            return new LoadedData(ks, toBytes(ks), vs, hs, ms, probeLen - 1);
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
        @Param({"BURST_BARTRIE_T8", "BURST_BARTRIE_T12", "BURST_BARTRIE_T16", "BITMAP_BTREE_64", "SWAR8_VARP_DYN", "SWAR8_VARP_COMPACT"})
        public Subject subject;

        @Param({"UUID", "URL", "INTEGER", "DENSE_ASCII94", "ZIPF_TEXT"})
        public BenchDataset dataset;

        @Param({"65536"})
        public int size;

        BurstBARTrieMap<Integer> bbar;
        CritBitBurstArtMap<Integer> cbit;
        LpcBurstArtMap<Integer> lpcVw;
        LpcBurstTrieMap<Integer> lpc;
        HotMap<String, Integer> hotClassic;
        ArenaHotMap<Integer> arenaHot;
        BurstHotMap<Integer> burstHot;
        BitmapBTreeMap<Integer> bbt;
        PopcntBurstArtMap<Integer> swar;

        String[] hits;
        String[] misses;
        byte[][] hitBytes;
        byte[][] missBytes;
        int probeMask;
        int c0, c1, c2, c3;

        @Setup(Level.Trial)
        public void setup() {
            LoadedData ld = LoadedData.load(dataset, size);
            this.hits = ld.hits();
            this.misses = ld.misses();
            this.hitBytes = LoadedData.toBytes(ld.hits());
            this.missBytes = LoadedData.toBytes(ld.misses());
            this.probeMask = ld.probeMask();

            switch (subject) {
                case BURST_BARTRIE_T8 -> {
                    bbar = new BurstBARTrieMap<>(64, 8);
                    for (int i = 0; i < ld.keys().length; i++) bbar.putBytes(ld.byteKeys()[i], ld.vals()[i]);
                }
                case BURST_BARTRIE_T12 -> {
                    bbar = new BurstBARTrieMap<>(64, 12);
                    for (int i = 0; i < ld.keys().length; i++) bbar.putBytes(ld.byteKeys()[i], ld.vals()[i]);
                }
                case BURST_BARTRIE_T16 -> {
                    bbar = new BurstBARTrieMap<>(64, 16);
                    for (int i = 0; i < ld.keys().length; i++) bbar.putBytes(ld.byteKeys()[i], ld.vals()[i]);
                }
                case CRITBIT_T12 -> {
                    cbit = new CritBitBurstArtMap<>(64, 12, 32);
                    for (int i = 0; i < ld.keys().length; i++) cbit.putBytes(ld.byteKeys()[i], ld.vals()[i]);
                }
                case LPC_VW_T12 -> {
                    lpcVw = new LpcBurstArtMap<>(64, 12, 32);
                    for (int i = 0; i < ld.keys().length; i++) lpcVw.putBytes(ld.byteKeys()[i], ld.vals()[i]);
                }
                case LPC_BURST -> {
                    lpc = new LpcBurstTrieMap<>(64);
                    for (int i = 0; i < ld.keys().length; i++) lpc.putBytes(ld.byteKeys()[i], ld.vals()[i]);
                }
                case HOT_CLASSIC -> {
                    hotClassic = HotMap.forStrings();
                    for (int i = 0; i < ld.keys().length; i++) hotClassic.put(ld.keys()[i], ld.vals()[i]);
                }
                case ARENA_HOT -> {
                    arenaHot = new ArenaHotMap<>();
                    for (int i = 0; i < ld.keys().length; i++) arenaHot.putBytes(ld.byteKeys()[i], ld.vals()[i]);
                }
                case BURST_HOT -> {
                    burstHot = new BurstHotMap<>(64, false);
                    for (int i = 0; i < ld.keys().length; i++) burstHot.putBytes(ld.byteKeys()[i], ld.vals()[i]);
                }
                case BURST_HOT_AVX2 -> {
                    burstHot = new BurstHotMap<>(64, true);
                    for (int i = 0; i < ld.keys().length; i++) burstHot.putBytes(ld.byteKeys()[i], ld.vals()[i]);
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
            }
        }
    }

    @Benchmark
    public Integer getHit(BenchState s) {
        String k = s.hits[s.c0++ & s.probeMask];
        return switch (s.subject) {
            case BURST_BARTRIE_T8, BURST_BARTRIE_T12, BURST_BARTRIE_T16 -> s.bbar.get(k);
            case CRITBIT_T12 -> s.cbit.get(k);
            case LPC_VW_T12 -> s.lpcVw.get(k);
            case LPC_BURST -> s.lpc.get(k);
            case HOT_CLASSIC -> s.hotClassic.get(k);
            case ARENA_HOT -> s.arenaHot.get(k);
            case BURST_HOT, BURST_HOT_AVX2 -> s.burstHot.get(k);
            case BITMAP_BTREE_64 -> s.bbt.get(k);
            case SWAR8_VARP_DYN, SWAR8_VARP_COMPACT -> s.swar.get(k);
        };
    }

    @Benchmark
    public Integer getMiss(BenchState s) {
        String k = s.misses[s.c1++ & s.probeMask];
        return switch (s.subject) {
            case BURST_BARTRIE_T8, BURST_BARTRIE_T12, BURST_BARTRIE_T16 -> s.bbar.get(k);
            case CRITBIT_T12 -> s.cbit.get(k);
            case LPC_VW_T12 -> s.lpcVw.get(k);
            case LPC_BURST -> s.lpc.get(k);
            case HOT_CLASSIC -> s.hotClassic.get(k);
            case ARENA_HOT -> s.arenaHot.get(k);
            case BURST_HOT, BURST_HOT_AVX2 -> s.burstHot.get(k);
            case BITMAP_BTREE_64 -> s.bbt.get(k);
            case SWAR8_VARP_DYN, SWAR8_VARP_COMPACT -> s.swar.get(k);
        };
    }

    @Benchmark
    public Integer getHitBytes(BenchState s) {
        byte[] k = s.hitBytes[s.c2++ & s.probeMask];
        return switch (s.subject) {
            case BURST_BARTRIE_T8, BURST_BARTRIE_T12, BURST_BARTRIE_T16 -> s.bbar.getBytes(k);
            case CRITBIT_T12 -> s.cbit.getBytes(k);
            case LPC_VW_T12 -> s.lpcVw.getBytes(k);
            case LPC_BURST -> s.lpc.getBytes(k);
            case ARENA_HOT -> s.arenaHot.getBytes(k);
            case BURST_HOT, BURST_HOT_AVX2 -> s.burstHot.getBytes(k);
            case BITMAP_BTREE_64 -> s.bbt.getBytes(k);
            default -> throw new UnsupportedOperationException();
        };
    }

    @Benchmark
    public Integer getMissBytes(BenchState s) {
        byte[] k = s.missBytes[s.c3++ & s.probeMask];
        return switch (s.subject) {
            case BURST_BARTRIE_T8, BURST_BARTRIE_T12, BURST_BARTRIE_T16 -> s.bbar.getBytes(k);
            case CRITBIT_T12 -> s.cbit.getBytes(k);
            case LPC_VW_T12 -> s.lpcVw.getBytes(k);
            case LPC_BURST -> s.lpc.getBytes(k);
            case ARENA_HOT -> s.arenaHot.getBytes(k);
            case BURST_HOT, BURST_HOT_AVX2 -> s.burstHot.getBytes(k);
            case BITMAP_BTREE_64 -> s.bbt.getBytes(k);
            default -> throw new UnsupportedOperationException();
        };
    }

    @Benchmark
    @OutputTimeUnit(TimeUnit.MILLISECONDS)
    public long iterateForEach(BenchState s, Blackhole bh) {
        long[] sum = new long[1];
        switch (s.subject) {
            case BURST_BARTRIE_T8, BURST_BARTRIE_T12, BURST_BARTRIE_T16 -> s.bbar.rangeScan(null, (k, v) -> sum[0] += k.length + v);
            case CRITBIT_T12 -> s.cbit.rangeScan((k, v) -> sum[0] += k.length + v);
            case LPC_VW_T12 -> s.lpcVw.rangeScan((k, v) -> sum[0] += k.length + v);
            case LPC_BURST -> s.lpc.rangeScan((k, v) -> sum[0] += k.length + v);
            case HOT_CLASSIC -> s.hotClassic.forEach((k, v) -> sum[0] += k.length() + v);
            case ARENA_HOT -> s.arenaHot.rangeScan((k, v) -> sum[0] += k.length + v);
            case BURST_HOT, BURST_HOT_AVX2 -> s.burstHot.rangeScan((k, v) -> sum[0] += k.length + v);
            case BITMAP_BTREE_64 -> s.bbt.rangeScan(null, (k, v) -> sum[0] += k.length + v);
            case SWAR8_VARP_DYN, SWAR8_VARP_COMPACT -> s.swar.forEach((k, v) -> sum[0] += k.length() + v);
        }
        bh.consume(sum[0]);
        return sum[0];
    }

    public static void main(String[] args) {
        if (args.length > 0 && "sweep".equals(args[0])) {
            runFillSweep();
            return;
        }
        int n = args.length > 0 ? Integer.parseInt(args[0]) : 65536;
        System.out.printf("=== True BurstBARTrie (Node8/NodeP + Virtual Wormhole NodePR/NodeWH) JOL Report (N = %,d) ===%n", n);
        for (BenchDataset ds : BenchDataset.values()) {
            LoadedData ld = LoadedData.load(ds, n);
            System.out.printf("%n--- Dataset = %s ---%n", ds);

            for (int t : new int[]{8, 12, 16, 24}) {
                BurstBARTrieMap<Integer> bbar = new BurstBARTrieMap<>(64, t);
                for (int i = 0; i < n; i++) bbar.putBytes(ld.byteKeys()[i], ld.vals()[i]);
                BurstBARTrieMap.Stats st = bbar.validate();
                GraphLayout gl = GraphLayout.parseInstance(bbar);
                System.out.printf("  %-20s : %6.2f B/ent | %6d objs | N8=%d NP=%d PR=%d WH=%d bursts=%d fill=%.1f%%%n",
                        "BURST_BARTRIE_T" + t, (double) gl.totalSize() / n, gl.totalCount(),
                        st.node8Count(), st.nodePCount(), st.nodePRCount(), st.nodeWHCount(),
                        st.burstCount(), 100.0 * st.avgLeafFill() / 64.0);
            }

            CritBitBurstArtMap<Integer> cbit = new CritBitBurstArtMap<>(64, 12, 32);
            for (int i = 0; i < n; i++) cbit.putBytes(ld.byteKeys()[i], ld.vals()[i]);
            CritBitBurstArtMap.Stats scb = cbit.stats();
            GraphLayout glCb = GraphLayout.parseInstance(cbit);
            System.out.printf("  %-20s : %6.2f B/ent | %6d objs | N8=%d NP=%d CB=%d WH=%d bursts=%d fill=%.1f%%%n",
                    "CRITBIT_T12", (double) glCb.totalSize() / n, glCb.totalCount(),
                    scb.node8Count(), scb.nodePCount(), scb.critBitCount(), scb.nodeWHCount(),
                    scb.burstCount(), 100.0 * scb.avgLeafFill() / 64.0);

            LpcBurstArtMap<Integer> lpcVw = new LpcBurstArtMap<>(64, 12, 32);
            for (int i = 0; i < n; i++) lpcVw.putBytes(ld.byteKeys()[i], ld.vals()[i]);
            LpcBurstArtMap.Stats slvw = lpcVw.stats();
            GraphLayout glLvw = GraphLayout.parseInstance(lpcVw);
            System.out.printf("  %-20s : %6.2f B/ent | %6d objs | N8=%d NP=%d LPC=%d WH=%d bursts=%d dbl=%d fill=%.1f%%%n",
                    "LPC_VW_T12", (double) glLvw.totalSize() / n, glLvw.totalCount(),
                    slvw.node8Count(), slvw.nodePCount(), slvw.lpcCount(), slvw.nodeWHCount(),
                    slvw.burstCount(), slvw.doubleCount(), 100.0 * slvw.avgLeafFill() / 64.0);

            LpcBurstTrieMap<Integer> lpc = new LpcBurstTrieMap<>(64);
            for (int i = 0; i < n; i++) lpc.putBytes(ld.byteKeys()[i], ld.vals()[i]);
            lpc.validate();
            LpcBurstTrieMap.Stats slpc = lpc.stats();
            GraphLayout glLpc = GraphLayout.parseInstance(lpc);
            System.out.printf("  %-20s : %6.2f B/ent | %6d objs | LPC=%d WH=%d dbl=%d fill=%.1f%% strides=%s%n",
                    "LPC_BURST", (double) glLpc.totalSize() / n, glLpc.totalCount(),
                    slpc.lpcNodes(), slpc.whLeaves(), slpc.doubles(), slpc.avgLeafFillPct(),
                    Arrays.toString(Arrays.copyOfRange(slpc.strideHist(), 1, 9)));

            HotMap<String, Integer> hc = HotMap.forStrings();
            for (int i = 0; i < n; i++) hc.put(ld.keys()[i], ld.vals()[i]);
            GraphLayout glHc = GraphLayout.parseInstance(hc);
            System.out.printf("  %-20s : %6.2f B/ent | %6d objs%n",
                    "HOT_CLASSIC", (double) glHc.totalSize() / n, glHc.totalCount());

            ArenaHotMap<Integer> ah = new ArenaHotMap<>();
            for (int i = 0; i < n; i++) ah.putBytes(ld.byteKeys()[i], ld.vals()[i]);
            ArenaHotMap.Stats sah = ah.stats();
            GraphLayout glAh = GraphLayout.parseInstance(ah);
            System.out.printf("  %-20s : %6.2f B/ent | %6d objs | S=%d M=%d L=%d depth=%d%n",
                    "ARENA_HOT", (double) glAh.totalSize() / n, glAh.totalCount(),
                    sah.singleNodes(), sah.multiNodes(), sah.leaves(), sah.maxDepth());

            BurstHotMap<Integer> bh = new BurstHotMap<>(64);
            for (int i = 0; i < n; i++) bh.putBytes(ld.byteKeys()[i], ld.vals()[i]);
            BurstHotMap.Stats sbh = bh.stats();
            GraphLayout glBh = GraphLayout.parseInstance(bh);
            System.out.printf("  %-20s : %6.2f B/ent | %6d objs | S=%d M=%d WH=%d depth=%d fill=%.1f%%%n",
                    "BURST_HOT", (double) glBh.totalSize() / n, glBh.totalCount(),
                    sbh.singleNodes(), sbh.multiNodes(), sbh.whLeaves(), sbh.maxDepth(),
                    100.0 * sbh.avgLeafFill() / 64.0);

            BitmapBTreeMap<Integer> bbt64 = new BitmapBTreeMap<>(64);
            for (int i = 0; i < n; i++) bbt64.putBytes(ld.byteKeys()[i], ld.vals()[i]);
            BitmapBTreeMap.Stats sbb = bbt64.validate();
            GraphLayout glBbt = GraphLayout.parseInstance(bbt64);
            System.out.printf("  %-20s : %6.2f B/ent | %6d objs | PR=%d WH=%d fill=%.1f%%%n",
                    "BITMAP_BTREE_64", (double) glBbt.totalSize() / n, glBbt.totalCount(),
                    sbb.nodePRCount(), sbb.nodeWHCount(), 100.0 * sbb.avgLeafFill() / 64.0);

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

    private static void runFillSweep() {
        int maxN = 200_000;
        int step = 10_000;
        System.out.println("=== NodeWH Fill Ratio Sweep (N = 10K .. 200K, step 10K, B = 64) ===");
        for (BenchDataset ds : BenchDataset.values()) {
            LoadedData ld = LoadedData.load(ds, maxN);
            BitmapBTreeMap<Integer> bbt = new BitmapBTreeMap<>(64);
            PopcntBurstArtMap<Integer> burst = new PopcntBurstArtMap<>(TierMode.SWAR8_VARP, 64, false);
            BurstBARTrieMap<Integer> bbar = new BurstBARTrieMap<>(64, 12);

            System.out.printf("%n--- Dataset = %s ---%n", ds);
            System.out.printf("  %7s | %18s | %18s | %22s%n",
                    "N", "BitmapBTree (WH)", "BurstART (WH)", "BurstBARTrie T12 (WH)");
            for (int n = step; n <= maxN; n += step) {
                for (int i = n - step; i < n; i++) {
                    bbt.putBytes(ld.byteKeys()[i], ld.vals()[i]);
                    burst.put(ld.keys()[i], ld.vals()[i]);
                    bbar.putBytes(ld.byteKeys()[i], ld.vals()[i]);
                }
                BitmapBTreeMap.Stats sbb = bbt.validate();
                int bWh = burst.nodeStats()[0];
                double bFill = bWh > 0 ? 100.0 * n / (bWh * 64.0) : 0.0;
                BurstBARTrieMap.Stats sbar = bbar.validate();
                System.out.printf("  %6dK | %5.1f%% (%5d WH) | %5.1f%% (%5d WH) | %5.1f%% (%5d WH, b=%d)%n",
                        n / 1000,
                        100.0 * sbb.avgLeafFill() / 64.0, sbb.nodeWHCount(),
                        bFill, bWh,
                        100.0 * sbar.avgLeafFill() / 64.0, sbar.nodeWHCount(), sbar.burstCount());
            }
        }
    }
}

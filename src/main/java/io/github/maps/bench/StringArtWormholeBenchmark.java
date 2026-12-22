package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.StringArenaArtMap;
import io.github.maps.impl.csr.SwissCsrStringMap;
import io.github.maps.impl.wormhole.StringArtWormholeMap;
import io.github.maps.impl.wormhole.StringArtWormholeMap.SuffixMode;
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

import java.util.Map;
import java.util.concurrent.TimeUnit;

/**
 * Head-to-head JOL + JMH ({@code -prof gc}) benchmark for mutable, string-absorbing,
 * per-leaf LCP + Suffix-HOPE {@link StringArtWormholeMap}:
 * <ul>
 *   <li>Compares <b>ART-extracted exact suffix dictionaries + prefix-aligned folding</b>
 *       ({@code fromStringArenaArt}) vs. <b>fixed chunking</b> vs. <b>pre-sampled bulk</b> vs.
 *       <b>pre-sampled dynamic {@code put()}</b>.</li>
 *   <li>Compares against mutable {@link StringArenaArtMap} and immutable {@link SwissCsrStringMap}
 *       across {@code STRING}, {@code URL}, {@code ZIPF_TEXT}, and {@code ZIPF_URL} on
 *       {@code getHitUniform}, {@code getHitZipf}, {@code getMissLate}, and {@code iterateForEach}.</li>
 * </ul>
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 300, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 500, timeUnit = TimeUnit.MILLISECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms2g", "-Xmx2g", "--add-modules", "jdk.incubator.vector"})
public class StringArtWormholeBenchmark {

    public enum Subject {
        STRING_ARENA_ART,
        SAW_ART_RAW,
        SAW_ART_SC,
        SAW_ART_ALM,
        SAW_ART_ONPAIR16_HOPE,
        SAW_PRESAMPLED_SC,
        SAW_DYNAMIC_SC,
        SWISS_CSR_OPT_FSST,
        SWISS_CSR_ONPAIR
    }

    @State(Scope.Benchmark)
    public static class BenchState {
        @Param({
                "STRING_ARENA_ART",
                "SAW_ART_RAW", "SAW_ART_SC", "SAW_ART_ALM", "SAW_ART_ONPAIR16_HOPE",
                "SAW_PRESAMPLED_SC", "SAW_DYNAMIC_SC",
                "SWISS_CSR_OPT_FSST", "SWISS_CSR_ONPAIR"
        })
        public Subject subject;

        @Param({"URL", "ZIPF_TEXT", "ZIPF_URL"})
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
            String[] keys = new String[ds.presentKeys.length];
            StringArenaArtMap<Object> art = new StringArenaArtMap<>();
            for (int i = 0; i < keys.length; i++) {
                keys[i] = (String) ds.presentKeys[i];
                art.put(keys[i], ds.values[i]);
            }
            this.map = switch (subject) {
                case STRING_ARENA_ART -> art;
                case SAW_ART_RAW -> StringArtWormholeMap.fromStringArenaArt(art, SuffixMode.RAW);
                case SAW_ART_SC -> StringArtWormholeMap.fromStringArenaArt(art, SuffixMode.SUFFIX_HOPE_SC);
                case SAW_ART_ALM -> StringArtWormholeMap.fromStringArenaArt(art, SuffixMode.SUFFIX_HOPE_ALM);
                case SAW_ART_ONPAIR16_HOPE -> StringArtWormholeMap.fromStringArenaArt(art, SuffixMode.SUFFIX_ONPAIR16_HOPE);
                case SAW_PRESAMPLED_SC -> StringArtWormholeMap.fromArraysPresampled(keys, ds.values, SuffixMode.SUFFIX_HOPE_SC);
                case SAW_DYNAMIC_SC -> StringArtWormholeMap.fromArraysDynamic(keys, ds.values, SuffixMode.SUFFIX_HOPE_SC);
                case SWISS_CSR_OPT_FSST -> SwissCsrStringMap.fromStringArenaArt(art, SwissCsrStringMap.Mode.BLOCK_PREFIX_OPT_FSST);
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
    public void iterateForEach(BenchState s, Blackhole bh) {
        s.map.forEach((k, v) -> {
            bh.consume(k);
            bh.consume(v);
        });
    }

    /** Prints JOL memory, leaf count, object count, and build/freeze time across STRING, URL, ZIPF_TEXT, ZIPF_URL. */
    public static void main(String[] args) {
        int n = 65536;
        for (KeyType kt : new KeyType[]{KeyType.STRING, KeyType.URL, KeyType.ZIPF_TEXT, KeyType.ZIPF_URL}) {
            Dataset ds = Dataset.generate(kt, n);
            String[] keys = new String[n];
            StringArenaArtMap<Object> art = new StringArenaArtMap<>();
            long rawBytes = 0;
            for (int i = 0; i < n; i++) {
                keys[i] = (String) ds.presentKeys[i];
                rawBytes += keys[i].length();
                art.put(keys[i], ds.values[i]);
            }

            System.out.printf("%n=== StringArtWormhole JOL (KeyType: %s, N=%d, avgRaw=%.1f B) ===%n",
                    kt, n, rawBytes / (double) n);
            System.out.printf("%-30s %9s %9s %9s %8s %7s %9s%n",
                    "Variant", "Tot(B/e)", "NoVal(B)", "Map+Key", "Objs", "Leaves", "Build(ms)");
            System.out.println("-".repeat(88));

            printJol("STRING_ARENA_ART (mutable)", art, ds.values, n, -1, -1.0);
            printJol("CSR:BLOCK_PREFIX_OPT_FSST",
                    SwissCsrStringMap.fromStringArenaArt(art, SwissCsrStringMap.Mode.BLOCK_PREFIX_OPT_FSST),
                    ds.values, n, -1, -1.0);
            printJol("CSR:ONPAIR",
                    SwissCsrStringMap.fromStringArenaArt(art, SwissCsrStringMap.Mode.ONPAIR),
                    ds.values, n, -1, -1.0);
            printJol("CSR:ONPAIR16_HOPE",
                    SwissCsrStringMap.fromStringArenaArt(art, SwissCsrStringMap.Mode.ONPAIR16_HOPE),
                    ds.values, n, -1, -1.0);

            // 1. From StringArenaArtMap (ART prefix-aligned folding + exact suffix dict)
            for (SuffixMode m : SuffixMode.values()) {
                StringArtWormholeMap.fromStringArenaArt(art, m);
                long t0 = System.nanoTime();
                StringArtWormholeMap<Object> saw = StringArtWormholeMap.fromStringArenaArt(art, m);
                double ms = (System.nanoTime() - t0) / 1e6;
                printJol("ART_FOLD:" + m.name(), saw, ds.values, n, saw.leafCount(), ms);
            }
            // 2. Fixed-56 chunking vs. ART-folded A/B check (SC + ONPAIR16_HOPE)
            for (SuffixMode m : new SuffixMode[]{SuffixMode.RAW, SuffixMode.SUFFIX_HOPE_SC, SuffixMode.SUFFIX_ONPAIR16_HOPE}) {
                long t0 = System.nanoTime();
                StringArtWormholeMap<Object> saw = StringArtWormholeMap.fromStringArenaArtFixedChunk(art, m);
                double ms = (System.nanoTime() - t0) / 1e6;
                printJol("ART_FIX56:" + m.name(), saw, ds.values, n, saw.leafCount(), ms);
            }
            // 3. Packed-64 ART-folded (max density, still mutable!)
            for (SuffixMode m : new SuffixMode[]{SuffixMode.SUFFIX_HOPE_SC, SuffixMode.SUFFIX_ONPAIR16_HOPE}) {
                long t0 = System.nanoTime();
                StringArtWormholeMap<Object> saw = StringArtWormholeMap.fromStringArenaArtPacked64(art, m);
                double ms = (System.nanoTime() - t0) / 1e6;
                printJol("ART_PACK64:" + m.name(), saw, ds.values, n, saw.leafCount(), ms);
            }
            // 4. Pre-sampled dictionary (Bulk sorted vs. Dynamic put())
            for (SuffixMode m : new SuffixMode[]{SuffixMode.SUFFIX_HOPE_SC, SuffixMode.SUFFIX_HOPE_ALM, SuffixMode.SUFFIX_ONPAIR16_HOPE}) {
                long t0 = System.nanoTime();
                StringArtWormholeMap<Object> bulk = StringArtWormholeMap.fromArraysPresampled(keys, ds.values, m);
                double ms = (System.nanoTime() - t0) / 1e6;
                printJol("PRESAMP_BULK:" + m.name(), bulk, ds.values, n, bulk.leafCount(), ms);
            }
            for (SuffixMode m : new SuffixMode[]{SuffixMode.RAW, SuffixMode.SUFFIX_HOPE_SC, SuffixMode.SUFFIX_HOPE_ALM}) {
                long t0 = System.nanoTime();
                StringArtWormholeMap<Object> dyn = StringArtWormholeMap.fromArraysDynamic(keys, ds.values, m);
                double ms = (System.nanoTime() - t0) / 1e6;
                printJol("PRESAMP_DYN:" + m.name(), dyn, ds.values, n, dyn.leafCount(), ms);
            }
        }
    }

    private static void printJol(String name, Object map, Object[] values, int n, int leaves, double ms) {
        GraphLayout total = GraphLayout.parseInstance(map);
        GraphLayout vals = GraphLayout.parseInstance((Object) values);
        GraphLayout noVal = total.subtract(vals);
        System.out.printf("%-30s %9.2f %9.2f %9d %8d %7s %9s%n",
                name,
                total.totalSize() / (double) n,
                noVal.totalSize() / (double) n,
                noVal.totalSize(),
                noVal.totalCount(),
                leaves >= 0 ? String.valueOf(leaves) : "-",
                ms >= 0.0 ? String.format("%.1f", ms) : "-");
    }
}

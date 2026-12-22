package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.StringArenaArtMap;
import io.github.maps.impl.csr.SwissCsrStringMap;
import io.github.maps.variant.MapVariant;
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
import org.openjdk.jol.info.GraphLayout;

import java.util.Map;
import java.util.concurrent.TimeUnit;

/**
 * Workload diversity benchmark addressing realistic text distributions and access/miss patterns:
 * <ul>
 *   <li><b>Zipfian text datasets</b>: {@link KeyType#ZIPF_TEXT} (variable-length Zipf(&alpha;=1.0)
 *       natural/technical phrases) and {@link KeyType#ZIPF_URL} (heavy-tailed Zipf domains/paths/queries),
 *       alongside {@link KeyType#STRING} and {@link KeyType#URL}.</li>
 *   <li><b>Access skew</b>: Uniform {@code getHitUniform} vs. Zipf(&theta;=0.99) {@code getHitZipf}.</li>
 *   <li><b>Miss diversity</b>: Early-divergence {@code getMissEarly} (e.g., {@code "key-m-..."} /
 *       byte-0 mismatch) vs. Late-divergence {@code getMissLate} (last character mutated on a real
 *       present key, forcing full prefix/trie traversal to the leaf before rejection).</li>
 * </ul>
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 400, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 600, timeUnit = TimeUnit.MILLISECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms2g", "-Xmx2g", "--add-modules", "jdk.incubator.vector"})
public class WorkloadDiversityBenchmark {

    public enum Subject {
        JDK_HASH_MAP,
        SWISS_HASH_MAP,
        CUCKOO_HASH_MAP,
        ART_MAP,
        ARENA_ART_MAP,
        ART_WORMHOLE_MAP,
        HOT_MAP,
        JDK_TREE_MAP,
        SWISS_CSR_OPT_FSST,
        SWISS_CSR_ONPAIR,
        SWISS_CSR_ONPAIR16_HOPE
    }

    @State(Scope.Benchmark)
    public static class BenchState {
        @Param({
                "JDK_HASH_MAP", "SWISS_HASH_MAP", "CUCKOO_HASH_MAP",
                "ART_MAP", "ARENA_ART_MAP", "ART_WORMHOLE_MAP", "HOT_MAP", "JDK_TREE_MAP",
                "SWISS_CSR_OPT_FSST", "SWISS_CSR_ONPAIR", "SWISS_CSR_ONPAIR16_HOPE"
        })
        public Subject subject;

        @Param({"STRING", "URL", "ZIPF_TEXT", "ZIPF_URL"})
        public KeyType keyType;

        @Param({"65536"})
        public int size;

        Map<Object, Object> map;
        Object[] uniformHits;
        Object[] zipfHits;
        Object[] earlyMisses;
        Object[] lateMisses;
        int probeMask;
        int c0, c1, c2, c3;

        @Setup(Level.Trial)
        @SuppressWarnings("unchecked")
        public void setup() {
            Dataset ds = Dataset.generate(keyType, size);
            this.map = buildSubject(subject, ds);
            this.uniformHits = ds.hitProbeKeys;
            this.zipfHits = ds.zipfHitProbeKeys;
            this.earlyMisses = ds.earlyMissProbeKeys;
            this.lateMisses = ds.lateMissProbeKeys;
            this.probeMask = ds.probeMask;
        }
    }

    @SuppressWarnings("unchecked")
    private static Map<Object, Object> buildSubject(Subject s, Dataset ds) {
        return switch (s) {
            case JDK_HASH_MAP -> MapVariant.JDK_HASH_MAP.fromArrays(ds.presentKeys, ds.values);
            case SWISS_HASH_MAP -> MapVariant.SWISS_HASH_MAP.fromArrays(ds.presentKeys, ds.values);
            case CUCKOO_HASH_MAP -> MapVariant.CUCKOO_HASH_MAP.fromArrays(ds.presentKeys, ds.values);
            case ART_MAP -> MapVariant.ART_MAP.fromArrays(ds.presentKeys, ds.values);
            case ARENA_ART_MAP -> MapVariant.ARENA_ART_MAP.fromArrays(ds.presentKeys, ds.values);
            case ART_WORMHOLE_MAP -> MapVariant.ART_WORMHOLE_MAP.fromArrays(ds.presentKeys, ds.values);
            case HOT_MAP -> MapVariant.HOT_MAP.fromArrays(ds.presentKeys, ds.values);
            case JDK_TREE_MAP -> MapVariant.JDK_TREE_MAP.fromArrays(ds.presentKeys, ds.values);
            case SWISS_CSR_OPT_FSST -> (Map<Object, Object>) (Map<?, ?>) freezeCsr(ds, SwissCsrStringMap.Mode.BLOCK_PREFIX_OPT_FSST);
            case SWISS_CSR_ONPAIR -> (Map<Object, Object>) (Map<?, ?>) freezeCsr(ds, SwissCsrStringMap.Mode.ONPAIR);
            case SWISS_CSR_ONPAIR16_HOPE -> (Map<Object, Object>) (Map<?, ?>) freezeCsr(ds, SwissCsrStringMap.Mode.ONPAIR16_HOPE);
        };
    }

    private static SwissCsrStringMap<Object> freezeCsr(Dataset ds, SwissCsrStringMap.Mode mode) {
        StringArenaArtMap<Object> art = new StringArenaArtMap<>();
        for (int i = 0; i < ds.presentKeys.length; i++) {
            art.put((String) ds.presentKeys[i], ds.values[i]);
        }
        return SwissCsrStringMap.fromStringArenaArt(art, mode);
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
    public Object getMissEarly(BenchState s) {
        return s.map.get(s.earlyMisses[s.c2++ & s.probeMask]);
    }

    @Benchmark
    public Object getMissLate(BenchState s) {
        return s.map.get(s.lateMisses[s.c3++ & s.probeMask]);
    }

    /** Prints JOL memory & freeze-time results on ZIPF_TEXT and ZIPF_URL across all 22 CSR modes + baseline maps. */
    public static void main(String[] args) {
        int n = 65536;
        for (KeyType kt : new KeyType[]{KeyType.ZIPF_TEXT, KeyType.ZIPF_URL}) {
            Dataset ds = Dataset.generate(kt, n);
            StringArenaArtMap<Object> art = new StringArenaArtMap<>();
            long rawBytes = 0;
            int minLen = Integer.MAX_VALUE;
            int maxLen = 0;
            for (int i = 0; i < n; i++) {
                String k = (String) ds.presentKeys[i];
                rawBytes += k.length();
                minLen = Math.min(minLen, k.length());
                maxLen = Math.max(maxLen, k.length());
                art.put(k, ds.values[i]);
            }

            System.out.printf("%n=== Zipfian Dataset JOL (KeyType: %s, N=%d, avgRaw=%.1f B, len=[%d..%d]) ===%n",
                    kt, n, rawBytes / (double) n, minLen, maxLen);
            System.out.printf("%-26s %10s %10s %10s %9s %9s%n",
                    "Variant / Codec", "Tot(B/ent)", "NoVal(B/e)", "Map+Key(B)", "Objs", "Build(ms)");
            System.out.println("-".repeat(80));

            // Baseline maps (total heap including key String objects!)
            for (MapVariant mv : new MapVariant[]{
                    MapVariant.JDK_HASH_MAP, MapVariant.SWISS_HASH_MAP, MapVariant.CUCKOO_HASH_MAP,
                    MapVariant.ART_MAP, MapVariant.ARENA_ART_MAP, MapVariant.ART_WORMHOLE_MAP,
                    MapVariant.HOT_MAP, MapVariant.JDK_TREE_MAP
            }) {
                long t0 = System.nanoTime();
                Map<Object, Object> m = mv.fromArrays(ds.presentKeys, ds.values);
                double ms = (System.nanoTime() - t0) / 1e6;
                GraphLayout total = GraphLayout.parseInstance(m);
                GraphLayout vals = GraphLayout.parseInstance((Object) ds.values);
                GraphLayout noVal = total.subtract(vals);
                System.out.printf("%-26s %10.2f %10.2f %10d %9d %9.1f%n",
                        mv.name(), total.totalSize() / (double) n, noVal.totalSize() / (double) n,
                        noVal.totalSize(), noVal.totalCount(), ms);
            }
            {
                GraphLayout total = GraphLayout.parseInstance(art);
                GraphLayout vals = GraphLayout.parseInstance((Object) ds.values);
                GraphLayout noVal = total.subtract(vals);
                System.out.printf("%-26s %10.2f %10.2f %10d %9d %9s%n",
                        "STRING_ARENA_ART", total.totalSize() / (double) n, noVal.totalSize() / (double) n,
                        noVal.totalSize(), noVal.totalCount(), "-");
            }
            for (SwissCsrStringMap.Mode m : SwissCsrStringMap.Mode.values()) {
                SwissCsrStringMap.fromStringArenaArt(art, m);
                long t0 = System.nanoTime();
                SwissCsrStringMap<Object> csr = SwissCsrStringMap.fromStringArenaArt(art, m);
                double ms = (System.nanoTime() - t0) / 1e6;
                GraphLayout total = GraphLayout.parseInstance(csr);
                GraphLayout vals = GraphLayout.parseInstance((Object) ds.values);
                GraphLayout noVal = total.subtract(vals);
                System.out.printf("%-26s %10.2f %10.2f %10d %9d %9.1f%n",
                        "CSR:" + m.name(), total.totalSize() / (double) n, noVal.totalSize() / (double) n,
                        noVal.totalSize(), noVal.totalCount(), ms);
            }
        }
    }
}

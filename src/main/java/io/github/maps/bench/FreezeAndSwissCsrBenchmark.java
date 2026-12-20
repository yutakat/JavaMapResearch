package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.StringArenaArtMap;
import io.github.maps.impl.csr.SwissCsrStringMap;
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

import java.util.Map;
import java.util.concurrent.TimeUnit;

/**
 * Head-to-head JOL memory & JMH ({@code -prof gc}) benchmark comparing:
 * <ol>
 *   <li>{@link HopeImmutableArtMap} trained via sampled {@code fromArrays} vs. {@code Node1}-guided
 *       {@link StringArenaArtMap#toHopeImmutableArtMap(HopeEncoder.Mode)}.</li>
 *   <li>1-level {@link SwissCsrStringMap} ({@code PACKED_RAW}, {@code HOPE_ALM},
 *       {@code BLOCK_PREFIX_RAW}, {@code BLOCK_PREFIX_SC}) frozen from {@link StringArenaArtMap}.</li>
 * </ol>
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 500, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 800, timeUnit = TimeUnit.MILLISECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms2g", "-Xmx2g", "--add-modules", "jdk.incubator.vector"})
@State(Scope.Thread)
public class FreezeAndSwissCsrBenchmark {

    public enum Target {
        HOPE_ART_SC_SAMPLED,
        HOPE_ART_SC_NODE1,
        HOPE_ART_ALM_SAMPLED,
        HOPE_ART_ALM_NODE1,
        SWISS_CSR_RAW,
        SWISS_CSR_HOPE_ALM,
        SWISS_CSR_BLK16_RAW,
        SWISS_CSR_BLK16_SC
    }

    @Param({
            "HOPE_ART_SC_NODE1",
            "HOPE_ART_ALM_SAMPLED",
            "HOPE_ART_ALM_NODE1",
            "SWISS_CSR_RAW",
            "SWISS_CSR_HOPE_ALM",
            "SWISS_CSR_BLK16_RAW",
            "SWISS_CSR_BLK16_SC"
    })
    public Target target;

    @Param({"STRING", "UUID", "SFDC_ID18", "URL"})
    public KeyType keyType;

    @Param({"65536"})
    public int size;

    private Dataset dataset;
    private String[] stringKeys;
    private StringArenaArtMap<Object> stagingArt;
    private Map<String, Object> map;
    private Object[] hitProbeKeys;
    private Object[] missProbeKeys;
    private int probeMask;
    private int probeIndex;

    @Setup(Level.Trial)
    public void setup() {
        this.dataset = Dataset.generate(keyType, size);
        this.stringKeys = new String[dataset.presentKeys.length];
        this.stagingArt = new StringArenaArtMap<>();
        for (int i = 0; i < dataset.presentKeys.length; i++) {
            String k = (String) dataset.presentKeys[i];
            this.stringKeys[i] = k;
            this.stagingArt.put(k, dataset.values[i]);
        }
        this.map = buildTarget(target, stagingArt, stringKeys, dataset.values);
        this.hitProbeKeys = dataset.hitProbeKeys;
        this.missProbeKeys = dataset.missProbeKeys;
        this.probeMask = dataset.probeMask;
        this.probeIndex = 0;
    }

    private static Map<String, Object> buildTarget(Target t, StringArenaArtMap<Object> art,
                                                   String[] keys, Object[] values) {
        return switch (t) {
            case HOPE_ART_SC_SAMPLED -> HopeImmutableArtMap.fromArrays(keys, values, HopeEncoder.Mode.SINGLE_CHAR);
            case HOPE_ART_SC_NODE1 -> art.toHopeImmutableArtMap(HopeEncoder.Mode.SINGLE_CHAR);
            case HOPE_ART_ALM_SAMPLED -> HopeImmutableArtMap.fromArrays(keys, values, HopeEncoder.Mode.ALM);
            case HOPE_ART_ALM_NODE1 -> art.toHopeImmutableArtMap(HopeEncoder.Mode.ALM);
            case SWISS_CSR_RAW -> art.toSwissCsrMap(SwissCsrStringMap.Mode.PACKED_RAW);
            case SWISS_CSR_HOPE_ALM -> art.toSwissCsrMap(SwissCsrStringMap.Mode.HOPE_ALM);
            case SWISS_CSR_BLK16_RAW -> art.toSwissCsrMap(SwissCsrStringMap.Mode.BLOCK_PREFIX_RAW);
            case SWISS_CSR_BLK16_SC -> art.toSwissCsrMap(SwissCsrStringMap.Mode.BLOCK_PREFIX_SC);
        };
    }

    @Benchmark
    public Object getHit() {
        return map.get(hitProbeKeys[probeIndex++ & probeMask]);
    }

    @Benchmark
    public Object getMiss() {
        return map.get(missProbeKeys[probeIndex++ & probeMask]);
    }

    @Benchmark
    @OutputTimeUnit(TimeUnit.MICROSECONDS)
    public void iterateForEach(Blackhole bh) {
        map.forEach((k, v) -> {
            bh.consume(k);
            bh.consume(v);
        });
    }

    @Benchmark
    @OutputTimeUnit(TimeUnit.MICROSECONDS)
    public Object buildOrFreeze() {
        return buildTarget(target, stagingArt, stringKeys, dataset.values);
    }

    /** Prints OpenJDK JOL total retained heap & no-val footprint comparison across all modes. */
    public static void main(String[] args) {
        int[] sizes = {1024, 65536};
        KeyType[] keyTypes = {KeyType.STRING, KeyType.UUID, KeyType.SFDC_ID18, KeyType.URL};

        for (KeyType kt : keyTypes) {
            System.out.printf("%n=== JOL Total & No-Val Heap (KeyType: %s) ===%n", kt);
            System.out.printf("%-22s %6s %10s %10s %10s %10s %8s %8s%n",
                    "Variant", "Size", "Total(B)", "Tot(B/ent)", "NoVal(B)", "NoVal/ent", "MapObjs", "TotObjs");
            System.out.println("-".repeat(94));

            for (int n : sizes) {
                Dataset ds = Dataset.generate(kt, n);
                String[] keys = new String[n];
                StringArenaArtMap<Object> art = new StringArenaArtMap<>();
                for (int i = 0; i < n; i++) {
                    keys[i] = (String) ds.presentKeys[i];
                    art.put(keys[i], ds.values[i]);
                }
                printRow("STRING_ARENA_ART", n, art, ds.values);
                for (Target t : Target.values()) {
                    Map<String, Object> m = buildTarget(t, art, keys, ds.values);
                    printRow(t.name(), n, m, ds.values);
                }
            }
        }
    }

    private static void printRow(String name, int n, Object mapObj, Object[] values) {
        GraphLayout total = GraphLayout.parseInstance(mapObj);
        GraphLayout valsOnly = GraphLayout.parseInstance((Object) values);
        GraphLayout noVal = total.subtract(valsOnly);
        long totBytes = total.totalSize();
        long nvBytes = noVal.totalSize();
        System.out.printf("%-22s %6d %10d %10.2f %10d %10.2f %8d %8d%n",
                name, n, totBytes, totBytes / (double) n,
                nvBytes, nvBytes / (double) n,
                noVal.totalCount(), total.totalCount());
    }
}

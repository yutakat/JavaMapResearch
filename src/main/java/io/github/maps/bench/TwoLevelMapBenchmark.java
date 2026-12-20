package io.github.maps.bench;

import io.github.maps.impl.art.TwoLevelArenaArtMap;
import io.github.maps.impl.csr.CsrTwoLevelMap;
import io.github.maps.impl.csr.HopeCsrTwoLevelMap;
import io.github.maps.impl.csr.RadixCsrTwoLevelMap;
import io.github.maps.impl.csr.SwissCsrTwoLevelMap;
import io.github.maps.impl.openaddr.SwissHashMap;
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

import java.util.HashMap;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;
import java.util.concurrent.TimeUnit;

/**
 * Benchmarks realistic two-level maps ({@code Map<String, Map<String, Object>>}) across three
 * fanout shapes totaling {@code N = 65,536} leaf entries:
 * <ul>
 *   <li>{@code SPARSE_16384x4}: 16,384 outer keys &times; 4 inner keys (e.g., user &rarr; attributes)</li>
 *   <li>{@code BALANCED_1024x64}: 1,024 outer keys &times; 64 inner keys (e.g., tenant &rarr; resources)</li>
 *   <li>{@code DENSE_64x1024}: 64 outer keys &times; 1,024 inner keys (e.g., bucket &rarr; objects)</li>
 * </ul>
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 500, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 1, timeUnit = TimeUnit.SECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms1g", "-Xmx1g", "--add-modules", "jdk.incubator.vector"})
@State(Scope.Thread)
public class TwoLevelMapBenchmark {

    public enum Shape {
        SPARSE_16384x4(16_384, 4),
        BALANCED_1024x64(1_024, 64),
        DENSE_64x1024(64, 1_024);

        public final int outerCount;
        public final int innerCount;

        Shape(int outerCount, int innerCount) {
            this.outerCount = outerCount;
            this.innerCount = innerCount;
        }
    }

    @Param({
            "JDK_HASH_2LEVEL", "JDK_TREE_2LEVEL", "SWISS_2LEVEL",
            "CSR_2LEVEL", "PACKED_CSR_RAW", "HOPE_CSR_SC", "HOPE_CSR_ALM",
            "SWISS_CSR_STRING", "SWISS_CSR_RAW", "SWISS_CSR_ALM",
            "RADIX_CSR_STRING", "RADIX_CSR_RAW", "RADIX_CSR_ALM",
            "TWO_LEVEL_ARENA_ART"
    })
    public String variant;

    @Param({"SPARSE_16384x4", "BALANCED_1024x64", "DENSE_64x1024"})
    public Shape shape;

    private String[] allK1;
    private String[] allK2;
    private Object[] allVals;

    private String[] outerKeys;
    private String[][] groupInnerKeys;
    private String[] probeHitK1;
    private String[] probeHitK2;
    private String[] probeMissK1;
    private String[] probeMissK2;
    private int probeMask;
    private int probeIdx;

    private Map<String, Map<String, Object>> map;
    private TwoLevelArenaArtMap<Object> artMap;
    private CsrTwoLevelMap<Object> csrMap;
    private HopeCsrTwoLevelMap<Object> hopeCsrMap;
    private SwissCsrTwoLevelMap<Object> swissCsrMap;
    private RadixCsrTwoLevelMap<Object> radixCsrMap;

    @Setup(Level.Trial)
    public void setup() {
        int g = shape.outerCount;
        int m = shape.innerCount;
        int n = g * m;

        this.outerKeys = new String[g];
        this.groupInnerKeys = new String[g][m];
        this.allK1 = new String[n];
        this.allK2 = new String[n];
        this.allVals = new Object[n];

        Random rng = new Random(20261219L + g);
        int idx = 0;
        for (int i = 0; i < g; i++) {
            String k1 = String.format("tenant/org-%05d/ws-%02x", i, (i * 31) & 0xFF);
            outerKeys[i] = k1;
            for (int j = 0; j < m; j++) {
                String k2 = String.format("res/item-%04d-%04x", j, rng.nextInt(0x10000));
                groupInnerKeys[i][j] = k2;
                allK1[idx] = k1;
                allK2[idx] = k2;
                allVals[idx] = Integer.valueOf(idx);
                idx++;
            }
        }
        // Shuffle insertion order so trees aren't built in sorted order
        for (int i = n - 1; i > 0; i--) {
            int j = rng.nextInt(i + 1);
            String t1 = allK1[i]; allK1[i] = allK1[j]; allK1[j] = t1;
            String t2 = allK2[i]; allK2[i] = allK2[j]; allK2[j] = t2;
            Object tv = allVals[i]; allVals[i] = allVals[j]; allVals[j] = tv;
        }

        this.map = buildVariant(variant, allK1, allK2, allVals);
        this.artMap = (map instanceof TwoLevelArenaArtMap<Object> a) ? a : null;
        this.csrMap = (map instanceof CsrTwoLevelMap<Object> c) ? c : null;
        this.hopeCsrMap = (map instanceof HopeCsrTwoLevelMap<Object> h) ? h : null;
        this.swissCsrMap = (map instanceof SwissCsrTwoLevelMap<Object> s) ? s : null;
        this.radixCsrMap = (map instanceof RadixCsrTwoLevelMap<Object> r) ? r : null;

        int probes = 16_384;
        this.probeMask = probes - 1;
        this.probeHitK1 = new String[probes];
        this.probeHitK2 = new String[probes];
        this.probeMissK1 = new String[probes];
        this.probeMissK2 = new String[probes];
        for (int i = 0; i < probes; i++) {
            int pick = rng.nextInt(n);
            probeHitK1[i] = allK1[pick];
            probeHitK2[i] = allK2[pick];
            probeMissK1[i] = String.format("tenant/org-%05d/ws-fe", g + rng.nextInt(g));
            probeMissK2[i] = String.format("res/item-%04d-fefe", m + rng.nextInt(m));
        }
        this.probeIdx = 0;
    }

    public static Map<String, Map<String, Object>> buildVariant(String variant, String[] k1s, String[] k2s, Object[] vals) {
        int n = k1s.length;
        return switch (variant) {
            case "JDK_HASH_2LEVEL" -> {
                HashMap<String, Map<String, Object>> outer = new HashMap<>();
                for (int i = 0; i < n; i++) {
                    outer.computeIfAbsent(k1s[i], k -> new HashMap<>()).put(k2s[i], vals[i]);
                }
                yield outer;
            }
            case "JDK_TREE_2LEVEL" -> {
                TreeMap<String, Map<String, Object>> outer = new TreeMap<>();
                for (int i = 0; i < n; i++) {
                    outer.computeIfAbsent(k1s[i], k -> new TreeMap<>()).put(k2s[i], vals[i]);
                }
                yield outer;
            }
            case "SWISS_2LEVEL" -> {
                SwissHashMap<String, Map<String, Object>> outer = new SwissHashMap<>();
                for (int i = 0; i < n; i++) {
                    Map<String, Object> inner = outer.get(k1s[i]);
                    if (inner == null) {
                        inner = new SwissHashMap<>();
                        outer.put(k1s[i], inner);
                    }
                    inner.put(k2s[i], vals[i]);
                }
                yield outer;
            }
            case "CSR_2LEVEL" -> CsrTwoLevelMap.fromTriples(k1s, k2s, vals);
            case "PACKED_CSR_RAW" -> HopeCsrTwoLevelMap.fromTriples(k1s, k2s, vals, HopeCsrTwoLevelMap.Encoding.RAW);
            case "HOPE_CSR_SC" -> HopeCsrTwoLevelMap.fromTriples(k1s, k2s, vals, HopeCsrTwoLevelMap.Encoding.HOPE_SINGLE_CHAR);
            case "HOPE_CSR_ALM" -> HopeCsrTwoLevelMap.fromTriples(k1s, k2s, vals, HopeCsrTwoLevelMap.Encoding.HOPE_ALM);
            case "SWISS_CSR_STRING" -> SwissCsrTwoLevelMap.fromTriples(k1s, k2s, vals, SwissCsrTwoLevelMap.Storage.STRING);
            case "SWISS_CSR_RAW" -> SwissCsrTwoLevelMap.fromTriples(k1s, k2s, vals, SwissCsrTwoLevelMap.Storage.PACKED_RAW);
            case "SWISS_CSR_ALM" -> SwissCsrTwoLevelMap.fromTriples(k1s, k2s, vals, SwissCsrTwoLevelMap.Storage.HOPE_ALM);
            case "RADIX_CSR_STRING" -> RadixCsrTwoLevelMap.fromTriples(k1s, k2s, vals, RadixCsrTwoLevelMap.Storage.STRING);
            case "RADIX_CSR_RAW" -> RadixCsrTwoLevelMap.fromTriples(k1s, k2s, vals, RadixCsrTwoLevelMap.Storage.PACKED_RAW);
            case "RADIX_CSR_ALM" -> RadixCsrTwoLevelMap.fromTriples(k1s, k2s, vals, RadixCsrTwoLevelMap.Storage.HOPE_ALM);
            case "TWO_LEVEL_ARENA_ART" -> TwoLevelArenaArtMap.fromTriples(k1s, k2s, vals);
            default -> throw new IllegalArgumentException("Unknown variant: " + variant);
        };
    }

    /** Idiomatic 2-level hit: {@code outer.get(k1).get(k2)}. */
    @Benchmark
    public Object getTwoLevelHit() {
        int i = probeIdx++ & probeMask;
        Map<String, Object> sub = map.get(probeHitK1[i]);
        return sub != null ? sub.get(probeHitK2[i]) : null;
    }

    /** Direct 2-key hit (zero view allocation for ART/CSR; identical 2-step for nested maps). */
    @Benchmark
    public Object getDirectHit() {
        int i = probeIdx++ & probeMask;
        if (artMap != null) {
            return artMap.get(probeHitK1[i], probeHitK2[i]);
        }
        if (csrMap != null) {
            return csrMap.get(probeHitK1[i], probeHitK2[i]);
        }
        if (hopeCsrMap != null) {
            return hopeCsrMap.get(probeHitK1[i], probeHitK2[i]);
        }
        if (swissCsrMap != null) {
            return swissCsrMap.get(probeHitK1[i], probeHitK2[i]);
        }
        if (radixCsrMap != null) {
            return radixCsrMap.get(probeHitK1[i], probeHitK2[i]);
        }
        Map<String, Object> sub = map.get(probeHitK1[i]);
        return sub != null ? sub.get(probeHitK2[i]) : null;
    }

    /** Present {@code k1}, absent {@code k2}. */
    @Benchmark
    public Object getTwoLevelMissK2() {
        int i = probeIdx++ & probeMask;
        if (artMap != null) {
            return artMap.get(probeHitK1[i], probeMissK2[i]);
        }
        if (csrMap != null) {
            return csrMap.get(probeHitK1[i], probeMissK2[i]);
        }
        if (hopeCsrMap != null) {
            return hopeCsrMap.get(probeHitK1[i], probeMissK2[i]);
        }
        if (swissCsrMap != null) {
            return swissCsrMap.get(probeHitK1[i], probeMissK2[i]);
        }
        if (radixCsrMap != null) {
            return radixCsrMap.get(probeHitK1[i], probeMissK2[i]);
        }
        Map<String, Object> sub = map.get(probeHitK1[i]);
        return sub != null ? sub.get(probeMissK2[i]) : null;
    }

    /** Absent {@code k1}. */
    @Benchmark
    public Object getTwoLevelMissK1() {
        int i = probeIdx++ & probeMask;
        return map.get(probeMissK1[i]);
    }

    /** Fetch sub-map once, then perform 4 inner lookups inside it (amortizing outer lookup!). */
    @Benchmark
    public void subMapBatch4(Blackhole bh) {
        int gIdx = probeIdx++ & (outerKeys.length - 1);
        Map<String, Object> sub = map.get(outerKeys[gIdx]);
        String[] ks = groupInnerKeys[gIdx];
        int step = Math.max(1, ks.length >>> 2);
        for (int j = 0; j < 4; j++) {
            bh.consume(sub.get(ks[(j * step) % ks.length]));
        }
    }

    /** Iterate all entries of one outer group {@code k1}. */
    @Benchmark
    @OutputTimeUnit(TimeUnit.MICROSECONDS)
    public void iterateSubMap(Blackhole bh) {
        int gIdx = probeIdx++ & (outerKeys.length - 1);
        if (artMap != null) {
            artMap.forEachInGroup(outerKeys[gIdx], (k2, v) -> {
                bh.consume(k2);
                bh.consume(v);
            });
        } else if (csrMap != null) {
            csrMap.forEachInGroup(outerKeys[gIdx], (k2, v) -> {
                bh.consume(k2);
                bh.consume(v);
            });
        } else if (hopeCsrMap != null) {
            hopeCsrMap.forEachInGroup(outerKeys[gIdx], (k2, v) -> {
                bh.consume(k2);
                bh.consume(v);
            });
        } else if (swissCsrMap != null) {
            swissCsrMap.forEachInGroup(outerKeys[gIdx], (k2, v) -> {
                bh.consume(k2);
                bh.consume(v);
            });
        } else if (radixCsrMap != null) {
            radixCsrMap.forEachInGroup(outerKeys[gIdx], (k2, v) -> {
                bh.consume(k2);
                bh.consume(v);
            });
        } else {
            map.get(outerKeys[gIdx]).forEach((k2, v) -> {
                bh.consume(k2);
                bh.consume(v);
            });
        }
    }

    /** Build the full 65,536-entry 2-level map from shuffled {@code (k1, k2, v)} triples. */
    @Benchmark
    @OutputTimeUnit(TimeUnit.MICROSECONDS)
    public Object buildFromTriples() {
        return buildVariant(variant, allK1, allK2, allVals);
    }
}

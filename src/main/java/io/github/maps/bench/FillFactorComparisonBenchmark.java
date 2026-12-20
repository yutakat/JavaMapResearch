package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.openaddr.ElasticHashMap;
import io.github.maps.impl.openaddr.FunnelHashMap;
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
 * Compares {@link ElasticHashMap} and {@link FunnelHashMap} across configurable fill factors
 * ({@code 0.90}, {@code 0.80}, {@code 0.75}) for reads, writes, iteration, presized construction,
 * and JOL structural footprint.
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 500, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 1, timeUnit = TimeUnit.SECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms1g", "-Xmx1g"})
@State(Scope.Thread)
public class FillFactorComparisonBenchmark {

    @Param({"ELASTIC", "FUNNEL"})
    public String mapType;

    @Param({"0.90", "0.80", "0.75"})
    public double loadFactor;

    @Param({"INTEGER", "STRING"})
    public KeyType keyType;

    @Param({"65536"})
    public int size;

    private Dataset dataset;
    private Map<Object, Object> readMap;
    private Map<Object, Object> mutateMap;
    private Object[] hitProbeKeys;
    private Object[] missProbeKeys;
    private Object[] presentKeys;
    private Object[] values;
    private int probeMask;
    private int probeIndex;
    private int mutateIndex;
    private int updateCounter;

    @Setup(Level.Trial)
    public void setupTrial() {
        this.dataset = Dataset.generate(keyType, size);
        this.hitProbeKeys = dataset.hitProbeKeys;
        this.missProbeKeys = dataset.missProbeKeys;
        this.presentKeys = dataset.presentKeys;
        this.values = dataset.values;
        this.probeMask = dataset.probeMask;
        this.probeIndex = 0;
        this.mutateIndex = 0;
        this.updateCounter = 0;
        this.readMap = buildPresized();
        this.mutateMap = buildPresized();
    }

    private Map<Object, Object> buildPresized() {
        if ("ELASTIC".equals(mapType)) {
            return ElasticHashMap.fromArrays(presentKeys, values, loadFactor);
        }
        return FunnelHashMap.fromArrays(presentKeys, values, loadFactor);
    }

    @Benchmark
    public Object getHit() {
        return readMap.get(hitProbeKeys[probeIndex++ & probeMask]);
    }

    @Benchmark
    public Object getMiss() {
        return readMap.get(missProbeKeys[probeIndex++ & probeMask]);
    }

    @Benchmark
    public Object putUpdateExisting() {
        int idx = mutateIndex++ & (size - 1);
        Object k = presentKeys[idx];
        Object v = values[(idx + (++updateCounter)) & (size - 1)];
        return mutateMap.put(k, v);
    }

    @Benchmark
    public Object removeAndReinsert() {
        int idx = mutateIndex++ & (size - 1);
        Object k = presentKeys[idx];
        Object old = mutateMap.remove(k);
        mutateMap.put(k, old);
        return old;
    }

    @Benchmark
    @OutputTimeUnit(TimeUnit.MICROSECONDS)
    public Map<Object, Object> buildFromArraysPresized() {
        return buildPresized();
    }

    @Benchmark
    @OutputTimeUnit(TimeUnit.MICROSECONDS)
    public void iterateForEach(Blackhole bh) {
        readMap.forEach((k, v) -> {
            bh.consume(k);
            bh.consume(v);
        });
    }

    /** Prints JOL structural memory & internal layout stats for 0.90, 0.80, and 0.75 fill factors. */
    public static void main(String[] args) {
        int n = 65_536;
        double[] factors = {0.90, 0.80, 0.75};
        Dataset ds = Dataset.generate(KeyType.INTEGER, n);
        GraphLayout kvLayout = GraphLayout.parseInstance(ds.presentKeys, ds.values);

        System.out.printf("%-10s %-6s %8s %9s %10s %10s %12s %s%n",
                "MapType", "Target", "Cap", "ActLoad", "Ovh(B)", "Ovh(B/ent)", "OvhObjs", "InternalConfig");
        System.out.println("-".repeat(100));

        for (double lf : factors) {
            ElasticHashMap<Object, Object> em = ElasticHashMap.fromArrays(ds.presentKeys, ds.values, lf);
            GraphLayout ovh = GraphLayout.parseInstance(em).subtract(kvLayout);
            System.out.printf("%-10s %-6.2f %8d %8.1f%% %10d %10.2f %12d deltaInv=%d, maxProbes=%d, activeLvls=%d/%d%n",
                    "ELASTIC", lf, em.capacity(), (100.0 * n) / em.capacity(),
                    ovh.totalSize(), (double) ovh.totalSize() / n, ovh.totalCount(),
                    em.deltaInv(), em.maxUpperGroupProbes(), em.activeLevels(), em.numLevels());
        }
        for (double lf : factors) {
            FunnelHashMap<Object, Object> fm = FunnelHashMap.fromArrays(ds.presentKeys, ds.values, lf);
            GraphLayout ovh = GraphLayout.parseInstance(fm).subtract(kvLayout);
            System.out.printf("%-10s %-6.2f %8d %8.1f%% %10d %10.2f %12d L0=%.0f%%, lvls=%d, specialUsed=%d%n",
                    "FUNNEL", lf, fm.capacity(), (100.0 * n) / fm.capacity(),
                    ovh.totalSize(), (double) ovh.totalSize() / n, ovh.totalCount(),
                    fm.level0Share() * 100.0, fm.numFunnelLevels(), fm.specialUsed());
        }
    }
}

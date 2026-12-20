package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.ArenaConcurrentArtOlcMap;
import io.github.maps.impl.art.ConcurrentArtOlcMap;
import io.github.maps.impl.openaddr.ConcurrentSwissHashMap;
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

import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.ConcurrentMap;
import java.util.concurrent.ConcurrentSkipListMap;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicInteger;

/**
 * Multi-threaded JMH ({@code -prof gc}) &amp; OpenJDK JOL benchmark comparing
 * {@link ConcurrentArtOlcMap} (ART-OLC) against {@link ConcurrentSkipListMap} (JDK ordered
 * concurrent baseline) and {@link ConcurrentHashMap} (JDK unordered concurrent reference).
 *
 * <p>Run with {@code -t 1}, {@code -t 4}, or {@code -t 8} in {@link Mode#Throughput} ({@code ops/us})
 * or {@link Mode#AverageTime} ({@code ns/op}).
 */
@BenchmarkMode(Mode.Throughput)
@OutputTimeUnit(TimeUnit.MICROSECONDS)
@Warmup(iterations = 2, time = 500, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 800, timeUnit = TimeUnit.MILLISECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms2g", "-Xmx2g", "--add-modules", "jdk.incubator.vector"})
public class ConcurrentOrderedMapBenchmark {

    public enum Variant {
        CONCURRENT_SWISS,
        CONCURRENT_ART_OLC,
        ARENA_CONCURRENT_ART_OLC,
        JDK_CONCURRENT_SKIPLIST,
        JDK_CONCURRENT_HASH_MAP
    }

    @State(Scope.Benchmark)
    public static class MapState {
        @Param({"CONCURRENT_SWISS", "CONCURRENT_ART_OLC", "ARENA_CONCURRENT_ART_OLC", "JDK_CONCURRENT_SKIPLIST", "JDK_CONCURRENT_HASH_MAP"})
        public Variant variant;

        @Param({"INTEGER", "STRING", "URL"})
        public KeyType keyType;

        @Param({"65536"})
        public int size;

        Dataset dataset;
        ConcurrentMap<Object, Object> map;
        Object[] hitProbeKeys;
        Object[] missProbeKeys;
        Object[] presentKeys;
        Object[] values;
        int probeMask;
        final AtomicInteger threadIds = new AtomicInteger();

        @Setup(Level.Trial)
        public void setup() {
            this.dataset = Dataset.generate(keyType, size);
            this.map = createMap(variant, keyType, size);
            for (int i = 0; i < dataset.presentKeys.length; i++) {
                this.map.put(dataset.presentKeys[i], dataset.values[i]);
            }
            this.hitProbeKeys = dataset.hitProbeKeys;
            this.missProbeKeys = dataset.missProbeKeys;
            this.presentKeys = dataset.presentKeys;
            this.values = dataset.values;
            this.probeMask = dataset.probeMask;
            this.threadIds.set(0);
        }
    }

    @State(Scope.Thread)
    public static class ThreadCursor {
        int idx;
        int churnIdx;
        int tid;

        @Setup(Level.Trial)
        public void setup(MapState s) {
            this.tid = s.threadIds.getAndIncrement();
            this.idx = this.tid * 9973;
            this.churnIdx = this.tid;
        }
    }

    @SuppressWarnings("unchecked")
    private static ConcurrentMap<Object, Object> createMap(Variant v, KeyType kt, int size) {
        return switch (v) {
            case CONCURRENT_SWISS -> new ConcurrentSwissHashMap<>(size);
            case CONCURRENT_ART_OLC -> (ConcurrentMap<Object, Object>) (Object)
                    (kt == KeyType.INTEGER ? ConcurrentArtOlcMap.forIntegers() : ConcurrentArtOlcMap.forStrings());
            case ARENA_CONCURRENT_ART_OLC -> (ConcurrentMap<Object, Object>) (Object)
                    (kt == KeyType.INTEGER ? ArenaConcurrentArtOlcMap.forIntegers() : ArenaConcurrentArtOlcMap.forStrings());
            case JDK_CONCURRENT_SKIPLIST -> new ConcurrentSkipListMap<>();
            case JDK_CONCURRENT_HASH_MAP -> new ConcurrentHashMap<>(size * 2);
        };
    }

    @Benchmark
    public Object getHit(MapState s, ThreadCursor c) {
        return s.map.get(s.hitProbeKeys[c.idx++ & s.probeMask]);
    }

    @Benchmark
    public Object getMiss(MapState s, ThreadCursor c) {
        return s.map.get(s.missProbeKeys[c.idx++ & s.probeMask]);
    }

    @Benchmark
    public Object readHeavy95(MapState s, ThreadCursor c) {
        int i = c.idx++;
        if ((i & 31) != 0) {
            return s.map.get(s.hitProbeKeys[i & s.probeMask]);
        }
        int pi = i & (s.presentKeys.length - 1);
        return s.map.put(s.presentKeys[pi], s.values[(pi + 1) & (s.values.length - 1)]);
    }

    @Benchmark
    public Object putUpdate100(MapState s, ThreadCursor c) {
        int pi = c.idx++ & (s.presentKeys.length - 1);
        return s.map.put(s.presentKeys[pi], s.values[(pi + 1) & (s.values.length - 1)]);
    }

    @Benchmark
    public Object churnRemoveReinsert(MapState s, ThreadCursor c) {
        // Each thread cycles over its own disjoint stride of keys to exercise concurrent split/collapse!
        int mask = s.presentKeys.length - 1;
        int pi = c.churnIdx & mask;
        c.churnIdx += 16;
        Object k = s.presentKeys[pi];
        Object prev = s.map.remove(k);
        return s.map.put(k, prev != null ? prev : s.values[pi]);
    }

    @Benchmark
    @BenchmarkMode(Mode.AverageTime)
    @OutputTimeUnit(TimeUnit.MICROSECONDS)
    public void iterateForEach(MapState s, Blackhole bh) {
        s.map.forEach((k, v) -> {
            bh.consume(k);
            bh.consume(v);
        });
    }

    /** Prints OpenJDK JOL structural overhead & total heap comparison. */
    public static void main(String[] args) {
        KeyType[] keyTypes = {KeyType.INTEGER, KeyType.STRING, KeyType.UUID, KeyType.SFDC_ID18, KeyType.URL};
        int[] sizes = {1024, 65536};
        for (KeyType kt : keyTypes) {
            System.out.printf("%n=== Concurrent JOL Structural Memory (KeyType: %s) ===%n", kt);
            System.out.printf("%-26s %6s %10s %10s %10s %10s %9s%n",
                    "Variant", "Size", "Total(B)", "Ovh(B)", "Ovh(B/ent)", "Tot(B/ent)", "OvhObjs");
            System.out.println("-".repeat(90));
            for (int n : sizes) {
                Dataset ds = Dataset.generate(kt, n);
                for (Variant v : Variant.values()) {
                    ConcurrentMap<Object, Object> m = createMap(v, kt, n);
                    for (int i = 0; i < n; i++) {
                        m.put(ds.presentKeys[i], ds.values[i]);
                    }
                    GraphLayout total = GraphLayout.parseInstance(m);
                    GraphLayout kvOnly = GraphLayout.parseInstance((Object) ds.presentKeys, (Object) ds.values);
                    GraphLayout ovh = total.subtract(kvOnly);
                    System.out.printf("%-26s %6d %10d %10d %10.2f %10.2f %9d%n",
                            v.name(), n, total.totalSize(), ovh.totalSize(),
                            ovh.totalSize() / (double) n, total.totalSize() / (double) n,
                            ovh.totalCount());
                }
            }
        }
    }
}

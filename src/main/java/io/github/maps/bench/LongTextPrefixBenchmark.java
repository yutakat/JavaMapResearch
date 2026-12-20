package io.github.maps.bench;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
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

import java.util.Map;
import java.util.concurrent.TimeUnit;

/**
 * Benchmarks long-text key distributions with varying prefix-sharing structures across all
 * 7 {@link MapVariant}s:
 * <ul>
 *   <li>{@link KeyType#UUID}: 36-char random UUIDv4 (zero shared prefix; tests anchor/mask compression)</li>
 *   <li>{@link KeyType#SFDC_ID18}: 18-char Salesforce-like IDs (8-byte shared SObject+pod prefix)</li>
 *   <li>{@link KeyType#URL}: ~125-char hierarchical REST URLs (~105-byte deep shared prefix)</li>
 * </ul>
 */
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@Warmup(iterations = 2, time = 500, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 1, timeUnit = TimeUnit.SECONDS)
@Fork(value = 1, jvmArgsAppend = {"-Xms2g", "-Xmx2g"})
@State(Scope.Thread)
public class LongTextPrefixBenchmark {

    @Param({"JDK_HASH_MAP", "JDK_IMMUTABLE_MAP", "JDK_TREE_MAP", "HOT_MAP", "WORMHOLE_MAP", "ARENA_WORMHOLE_MAP", "ART_WORMHOLE_MAP", "ART_MAP", "ARENA_ART_MAP", "ELASTIC_HASH_MAP", "FUNNEL_HASH_MAP", "SWISS_HASH_MAP", "CUCKOO_HASH_MAP"})
    public MapVariant variant;

    @Param({"UUID", "SFDC_ID18", "URL"})
    public KeyType keyType;

    @Param({"65536"})
    public int size;

    private Dataset dataset;
    private Map<Object, Object> map;
    private Object[] hitProbeKeys;
    private Object[] missProbeKeys;
    private int probeMask;
    private int probeIndex;

    @Setup(Level.Trial)
    public void setup() {
        this.dataset = Dataset.generate(keyType, size);
        this.map = variant.fromArrays(dataset.presentKeys, dataset.values);
        this.hitProbeKeys = dataset.hitProbeKeys;
        this.missProbeKeys = dataset.missProbeKeys;
        this.probeMask = dataset.probeMask;
        this.probeIndex = 0;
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
    public Map<Object, Object> buildFromArraysPresized() {
        return variant.fromArrays(dataset.presentKeys, dataset.values);
    }

    /** Prints sample keys and prefix-sharing statistics for UUID, SFDC_ID18, and URL datasets. */
    public static void main(String[] args) {
        int n = 65_536;
        for (KeyType kt : new KeyType[]{KeyType.UUID, KeyType.SFDC_ID18, KeyType.URL}) {
            Dataset ds = Dataset.generate(kt, n);
            String[] sorted = new String[n];
            long lenSum = 0;
            for (int i = 0; i < n; i++) {
                sorted[i] = (String) ds.presentKeys[i];
                lenSum += sorted[i].length();
            }
            java.util.Arrays.sort(sorted);
            long lcpSum = 0;
            int maxLcp = 0;
            for (int i = 1; i < n; i++) {
                int lcp = lcpLen(sorted[i - 1], sorted[i]);
                lcpSum += lcp;
                if (lcp > maxLcp) {
                    maxLcp = lcp;
                }
            }
            System.out.printf("%-10s | avgLen=%5.1f B | avgNeighborLCP=%5.1f B | maxLCP=%3d B | sample=%s%n",
                    kt, (double) lenSum / n, (double) lcpSum / (n - 1), maxLcp, sorted[0]);
        }
    }

    private static int lcpLen(String a, String b) {
        int lim = Math.min(a.length(), b.length());
        int i = 0;
        while (i < lim && a.charAt(i) == b.charAt(i)) {
            i++;
        }
        return i;
    }
}

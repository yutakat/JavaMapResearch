package io.github.maps.bench;

import org.openjdk.jmh.profile.GCProfiler;
import org.openjdk.jmh.results.format.ResultFormatType;
import org.openjdk.jmh.runner.Runner;
import org.openjdk.jmh.runner.RunnerException;
import org.openjdk.jmh.runner.options.ChainedOptionsBuilder;
import org.openjdk.jmh.runner.options.OptionsBuilder;
import org.openjdk.jmh.runner.options.TimeValue;

/**
 * Convenience JMH launcher with {@link GCProfiler} enabled by default so every run captures
 * both latency and allocation metrics ({@code gc.alloc.rate.norm}).
 *
 * <p>Usage examples:
 * <pre>
 *   java -cp target/benchmarks.jar io.github.maps.bench.BenchmarkRunner --quick
 *   java -cp target/benchmarks.jar io.github.maps.bench.BenchmarkRunner --include MapAccessBenchmark --sizes 16,1024
 *   java -cp target/benchmarks.jar io.github.maps.bench.BenchmarkRunner --json results/jmh-baseline.json
 * </pre>
 */
public final class BenchmarkRunner {

    private BenchmarkRunner() {}

    public static void main(String[] args) throws RunnerException {
        boolean quick = false;
        boolean gcProfile = true;
        String include = "io\\.github\\.maps\\.bench\\..*";
        String sizes = null;
        String variants = null;
        String keyTypes = null;
        String jsonOut = null;

        for (int i = 0; i < args.length; i++) {
            switch (args[i]) {
                case "--quick" -> quick = true;
                case "--no-gc" -> gcProfile = false;
                case "--include" -> include = args[++i];
                case "--sizes" -> sizes = args[++i];
                case "--variants" -> variants = args[++i];
                case "--key-types" -> keyTypes = args[++i];
                case "--json" -> jsonOut = args[++i];
                case "--help", "-h" -> {
                    printUsage();
                    return;
                }
                default -> {
                    System.err.println("Unknown option: " + args[i]);
                    printUsage();
                    System.exit(1);
                }
            }
        }

        ChainedOptionsBuilder opt = new OptionsBuilder()
                .include(include);

        if (gcProfile) {
            opt.addProfiler(GCProfiler.class);
        }
        if (quick) {
            opt.forks(1)
                    .warmupIterations(2)
                    .warmupTime(TimeValue.milliseconds(500))
                    .measurementIterations(3)
                    .measurementTime(TimeValue.milliseconds(500));
        }
        if (sizes != null) {
            opt.param("size", sizes.split(","));
        }
        if (variants != null) {
            opt.param("variant", variants.split(","));
        }
        if (keyTypes != null) {
            opt.param("keyType", keyTypes.split(","));
        }
        if (jsonOut != null) {
            opt.resultFormat(ResultFormatType.JSON)
                    .result(jsonOut);
        }

        new Runner(opt.build()).run();
    }

    private static void printUsage() {
        System.out.println("""
                Usage: java -cp target/benchmarks.jar io.github.maps.bench.BenchmarkRunner [options]
                  --quick                Fast smoke run (1 fork, 2x500ms warmup, 3x500ms measurement)
                  --no-gc                Disable JMH GC allocation profiler (enabled by default)
                  --include <regex>      Benchmark class/method regex filter
                  --sizes <csv>          Override @Param size values (e.g. 16,1024,65536)
                  --variants <csv>       Override @Param variant values (e.g. JDK_HASH_MAP,JDK_IMMUTABLE_MAP)
                  --key-types <csv>      Override @Param keyType values (e.g. INTEGER,STRING)
                  --json <path>          Write JMH JSON results to file
                """);
    }
}

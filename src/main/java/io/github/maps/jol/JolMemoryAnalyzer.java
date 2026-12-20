package io.github.maps.jol;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.variant.MapVariant;
import org.openjdk.jol.info.ClassLayout;
import org.openjdk.jol.info.GraphLayout;
import org.openjdk.jol.vm.VM;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Locale;
import java.util.Map;

/**
 * OpenJDK JOL memory layout and retained footprint analyzer for {@link MapVariant}s.
 *
 * <p>Uses {@link GraphLayout#subtract(GraphLayout)} to separate the map's exact structural
 * overhead (container object, backing arrays, internal node objects) from shared key/value payloads.
 *
 * <p>Recommended JVM flags on JDK 17+:
 * <pre>
 *   java --add-opens java.base/java.util=ALL-UNNAMED \
 *        --add-opens java.base/java.lang=ALL-UNNAMED \
 *        -cp target/benchmarks.jar io.github.maps.jol.JolMemoryAnalyzer
 * </pre>
 */
public final class JolMemoryAnalyzer {

    private static final int[] DEFAULT_SIZES = {0, 1, 2, 8, 16, 64, 256, 1_024, 16_384, 65_536};
    private static final int DEFAULT_DETAIL_SIZE = 1_024;

    private record Measurement(
            MapVariant variant,
            KeyType keyType,
            int size,
            String implClass,
            long totalBytes,
            long overheadBytes,
            long totalObjects,
            long overheadObjects) {

        double overheadBytesPerEntry() {
            return size == 0 ? overheadBytes : (double) overheadBytes / size;
        }

        double totalBytesPerEntry() {
            return size == 0 ? totalBytes : (double) totalBytes / size;
        }
    }

    private JolMemoryAnalyzer() {}

    public static void main(String[] args) throws IOException {
        int[] sizes = DEFAULT_SIZES;
        List<MapVariant> variants = List.of(MapVariant.values());
        List<KeyType> keyTypes = List.of(KeyType.INTEGER, KeyType.STRING);
        int detailSize = DEFAULT_DETAIL_SIZE;
        Path csvOut = null;

        for (int i = 0; i < args.length; i++) {
            switch (args[i]) {
                case "--sizes" -> sizes = Arrays.stream(args[++i].split(","))
                        .mapToInt(Integer::parseInt)
                        .toArray();
                case "--variants" -> variants = Arrays.stream(args[++i].split(","))
                        .map(MapVariant::valueOf)
                        .toList();
                case "--key-types" -> keyTypes = Arrays.stream(args[++i].split(","))
                        .map(KeyType::valueOf)
                        .toList();
                case "--detail-size" -> detailSize = Integer.parseInt(args[++i]);
                case "--csv" -> csvOut = Path.of(args[++i]);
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

        System.out.println("=== JVM Memory Layout Details ===");
        System.out.println(VM.current().details());

        List<Measurement> results = new ArrayList<>();

        for (KeyType keyType : keyTypes) {
            System.out.printf("%n=== JOL Memory Footprint Summary (KeyType: %s) ===%n", keyType);
            printTableHeader();

            for (int size : sizes) {
                Dataset dataset = Dataset.generate(keyType, size);
                long payloadBytes = 0;
                long payloadObjects = 0;
                if (size > 0) {
                    GraphLayout payloadLayout = GraphLayout.parseInstance(dataset.presentKeys, dataset.values);
                    long outerArraysSize = ClassLayout.parseInstance(dataset.presentKeys).instanceSize()
                            + ClassLayout.parseInstance(dataset.values).instanceSize();
                    payloadBytes = payloadLayout.totalSize() - outerArraysSize;
                    payloadObjects = payloadLayout.totalCount() - 2;
                }

                for (MapVariant variant : variants) {
                    Map<Object, Object> map = variant.fromArrays(dataset.presentKeys, dataset.values);
                    GraphLayout mapLayout = GraphLayout.parseInstance(map);
                    long overheadBytes = mapLayout.totalSize() - payloadBytes;
                    long overheadObjects = mapLayout.totalCount() - payloadObjects;

                    Measurement m = new Measurement(
                            variant,
                            keyType,
                            size,
                            map.getClass().getName(),
                            mapLayout.totalSize(),
                            overheadBytes,
                            mapLayout.totalCount(),
                            overheadObjects);
                    results.add(m);
                    printRow(m);
                }
            }
        }

        // Detailed shallow ClassLayout and structural footprint breakdown at detailSize
        System.out.printf("%n=== Detailed Structural Breakdown (size=%d, KeyType=STRING) ===%n", detailSize);
        Dataset detailDataset = Dataset.generate(KeyType.STRING, detailSize);

        for (MapVariant variant : variants) {
            Map<Object, Object> map = variant.fromArrays(detailDataset.presentKeys, detailDataset.values);
            System.gc();
            GraphLayout mapLayout = GraphLayout.parseInstance(map);
            GraphLayout overheadLayout = (detailSize == 0)
                    ? mapLayout
                    : mapLayout.subtract(GraphLayout.parseInstance(detailDataset.presentKeys, detailDataset.values));

            System.out.printf("%n--- %s (%s) ---%n", variant.displayName(), map.getClass().getName());
            System.out.println("[Container Shallow Layout]");
            System.out.println(ClassLayout.parseClass(map.getClass()).toPrintable());
            System.out.println("[Map Structural Overhead Footprint (excluding keys & values)]");
            System.out.println(overheadLayout.toFootprint());
        }

        if (csvOut != null) {
            writeCsv(csvOut, results);
            System.out.println("Wrote CSV report to: " + csvOut.toAbsolutePath());
        }
    }

    private static void printTableHeader() {
        System.out.printf(Locale.ROOT,
                "%-20s %8s %12s %12s %12s %12s %11s %11s  %s%n",
                "Variant", "Size", "Total(B)", "Overhead(B)", "Ovh(B/ent)", "Tot(B/ent)",
                "OvhObjs", "TotObjs", "ImplClass");
        System.out.println("-".repeat(132));
    }

    private static void printRow(Measurement m) {
        System.out.printf(Locale.ROOT,
                "%-20s %8d %12d %12d %12.2f %12.2f %11d %11d  %s%n",
                m.variant().name(),
                m.size(),
                m.totalBytes(),
                m.overheadBytes(),
                m.overheadBytesPerEntry(),
                m.totalBytesPerEntry(),
                m.overheadObjects(),
                m.totalObjects(),
                m.implClass());
    }

    private static void writeCsv(Path path, List<Measurement> measurements) throws IOException {
        if (path.getParent() != null) {
            Files.createDirectories(path.getParent());
        }
        StringBuilder sb = new StringBuilder();
        sb.append("variant,key_type,size,impl_class,total_bytes,overhead_bytes,overhead_bytes_per_entry,total_bytes_per_entry,overhead_objects,total_objects\n");
        for (Measurement m : measurements) {
            sb.append(String.format(Locale.ROOT,
                    "%s,%s,%d,%s,%d,%d,%.4f,%.4f,%d,%d%n",
                    m.variant().name(),
                    m.keyType().name(),
                    m.size(),
                    m.implClass(),
                    m.totalBytes(),
                    m.overheadBytes(),
                    m.overheadBytesPerEntry(),
                    m.totalBytesPerEntry(),
                    m.overheadObjects(),
                    m.totalObjects()));
        }
        Files.writeString(path, sb.toString());
    }

    private static void printUsage() {
        System.out.println("""
                Usage: java --add-opens java.base/java.util=ALL-UNNAMED \\
                            --add-opens java.base/java.lang=ALL-UNNAMED \\
                            -cp target/benchmarks.jar io.github.maps.jol.JolMemoryAnalyzer [options]
                  --sizes <csv>        Comma-separated map sizes (default: 0,1,2,8,16,64,256,1024,16384,65536)
                  --variants <csv>     Comma-separated MapVariant names (default: all)
                  --key-types <csv>    Comma-separated KeyType names (default: INTEGER,STRING)
                  --detail-size <n>    Size for detailed ClassLayout & footprint printout (default: 1024)
                  --csv <path>         Optional path to write CSV report
                """);
    }
}

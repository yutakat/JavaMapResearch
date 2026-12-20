package io.github.maps.variant;

import java.util.Map;

/**
 * Factory SPI for creating {@link Map} instances of a specific implementation variant.
 * Implement or register new variants in {@link MapVariant} to automatically include them
 * in correctness tests, JMH benchmarks, and JOL memory analysis.
 */
public interface MapFactory {

    /**
     * Human-readable display name for reports.
     */
    String displayName();

    /**
     * Whether maps created by this factory support mutation ({@code put}, {@code remove}, {@code clear}).
     */
    boolean isMutable();

    /**
     * Creates an empty map with default initial capacity.
     */
    <K, V> Map<K, V> createEmpty();

    /**
     * Creates an empty mutable map pre-sized for {@code expectedSize} entries.
     *
     * @throws UnsupportedOperationException if this variant is immutable
     */
    <K, V> Map<K, V> createWithExpectedSize(int expectedSize);

    /**
     * Builds a map populated with the given parallel key and value arrays,
     * using optimal pre-sizing when supported.
     */
    <K, V> Map<K, V> fromArrays(K[] keys, V[] values);

    /**
     * Builds a map populated with the given parallel key and value arrays
     * by inserting into a default-sized map (measures dynamic growth / rehashing cost).
     * For immutable variants, delegates to {@link #fromArrays(Object[], Object[])}.
     */
    <K, V> Map<K, V> fromArraysDynamic(K[] keys, V[] values);

    /**
     * Builds a map from a pre-allocated array of {@link Map.Entry} instances.
     */
    <K, V> Map<K, V> fromEntryArray(Map.Entry<K, V>[] entries);

    /**
     * Creates a new map containing all entries from {@code source}.
     */
    <K, V> Map<K, V> copyOf(Map<K, V> source);
}

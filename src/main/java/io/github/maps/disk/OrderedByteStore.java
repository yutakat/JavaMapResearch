package io.github.maps.disk;

import java.util.function.BiConsumer;

/**
 * Low-level byte-slice ordered on-disk key-value store interface.
 *
 * <p>Keys are ordered by unsigned lexicographic byte comparison
 * ({@link java.util.Arrays#compareUnsigned(byte[], int, int, byte[], int, int)}).
 * Higher-level typed {@link DiskMap} wrappers delegate to an {@code OrderedByteStore}
 * via pluggable {@link Codec}s, while performance-critical callers may use this interface directly.
 */
public interface OrderedByteStore extends AutoCloseable {

    /** Returns a copy of the value bytes for {@code key}, or {@code null} if absent. */
    byte[] getBytes(byte[] key);

    /** Returns {@code true} if {@code key} is present. */
    boolean containsKeyBytes(byte[] key);

    /**
     * Inserts or replaces the mapping for {@code key}, returning the previous value bytes
     * or {@code null} if {@code key} was absent.
     */
    byte[] putBytes(byte[] key, byte[] value);

    /**
     * Removes {@code key} if present, returning its previous value bytes or {@code null}.
     */
    byte[] removeBytes(byte[] key);

    /** Visits every entry in ascending unsigned lexicographic key order. */
    void forEachBytes(BiConsumer<byte[], byte[]> action);

    /**
     * Visits entries with keys in {@code [fromInclusive, toExclusive)} in ascending order.
     * Either bound may be {@code null} to indicate an unbounded side.
     */
    void scanRangeBytes(byte[] fromInclusive, byte[] toExclusive, BiConsumer<byte[], byte[]> action);

    /** Returns the number of entries stored. */
    long entryCount();

    /** Removes all entries and reclaims storage. */
    void clear();

    /** Flushes dirty pages to the underlying store. */
    void flush();

    /** Flushes dirty pages and forces durability to disk. */
    void sync();

    /** Flushes and closes the store. */
    @Override
    void close();

    /** Total number of pages currently allocated in the backing store. */
    long pageCount();

    /** Current backing store size in bytes. */
    long diskSizeBytes();
}

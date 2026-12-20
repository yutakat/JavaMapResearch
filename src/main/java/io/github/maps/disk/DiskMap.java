package io.github.maps.disk;

import java.util.Map;
import java.util.function.BiConsumer;

/**
 * Common interface for disk-backed {@link Map} implementations.
 *
 * <p>I/O failures during {@link Map} or lifecycle methods are surfaced as
 * {@link java.io.UncheckedIOException} to remain compatible with the {@link Map} contract.
 */
public interface DiskMap<K, V> extends Map<K, V>, AutoCloseable {

    /**
     * Scans all entries with encoded keys in {@code [fromInclusive, toExclusive)} in ascending
     * key order. A {@code null} bound means unbounded on that side.
     */
    void scanRange(K fromInclusive, K toExclusive, BiConsumer<? super K, ? super V> action);

    /**
     * Flushes all dirty buffered pages to the underlying {@link PageStore} without necessarily
     * forcing an OS {@code fsync}.
     */
    void flush();

    /**
     * Flushes all dirty buffered pages and forces durable persistence on the underlying storage
     * (e.g., {@code FileChannel.force(true)} or {@code MemorySegment.force()}).
     */
    void sync();

    /**
     * Flushes dirty state and releases all open file/mapping resources.
     */
    @Override
    void close();

    /**
     * Returns the total number of pages currently allocated in the backing store.
     */
    long pageCount();

    /**
     * Returns the current size of the backing store in bytes.
     */
    long diskSizeBytes();
}

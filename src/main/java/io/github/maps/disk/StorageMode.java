package io.github.maps.disk;

/**
 * Backing {@link PageStore} I/O mode for on-disk map structures.
 */
public enum StorageMode {
    /** Standard {@link java.nio.channels.FileChannel} positioned read/write I/O. */
    FILE_CHANNEL,
    /** Java 25 FFM {@link java.lang.foreign.MemorySegment} chunked memory-mapped I/O. */
    MMAP,
    /** Pure in-memory paged store (no filesystem I/O; useful for testing and overhead isolation). */
    IN_MEMORY
}

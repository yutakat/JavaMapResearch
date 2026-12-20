package io.github.maps.disk;

import java.io.UncheckedIOException;
import java.nio.file.Path;

/**
 * Low-level fixed-size page storage abstraction shared by all on-disk map structures.
 *
 * <p>Pages are addressed by non-negative 32-bit {@code pageId}s ({@code 0 .. pageCount - 1}).
 * All I/O errors are wrapped in {@link UncheckedIOException}.
 */
public interface PageStore extends AutoCloseable {

    int DEFAULT_PAGE_SIZE = 4096;

    /** Opens a {@link PageStore} for the requested {@link StorageMode}. */
    static PageStore open(Path path, StorageMode mode, int pageSize) {
        return switch (mode) {
            case FILE_CHANNEL -> new FileChannelPageStore(path, pageSize);
            case MMAP -> new MmapPageStore(path, pageSize);
            case IN_MEMORY -> new InMemoryPageStore(pageSize);
        };
    }

    /** Fixed size of every page in bytes (power of two, >= 512). */
    int pageSize();

    /** Current number of pages allocated in this store. */
    int pageCount();

    /** Reads the entire page {@code pageId} into {@code dst[dstOffset .. dstOffset + pageSize - 1]}. */
    void readPage(int pageId, byte[] dst, int dstOffset);

    /** Writes {@code src[srcOffset .. srcOffset + pageSize - 1]} to page {@code pageId}. */
    void writePage(int pageId, byte[] src, int srcOffset);

    /** Appends a new zero-initialized page at the end of the store and returns its {@code pageId}. */
    int allocatePage();

    /** Truncates the store to {@code newPageCount} pages (used by {@code clear()}). */
    void truncate(int newPageCount);

    /** Forces all previously written pages to durable storage. */
    void sync();

    /** Releases underlying file descriptors and/or memory mappings. */
    @Override
    void close();

    /** Total size of this store in bytes. */
    default long sizeBytes() {
        return (long) pageCount() * pageSize();
    }
}

package io.github.maps.disk;

import java.io.IOException;
import java.io.UncheckedIOException;
import java.lang.foreign.Arena;
import java.lang.foreign.MemorySegment;
import java.lang.foreign.ValueLayout;
import java.nio.channels.FileChannel;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.util.ArrayList;
import java.util.List;
import java.util.Objects;

/**
 * {@link PageStore} backed by Java 25 FFM chunked {@link MemorySegment} mappings
 * ({@link FileChannel#map(FileChannel.MapMode, long, long, Arena)}).
 *
 * <p>Maps the backing file in fixed-size chunks (256 pages = 1 MiB for 4 KiB pages) so growth
 * never invalidates previously mapped segments. On {@link #close()}, all segments are unmapped
 * deterministically via {@link Arena#close()} and the file is truncated to the exact logical
 * page count, making files 100% binary-interoperable with {@link FileChannelPageStore}.
 */
public final class MmapPageStore implements PageStore {

    private static final int PAGES_PER_CHUNK_SHIFT = 8; // 256 pages per chunk (1 MiB for 4 KiB pages)
    private static final int PAGES_PER_CHUNK = 1 << PAGES_PER_CHUNK_SHIFT;
    private static final int CHUNK_PAGE_MASK = PAGES_PER_CHUNK - 1;

    private final Path path;
    private final int pageSize;
    private final long chunkBytes;
    private final FileChannel channel;
    private Arena arena;
    private final List<MemorySegment> chunks = new ArrayList<>();
    private int pageCount;
    private boolean closed;

    public MmapPageStore(Path path, int pageSize) {
        this.path = Objects.requireNonNull(path, "path");
        FileChannelPageStore.validatePageSize(pageSize);
        this.pageSize = pageSize;
        this.chunkBytes = (long) PAGES_PER_CHUNK * pageSize;
        try {
            this.channel = FileChannel.open(
                    path,
                    StandardOpenOption.CREATE,
                    StandardOpenOption.READ,
                    StandardOpenOption.WRITE);
            long fileSize = channel.size();
            if (fileSize % pageSize != 0) {
                channel.close();
                throw new IllegalStateException(
                        "Corrupt page file " + path + ": size " + fileSize
                                + " is not a multiple of pageSize " + pageSize);
            }
            long pages = fileSize / pageSize;
            if (pages > Integer.MAX_VALUE) {
                channel.close();
                throw new IllegalStateException("File exceeds maximum 32-bit page count: " + pages);
            }
            this.pageCount = (int) pages;
            this.arena = Arena.ofConfined();
            if (pageCount > 0) {
                ensureChunkMapped((pageCount - 1) >>> PAGES_PER_CHUNK_SHIFT);
            }
        } catch (IOException e) {
            throw new UncheckedIOException("Failed to open MmapPageStore at " + path, e);
        }
    }

    public Path path() {
        return path;
    }

    @Override
    public int pageSize() {
        return pageSize;
    }

    @Override
    public int pageCount() {
        return pageCount;
    }

    @Override
    public void readPage(int pageId, byte[] dst, int dstOffset) {
        ensureOpen();
        checkPageId(pageId);
        int chunkIdx = pageId >>> PAGES_PER_CHUNK_SHIFT;
        long byteOffset = (long) (pageId & CHUNK_PAGE_MASK) * pageSize;
        MemorySegment seg = chunks.get(chunkIdx);
        MemorySegment.copy(seg, ValueLayout.JAVA_BYTE, byteOffset, dst, dstOffset, pageSize);
    }

    @Override
    public void writePage(int pageId, byte[] src, int srcOffset) {
        ensureOpen();
        checkPageId(pageId);
        int chunkIdx = pageId >>> PAGES_PER_CHUNK_SHIFT;
        long byteOffset = (long) (pageId & CHUNK_PAGE_MASK) * pageSize;
        MemorySegment seg = chunks.get(chunkIdx);
        MemorySegment.copy(src, srcOffset, seg, ValueLayout.JAVA_BYTE, byteOffset, pageSize);
    }

    @Override
    public int allocatePage() {
        ensureOpen();
        if (pageCount == Integer.MAX_VALUE) {
            throw new IllegalStateException("Maximum page count reached");
        }
        int newPageId = pageCount;
        int chunkIdx = newPageId >>> PAGES_PER_CHUNK_SHIFT;
        ensureChunkMapped(chunkIdx);
        long byteOffset = (long) (newPageId & CHUNK_PAGE_MASK) * pageSize;
        chunks.get(chunkIdx).asSlice(byteOffset, pageSize).fill((byte) 0);
        pageCount = newPageId + 1;
        return newPageId;
    }

    @Override
    public void truncate(int newPageCount) {
        ensureOpen();
        if (newPageCount < 0 || newPageCount > pageCount) {
            throw new IllegalArgumentException(
                    "Invalid truncate target " + newPageCount + " (current " + pageCount + ")");
        }
        // Unmap all chunks deterministically before truncating the underlying file.
        chunks.clear();
        arena.close();
        try {
            channel.truncate((long) newPageCount * pageSize);
        } catch (IOException e) {
            throw new UncheckedIOException("Failed to truncate MmapPageStore to " + newPageCount, e);
        }
        pageCount = newPageCount;
        arena = Arena.ofConfined();
        if (pageCount > 0) {
            ensureChunkMapped((pageCount - 1) >>> PAGES_PER_CHUNK_SHIFT);
        }
    }

    @Override
    public void sync() {
        ensureOpen();
        for (MemorySegment seg : chunks) {
            seg.force();
        }
        try {
            channel.force(true);
        } catch (IOException e) {
            throw new UncheckedIOException("Failed to sync MmapPageStore " + path, e);
        }
    }

    @Override
    public void close() {
        if (!closed) {
            closed = true;
            RuntimeException firstError = null;
            try {
                for (MemorySegment seg : chunks) {
                    seg.force();
                }
            } catch (RuntimeException e) {
                firstError = e;
            }
            chunks.clear();
            try {
                arena.close();
            } catch (RuntimeException e) {
                if (firstError == null) {
                    firstError = e;
                }
            }
            try {
                // Trim chunk slack back to exact logical pageCount so FileChannelPageStore can reopen it.
                channel.truncate((long) pageCount * pageSize);
                channel.close();
            } catch (IOException e) {
                if (firstError == null) {
                    firstError = new UncheckedIOException("Failed to close MmapPageStore " + path, e);
                }
            }
            if (firstError != null) {
                throw firstError;
            }
        }
    }

    private void ensureChunkMapped(int chunkIdx) {
        try {
            while (chunks.size() <= chunkIdx) {
                long offset = (long) chunks.size() * chunkBytes;
                MemorySegment seg = channel.map(FileChannel.MapMode.READ_WRITE, offset, chunkBytes, arena);
                chunks.add(seg);
            }
        } catch (IOException e) {
            throw new UncheckedIOException("Failed to map chunk " + chunkIdx + " of " + path, e);
        }
    }

    private void ensureOpen() {
        if (closed) {
            throw new IllegalStateException("MmapPageStore is closed: " + path);
        }
    }

    private void checkPageId(int pageId) {
        if (pageId < 0 || pageId >= pageCount) {
            throw new IndexOutOfBoundsException(
                    "Invalid pageId " + pageId + " (pageCount=" + pageCount + ")");
        }
    }
}

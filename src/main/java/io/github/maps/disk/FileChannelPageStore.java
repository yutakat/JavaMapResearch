package io.github.maps.disk;

import java.io.IOException;
import java.io.UncheckedIOException;
import java.nio.ByteBuffer;
import java.nio.channels.FileChannel;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.util.Objects;

/**
 * {@link PageStore} backed by {@link FileChannel} positioned I/O ({@code pread}/{@code pwrite}).
 */
public final class FileChannelPageStore implements PageStore {

    private final Path path;
    private final int pageSize;
    private final FileChannel channel;
    private final ByteBuffer zeroPage;
    private int pageCount;
    private boolean closed;

    public FileChannelPageStore(Path path, int pageSize) {
        this.path = Objects.requireNonNull(path, "path");
        validatePageSize(pageSize);
        this.pageSize = pageSize;
        this.zeroPage = ByteBuffer.allocate(pageSize);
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
        } catch (IOException e) {
            throw new UncheckedIOException("Failed to open FileChannelPageStore at " + path, e);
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
        long pos = (long) pageId * pageSize;
        ByteBuffer buf = ByteBuffer.wrap(dst, dstOffset, pageSize);
        try {
            while (buf.hasRemaining()) {
                int read = channel.read(buf, pos + buf.position() - dstOffset);
                if (read < 0) {
                    throw new IOException("Unexpected EOF reading page " + pageId + " from " + path);
                }
            }
        } catch (IOException e) {
            throw new UncheckedIOException("Failed to read page " + pageId, e);
        }
    }

    @Override
    public void writePage(int pageId, byte[] src, int srcOffset) {
        ensureOpen();
        checkPageId(pageId);
        long pos = (long) pageId * pageSize;
        ByteBuffer buf = ByteBuffer.wrap(src, srcOffset, pageSize);
        try {
            while (buf.hasRemaining()) {
                int written = channel.write(buf, pos + buf.position() - srcOffset);
                if (written <= 0) {
                    throw new IOException("Failed to write page " + pageId + " to " + path);
                }
            }
        } catch (IOException e) {
            throw new UncheckedIOException("Failed to write page " + pageId, e);
        }
    }

    @Override
    public int allocatePage() {
        ensureOpen();
        if (pageCount == Integer.MAX_VALUE) {
            throw new IllegalStateException("Maximum page count reached");
        }
        int newPageId = pageCount;
        long pos = (long) newPageId * pageSize;
        zeroPage.clear();
        try {
            while (zeroPage.hasRemaining()) {
                channel.write(zeroPage, pos + zeroPage.position());
            }
        } catch (IOException e) {
            throw new UncheckedIOException("Failed to allocate page " + newPageId, e);
        }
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
        try {
            channel.truncate((long) newPageCount * pageSize);
            pageCount = newPageCount;
        } catch (IOException e) {
            throw new UncheckedIOException("Failed to truncate page store to " + newPageCount, e);
        }
    }

    @Override
    public void sync() {
        ensureOpen();
        try {
            channel.force(true);
        } catch (IOException e) {
            throw new UncheckedIOException("Failed to sync page store " + path, e);
        }
    }

    @Override
    public void close() {
        if (!closed) {
            closed = true;
            try {
                channel.close();
            } catch (IOException e) {
                throw new UncheckedIOException("Failed to close page store " + path, e);
            }
        }
    }

    private void ensureOpen() {
        if (closed) {
            throw new IllegalStateException("PageStore is closed: " + path);
        }
    }

    private void checkPageId(int pageId) {
        if (pageId < 0 || pageId >= pageCount) {
            throw new IndexOutOfBoundsException(
                    "Invalid pageId " + pageId + " (pageCount=" + pageCount + ")");
        }
    }

    static void validatePageSize(int pageSize) {
        if (pageSize < 512 || pageSize > 65536 || (pageSize & (pageSize - 1)) != 0) {
            throw new IllegalArgumentException(
                    "pageSize must be a power of 2 in [512, 65536], got " + pageSize);
        }
    }
}

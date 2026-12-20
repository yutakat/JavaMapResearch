package io.github.maps.disk;

import java.util.ArrayList;
import java.util.List;

/**
 * Pure in-memory {@link PageStore} backed by a {@link List} of page byte arrays.
 * Useful for unit testing and isolating page-format/buffer-pool overhead from filesystem I/O.
 */
public final class InMemoryPageStore implements PageStore {

    private final int pageSize;
    private final List<byte[]> pages = new ArrayList<>();
    private boolean closed;

    public InMemoryPageStore(int pageSize) {
        FileChannelPageStore.validatePageSize(pageSize);
        this.pageSize = pageSize;
    }

    public InMemoryPageStore() {
        this(DEFAULT_PAGE_SIZE);
    }

    @Override
    public int pageSize() {
        return pageSize;
    }

    @Override
    public int pageCount() {
        return pages.size();
    }

    @Override
    public void readPage(int pageId, byte[] dst, int dstOffset) {
        ensureOpen();
        byte[] page = pages.get(pageId);
        System.arraycopy(page, 0, dst, dstOffset, pageSize);
    }

    @Override
    public void writePage(int pageId, byte[] src, int srcOffset) {
        ensureOpen();
        byte[] page = pages.get(pageId);
        System.arraycopy(src, srcOffset, page, 0, pageSize);
    }

    @Override
    public int allocatePage() {
        ensureOpen();
        int id = pages.size();
        pages.add(new byte[pageSize]);
        return id;
    }

    @Override
    public void truncate(int newPageCount) {
        ensureOpen();
        if (newPageCount < 0 || newPageCount > pages.size()) {
            throw new IllegalArgumentException(
                    "Invalid truncate target " + newPageCount + " (current " + pages.size() + ")");
        }
        while (pages.size() > newPageCount) {
            pages.remove(pages.size() - 1);
        }
    }

    @Override
    public void sync() {
        ensureOpen();
    }

    @Override
    public void close() {
        closed = true;
    }

    private void ensureOpen() {
        if (closed) {
            throw new IllegalStateException("InMemoryPageStore is closed");
        }
    }
}

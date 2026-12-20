package io.github.maps.impl.bptree;

import io.github.maps.disk.PageStore;
import io.github.maps.disk.StorageMode;

import java.util.Objects;

/**
 * Configuration for {@link BPlusTreeEngine} and {@link BPlusTreeDiskMap}.
 */
public record BPlusTreeConfig(
        int pageSize,
        int bufferPoolPages,
        StorageMode storageMode
) {
    public static final int DEFAULT_PAGE_SIZE = PageStore.DEFAULT_PAGE_SIZE;
    public static final int DEFAULT_BUFFER_POOL_PAGES = 1024; // 4 MiB with 4 KiB pages
    public static final StorageMode DEFAULT_STORAGE_MODE = StorageMode.FILE_CHANNEL;

    public BPlusTreeConfig {
        if (pageSize < 512 || pageSize > 65536 || (pageSize & (pageSize - 1)) != 0) {
            throw new IllegalArgumentException(
                    "pageSize must be a power of 2 in [512, 65536], got " + pageSize);
        }
        if (bufferPoolPages < 4) {
            throw new IllegalArgumentException(
                    "bufferPoolPages must be >= 4, got " + bufferPoolPages);
        }
        Objects.requireNonNull(storageMode, "storageMode");
    }

    public static BPlusTreeConfig defaults() {
        return new BPlusTreeConfig(DEFAULT_PAGE_SIZE, DEFAULT_BUFFER_POOL_PAGES, DEFAULT_STORAGE_MODE);
    }

    public BPlusTreeConfig withPageSize(int pageSize) {
        return new BPlusTreeConfig(pageSize, bufferPoolPages, storageMode);
    }

    public BPlusTreeConfig withBufferPoolPages(int bufferPoolPages) {
        return new BPlusTreeConfig(pageSize, bufferPoolPages, storageMode);
    }

    public BPlusTreeConfig withStorageMode(StorageMode storageMode) {
        return new BPlusTreeConfig(pageSize, bufferPoolPages, storageMode);
    }
}

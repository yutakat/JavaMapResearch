package io.github.maps.impl.roart;

import io.github.maps.disk.PageStore;
import io.github.maps.disk.StorageMode;

import java.util.Objects;

/**
 * Configuration for {@link RoartEngine} and {@link RoartDiskMap}.
 */
public record RoartConfig(
        int pageSize,
        int bufferPoolPages,
        StorageMode storageMode
) {
    public static final int DEFAULT_PAGE_SIZE = PageStore.DEFAULT_PAGE_SIZE;
    public static final int DEFAULT_BUFFER_POOL_PAGES = 1024;
    public static final StorageMode DEFAULT_STORAGE_MODE = StorageMode.FILE_CHANNEL;

    public RoartConfig {
        if (pageSize < 4096 || pageSize > 65536 || (pageSize & (pageSize - 1)) != 0) {
            throw new IllegalArgumentException(
                    "ROART pageSize must be a power of 2 in [4096, 65536], got " + pageSize);
        }
        if (bufferPoolPages < 4) {
            throw new IllegalArgumentException(
                    "bufferPoolPages must be >= 4, got " + bufferPoolPages);
        }
        Objects.requireNonNull(storageMode, "storageMode");
    }

    public static RoartConfig defaults() {
        return new RoartConfig(DEFAULT_PAGE_SIZE, DEFAULT_BUFFER_POOL_PAGES, DEFAULT_STORAGE_MODE);
    }

    public RoartConfig withPageSize(int pageSize) {
        return new RoartConfig(pageSize, bufferPoolPages, storageMode);
    }

    public RoartConfig withBufferPoolPages(int bufferPoolPages) {
        return new RoartConfig(pageSize, bufferPoolPages, storageMode);
    }

    public RoartConfig withStorageMode(StorageMode storageMode) {
        return new RoartConfig(pageSize, bufferPoolPages, storageMode);
    }
}

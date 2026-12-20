package io.github.maps.impl.hybridart;

import io.github.maps.disk.PageStore;
import io.github.maps.disk.StorageMode;
import io.github.maps.impl.hope.HopeEncoder;

import java.util.Objects;

/**
 * Configuration for {@link HybridArtEngine} and {@link HybridArtDiskMap}.
 *
 * <p>When {@code suffixEncoder} is non-null, {@link PrefixLeafPage} keeps each leaf's shared
 * {@code leafPrefix} and Anchor ART anchors uncompressed while HOPE-compressing only the short
 * post-LCP suffixes stored inside leaf slots (combining per-leaf LCP compression with low-cost
 * suffix-only HOPE entropy coding).
 */
public record HybridArtConfig(
        int pageSize,
        int bufferPoolPages,
        StorageMode storageMode,
        HopeEncoder suffixEncoder
) {
    public static final int DEFAULT_PAGE_SIZE = PageStore.DEFAULT_PAGE_SIZE;
    public static final int DEFAULT_BUFFER_POOL_PAGES = 1024;
    public static final StorageMode DEFAULT_STORAGE_MODE = StorageMode.FILE_CHANNEL;

    public HybridArtConfig {
        if (pageSize < 4096 || pageSize > 65536 || (pageSize & (pageSize - 1)) != 0) {
            throw new IllegalArgumentException(
                    "HybridArt pageSize must be a power of 2 in [4096, 65536], got " + pageSize);
        }
        if (bufferPoolPages < 4) {
            throw new IllegalArgumentException(
                    "bufferPoolPages must be >= 4, got " + bufferPoolPages);
        }
        Objects.requireNonNull(storageMode, "storageMode");
    }

    public HybridArtConfig(int pageSize, int bufferPoolPages, StorageMode storageMode) {
        this(pageSize, bufferPoolPages, storageMode, null);
    }

    public static HybridArtConfig defaults() {
        return new HybridArtConfig(DEFAULT_PAGE_SIZE, DEFAULT_BUFFER_POOL_PAGES, DEFAULT_STORAGE_MODE, null);
    }

    public HybridArtConfig withPageSize(int pageSize) {
        return new HybridArtConfig(pageSize, bufferPoolPages, storageMode, suffixEncoder);
    }

    public HybridArtConfig withBufferPoolPages(int bufferPoolPages) {
        return new HybridArtConfig(pageSize, bufferPoolPages, storageMode, suffixEncoder);
    }

    public HybridArtConfig withStorageMode(StorageMode storageMode) {
        return new HybridArtConfig(pageSize, bufferPoolPages, storageMode, suffixEncoder);
    }

    public HybridArtConfig withSuffixEncoder(HopeEncoder suffixEncoder) {
        return new HybridArtConfig(pageSize, bufferPoolPages, storageMode, suffixEncoder);
    }
}

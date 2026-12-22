package io.github.maps.impl.lsm;

import io.github.maps.disk.PageStore;
import io.github.maps.disk.StorageMode;

import java.util.Objects;

/**
 * Configuration for the on-disk Leveled LSM-Tree ({@link LsmEngine} / {@link LsmDiskMap}).
 *
 * <p>Architecture informed by empirical URL benchmarks:
 * <ul>
 *   <li><b>MemTable</b>: sorted in-memory write buffer with tombstone support.</li>
 *   <li><b>Upper levels (L0 / L1)</b>: ~98%-full immutable raw per-leaf LCP prefix-compressed
 *       SSTable blocks + compact radix-accelerated fence index + per-SSTable filter
 *       ({@link FilterType#BLOOM} or path-compressed {@code SuRF}:
 *       {@link FilterType#SURF_BASE}, {@link FilterType#SURF_HASH},
 *       {@link FilterType#SURF_REAL}, {@link FilterType#SURF_MIXED}).</li>
 *   <li><b>Bottom archive level (L_max)</b>: ~98%-full immutable SSTable blocks with optional
 *       <b>suffix-only HOPE compression</b> ({@code SUFFIX_HOPE_SC}, {@code SUFFIX_HOPE_ALM},
 *       {@code SUFFIX_OPT_HOPE}, {@code SUFFIX_OPT_HOPE_12}, {@code SUFFIX_ONPAIR16_HOPE}),
 *       automatically trained on the sorted compaction stream for fast-ASCII keys and falling
 *       back cleanly to raw LCP blocks for binary/integer keys.</li>
 * </ul>
 */
public final class LsmConfig {

    public enum ArchiveCompression {
        RAW,
        SUFFIX_HOPE_SC,
        SUFFIX_HOPE_ALM,
        SUFFIX_OPT_HOPE,
        SUFFIX_OPT_HOPE_12,
        SUFFIX_ONPAIR16_HOPE
    }

    public enum FilterType {
        BLOOM,
        SURF_BASE,
        SURF_HASH,
        SURF_REAL,
        SURF_MIXED
    }

    public static final int DEFAULT_PAGE_SIZE = PageStore.DEFAULT_PAGE_SIZE;
    public static final int DEFAULT_BUFFER_POOL_PAGES = 1024;
    public static final int DEFAULT_MEMTABLE_MAX_BYTES = 256 * 1024;
    public static final int DEFAULT_L0_MAX_RUNS = 4;
    public static final int DEFAULT_L1_MAX_BYTES = 1024 * 1024;
    public static final int DEFAULT_BLOOM_BITS_PER_KEY = 10;

    private final int pageSize;
    private final int bufferPoolPages;
    private final StorageMode storageMode;
    private final int memTableMaxBytes;
    private final int l0MaxRuns;
    private final int l1MaxBytes;
    private final int bloomBitsPerKey;
    private final ArchiveCompression archiveCompression;
    private final FilterType filterType;

    public LsmConfig(int pageSize, int bufferPoolPages, StorageMode storageMode) {
        this(pageSize, bufferPoolPages, storageMode,
                DEFAULT_MEMTABLE_MAX_BYTES, DEFAULT_L0_MAX_RUNS, DEFAULT_L1_MAX_BYTES,
                DEFAULT_BLOOM_BITS_PER_KEY, ArchiveCompression.SUFFIX_HOPE_ALM, FilterType.BLOOM);
    }

    public LsmConfig(
            int pageSize,
            int bufferPoolPages,
            StorageMode storageMode,
            int memTableMaxBytes,
            int l0MaxRuns,
            int l1MaxBytes,
            int bloomBitsPerKey,
            ArchiveCompression archiveCompression) {
        this(pageSize, bufferPoolPages, storageMode, memTableMaxBytes, l0MaxRuns, l1MaxBytes,
                bloomBitsPerKey, archiveCompression, FilterType.BLOOM);
    }

    public LsmConfig(
            int pageSize,
            int bufferPoolPages,
            StorageMode storageMode,
            int memTableMaxBytes,
            int l0MaxRuns,
            int l1MaxBytes,
            int bloomBitsPerKey,
            ArchiveCompression archiveCompression,
            FilterType filterType) {
        if (pageSize < 512 || Integer.bitCount(pageSize) != 1 || pageSize > 65536) {
            throw new IllegalArgumentException("pageSize must be a power of two in [512, 65536]: " + pageSize);
        }
        if (bufferPoolPages < 8) {
            throw new IllegalArgumentException("bufferPoolPages must be >= 8: " + bufferPoolPages);
        }
        if (memTableMaxBytes < 1024) {
            throw new IllegalArgumentException("memTableMaxBytes must be >= 1024: " + memTableMaxBytes);
        }
        if (l0MaxRuns < 2 || l0MaxRuns > 64) {
            throw new IllegalArgumentException("l0MaxRuns must be in [2, 64]: " + l0MaxRuns);
        }
        if (l1MaxBytes < pageSize) {
            throw new IllegalArgumentException("l1MaxBytes must be >= pageSize: " + l1MaxBytes);
        }
        if (bloomBitsPerKey < 0 || bloomBitsPerKey > 32) {
            throw new IllegalArgumentException("bloomBitsPerKey must be in [0, 32]: " + bloomBitsPerKey);
        }
        this.pageSize = pageSize;
        this.bufferPoolPages = bufferPoolPages;
        this.storageMode = Objects.requireNonNull(storageMode, "storageMode");
        this.memTableMaxBytes = memTableMaxBytes;
        this.l0MaxRuns = l0MaxRuns;
        this.l1MaxBytes = l1MaxBytes;
        this.bloomBitsPerKey = bloomBitsPerKey;
        this.archiveCompression = Objects.requireNonNull(archiveCompression, "archiveCompression");
        this.filterType = Objects.requireNonNull(filterType, "filterType");
    }

    public static LsmConfig defaults() {
        return new LsmConfig(DEFAULT_PAGE_SIZE, DEFAULT_BUFFER_POOL_PAGES, StorageMode.FILE_CHANNEL);
    }

    public int pageSize() {
        return pageSize;
    }

    public int bufferPoolPages() {
        return bufferPoolPages;
    }

    public StorageMode storageMode() {
        return storageMode;
    }

    public int memTableMaxBytes() {
        return memTableMaxBytes;
    }

    public int l0MaxRuns() {
        return l0MaxRuns;
    }

    public int l1MaxBytes() {
        return l1MaxBytes;
    }

    public int bloomBitsPerKey() {
        return bloomBitsPerKey;
    }

    public ArchiveCompression archiveCompression() {
        return archiveCompression;
    }

    public FilterType filterType() {
        return filterType;
    }

    public LsmConfig withArchiveCompression(ArchiveCompression compression) {
        return new LsmConfig(pageSize, bufferPoolPages, storageMode,
                memTableMaxBytes, l0MaxRuns, l1MaxBytes, bloomBitsPerKey, compression, filterType);
    }

    public LsmConfig withFilterType(FilterType filterType) {
        return new LsmConfig(pageSize, bufferPoolPages, storageMode,
                memTableMaxBytes, l0MaxRuns, l1MaxBytes, bloomBitsPerKey, archiveCompression, filterType);
    }

    public LsmConfig withCompactionThresholds(int memTableMaxBytes, int l0MaxRuns, int l1MaxBytes) {
        return new LsmConfig(pageSize, bufferPoolPages, storageMode,
                memTableMaxBytes, l0MaxRuns, l1MaxBytes, bloomBitsPerKey, archiveCompression, filterType);
    }
}

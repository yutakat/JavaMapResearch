package io.github.maps.impl.lsm;

import io.github.maps.disk.BufferPool;
import io.github.maps.disk.OrderedByteStore;
import io.github.maps.disk.PageStore;
import io.github.maps.disk.SlottedPage;
import io.github.maps.impl.bptree.BPlusTreeEngine;

import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Comparator;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.TreeMap;
import java.util.function.BiConsumer;
import java.util.zip.CRC32;

/**
 * Single-file paged Leveled On-Disk LSM-Tree engine implementing {@link OrderedByteStore}.
 *
 * <p>Formally verified semantics in {@code formal/lsm/}:
 * <ul>
 *   <li>Shadow-override read resolution: {@code MemTable -> L0 (newest..oldest) -> L1 -> L_max}.</li>
 *   <li>Bloom-filter gated SSTable point lookups ({@code lookupRunWithBloom_eq}).</li>
 *   <li>Compaction merge equivalence preserving tombstones in upper levels ({@code compactAdjacent_preserves_lookup})
 *       and reclaiming tombstones at the bottom archive level ({@code compactBottom_preserves_external}).</li>
 * </ul>
 *
 * <h3>Hybrid Tiering Strategy</h3>
 * <ul>
 *   <li><b>L0 / L1</b>: ~98%-full immutable raw per-block LCP prefix-compressed SSTables
 *       (zero encode/decode CPU, fast scans and compactions).</li>
 *   <li><b>L_max (Archive)</b>: ~98%-full immutable SSTable with automatic <b>suffix-only HOPE
 *       compression</b> ({@code SUFFIX_HOPE_ALM} default for fast-ASCII keys, graceful raw LCP
 *       fallback for binary/integer keys).</li>
 * </ul>
 */
public final class LsmEngine implements OrderedByteStore {

    private static final int MANIFEST_PAGE_ID = 0;
    private static final int MANIFEST_MAGIC = 0x4C534D31; // "LSM1"
    private static final int MANIFEST_VERSION = 1;
    private static final int MAX_L0_MANIFEST = 64;

    private static final int OFF_MAGIC = 0;
    private static final int OFF_VERSION = 4;
    private static final int OFF_PAGE_SIZE = 8;
    private static final int OFF_TOTAL_PAGES = 12;
    private static final int OFF_FREE_LIST_HEAD = 16;
    private static final int OFF_FREE_PAGE_COUNT = 20;
    private static final int OFF_NEXT_SST_ID = 24;
    private static final int OFF_ARCHIVE_COMP = 28;
    private static final int OFF_LIVE_COUNT = 32;
    private static final int OFF_L1_META_PAGE = 40;
    private static final int OFF_LMAX_META_PAGE = 44;
    private static final int OFF_L0_COUNT = 48;
    private static final int OFF_L0_ARRAY = 52;
    private static final int OFF_MANIFEST_CRC = OFF_L0_ARRAY + MAX_L0_MANIFEST * 4; // 308

    /** Identity sentinel for tombstones inside the MemTable (distinct from empty {@code byte[0]} values). */
    private static final byte[] MEM_TOMBSTONE = new byte[0];

    /** Reusable zero-allocation slice probe for {@link #memTable} lookups. */
    private static final class SliceProbe {
        byte[] buf;
        int off;
        int len;

        SliceProbe reset(byte[] buf, int off, int len) {
            this.buf = buf;
            this.off = off;
            this.len = len;
            return this;
        }
    }

    private static final Comparator<Object> KEY_OBJ_CMP = (a, b) -> {
        byte[] ab;
        int aOff;
        int aEnd;
        if (a instanceof byte[] ba) {
            ab = ba;
            aOff = 0;
            aEnd = ba.length;
        } else {
            SliceProbe pa = (SliceProbe) a;
            ab = pa.buf;
            aOff = pa.off;
            aEnd = pa.off + pa.len;
        }
        byte[] bb;
        int bOff;
        int bEnd;
        if (b instanceof byte[] bArr) {
            bb = bArr;
            bOff = 0;
            bEnd = bArr.length;
        } else {
            SliceProbe pb = (SliceProbe) b;
            bb = pb.buf;
            bOff = pb.off;
            bEnd = pb.off + pb.len;
        }
        return Arrays.compareUnsigned(ab, aOff, aEnd, bb, bOff, bEnd);
    };

    private final BufferPool pool;
    private final int pageSize;
    private final int maxKeyLength;
    private final int maxValueLength;
    private final LsmConfig config;
    private final LsmConfig.ArchiveCompression archiveCompression;
    private final LsmConfig.FilterType filterType;

    // Persisted manifest state
    private int totalPages;
    private int freeListHead;
    private int freePageCount;
    private int nextSstId;
    private long liveEntryCount;

    // Active immutable SSTables
    private final List<SstTable> l0Runs = new ArrayList<>(); // index 0 = newest L0
    private SstTable l1Run;
    private SstTable lMaxRun;

    // Active in-memory MemTable
    private final TreeMap<Object, byte[]> memTable = new TreeMap<>(KEY_OBJ_CMP);
    private final SliceProbe probe = new SliceProbe();
    private int memTableBytes;

    // Reusable scratch buffers (single-threaded engine)
    private final byte[] hopeScratch;
    private final byte[] decodeScratch;
    private final byte[] scanWinKeyBuf;
    private byte[][] cursorPagePool = new byte[8][];
    private byte[][] cursorKeyPool = new byte[8][];
    private boolean closed;

    public static LsmEngine open(Path file, LsmConfig config) {
        Objects.requireNonNull(config, "config");
        PageStore store = PageStore.open(file, config.storageMode(), config.pageSize());
        return new LsmEngine(store, config);
    }

    public static LsmEngine open(PageStore store, int bufferPoolPages) {
        LsmConfig cfg = new LsmConfig(store.pageSize(), bufferPoolPages, LsmConfig.defaults().storageMode());
        return new LsmEngine(store, cfg);
    }

    public LsmEngine(PageStore store, LsmConfig config) {
        Objects.requireNonNull(store, "store");
        Objects.requireNonNull(config, "config");
        this.pool = new BufferPool(store, config.bufferPoolPages());
        this.pageSize = store.pageSize();
        this.config = config;
        this.maxKeyLength = Math.max(64, pageSize / 4);
        this.maxValueLength = Math.max(64, pageSize / 2);
        this.hopeScratch = new byte[Math.max(4096, pageSize * 2)];
        this.decodeScratch = new byte[Math.max(4096, pageSize * 2)];
        this.scanWinKeyBuf = new byte[Math.max(256, maxKeyLength + 16)];

        if (store.pageCount() == 0) {
            this.archiveCompression = config.archiveCompression();
            this.filterType = config.filterType();
            initNewStore();
        } else {
            int loadedModes = loadExistingStore();
            this.archiveCompression = LsmConfig.ArchiveCompression.values()[loadedModes & 0xFFFF];
            this.filterType = LsmConfig.FilterType.values()[(loadedModes >>> 16) & 0xFFFF];
        }
    }

    private void initNewStore() {
        int metaFrame = pool.allocateNewPage();
        if (pool.pageId(metaFrame) != MANIFEST_PAGE_ID) {
            pool.unpin(metaFrame);
            throw new IllegalStateException("Expected manifest pageId 0");
        }
        pool.unpin(metaFrame);

        this.totalPages = 1;
        this.freeListHead = SlottedPage.NO_PAGE;
        this.freePageCount = 0;
        this.nextSstId = 1;
        this.liveEntryCount = 0L;
        this.l0Runs.clear();
        this.l1Run = null;
        this.lMaxRun = null;
        this.memTable.clear();
        this.memTableBytes = 0;
        writeManifestPage();
    }

    private int loadExistingStore() {
        int frame = pool.pin(MANIFEST_PAGE_ID);
        int l1MetaPid;
        int lMaxMetaPid;
        int[] l0MetaPids;
        int packedModes;
        try {
            byte[] page = pool.frameData(frame);
            int magic = SlottedPage.getInt(page, OFF_MAGIC);
            if (magic != MANIFEST_MAGIC) {
                throw new IllegalStateException("Invalid LSM manifest magic: 0x" + Integer.toHexString(magic));
            }
            int version = SlottedPage.getInt(page, OFF_VERSION);
            if (version != MANIFEST_VERSION) {
                throw new IllegalStateException("Unsupported LSM manifest version: " + version);
            }
            int storedCrc = SlottedPage.getInt(page, OFF_MANIFEST_CRC);
            int computedCrc = computeManifestCrc(page);
            if (storedCrc != computedCrc) {
                throw new IllegalStateException("Corrupt LSM manifest page (CRC32 mismatch)");
            }
            int storedPageSize = SlottedPage.getInt(page, OFF_PAGE_SIZE);
            if (storedPageSize != pageSize) {
                throw new IllegalStateException(
                        "Page size mismatch: store=" + pageSize + ", manifest=" + storedPageSize);
            }
            this.totalPages = SlottedPage.getInt(page, OFF_TOTAL_PAGES);
            this.freeListHead = SlottedPage.getInt(page, OFF_FREE_LIST_HEAD);
            this.freePageCount = SlottedPage.getInt(page, OFF_FREE_PAGE_COUNT);
            this.nextSstId = SlottedPage.getInt(page, OFF_NEXT_SST_ID);
            packedModes = SlottedPage.getInt(page, OFF_ARCHIVE_COMP);
            int compOrd = packedModes & 0xFFFF;
            int filterOrd = (packedModes >>> 16) & 0xFFFF;
            LsmConfig.ArchiveCompression[] cVals = LsmConfig.ArchiveCompression.values();
            if (compOrd < 0 || compOrd >= cVals.length) {
                throw new IllegalStateException("Invalid archive compression ordinal: " + compOrd);
            }
            LsmConfig.FilterType[] fVals = LsmConfig.FilterType.values();
            if (filterOrd < 0 || filterOrd >= fVals.length) {
                throw new IllegalStateException("Invalid filter type ordinal: " + filterOrd);
            }
            this.liveEntryCount = getLong(page, OFF_LIVE_COUNT);
            l1MetaPid = SlottedPage.getInt(page, OFF_L1_META_PAGE);
            lMaxMetaPid = SlottedPage.getInt(page, OFF_LMAX_META_PAGE);
            int l0Count = SlottedPage.getInt(page, OFF_L0_COUNT);
            if (l0Count < 0 || l0Count > MAX_L0_MANIFEST) {
                throw new IllegalStateException("Invalid L0 run count in manifest: " + l0Count);
            }
            l0MetaPids = new int[l0Count];
            for (int i = 0; i < l0Count; i++) {
                l0MetaPids[i] = SlottedPage.getInt(page, OFF_L0_ARRAY + i * 4);
            }
        } finally {
            pool.unpin(frame);
        }

        this.l0Runs.clear();
        for (int pid : l0MetaPids) {
            this.l0Runs.add(SstTable.loadFromPages(pool, pid));
        }
        this.l1Run = (l1MetaPid == SlottedPage.NO_PAGE) ? null : SstTable.loadFromPages(pool, l1MetaPid);
        this.lMaxRun = (lMaxMetaPid == SlottedPage.NO_PAGE) ? null : SstTable.loadFromPages(pool, lMaxMetaPid);
        return packedModes;
    }

    private void writeManifestPage() {
        int frame = pool.pin(MANIFEST_PAGE_ID);
        try {
            byte[] page = pool.frameData(frame);
            Arrays.fill(page, (byte) 0);
            SlottedPage.putInt(page, OFF_MAGIC, MANIFEST_MAGIC);
            SlottedPage.putInt(page, OFF_VERSION, MANIFEST_VERSION);
            SlottedPage.putInt(page, OFF_PAGE_SIZE, pageSize);
            SlottedPage.putInt(page, OFF_TOTAL_PAGES, totalPages);
            SlottedPage.putInt(page, OFF_FREE_LIST_HEAD, freeListHead);
            SlottedPage.putInt(page, OFF_FREE_PAGE_COUNT, freePageCount);
            SlottedPage.putInt(page, OFF_NEXT_SST_ID, nextSstId);
            SlottedPage.putInt(page, OFF_ARCHIVE_COMP,
                    (filterType.ordinal() << 16) | (archiveCompression.ordinal() & 0xFFFF));
            putLong(page, OFF_LIVE_COUNT, liveEntryCount);
            SlottedPage.putInt(page, OFF_L1_META_PAGE, (l1Run == null) ? SlottedPage.NO_PAGE : l1Run.metaHeadPageId);
            SlottedPage.putInt(page, OFF_LMAX_META_PAGE, (lMaxRun == null) ? SlottedPage.NO_PAGE : lMaxRun.metaHeadPageId);
            int l0Count = l0Runs.size();
            SlottedPage.putInt(page, OFF_L0_COUNT, l0Count);
            for (int i = 0; i < l0Count; i++) {
                SlottedPage.putInt(page, OFF_L0_ARRAY + i * 4, l0Runs.get(i).metaHeadPageId);
            }
            SlottedPage.putInt(page, OFF_MANIFEST_CRC, computeManifestCrc(page));
            pool.markDirty(frame);
        } finally {
            pool.unpin(frame);
        }
    }

    private static int computeManifestCrc(byte[] page) {
        CRC32 crc = new CRC32();
        crc.update(page, 0, OFF_MANIFEST_CRC);
        return (int) crc.getValue();
    }

    private static long getLong(byte[] page, int off) {
        long hi = SlottedPage.getInt(page, off);
        long lo = SlottedPage.getInt(page, off + 4) & 0xFFFF_FFFFL;
        return (hi << 32) | lo;
    }

    private static void putLong(byte[] page, int off, long val) {
        SlottedPage.putInt(page, off, (int) (val >>> 32));
        SlottedPage.putInt(page, off + 4, (int) val);
    }

    public BufferPool bufferPool() {
        return pool;
    }

    public int pageSize() {
        return pageSize;
    }

    public int maxKeyLength() {
        return maxKeyLength;
    }

    public int maxValueLength() {
        return maxValueLength;
    }

    public int l0RunCount() {
        return l0Runs.size();
    }

    public boolean hasL1() {
        return l1Run != null;
    }

    public boolean hasArchive() {
        return lMaxRun != null;
    }

    public boolean archiveHasSuffixHope() {
        return lMaxRun != null && lMaxRun.suffixEncoder != null;
    }

    public int memTableEntryCount() {
        return memTable.size();
    }

    public LsmConfig.ArchiveCompression archiveCompression() {
        return archiveCompression;
    }

    public LsmConfig.FilterType filterType() {
        return filterType;
    }

    public int freePageCount() {
        return freePageCount;
    }

    /* ===================== Point Lookups (Zero-Alloc Hot Path) ===================== */

    public boolean containsKeyBytes(byte[] key, int keyOff, int keyLen) {
        ensureOpen();
        if (!memTable.isEmpty()) {
            byte[] mv = memTable.get(probe.reset(key, keyOff, keyLen));
            if (mv != null) {
                return mv != MEM_TOMBSTONE;
            }
        }
        int l0Size = l0Runs.size();
        for (int i = 0; i < l0Size; i++) {
            Object res = l0Runs.get(i).lookupDecoded(pool, key, keyOff, keyLen, EXISTENCE_DECODER, hopeScratch);
            if (res != null) {
                return res != SstTable.TOMBSTONE_SENTINEL;
            }
        }
        if (l1Run != null) {
            Object res = l1Run.lookupDecoded(pool, key, keyOff, keyLen, EXISTENCE_DECODER, hopeScratch);
            if (res != null) {
                return res != SstTable.TOMBSTONE_SENTINEL;
            }
        }
        if (lMaxRun != null) {
            Object res = lMaxRun.lookupDecoded(pool, key, keyOff, keyLen, EXISTENCE_DECODER, hopeScratch);
            if (res != null) {
                return res != SstTable.TOMBSTONE_SENTINEL;
            }
        }
        return false;
    }

    private static final Object PRESENT_SENTINEL = new Object();
    private static final BPlusTreeEngine.SliceDecoder<Object> EXISTENCE_DECODER = (buf, off, len) -> PRESENT_SENTINEL;

    @SuppressWarnings("unchecked")
    public <V> V getDecoded(byte[] key, int keyOff, int keyLen, BPlusTreeEngine.SliceDecoder<V> decoder) {
        ensureOpen();
        if (!memTable.isEmpty()) {
            byte[] mv = memTable.get(probe.reset(key, keyOff, keyLen));
            if (mv != null) {
                return (mv == MEM_TOMBSTONE) ? null : decoder.decode(mv, 0, mv.length);
            }
        }
        int l0Size = l0Runs.size();
        for (int i = 0; i < l0Size; i++) {
            Object res = l0Runs.get(i).lookupDecoded(pool, key, keyOff, keyLen, decoder, hopeScratch);
            if (res != null) {
                return (res == SstTable.TOMBSTONE_SENTINEL) ? null : (V) res;
            }
        }
        if (l1Run != null) {
            Object res = l1Run.lookupDecoded(pool, key, keyOff, keyLen, decoder, hopeScratch);
            if (res != null) {
                return (res == SstTable.TOMBSTONE_SENTINEL) ? null : (V) res;
            }
        }
        if (lMaxRun != null) {
            Object res = lMaxRun.lookupDecoded(pool, key, keyOff, keyLen, decoder, hopeScratch);
            if (res != null) {
                return (res == SstTable.TOMBSTONE_SENTINEL) ? null : (V) res;
            }
        }
        return null;
    }

    @Override
    public byte[] getBytes(byte[] key) {
        Objects.requireNonNull(key, "key");
        ensureOpen();
        return lookupRawInternal(key, 0, key.length);
    }

    @Override
    public boolean containsKeyBytes(byte[] key) {
        Objects.requireNonNull(key, "key");
        return containsKeyBytes(key, 0, key.length);
    }

    private byte[] lookupRawInternal(byte[] key, int keyOff, int keyLen) {
        if (!memTable.isEmpty()) {
            byte[] mv = memTable.get(probe.reset(key, keyOff, keyLen));
            if (mv != null) {
                return (mv == MEM_TOMBSTONE) ? null : mv.clone();
            }
        }
        return lookupDiskLevelsBytes(key, keyOff, keyLen);
    }

    private byte[] lookupDiskLevelsBytes(byte[] key, int keyOff, int keyLen) {
        int l0Size = l0Runs.size();
        for (int i = 0; i < l0Size; i++) {
            byte[] res = l0Runs.get(i).lookupBytes(pool, key, keyOff, keyLen, hopeScratch);
            if (res != null) {
                return (res == SstTable.TOMBSTONE_BYTES) ? null : res;
            }
        }
        if (l1Run != null) {
            byte[] res = l1Run.lookupBytes(pool, key, keyOff, keyLen, hopeScratch);
            if (res != null) {
                return (res == SstTable.TOMBSTONE_BYTES) ? null : res;
            }
        }
        if (lMaxRun != null) {
            byte[] res = lMaxRun.lookupBytes(pool, key, keyOff, keyLen, hopeScratch);
            if (res != null) {
                return (res == SstTable.TOMBSTONE_BYTES) ? null : res;
            }
        }
        return null;
    }

    /* ===================== Writes (MemTable + Automatic Flush/Compaction) ===================== */

    @Override
    public byte[] putBytes(byte[] key, byte[] value) {
        Objects.requireNonNull(key, "key");
        Objects.requireNonNull(value, "value");
        ensureOpen();
        validateKeyVal(key, value);

        byte[] prev;
        byte[] oldMem = memTable.get(probe.reset(key, 0, key.length));
        if (oldMem != null) {
            if (oldMem == MEM_TOMBSTONE) {
                prev = null;
                liveEntryCount++;
            } else {
                prev = oldMem.clone();
                memTableBytes -= oldMem.length;
            }
            byte[] valCopy = value.clone();
            memTable.put(key.clone(), valCopy);
            memTableBytes += valCopy.length;
        } else {
            prev = lookupDiskLevelsBytes(key, 0, key.length);
            if (prev == null) {
                liveEntryCount++;
            }
            byte[] keyCopy = key.clone();
            byte[] valCopy = value.clone();
            memTable.put(keyCopy, valCopy);
            memTableBytes += keyCopy.length + valCopy.length + 32;
        }

        if (memTableBytes >= config.memTableMaxBytes()) {
            flushMemTable();
        }
        return prev;
    }

    @Override
    public byte[] removeBytes(byte[] key) {
        Objects.requireNonNull(key, "key");
        ensureOpen();
        if (key.length > maxKeyLength) {
            return null;
        }

        byte[] oldMem = memTable.get(probe.reset(key, 0, key.length));
        if (oldMem != null) {
            if (oldMem == MEM_TOMBSTONE) {
                return null;
            }
            byte[] prev = oldMem.clone();
            memTableBytes -= oldMem.length;
            liveEntryCount--;
            if (l0Runs.isEmpty() && l1Run == null && lMaxRun == null) {
                memTable.remove(probe.reset(key, 0, key.length));
                memTableBytes = Math.max(0, memTableBytes - key.length - 32);
            } else {
                memTable.put(key.clone(), MEM_TOMBSTONE);
            }
            return prev;
        }

        byte[] diskPrev = lookupDiskLevelsBytes(key, 0, key.length);
        if (diskPrev == null) {
            return null;
        }
        liveEntryCount--;
        byte[] keyCopy = key.clone();
        memTable.put(keyCopy, MEM_TOMBSTONE);
        memTableBytes += keyCopy.length + 32;
        if (memTableBytes >= config.memTableMaxBytes()) {
            flushMemTable();
        }
        return diskPrev;
    }

    private void validateKeyVal(byte[] key, byte[] value) {
        if (key.length > maxKeyLength) {
            throw new IllegalArgumentException(
                    "Key length " + key.length + " exceeds maxKeyLength " + maxKeyLength);
        }
        if (value.length > maxValueLength) {
            throw new IllegalArgumentException(
                    "Value length " + value.length + " exceeds maxValueLength " + maxValueLength);
        }
    }

    /* ===================== Flush & Multi-Level Compaction ===================== */

    /** Flushes the in-memory MemTable to an immutable RAW L0 SSTable and runs compaction if needed. */
    public void flushMemTable() {
        ensureOpen();
        if (memTable.isEmpty()) {
            return;
        }
        boolean dropTombs = l0Runs.isEmpty() && l1Run == null && lMaxRun == null;
        int n = memTable.size();
        byte[][] keys = new byte[n][];
        byte[][] vals = new byte[n][];
        int out = 0;
        for (Map.Entry<Object, byte[]> e : memTable.entrySet()) {
            byte[] v = e.getValue();
            if (v == MEM_TOMBSTONE) {
                if (dropTombs) {
                    continue;
                }
                keys[out] = (byte[]) e.getKey();
                vals[out] = null;
                out++;
            } else {
                keys[out] = (byte[]) e.getKey();
                vals[out] = v;
                out++;
            }
        }
        memTable.clear();
        memTableBytes = 0;

        if (out > 0) {
            SstTable sst = SstBuilder.build(
                    nextSstId++, 0, keys, vals, out,
                    config.bloomBitsPerKey(), filterType, LsmConfig.ArchiveCompression.RAW,
                    pool, this::allocatePage, hopeScratch);
            l0Runs.add(0, sst);
        }

        if (l0Runs.size() >= config.l0MaxRuns()) {
            compactL0ToL1();
        }
        writeManifestPage();
    }

    private void compactL0ToL1() {
        if (l0Runs.isEmpty()) {
            return;
        }
        List<SstTable> sources = new ArrayList<>(l0Runs.size() + 1);
        sources.addAll(l0Runs);
        if (l1Run != null) {
            sources.add(l1Run);
        }
        boolean isBottom = (lMaxRun == null);
        MergedBatch merged = mergeSstTables(sources, isBottom);

        SstTable newL1 = null;
        if (merged.count > 0) {
            newL1 = SstBuilder.build(
                    nextSstId++, 1, merged.keys, merged.vals, merged.count,
                    config.bloomBitsPerKey(), filterType, LsmConfig.ArchiveCompression.RAW,
                    pool, this::allocatePage, hopeScratch);
        }

        for (SstTable old : l0Runs) {
            freeSst(old);
        }
        if (l1Run != null) {
            freeSst(l1Run);
        }
        l0Runs.clear();
        l1Run = newL1;

        if (l1Run != null && (long) l1Run.dataBlockCount() * pageSize >= config.l1MaxBytes()) {
            compactL1ToArchive();
        }
    }

    private void compactL1ToArchive() {
        if (l1Run == null) {
            return;
        }
        List<SstTable> sources = new ArrayList<>(2);
        sources.add(l1Run);
        if (lMaxRun != null) {
            sources.add(lMaxRun);
        }
        // Bottom archive always drops tombstones (proven by compactBottom_preserves_external)
        MergedBatch merged = mergeSstTables(sources, true);

        SstTable newArchive = null;
        if (merged.count > 0) {
            newArchive = SstBuilder.build(
                    nextSstId++, 2, merged.keys, merged.vals, merged.count,
                    config.bloomBitsPerKey(), filterType, archiveCompression,
                    pool, this::allocatePage, hopeScratch);
        }

        freeSst(l1Run);
        if (lMaxRun != null) {
            freeSst(lMaxRun);
        }
        l1Run = null;
        lMaxRun = newArchive;
    }

    /**
     * Major compaction: flushes MemTable and compacts all levels into a single ~98%-full
     * bottom-level archive SSTable ({@code L_max}), reclaiming all tombstones and truncating
     * the backing file to its exact contiguous size with zero free-page holes.
     */
    public void compactAll() {
        ensureOpen();
        List<RunCursor> cursors = openAllCursors(null, null, false);
        MergedBatch merged = mergeCursors(cursors, true);

        memTable.clear();
        memTableBytes = 0;
        l0Runs.clear();
        l1Run = null;
        lMaxRun = null;

        // Reset backing store to just Page 0 so archive pages pack contiguously from page 1
        pool.resetAndTruncate(1);
        this.totalPages = 1;
        this.freeListHead = SlottedPage.NO_PAGE;
        this.freePageCount = 0;
        this.liveEntryCount = merged.count;

        if (merged.count > 0) {
            lMaxRun = SstBuilder.build(
                    nextSstId++, 2, merged.keys, merged.vals, merged.count,
                    config.bloomBitsPerKey(), filterType, archiveCompression,
                    pool, this::allocatePage, hopeScratch);
        }
        writeManifestPage();
        pool.flushAll();
    }

    private static final class MergedBatch {
        final byte[][] keys;
        final byte[][] vals;
        final int count;

        MergedBatch(byte[][] keys, byte[][] vals, int count) {
            this.keys = keys;
            this.vals = vals;
            this.count = count;
        }
    }

    private MergedBatch mergeSstTables(List<SstTable> tables, boolean dropTombstones) {
        List<RunCursor> cursors = new ArrayList<>(tables.size());
        int slot = 0;
        for (SstTable sst : tables) {
            SstCursor c = new SstCursor(sst, null, false, slot++);
            if (c.valid()) {
                cursors.add(c);
            }
        }
        return mergeCursors(cursors, dropTombstones);
    }

    private MergedBatch mergeCursors(List<RunCursor> cursors, boolean dropTombstones) {
        int cap = 64;
        byte[][] keys = new byte[cap][];
        byte[][] vals = new byte[cap][];
        int count = 0;
        int nCursors = cursors.size();
        RunCursor[] arr = cursors.toArray(new RunCursor[0]);

        while (true) {
            int best = -1;
            for (int i = 0; i < nCursors; i++) {
                RunCursor c = arr[i];
                if (!c.valid()) {
                    continue;
                }
                if (best < 0 || c.compareKeyTo(arr[best]) < 0) {
                    best = i;
                }
            }
            if (best < 0) {
                break;
            }
            RunCursor winner = arr[best];
            byte[] k = winner.copyKey();
            boolean tomb = winner.isTombstone();
            byte[] v = tomb ? null : winner.copyValue();

            // Advance winner AND every older cursor sharing the exact same key (shadow override)
            winner.advance();
            for (int i = best + 1; i < nCursors; i++) {
                RunCursor other = arr[i];
                if (other.valid() && other.compareKeyToBytes(k) == 0) {
                    other.advance();
                }
            }

            if (tomb && dropTombstones) {
                continue;
            }
            if (count == cap) {
                cap *= 2;
                keys = Arrays.copyOf(keys, cap);
                vals = Arrays.copyOf(vals, cap);
            }
            keys[count] = k;
            vals[count] = v;
            count++;
        }
        return new MergedBatch(keys, vals, count);
    }

    /* ===================== Range Scans & Ordered Iteration ===================== */

    @FunctionalInterface
    public interface SliceEntryConsumer {
        void accept(byte[] keyBuf, int keyOff, int keyLen, byte[] valBuf, int valOff, int valLen);
    }

    public void scanRangeDecoded(
            byte[] fromInclusive,
            byte[] toExclusive,
            SliceEntryConsumer consumer) {
        Objects.requireNonNull(consumer, "consumer");
        ensureOpen();
        if (fromInclusive != null && toExclusive != null
                && Arrays.compareUnsigned(fromInclusive, toExclusive) >= 0) {
            return;
        }
        List<RunCursor> cursors = openAllCursors(fromInclusive, toExclusive, false);
        int nCursors = cursors.size();
        if (nCursors == 0) {
            return;
        }
        // Single-run fast path: no k-way merge or key copying needed
        if (nCursors == 1) {
            RunCursor only = cursors.get(0);
            while (only.valid()) {
                if (toExclusive != null && only.compareKeyToBytes(toExclusive) >= 0) {
                    break;
                }
                if (!only.isTombstone()) {
                    only.emitTo(consumer);
                }
                only.advance();
            }
            return;
        }
        RunCursor[] arr = cursors.toArray(new RunCursor[0]);
        byte[] winKeyBuf = this.scanWinKeyBuf;

        while (true) {
            int best = -1;
            for (int i = 0; i < nCursors; i++) {
                RunCursor c = arr[i];
                if (!c.valid()) {
                    continue;
                }
                if (best < 0 || c.compareKeyTo(arr[best]) < 0) {
                    best = i;
                }
            }
            if (best < 0) {
                break;
            }
            RunCursor winner = arr[best];
            if (toExclusive != null && winner.compareKeyToBytes(toExclusive) >= 0) {
                break;
            }
            int kLen = winner.keyLength();
            if (kLen > winKeyBuf.length) {
                winKeyBuf = new byte[kLen];
            }
            System.arraycopy(winner.keyBuf(), 0, winKeyBuf, 0, kLen);

            if (!winner.isTombstone()) {
                winner.emitTo(consumer);
            }

            winner.advance();
            for (int i = best + 1; i < nCursors; i++) {
                RunCursor other = arr[i];
                if (other.valid() && other.compareKeyToSlice(winKeyBuf, 0, kLen) == 0) {
                    other.advance();
                }
            }
        }
    }

    @Override
    public void forEachBytes(BiConsumer<byte[], byte[]> action) {
        Objects.requireNonNull(action, "action");
        scanRangeBytes(null, null, action);
    }

    @Override
    public void scanRangeBytes(byte[] fromInclusive, byte[] toExclusive, BiConsumer<byte[], byte[]> action) {
        Objects.requireNonNull(action, "action");
        scanRangeDecoded(fromInclusive, toExclusive, (kBuf, kOff, kLen, vBuf, vOff, vLen) ->
                action.accept(
                        Arrays.copyOfRange(kBuf, kOff, kOff + kLen),
                        Arrays.copyOfRange(vBuf, vOff, vOff + vLen)));
    }

    /** Returns {@code [keyCopy, valCopy]} for the smallest live entry strictly greater than {@code afterKey}. */
    byte[][] nextEntryAfter(byte[] afterKey) {
        ensureOpen();
        List<RunCursor> cursors = openAllCursors(afterKey, null, afterKey != null);
        int nCursors = cursors.size();
        if (nCursors == 0) {
            return null;
        }
        RunCursor[] arr = cursors.toArray(new RunCursor[0]);

        while (true) {
            int best = -1;
            for (int i = 0; i < nCursors; i++) {
                RunCursor c = arr[i];
                if (!c.valid()) {
                    continue;
                }
                if (best < 0 || c.compareKeyTo(arr[best]) < 0) {
                    best = i;
                }
            }
            if (best < 0) {
                return null;
            }
            RunCursor winner = arr[best];
            if (!winner.isTombstone()) {
                return new byte[][]{winner.copyKey(), winner.copyValue()};
            }
            byte[] tombKey = winner.copyKey();
            winner.advance();
            for (int i = best + 1; i < nCursors; i++) {
                RunCursor other = arr[i];
                if (other.valid() && other.compareKeyToBytes(tombKey) == 0) {
                    other.advance();
                }
            }
        }
    }

    private List<RunCursor> openAllCursors(byte[] startKey, byte[] endKeyExclusive, boolean strictGreater) {
        List<RunCursor> cursors = null;
        int poolSlot = 0;
        if (!memTable.isEmpty()) {
            MemCursor mc = new MemCursor(startKey, strictGreater);
            if (mc.valid()) {
                cursors = new ArrayList<>(l0Runs.size() + 3);
                cursors.add(mc);
            }
        }
        for (int i = 0; i < l0Runs.size(); i++) {
            SstTable sst = l0Runs.get(i);
            if (!sst.mightContainRange(startKey, endKeyExclusive)) {
                continue;
            }
            SstCursor sc = new SstCursor(sst, startKey, strictGreater, poolSlot++);
            if (sc.valid()) {
                if (cursors == null) cursors = new ArrayList<>(l0Runs.size() + 3);
                cursors.add(sc);
            }
        }
        if (l1Run != null && l1Run.mightContainRange(startKey, endKeyExclusive)) {
            SstCursor sc = new SstCursor(l1Run, startKey, strictGreater, poolSlot++);
            if (sc.valid()) {
                if (cursors == null) cursors = new ArrayList<>(4);
                cursors.add(sc);
            }
        }
        if (lMaxRun != null && lMaxRun.mightContainRange(startKey, endKeyExclusive)) {
            SstCursor sc = new SstCursor(lMaxRun, startKey, strictGreater, poolSlot++);
            if (sc.valid()) {
                if (cursors == null) cursors = new ArrayList<>(2);
                cursors.add(sc);
            }
        }
        return (cursors == null) ? List.of() : cursors;
    }

    private byte[] borrowCursorPageBuf(int slot) {
        if (slot >= cursorPagePool.length) {
            cursorPagePool = Arrays.copyOf(cursorPagePool, slot + 4);
        }
        byte[] buf = cursorPagePool[slot];
        if (buf == null) {
            buf = new byte[pageSize];
            cursorPagePool[slot] = buf;
        }
        return buf;
    }

    private byte[] borrowCursorKeyBuf(int slot) {
        if (slot >= cursorKeyPool.length) {
            cursorKeyPool = Arrays.copyOf(cursorKeyPool, slot + 4);
        }
        byte[] buf = cursorKeyPool[slot];
        if (buf == null) {
            buf = new byte[Math.max(4096, pageSize * 2)];
            cursorKeyPool[slot] = buf;
        }
        return buf;
    }

    /* ===================== Run Cursors ===================== */

    private interface RunCursor {
        boolean valid();
        byte[] keyBuf();
        int keyLength();
        boolean isTombstone();
        byte[] copyKey();
        byte[] copyValue();
        void emitTo(SliceEntryConsumer consumer);
        void advance();

        default int compareKeyTo(RunCursor other) {
            return Arrays.compareUnsigned(
                    this.keyBuf(), 0, this.keyLength(),
                    other.keyBuf(), 0, other.keyLength());
        }

        default int compareKeyToBytes(byte[] k) {
            return Arrays.compareUnsigned(this.keyBuf(), 0, this.keyLength(), k, 0, k.length);
        }

        default int compareKeyToSlice(byte[] buf, int off, int len) {
            return Arrays.compareUnsigned(this.keyBuf(), 0, this.keyLength(), buf, off, off + len);
        }
    }

    private final class MemCursor implements RunCursor {
        private final Iterator<Map.Entry<Object, byte[]>> it;
        private byte[] curKey;
        private byte[] curVal;

        MemCursor(byte[] startKey, boolean strictGreater) {
            if (startKey == null) {
                this.it = memTable.entrySet().iterator();
            } else {
                this.it = memTable.tailMap(startKey, !strictGreater).entrySet().iterator();
            }
            advance();
        }

        @Override
        public boolean valid() {
            return curKey != null;
        }

        @Override
        public byte[] keyBuf() {
            return curKey;
        }

        @Override
        public int keyLength() {
            return curKey.length;
        }

        @Override
        public boolean isTombstone() {
            return curVal == MEM_TOMBSTONE;
        }

        @Override
        public byte[] copyKey() {
            return curKey.clone();
        }

        @Override
        public byte[] copyValue() {
            return (curVal == MEM_TOMBSTONE) ? null : curVal.clone();
        }

        @Override
        public void emitTo(SliceEntryConsumer consumer) {
            consumer.accept(curKey, 0, curKey.length, curVal, 0, curVal.length);
        }

        @Override
        public void advance() {
            if (it.hasNext()) {
                Map.Entry<Object, byte[]> e = it.next();
                curKey = (byte[]) e.getKey();
                curVal = e.getValue();
            } else {
                curKey = null;
                curVal = null;
            }
        }
    }

    private final class SstCursor implements RunCursor {
        private final SstTable sst;
        private final byte[] keyScratchBuf;
        private final byte[] pageCopy; // decoupled copy of current block so BufferPool never holds open pins!
        private int nextBlockPid;
        private int slotCount;
        private int slotIdx;
        private int curKeyLen;
        private boolean curTombstone;
        private int curValOff;
        private int curValLen;
        private boolean valid;

        SstCursor(SstTable sst, byte[] startKey, boolean strictGreater, int poolSlot) {
            this.sst = sst;
            this.keyScratchBuf = borrowCursorKeyBuf(poolSlot);
            this.pageCopy = borrowCursorPageBuf(poolSlot);
            seek(startKey, strictGreater);
        }

        private void seek(byte[] startKey, boolean strictGreater) {
            if (startKey == null) {
                loadBlock(sst.firstDataPageId());
                if (slotCount > 0) {
                    slotIdx = 0;
                    decodeCurrentSlot();
                    valid = true;
                } else {
                    valid = false;
                }
                return;
            }
            int cmpMax = Arrays.compareUnsigned(startKey, sst.maxKey);
            if (strictGreater ? (cmpMax >= 0) : (cmpMax > 0)) {
                valid = false;
                return;
            }
            int blockIdx = sst.index.locateBlockIndex(startKey, 0, startKey.length);
            if (blockIdx < 0) {
                blockIdx = 0;
            }
            loadBlock(sst.index.blockPageId(blockIdx));
            int pos = SstDataPage.binarySearch(
                    pageCopy, startKey, 0, startKey.length, sst.suffixEncoder, hopeScratch);
            int idx;
            if (pos == SstDataPage.ABSENT_UNENCODABLE) {
                idx = SstDataPage.findLowerBoundRaw(
                        pageCopy, startKey, strictGreater, sst.suffixEncoder, decodeScratch);
            } else if (pos >= 0) {
                idx = strictGreater ? (pos + 1) : pos;
            } else {
                idx = -(pos + 1);
            }
            while (idx >= slotCount) {
                if (nextBlockPid == SlottedPage.NO_PAGE) {
                    valid = false;
                    return;
                }
                loadBlock(nextBlockPid);
                idx = 0;
            }
            slotIdx = idx;
            decodeCurrentSlot();
            valid = true;
        }

        private void loadBlock(int pid) {
            int frame = pool.pin(pid);
            try {
                System.arraycopy(pool.frameData(frame), 0, pageCopy, 0, pageSize);
            } finally {
                pool.unpin(frame);
            }
            this.slotCount = SstDataPage.slotCount(pageCopy);
            this.nextBlockPid = SstDataPage.nextDataPage(pageCopy);
        }

        private void decodeCurrentSlot() {
            this.curKeyLen = SstDataPage.decodeFullKeyInto(
                    pageCopy, slotIdx, sst.suffixEncoder, keyScratchBuf);
            this.curTombstone = SstDataPage.isTombstone(pageCopy, slotIdx);
            if (!curTombstone) {
                this.curValOff = SstDataPage.valueOffset(pageCopy, slotIdx);
                this.curValLen = SstDataPage.valueLength(pageCopy, slotIdx);
            } else {
                this.curValOff = 0;
                this.curValLen = 0;
            }
        }

        @Override
        public boolean valid() {
            return valid;
        }

        @Override
        public byte[] keyBuf() {
            return keyScratchBuf;
        }

        @Override
        public int keyLength() {
            return curKeyLen;
        }

        @Override
        public boolean isTombstone() {
            return curTombstone;
        }

        @Override
        public byte[] copyKey() {
            return Arrays.copyOf(keyScratchBuf, curKeyLen);
        }

        @Override
        public byte[] copyValue() {
            return curTombstone ? null : Arrays.copyOfRange(pageCopy, curValOff, curValOff + curValLen);
        }

        @Override
        public void emitTo(SliceEntryConsumer consumer) {
            consumer.accept(keyScratchBuf, 0, curKeyLen, pageCopy, curValOff, curValLen);
        }

        @Override
        public void advance() {
            if (!valid) {
                return;
            }
            slotIdx++;
            while (slotIdx >= slotCount) {
                if (nextBlockPid == SlottedPage.NO_PAGE) {
                    valid = false;
                    return;
                }
                loadBlock(nextBlockPid);
                slotIdx = 0;
            }
            decodeCurrentSlot();
        }
    }

    /* ===================== Page Allocation & Free List ===================== */

    private int allocatePage() {
        if (freeListHead != SlottedPage.NO_PAGE) {
            int pid = freeListHead;
            int frame = pool.pin(pid);
            try {
                byte[] page = pool.frameData(frame);
                freeListHead = SlottedPage.getInt(page, 4);
                freePageCount--;
                Arrays.fill(page, (byte) 0);
                pool.markDirty(frame);
            } finally {
                pool.unpin(frame);
            }
            return pid;
        }
        int frame = pool.allocateNewPage();
        int pid = pool.pageId(frame);
        pool.unpin(frame);
        totalPages++;
        return pid;
    }

    private void freePage(int pid) {
        int frame = pool.pin(pid);
        try {
            byte[] page = pool.frameData(frame);
            Arrays.fill(page, (byte) 0);
            SlottedPage.putUnsignedShort(page, 0, SlottedPage.TYPE_FREE);
            SlottedPage.putInt(page, 4, freeListHead);
            pool.markDirty(frame);
        } finally {
            pool.unpin(frame);
        }
        freeListHead = pid;
        freePageCount++;
    }

    private void freeSst(SstTable sst) {
        for (int pid : sst.index.blockPageIds()) {
            freePage(pid);
        }
        for (int pid : sst.metaBlobPageIds) {
            freePage(pid);
        }
    }

    /* ===================== Lifecycle & Invariants ===================== */

    @Override
    public long entryCount() {
        ensureOpen();
        return liveEntryCount;
    }

    @Override
    public void clear() {
        ensureOpen();
        memTable.clear();
        memTableBytes = 0;
        l0Runs.clear();
        l1Run = null;
        lMaxRun = null;
        pool.resetAndTruncate(1);
        this.totalPages = 1;
        this.freeListHead = SlottedPage.NO_PAGE;
        this.freePageCount = 0;
        this.liveEntryCount = 0L;
        writeManifestPage();
    }

    @Override
    public void flush() {
        ensureOpen();
        if (!memTable.isEmpty()) {
            flushMemTable();
        } else {
            writeManifestPage();
        }
        pool.flushAll();
    }

    @Override
    public void sync() {
        ensureOpen();
        if (!memTable.isEmpty()) {
            flushMemTable();
        } else {
            writeManifestPage();
        }
        pool.sync();
    }

    @Override
    public void close() {
        if (!closed) {
            try {
                if (!memTable.isEmpty()) {
                    flushMemTable();
                } else {
                    writeManifestPage();
                }
            } finally {
                closed = true;
                pool.close();
            }
        }
    }

    @Override
    public long pageCount() {
        return totalPages;
    }

    @Override
    public long diskSizeBytes() {
        return (long) totalPages * pageSize;
    }

    private void ensureOpen() {
        if (closed) {
            throw new IllegalStateException("LsmEngine is closed");
        }
    }

    /**
     * Verifies structural integrity of the entire LSM-Tree:
     * zero leaked pins, exact page conservation across Manifest + SSTables + Free List,
     * strict sortedness inside every SSTable block and across block fences, and exact live entry count.
     */
    public void verifyInvariants() {
        ensureOpen();
        if (pool.pinnedFrameCount() != 0) {
            throw new IllegalStateException("Pinned frames leaked: " + pool.pinnedFrameCount());
        }
        if (totalPages != pool.storePageCount()) {
            throw new IllegalStateException(
                    "totalPages mismatch: manifest=" + totalPages + ", store=" + pool.storePageCount());
        }
        boolean[] visited = new boolean[totalPages];
        visited[MANIFEST_PAGE_ID] = true;
        int visitedCount = 1;

        // Verify all SSTables
        List<SstTable> allSsts = new ArrayList<>(l0Runs.size() + 2);
        allSsts.addAll(l0Runs);
        if (l1Run != null) {
            allSsts.add(l1Run);
        }
        if (lMaxRun != null) {
            allSsts.add(lMaxRun);
        }

        for (SstTable sst : allSsts) {
            for (int pid : sst.metaBlobPageIds) {
                markVisited(visited, pid, "SST meta blob");
                visitedCount++;
            }
            int[] dataPids = sst.index.blockPageIds();
            byte[] prevKey = null;
            int totalEntries = 0;
            for (int b = 0; b < dataPids.length; b++) {
                int pid = dataPids[b];
                markVisited(visited, pid, "SST data block");
                visitedCount++;

                int frame = pool.pin(pid);
                try {
                    byte[] page = pool.frameData(frame);
                    if (SstDataPage.pageType(page) != SstDataPage.TYPE_SST_DATA) {
                        throw new IllegalStateException("Bad SST data pageType on page " + pid);
                    }
                    int expectedNext = (b + 1 < dataPids.length) ? dataPids[b + 1] : SlottedPage.NO_PAGE;
                    if (SstDataPage.nextDataPage(page) != expectedNext) {
                        throw new IllegalStateException("Broken nextDataPage link on page " + pid);
                    }
                    int n = SstDataPage.slotCount(page);
                    if (n <= 0) {
                        throw new IllegalStateException("Empty SST data block on page " + pid);
                    }
                    for (int i = 0; i < n; i++) {
                        byte[] k = SstDataPage.readFullKey(page, i, sst.suffixEncoder, decodeScratch);
                        if (prevKey != null && Arrays.compareUnsigned(prevKey, k) >= 0) {
                            throw new IllegalStateException("Keys out of strict order in SST " + sst.id);
                        }
                        prevKey = k;
                        totalEntries++;
                    }
                } finally {
                    pool.unpin(frame);
                }
            }
            if (totalEntries != sst.entryCount) {
                throw new IllegalStateException(
                        "SST " + sst.id + " entryCount mismatch: " + totalEntries + " vs " + sst.entryCount);
            }
        }

        // Verify bottom archive contains zero tombstones
        if (lMaxRun != null && lMaxRun.tombstoneCount != 0) {
            throw new IllegalStateException("Archive L_max contains tombstones: " + lMaxRun.tombstoneCount);
        }

        // Verify free list
        int freeVisited = 0;
        int curFree = freeListHead;
        while (curFree != SlottedPage.NO_PAGE) {
            markVisited(visited, curFree, "free page");
            visitedCount++;
            freeVisited++;
            int frame = pool.pin(curFree);
            try {
                byte[] page = pool.frameData(frame);
                if (SlottedPage.getUnsignedShort(page, 0) != SlottedPage.TYPE_FREE) {
                    throw new IllegalStateException("Non-FREE page on free list: " + curFree);
                }
                curFree = SlottedPage.getInt(page, 4);
            } finally {
                pool.unpin(frame);
            }
        }
        if (freeVisited != freePageCount) {
            throw new IllegalStateException(
                    "freePageCount mismatch: walked=" + freeVisited + ", header=" + freePageCount);
        }
        if (visitedCount != totalPages) {
            throw new IllegalStateException(
                    "Page conservation violated: visited=" + visitedCount + ", totalPages=" + totalPages);
        }

        // Verify live entry count via full merged scan
        long[] scanned = {0L};
        scanRangeDecoded(null, null, (kBuf, kOff, kLen, vBuf, vOff, vLen) -> scanned[0]++);
        if (scanned[0] != liveEntryCount) {
            throw new IllegalStateException(
                    "liveEntryCount mismatch: scanned=" + scanned[0] + ", tracked=" + liveEntryCount);
        }
    }

    private static void markVisited(boolean[] visited, int pid, String role) {
        if (pid < 0 || pid >= visited.length) {
            throw new IllegalStateException("Out-of-range " + role + " pageId: " + pid);
        }
        if (visited[pid]) {
            throw new IllegalStateException("Page double-referenced (" + role + "): " + pid);
        }
        visited[pid] = true;
    }
}

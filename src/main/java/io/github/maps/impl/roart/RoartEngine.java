package io.github.maps.impl.roart;

import io.github.maps.disk.BufferPool;
import io.github.maps.disk.OrderedByteStore;
import io.github.maps.disk.PageStore;
import io.github.maps.disk.SlottedPage;
import io.github.maps.impl.bptree.BPlusTreeEngine;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.nio.file.Path;
import java.util.Arrays;
import java.util.BitSet;
import java.util.Objects;
import java.util.function.BiConsumer;
import java.util.zip.CRC32;

/**
 * Faithful On-Disk ROART (Range-query Optimized Adaptive Radix Tree — Ma et al., USENIX ATC 2021)
 * built on the shared {@link PageStore} + {@link BufferPool} layer.
 *
 * <h3>On-Disk Representation</h3>
 * <ul>
 *   <li><b>Page 0 (Meta Page)</b>: magic {@code "ROA1"}, version, {@code pageSize}, {@code rootRef},
 *       {@code entryCount}, {@code freeListHead}, {@code freePageCount}, {@code totalPages},
 *       {@code activeSmallSlabPage}, {@code activeLargeSlabPage}, and CRC32 checksum.</li>
 *   <li><b>Tagged 64-bit {@code NodeRef}</b>:
 *       {@code [tag:8][unused:8][pageId:32][slotId:16]}.
 *       {@code TAG_SINGLE_LEAF (1)} and {@code TAG_INTERNAL (3)} live in 4 KiB
 *       {@link RoartSlabPage}s with stable slot IDs; {@code TAG_LEAF_ARRAY (2)} owns a dedicated
 *       4 KiB {@link RoartLeafArrayPage} (up to 64 unsorted SWAR-fingerprinted entries).</li>
 *   <li><b>Internal Nodes</b>: path-compressed {@code Node4 / Node16 / Node48 / Node256} storing
 *       exact full compressed prefix bytes (zero extra disk reads on prefix mismatch!) and an
 *       optional {@code prefixLeafRef} for keys that are prefixes of longer keys.</li>
 * </ul>
 */
public final class RoartEngine implements OrderedByteStore {

    private static final int MAGIC = 0x524F4131; // "ROA1"
    private static final int FORMAT_VERSION = 1;
    private static final int META_PAGE_ID = 0;

    // Meta page offsets
    private static final int META_OFF_MAGIC = 0;
    private static final int META_OFF_VERSION = 4;
    private static final int META_OFF_PAGE_SIZE = 8;
    private static final int META_OFF_ROOT_REF = 12;
    private static final int META_OFF_ENTRY_COUNT = 20;
    private static final int META_OFF_FREE_HEAD = 28;
    private static final int META_OFF_FREE_COUNT = 32;
    private static final int META_OFF_TOTAL_PAGES = 36;
    private static final int META_OFF_SMALL_SLAB = 40;
    private static final int META_OFF_LARGE_SLAB = 44;
    private static final int META_OFF_CRC32 = 48;

    // 64-bit tagged NodeRef encoding
    static final long NO_REF = 0L;
    private static final int TAG_SINGLE_LEAF = 1;
    private static final int TAG_LEAF_ARRAY = 2;
    private static final int TAG_INTERNAL = 3;

    // Internal node kinds
    private static final byte KIND_NODE4 = 1;
    private static final byte KIND_NODE16 = 2;
    private static final byte KIND_NODE48 = 3;
    private static final byte KIND_NODE256 = 4;

    private static final int INTERNAL_HEADER_SIZE = 16;
    private static final int LARGE_SLAB_THRESHOLD = 400;
    private static final int MAX_KEY_LENGTH = 512;
    private static final int MAX_PATH_DEPTH = MAX_KEY_LENGTH + 4;

    private static final VarHandle LONG_BE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.BIG_ENDIAN);

    private final BufferPool pool;
    private final int pageSize;
    private final int maxKeyLength;
    private final int maxLeafRecordLength;

    // Reusable single-thread buffers
    private final byte[] scratch;
    private final long[] pathRefs = new long[MAX_PATH_DEPTH];
    private final int[] pathBytes = new int[MAX_PATH_DEPTH]; // -1 means prefixLeafRef slot
    private final int[] scanSlotsBuf = new int[RoartLeafArrayPage.MAX_ENTRIES];

    // Persistent metadata
    private long rootRef;
    private long entryCount;
    private int freeListHead;
    private int freePageCount;
    private int totalPages;
    private int activeSmallSlabPage;
    private int activeLargeSlabPage;
    private boolean metaDirty;
    private boolean closed;

    public static RoartEngine open(Path file, RoartConfig config) {
        Objects.requireNonNull(file, "file");
        Objects.requireNonNull(config, "config");
        PageStore store = PageStore.open(file, config.storageMode(), config.pageSize());
        return new RoartEngine(new BufferPool(store, config.bufferPoolPages()));
    }

    public static RoartEngine open(PageStore store, int bufferPoolPages) {
        Objects.requireNonNull(store, "store");
        return new RoartEngine(new BufferPool(store, bufferPoolPages));
    }

    public RoartEngine(BufferPool pool) {
        this.pool = Objects.requireNonNull(pool, "pool");
        this.pageSize = pool.pageSize();
        if (pageSize < 4096) {
            throw new IllegalArgumentException("ROART requires pageSize >= 4096, got " + pageSize);
        }
        this.maxKeyLength = MAX_KEY_LENGTH;
        // Ensures 2 max-sized records always fit in one LeafArray page (for SingleLeaf -> LeafArray promotion)
        this.maxLeafRecordLength = (pageSize - RoartLeafArrayPage.PAYLOAD_MIN_OFFSET) / 2;
        this.scratch = new byte[pageSize];

        if (pool.storePageCount() == 0) {
            initNewStore();
        } else {
            loadMetaPage();
        }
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

    public int maxLeafRecordLength() {
        return maxLeafRecordLength;
    }

    public int freePageCount() {
        return freePageCount;
    }

    @Override
    public long entryCount() {
        return entryCount;
    }

    @Override
    public long pageCount() {
        return totalPages;
    }

    @Override
    public long diskSizeBytes() {
        return (long) totalPages * pageSize;
    }

    // -------------------------------------------------------------------------
    // NodeRef Tag Helpers
    // -------------------------------------------------------------------------

    private static long makeRef(int tag, int pageId, int slotId) {
        return (((long) tag) << 56) | ((pageId & 0xFFFF_FFFFL) << 16) | (slotId & 0xFFFFL);
    }

    private static int refTag(long ref) {
        return (int) (ref >>> 56);
    }

    private static int refPageId(long ref) {
        return (int) (ref >>> 16);
    }

    private static int refSlotId(long ref) {
        return (int) (ref & 0xFFFFL);
    }

    // -------------------------------------------------------------------------
    // Meta Page Persistence
    // -------------------------------------------------------------------------

    private void initNewStore() {
        int metaFrame = pool.allocateNewPage();
        int pid = pool.pageId(metaFrame);
        if (pid != META_PAGE_ID) {
            pool.unpin(metaFrame);
            throw new IllegalStateException("Expected meta page id 0, got " + pid);
        }
        this.rootRef = NO_REF;
        this.entryCount = 0L;
        this.freeListHead = SlottedPage.NO_PAGE;
        this.freePageCount = 0;
        this.totalPages = 1;
        this.activeSmallSlabPage = SlottedPage.NO_PAGE;
        this.activeLargeSlabPage = SlottedPage.NO_PAGE;
        writeMetaToBuffer(pool.frameData(metaFrame));
        pool.unpinDirty(metaFrame);
        this.metaDirty = false;
    }

    private void loadMetaPage() {
        int metaFrame = pool.pin(META_PAGE_ID);
        try {
            byte[] buf = pool.frameData(metaFrame);
            int magic = SlottedPage.getInt(buf, META_OFF_MAGIC);
            if (magic != MAGIC) {
                throw new IllegalStateException(
                        String.format("Invalid ROART file magic: 0x%08x (expected 0x%08x)", magic, MAGIC));
            }
            int version = SlottedPage.getInt(buf, META_OFF_VERSION);
            if (version != FORMAT_VERSION) {
                throw new IllegalStateException("Unsupported ROART format version: " + version);
            }
            int storedPageSize = SlottedPage.getInt(buf, META_OFF_PAGE_SIZE);
            if (storedPageSize != pageSize) {
                throw new IllegalStateException(
                        "Page size mismatch: file has " + storedPageSize + ", configured " + pageSize);
            }
            int expectedCrc = SlottedPage.getInt(buf, META_OFF_CRC32);
            int actualCrc = computeMetaCrc(buf);
            if (expectedCrc != actualCrc) {
                throw new IllegalStateException(
                        String.format("ROART meta page checksum mismatch: stored 0x%08x != computed 0x%08x",
                                expectedCrc, actualCrc));
            }
            this.rootRef = (long) LONG_BE.get(buf, META_OFF_ROOT_REF);
            this.entryCount = (long) LONG_BE.get(buf, META_OFF_ENTRY_COUNT);
            this.freeListHead = SlottedPage.getInt(buf, META_OFF_FREE_HEAD);
            this.freePageCount = SlottedPage.getInt(buf, META_OFF_FREE_COUNT);
            this.totalPages = SlottedPage.getInt(buf, META_OFF_TOTAL_PAGES);
            this.activeSmallSlabPage = SlottedPage.getInt(buf, META_OFF_SMALL_SLAB);
            this.activeLargeSlabPage = SlottedPage.getInt(buf, META_OFF_LARGE_SLAB);
            if (this.totalPages > pool.storePageCount()) {
                throw new IllegalStateException(
                        "Truncated ROART file: meta totalPages=" + totalPages
                                + " > store pageCount=" + pool.storePageCount());
            }
            this.metaDirty = false;
        } finally {
            pool.unpin(metaFrame);
        }
    }

    private void persistMetaIfDirty() {
        if (!metaDirty) {
            return;
        }
        int metaFrame = pool.pin(META_PAGE_ID);
        try {
            writeMetaToBuffer(pool.frameData(metaFrame));
            pool.markDirty(metaFrame);
            metaDirty = false;
        } finally {
            pool.unpin(metaFrame);
        }
    }

    private void writeMetaToBuffer(byte[] buf) {
        Arrays.fill(buf, (byte) 0);
        SlottedPage.putInt(buf, META_OFF_MAGIC, MAGIC);
        SlottedPage.putInt(buf, META_OFF_VERSION, FORMAT_VERSION);
        SlottedPage.putInt(buf, META_OFF_PAGE_SIZE, pageSize);
        LONG_BE.set(buf, META_OFF_ROOT_REF, rootRef);
        LONG_BE.set(buf, META_OFF_ENTRY_COUNT, entryCount);
        SlottedPage.putInt(buf, META_OFF_FREE_HEAD, freeListHead);
        SlottedPage.putInt(buf, META_OFF_FREE_COUNT, freePageCount);
        SlottedPage.putInt(buf, META_OFF_TOTAL_PAGES, totalPages);
        SlottedPage.putInt(buf, META_OFF_SMALL_SLAB, activeSmallSlabPage);
        SlottedPage.putInt(buf, META_OFF_LARGE_SLAB, activeLargeSlabPage);
        SlottedPage.putInt(buf, META_OFF_CRC32, computeMetaCrc(buf));
    }

    private static int computeMetaCrc(byte[] buf) {
        CRC32 crc = new CRC32();
        crc.update(buf, 0, META_OFF_CRC32);
        return (int) crc.getValue();
    }

    // -------------------------------------------------------------------------
    // Page & Slab Allocation / Reclamation
    // -------------------------------------------------------------------------

    private int allocRawPageFrame() {
        int frame;
        if (freeListHead != SlottedPage.NO_PAGE) {
            int reusedId = freeListHead;
            frame = pool.pin(reusedId);
            freeListHead = SlottedPage.rightSibling(pool.frameData(frame));
            freePageCount--;
            pool.markDirty(frame);
        } else {
            frame = pool.allocateNewPage();
            totalPages++;
        }
        metaDirty = true;
        return frame;
    }

    private void freeRawPage(int pageId) {
        int frame = pool.pin(pageId);
        try {
            byte[] page = pool.frameData(frame);
            SlottedPage.init(page, SlottedPage.TYPE_FREE);
            SlottedPage.setRightSibling(page, freeListHead);
            freeListHead = pageId;
            freePageCount++;
            metaDirty = true;
            pool.markDirty(frame);
        } finally {
            pool.unpin(frame);
        }
    }

    private long allocLeafArrayPage() {
        int frame = allocRawPageFrame();
        int pid = pool.pageId(frame);
        RoartLeafArrayPage.init(pool.frameData(frame));
        pool.unpinDirty(frame);
        return makeRef(TAG_LEAF_ARRAY, pid, 0);
    }

    private long allocSlabObject(int tag, byte[] recordBytes) {
        int recLen = recordBytes.length;
        boolean large = recLen >= LARGE_SLAB_THRESHOLD;
        int activePage = large ? activeLargeSlabPage : activeSmallSlabPage;

        if (activePage != SlottedPage.NO_PAGE) {
            int frame = pool.pin(activePage);
            byte[] page = pool.frameData(frame);
            int slotId = RoartSlabPage.allocate(page, recLen, scratch);
            if (slotId >= 0) {
                int off = RoartSlabPage.slotOffset(page, slotId);
                System.arraycopy(recordBytes, 0, page, off, recLen);
                pool.unpinDirty(frame);
                return makeRef(tag, activePage, slotId);
            }
            pool.unpin(frame);
        }

        // Allocate fresh slab page
        int newFrame = allocRawPageFrame();
        int newPageId = pool.pageId(newFrame);
        byte[] page = pool.frameData(newFrame);
        RoartSlabPage.init(page);
        int slotId = RoartSlabPage.allocate(page, recLen, scratch);
        if (slotId < 0) {
            pool.unpinDirty(newFrame);
            throw new IllegalStateException("Record length " + recLen + " exceeds slab page capacity");
        }
        int off = RoartSlabPage.slotOffset(page, slotId);
        System.arraycopy(recordBytes, 0, page, off, recLen);
        pool.unpinDirty(newFrame);

        if (large) {
            activeLargeSlabPage = newPageId;
        } else {
            activeSmallSlabPage = newPageId;
        }
        metaDirty = true;
        return makeRef(tag, newPageId, slotId);
    }

    /**
     * Updates an existing slab object in-place if it fits on the same page; otherwise reallocates
     * in a new slab page and frees the old slot. Returns the (possibly updated) {@code NodeRef}.
     */
    private long updateOrReallocSlabObject(long oldRef, byte[] newRecordBytes) {
        int tag = refTag(oldRef);
        int pid = refPageId(oldRef);
        int slotId = refSlotId(oldRef);
        int frame = pool.pin(pid);
        byte[] page = pool.frameData(frame);
        int off = RoartSlabPage.updateInPlace(page, slotId, newRecordBytes.length, scratch);
        if (off >= 0) {
            System.arraycopy(newRecordBytes, 0, page, off, newRecordBytes.length);
            pool.unpinDirty(frame);
            return oldRef;
        }
        pool.unpin(frame);
        long newRef = allocSlabObject(tag, newRecordBytes);
        freeSlabObject(oldRef);
        return newRef;
    }

    private void freeSlabObject(long ref) {
        int pid = refPageId(ref);
        int slotId = refSlotId(ref);
        int frame = pool.pin(pid);
        int remaining = RoartSlabPage.freeSlot(pool.frameData(frame), slotId);
        pool.unpinDirty(frame);
        if (remaining == 0) {
            if (pid == activeSmallSlabPage) {
                activeSmallSlabPage = SlottedPage.NO_PAGE;
                metaDirty = true;
            }
            if (pid == activeLargeSlabPage) {
                activeLargeSlabPage = SlottedPage.NO_PAGE;
                metaDirty = true;
            }
            freeRawPage(pid);
        }
    }

    private long allocSingleLeaf(byte[] key, byte[] value) {
        byte[] rec = encodeSingleLeaf(key, value);
        return allocSlabObject(TAG_SINGLE_LEAF, rec);
    }

    private static byte[] encodeSingleLeaf(byte[] key, byte[] value) {
        byte[] rec = new byte[2 + key.length + value.length];
        SlottedPage.putUnsignedShort(rec, 0, key.length);
        System.arraycopy(key, 0, rec, 2, key.length);
        System.arraycopy(value, 0, rec, 2 + key.length, value.length);
        return rec;
    }

    private byte[][] readSingleLeaf(long ref) {
        int frame = pool.pin(refPageId(ref));
        try {
            byte[] page = pool.frameData(frame);
            int slotId = refSlotId(ref);
            int off = RoartSlabPage.slotOffset(page, slotId);
            int len = RoartSlabPage.slotLength(page, slotId);
            int kLen = SlottedPage.getUnsignedShort(page, off);
            byte[] k = Arrays.copyOfRange(page, off + 2, off + 2 + kLen);
            byte[] v = Arrays.copyOfRange(page, off + 2 + kLen, off + len);
            return new byte[][]{k, v};
        } finally {
            pool.unpin(frame);
        }
    }

    // -------------------------------------------------------------------------
    // Point Lookup & Zero-Copy Decode
    // -------------------------------------------------------------------------

    @Override
    public byte[] getBytes(byte[] key) {
        ensureOpen();
        Objects.requireNonNull(key, "key");
        return getBytes(key, 0, key.length);
    }

    public byte[] getBytes(byte[] key, int keyOff, int keyLen) {
        return getDecoded(key, keyOff, keyLen, (buf, off, len) -> Arrays.copyOfRange(buf, off, off + len));
    }

    @Override
    public boolean containsKeyBytes(byte[] key) {
        ensureOpen();
        Objects.requireNonNull(key, "key");
        return containsKeyBytes(key, 0, key.length);
    }

    public boolean containsKeyBytes(byte[] key, int keyOff, int keyLen) {
        return getDecoded(key, keyOff, keyLen, (buf, off, len) -> Boolean.TRUE) != null;
    }

    /** Zero-copy lookup invoking {@code decoder} directly on the pinned leaf page buffer. */
    public <R> R getDecoded(byte[] key, int keyOff, int keyLen, BPlusTreeEngine.SliceDecoder<R> decoder) {
        ensureOpen();
        Objects.requireNonNull(key, "key");
        long curRef = rootRef;
        int depth = 0;

        while (curRef != NO_REF) {
            int tag = refTag(curRef);
            if (tag == TAG_SINGLE_LEAF) {
                int frame = pool.pin(refPageId(curRef));
                try {
                    byte[] page = pool.frameData(frame);
                    int slotId = refSlotId(curRef);
                    int off = RoartSlabPage.slotOffset(page, slotId);
                    int len = RoartSlabPage.slotLength(page, slotId);
                    int kLen = SlottedPage.getUnsignedShort(page, off);
                    if (kLen == keyLen && Arrays.equals(page, off + 2, off + 2 + kLen, key, keyOff, keyOff + keyLen)) {
                        return decoder.decode(page, off + 2 + kLen, len - 2 - kLen);
                    }
                    return null;
                } finally {
                    pool.unpin(frame);
                }
            }
            if (tag == TAG_LEAF_ARRAY) {
                int frame = pool.pin(refPageId(curRef));
                try {
                    byte[] page = pool.frameData(frame);
                    int slot = RoartLeafArrayPage.findSlot(page, key, keyOff, keyLen);
                    if (slot < 0) {
                        return null;
                    }
                    int off = RoartLeafArrayPage.slotOffset(page, slot);
                    int len = RoartLeafArrayPage.slotLength(page, slot);
                    int kLen = SlottedPage.getUnsignedShort(page, off);
                    return decoder.decode(page, off + 2 + kLen, len - 2 - kLen);
                } finally {
                    pool.unpin(frame);
                }
            }

            // TAG_INTERNAL
            int frame = pool.pin(refPageId(curRef));
            long nextRef;
            try {
                byte[] page = pool.frameData(frame);
                int off = RoartSlabPage.slotOffset(page, refSlotId(curRef));
                int pLen = SlottedPage.getUnsignedShort(page, off + 4);
                if (keyLen - depth < pLen) {
                    return null;
                }
                if (pLen > 0 && !Arrays.equals(page, off + INTERNAL_HEADER_SIZE, off + INTERNAL_HEADER_SIZE + pLen,
                        key, keyOff + depth, keyOff + depth + pLen)) {
                    return null;
                }
                depth += pLen;
                if (depth == keyLen) {
                    nextRef = (long) LONG_BE.get(page, off + 8);
                } else {
                    int b = key[keyOff + depth] & 0xFF;
                    nextRef = lookupInternalChild(page, off, pLen, b);
                    depth++;
                }
            } finally {
                pool.unpin(frame);
            }
            curRef = nextRef;
        }
        return null;
    }

    // -------------------------------------------------------------------------
    // Insert, Update, Split & Promotion
    // -------------------------------------------------------------------------

    @Override
    public byte[] putBytes(byte[] key, byte[] value) {
        ensureOpen();
        validateEntrySizes(key, value);

        if (rootRef == NO_REF) {
            long laRef = allocLeafArrayPage();
            int frame = pool.pin(refPageId(laRef));
            boolean ok = RoartLeafArrayPage.insert(pool.frameData(frame), key, value, scratch);
            pool.unpinDirty(frame);
            if (!ok) {
                throw new IllegalStateException("Failed to insert into empty LeafArray");
            }
            rootRef = laRef;
            entryCount = 1L;
            metaDirty = true;
            return null;
        }

        long curRef = rootRef;
        int depth = 0;
        int pathLen = 0;

        while (true) {
            int tag = refTag(curRef);

            if (tag == TAG_SINGLE_LEAF) {
                byte[][] existing = readSingleLeaf(curRef);
                if (Arrays.equals(existing[0], key)) {
                    long updated = updateOrReallocSlabObject(curRef, encodeSingleLeaf(key, value));
                    if (updated != curRef) {
                        replaceChildAlongPath(pathLen, updated);
                    }
                    return existing[1];
                }
                // ROART optimization: promote SingleLeaf + new key -> 2-entry LeafArray
                long laRef = allocLeafArrayPage();
                int frame = pool.pin(refPageId(laRef));
                byte[] laPage = pool.frameData(frame);
                boolean ok1 = RoartLeafArrayPage.insert(laPage, existing[0], existing[1], scratch);
                boolean ok2 = ok1 && RoartLeafArrayPage.insert(laPage, key, value, scratch);
                pool.unpinDirty(frame);
                if (!ok2) {
                    freeRawPage(refPageId(laRef));
                    throw new IllegalStateException("Two valid entries failed to fit in LeafArray");
                }
                freeSlabObject(curRef);
                replaceChildAlongPath(pathLen, laRef);
                entryCount++;
                metaDirty = true;
                return null;
            }

            if (tag == TAG_LEAF_ARRAY) {
                int laPid = refPageId(curRef);
                int frame = pool.pin(laPid);
                byte[] laPage = pool.frameData(frame);
                int existingSlot = RoartLeafArrayPage.findSlot(laPage, key, 0, key.length);
                if (existingSlot >= 0) {
                    byte[] oldVal = RoartLeafArrayPage.readValue(laPage, existingSlot);
                    if (RoartLeafArrayPage.update(laPage, existingSlot, key, value, scratch)) {
                        pool.unpinDirty(frame);
                        return oldVal;
                    }
                    // Grown value overflowed LeafArray -> extract all entries (with replacement), free page, split
                    int cnt = RoartLeafArrayPage.count(laPage);
                    byte[][] keys = new byte[cnt][];
                    byte[][] vals = new byte[cnt][];
                    long bm = RoartLeafArrayPage.bitmap(laPage);
                    int idx = 0;
                    while (bm != 0L) {
                        int s = Long.numberOfTrailingZeros(bm);
                        bm &= (bm - 1L);
                        keys[idx] = RoartLeafArrayPage.readKey(laPage, s);
                        vals[idx] = (s == existingSlot) ? value : RoartLeafArrayPage.readValue(laPage, s);
                        idx++;
                    }
                    pool.unpin(frame);
                    freeRawPage(laPid);
                    long splitRef = buildSubtreeFromEntries(keys, vals, cnt, depth);
                    replaceChildAlongPath(pathLen, splitRef);
                    return oldVal;
                }

                // New key into LeafArray
                if (RoartLeafArrayPage.insert(laPage, key, value, scratch)) {
                    pool.unpinDirty(frame);
                    entryCount++;
                    metaDirty = true;
                    return null;
                }

                // LeafArray full -> ROART Split-to-Internal
                int cnt = RoartLeafArrayPage.count(laPage);
                byte[][] keys = new byte[cnt + 1][];
                byte[][] vals = new byte[cnt + 1][];
                long bm = RoartLeafArrayPage.bitmap(laPage);
                int idx = 0;
                while (bm != 0L) {
                    int s = Long.numberOfTrailingZeros(bm);
                    bm &= (bm - 1L);
                    keys[idx] = RoartLeafArrayPage.readKey(laPage, s);
                    vals[idx] = RoartLeafArrayPage.readValue(laPage, s);
                    idx++;
                }
                keys[cnt] = key;
                vals[cnt] = value;
                pool.unpin(frame);
                freeRawPage(laPid);

                long splitRef = buildSubtreeFromEntries(keys, vals, cnt + 1, depth);
                replaceChildAlongPath(pathLen, splitRef);
                entryCount++;
                metaDirty = true;
                return null;
            }

            // TAG_INTERNAL: fast zero-allocation descent when prefix matches and child exists
            int iFrame = pool.pin(refPageId(curRef));
            int pLen;
            int mismatch = 0;
            long childRef = NO_REF;
            int branchByte = -1;
            try {
                byte[] page = pool.frameData(iFrame);
                int off = RoartSlabPage.slotOffset(page, refSlotId(curRef));
                pLen = SlottedPage.getUnsignedShort(page, off + 4);
                int maxCmp = Math.min(pLen, key.length - depth);
                int pBase = off + INTERNAL_HEADER_SIZE;
                while (mismatch < maxCmp && page[pBase + mismatch] == key[depth + mismatch]) {
                    mismatch++;
                }
                if (mismatch == pLen && depth + pLen < key.length) {
                    branchByte = key[depth + pLen] & 0xFF;
                    childRef = lookupInternalChild(page, off, pLen, branchByte);
                }
            } finally {
                pool.unpin(iFrame);
            }

            if (mismatch == pLen && childRef != NO_REF) {
                pathRefs[pathLen] = curRef;
                pathBytes[pathLen] = branchByte;
                pathLen++;
                curRef = childRef;
                depth += pLen + 1;
                continue;
            }

            // Slow path: prefix split, exact-prefix key, or inserting a new child byte
            InternalNode node = readInternalNode(curRef);
            if (mismatch < pLen) {
                // Prefix mismatch -> Prefix Split (matching formal/roart/Roart/Split.lean)
                byte[] commonPfx = Arrays.copyOf(node.prefix, mismatch);
                int oldBranchByte = node.prefix[mismatch] & 0xFF;
                byte[] trimmedOldPfx = Arrays.copyOfRange(node.prefix, mismatch + 1, pLen);

                node.prefix = trimmedOldPfx;
                long updatedOldRef = updateOrReallocSlabObject(curRef, node.encode());

                long newLeafRef = allocSingleLeaf(key, value);
                InternalNode parent = new InternalNode(commonPfx);
                if (depth + mismatch == key.length) {
                    // New key ends exactly at split point
                    parent.prefixLeafRef = newLeafRef;
                    parent.addChild(oldBranchByte, updatedOldRef);
                } else {
                    int newBranchByte = key[depth + mismatch] & 0xFF;
                    parent.addChild(oldBranchByte, updatedOldRef);
                    parent.addChild(newBranchByte, newLeafRef);
                }
                long parentRef = allocSlabObject(TAG_INTERNAL, parent.encode());
                replaceChildAlongPath(pathLen, parentRef);
                entryCount++;
                metaDirty = true;
                return null;
            }

            // Full prefix matched
            depth += pLen;
            if (depth == key.length) {
                if (node.prefixLeafRef == NO_REF) {
                    node.prefixLeafRef = allocSingleLeaf(key, value);
                    long updatedNodeRef = updateOrReallocSlabObject(curRef, node.encode());
                    if (updatedNodeRef != curRef) {
                        replaceChildAlongPath(pathLen, updatedNodeRef);
                    }
                    entryCount++;
                    metaDirty = true;
                    return null;
                }
                byte[][] existing = readSingleLeaf(node.prefixLeafRef);
                long updatedLeaf = updateOrReallocSlabObject(node.prefixLeafRef, encodeSingleLeaf(key, value));
                if (updatedLeaf != node.prefixLeafRef) {
                    node.prefixLeafRef = updatedLeaf;
                    long updatedNodeRef = updateOrReallocSlabObject(curRef, node.encode());
                    if (updatedNodeRef != curRef) {
                        replaceChildAlongPath(pathLen, updatedNodeRef);
                    }
                }
                return existing[1];
            }

            long newLeafRef = allocSingleLeaf(key, value);
            node.addChild(branchByte, newLeafRef);
            long updatedNodeRef = updateOrReallocSlabObject(curRef, node.encode());
            if (updatedNodeRef != curRef) {
                replaceChildAlongPath(pathLen, updatedNodeRef);
            }
            entryCount++;
            metaDirty = true;
            return null;
        }
    }

    /**
     * Builds a ROART subtree from {@code count} pairwise-distinct entries all sharing a common
     * path prefix of length {@code depth}. Used when splitting an overflowing {@code LeafArray}.
     */
    private long buildSubtreeFromEntries(byte[][] keys, byte[][] vals, int count, int depth) {
        if (count == 1) {
            return allocSingleLeaf(keys[0], vals[0]);
        }

        // Compute longest common prefix length >= depth across all count keys
        int lcp = keys[0].length;
        for (int i = 1; i < count; i++) {
            int limit = Math.min(lcp, keys[i].length);
            int m = Arrays.mismatch(keys[0], depth, limit, keys[i], depth, limit);
            if (m < 0) {
                lcp = limit;
            } else {
                lcp = depth + m;
            }
            if (lcp == depth) {
                break;
            }
        }

        byte[] pfx = Arrays.copyOfRange(keys[0], depth, lcp);
        InternalNode internal = new InternalNode(pfx);

        // Count entries per byte bucket [0..255] + optional exact-prefix entry
        int[] bucketCounts = new int[256];
        int exactIdx = -1;
        for (int i = 0; i < count; i++) {
            if (keys[i].length == lcp) {
                exactIdx = i;
            } else {
                bucketCounts[keys[i][lcp] & 0xFF]++;
            }
        }

        if (exactIdx >= 0) {
            internal.prefixLeafRef = allocSingleLeaf(keys[exactIdx], vals[exactIdx]);
        }

        // Populate child buckets in ascending byte order
        for (int b = 0; b < 256; b++) {
            int bc = bucketCounts[b];
            if (bc == 0) {
                continue;
            }
            if (bc == 1) {
                for (int i = 0; i < count; i++) {
                    if (keys[i].length > lcp && (keys[i][lcp] & 0xFF) == b) {
                        internal.addChild(b, allocSingleLeaf(keys[i], vals[i]));
                        break;
                    }
                }
            } else {
                byte[][] bKeys = new byte[bc][];
                byte[][] bVals = new byte[bc][];
                int bi = 0;
                for (int i = 0; i < count; i++) {
                    if (keys[i].length > lcp && (keys[i][lcp] & 0xFF) == b) {
                        bKeys[bi] = keys[i];
                        bVals[bi] = vals[i];
                        bi++;
                    }
                }
                long childRef = tryBuildLeafArrayOrSplit(bKeys, bVals, bc, lcp + 1);
                internal.addChild(b, childRef);
            }
        }

        return allocSlabObject(TAG_INTERNAL, internal.encode());
    }

    private long tryBuildLeafArrayOrSplit(byte[][] keys, byte[][] vals, int count, int depth) {
        if (count <= RoartLeafArrayPage.MAX_ENTRIES) {
            long laRef = allocLeafArrayPage();
            int laPid = refPageId(laRef);
            int frame = pool.pin(laPid);
            byte[] page = pool.frameData(frame);
            boolean allFit = true;
            for (int i = 0; i < count; i++) {
                if (!RoartLeafArrayPage.insert(page, keys[i], vals[i], scratch)) {
                    allFit = false;
                    break;
                }
            }
            if (allFit) {
                pool.unpinDirty(frame);
                return laRef;
            }
            pool.unpin(frame);
            freeRawPage(laPid);
        }
        return buildSubtreeFromEntries(keys, vals, count, depth);
    }

    // -------------------------------------------------------------------------
    // Delete with Demotion, Node Shrinking & Path Collapse
    // -------------------------------------------------------------------------

    @Override
    public byte[] removeBytes(byte[] key) {
        ensureOpen();
        Objects.requireNonNull(key, "key");
        if (rootRef == NO_REF) {
            return null;
        }

        long curRef = rootRef;
        int depth = 0;
        int pathLen = 0;

        while (curRef != NO_REF) {
            int tag = refTag(curRef);

            if (tag == TAG_SINGLE_LEAF) {
                byte[][] existing = readSingleLeaf(curRef);
                if (!Arrays.equals(existing[0], key)) {
                    return null;
                }
                freeSlabObject(curRef);
                entryCount--;
                metaDirty = true;
                removeChildAlongPath(pathLen);
                return existing[1];
            }

            if (tag == TAG_LEAF_ARRAY) {
                int laPid = refPageId(curRef);
                int frame = pool.pin(laPid);
                byte[] laPage = pool.frameData(frame);
                int slot = RoartLeafArrayPage.findSlot(laPage, key, 0, key.length);
                if (slot < 0) {
                    pool.unpin(frame);
                    return null;
                }
                byte[] oldVal = RoartLeafArrayPage.readValue(laPage, slot);
                int remaining = RoartLeafArrayPage.delete(laPage, slot);
                entryCount--;
                metaDirty = true;

                if (remaining == 0) {
                    pool.unpin(frame);
                    freeRawPage(laPid);
                    removeChildAlongPath(pathLen);
                } else if (remaining == 1 && pathLen > 0) {
                    // Demote 1-entry non-root LeafArray back to compact SingleLeaf and reclaim 4 KiB page!
                    int loneSlot = Long.numberOfTrailingZeros(RoartLeafArrayPage.bitmap(laPage));
                    byte[] loneK = RoartLeafArrayPage.readKey(laPage, loneSlot);
                    byte[] loneV = RoartLeafArrayPage.readValue(laPage, loneSlot);
                    pool.unpin(frame);
                    freeRawPage(laPid);
                    long singleRef = allocSingleLeaf(loneK, loneV);
                    replaceChildAlongPath(pathLen, singleRef);
                } else {
                    pool.unpinDirty(frame);
                }
                return oldVal;
            }

            // TAG_INTERNAL: fast zero-allocation descent
            int iFrame = pool.pin(refPageId(curRef));
            int pLen;
            boolean pfxMatch;
            long nextChild = NO_REF;
            int branchByte = -1;
            boolean atExactPrefix = false;
            try {
                byte[] page = pool.frameData(iFrame);
                int off = RoartSlabPage.slotOffset(page, refSlotId(curRef));
                pLen = SlottedPage.getUnsignedShort(page, off + 4);
                pfxMatch = (key.length - depth >= pLen)
                        && (pLen == 0 || Arrays.equals(
                                page, off + INTERNAL_HEADER_SIZE, off + INTERNAL_HEADER_SIZE + pLen,
                                key, depth, depth + pLen));
                if (pfxMatch) {
                    if (depth + pLen == key.length) {
                        atExactPrefix = true;
                    } else {
                        branchByte = key[depth + pLen] & 0xFF;
                        nextChild = lookupInternalChild(page, off, pLen, branchByte);
                    }
                }
            } finally {
                pool.unpin(iFrame);
            }

            if (!pfxMatch) {
                return null;
            }
            depth += pLen;
            if (atExactPrefix) {
                InternalNode node = readInternalNode(curRef);
                if (node.prefixLeafRef == NO_REF) {
                    return null;
                }
                byte[][] existing = readSingleLeaf(node.prefixLeafRef);
                freeSlabObject(node.prefixLeafRef);
                node.prefixLeafRef = NO_REF;
                entryCount--;
                metaDirty = true;
                updateOrCollapseInternal(curRef, node, pathLen);
                return existing[1];
            }
            if (nextChild == NO_REF) {
                return null;
            }
            pathRefs[pathLen] = curRef;
            pathBytes[pathLen] = branchByte;
            pathLen++;
            curRef = nextChild;
            depth++;
        }
        return null;
    }

    /** Updates parent chain after replacing the child at {@code pathLen} with {@code newChildRef}. */
    private void replaceChildAlongPath(int pathLen, long newChildRef) {
        long childRef = newChildRef;
        for (int i = pathLen - 1; i >= 0; i--) {
            long parentRef = pathRefs[i];
            int b = pathBytes[i];
            InternalNode parent = readInternalNode(parentRef);
            parent.setChild(b, childRef);
            long updatedParent = updateOrReallocSlabObject(parentRef, parent.encode());
            if (updatedParent == parentRef) {
                return;
            }
            childRef = updatedParent;
        }
        rootRef = childRef;
        metaDirty = true;
    }

    /** Removes the child at {@code pathLen} from its parent internal node, shrinking/collapsing upward. */
    private void removeChildAlongPath(int pathLen) {
        if (pathLen == 0) {
            rootRef = NO_REF;
            metaDirty = true;
            return;
        }
        long parentRef = pathRefs[pathLen - 1];
        int b = pathBytes[pathLen - 1];
        InternalNode parent = readInternalNode(parentRef);
        parent.removeChild(b);
        updateOrCollapseInternal(parentRef, parent, pathLen - 1);
    }

    private void updateOrCollapseInternal(long nodeRef, InternalNode node, int nodeDepthInPath) {
        if (node.childCount == 0 && node.prefixLeafRef == NO_REF) {
            freeSlabObject(nodeRef);
            removeChildAlongPath(nodeDepthInPath);
            return;
        }
        if (node.childCount == 0 && node.prefixLeafRef != NO_REF) {
            long replacement = node.prefixLeafRef;
            freeSlabObject(nodeRef);
            replaceChildAlongPath(nodeDepthInPath, replacement);
            return;
        }
        if (node.childCount == 1 && node.prefixLeafRef == NO_REF) {
            int onlyByte = node.firstChildByte();
            long onlyChild = node.getChild(onlyByte);
            if (refTag(onlyChild) == TAG_INTERNAL) {
                InternalNode child = readInternalNode(onlyChild);
                int mergedLen = node.prefix.length + 1 + child.prefix.length;
                if (mergedLen <= maxKeyLength) {
                    byte[] mergedPrefix = new byte[mergedLen];
                    System.arraycopy(node.prefix, 0, mergedPrefix, 0, node.prefix.length);
                    mergedPrefix[node.prefix.length] = (byte) onlyByte;
                    System.arraycopy(child.prefix, 0, mergedPrefix, node.prefix.length + 1, child.prefix.length);
                    child.prefix = mergedPrefix;
                    long updatedChild = updateOrReallocSlabObject(onlyChild, child.encode());
                    freeSlabObject(nodeRef);
                    replaceChildAlongPath(nodeDepthInPath, updatedChild);
                    return;
                }
            } else {
                // SingleLeaf or LeafArray stores full keys -> replace internal node directly
                freeSlabObject(nodeRef);
                replaceChildAlongPath(nodeDepthInPath, onlyChild);
                return;
            }
        }
        long updated = updateOrReallocSlabObject(nodeRef, node.encode());
        if (updated != nodeRef) {
            replaceChildAlongPath(nodeDepthInPath, updated);
        }
    }

    // -------------------------------------------------------------------------
    // Ordered Full Scan, Subtree-Pruned Range Scan & Stateless Cursor
    // -------------------------------------------------------------------------

    @Override
    public void forEachBytes(BiConsumer<byte[], byte[]> action) {
        Objects.requireNonNull(action, "action");
        scanRangeBytes(null, null, action);
    }

    @Override
    public void scanRangeBytes(byte[] fromInclusive, byte[] toExclusive, BiConsumer<byte[], byte[]> action) {
        Objects.requireNonNull(action, "action");
        scanRangeSlices(fromInclusive, toExclusive, (page, kOff, kLen, vOff, vLen) ->
                action.accept(
                        Arrays.copyOfRange(page, kOff, kOff + kLen),
                        Arrays.copyOfRange(page, vOff, vOff + vLen)));
    }

    /** Zero-copy ordered range scan over {@code [fromInclusive, toExclusive)} with subtree pruning. */
    public void scanRangeSlices(
            byte[] fromInclusive,
            byte[] toExclusive,
            BPlusTreeEngine.EntrySliceVisitor visitor) {
        ensureOpen();
        Objects.requireNonNull(visitor, "visitor");
        if (rootRef == NO_REF) {
            return;
        }
        if (fromInclusive != null && toExclusive != null
                && Arrays.compareUnsigned(fromInclusive, toExclusive) >= 0) {
            return;
        }
        scanSubtree(rootRef, 0, fromInclusive, toExclusive, fromInclusive != null, toExclusive != null, visitor);
    }

    private void scanSubtree(
            long ref,
            int depth,
            byte[] fromInc,
            byte[] toExc,
            boolean onLo,
            boolean onHi,
            BPlusTreeEngine.EntrySliceVisitor visitor) {
        int tag = refTag(ref);
        if (tag == TAG_SINGLE_LEAF) {
            int frame = pool.pin(refPageId(ref));
            try {
                byte[] page = pool.frameData(frame);
                int slotId = refSlotId(ref);
                int off = RoartSlabPage.slotOffset(page, slotId);
                int len = RoartSlabPage.slotLength(page, slotId);
                int kLen = SlottedPage.getUnsignedShort(page, off);
                if (keyInRange(page, off + 2, kLen, fromInc, toExc)) {
                    visitor.visit(page, off + 2, kLen, off + 2 + kLen, len - 2 - kLen);
                }
            } finally {
                pool.unpin(frame);
            }
            return;
        }

        if (tag == TAG_LEAF_ARRAY) {
            int frame = pool.pin(refPageId(ref));
            try {
                byte[] page = pool.frameData(frame);
                long bm = RoartLeafArrayPage.bitmap(page);
                int matchCount = 0;
                while (bm != 0L) {
                    int s = Long.numberOfTrailingZeros(bm);
                    bm &= (bm - 1L);
                    int off = RoartLeafArrayPage.slotOffset(page, s);
                    int kLen = SlottedPage.getUnsignedShort(page, off);
                    if ((!onLo && !onHi) || keyInRange(page, off + 2, kLen, fromInc, toExc)) {
                        scanSlotsBuf[matchCount++] = s;
                    }
                }
                // Insertion-sort up to 64 matching slot indices in-place (zero byte[] allocation!)
                for (int i = 1; i < matchCount; i++) {
                    int keySlot = scanSlotsBuf[i];
                    int kOff = RoartLeafArrayPage.slotOffset(page, keySlot);
                    int kLen = SlottedPage.getUnsignedShort(page, kOff);
                    int j = i - 1;
                    while (j >= 0) {
                        int prevSlot = scanSlotsBuf[j];
                        int pOff = RoartLeafArrayPage.slotOffset(page, prevSlot);
                        int pLen = SlottedPage.getUnsignedShort(page, pOff);
                        if (Arrays.compareUnsigned(page, pOff + 2, pOff + 2 + pLen,
                                page, kOff + 2, kOff + 2 + kLen) <= 0) {
                            break;
                        }
                        scanSlotsBuf[j + 1] = prevSlot;
                        j--;
                    }
                    scanSlotsBuf[j + 1] = keySlot;
                }
                for (int i = 0; i < matchCount; i++) {
                    int s = scanSlotsBuf[i];
                    int off = RoartLeafArrayPage.slotOffset(page, s);
                    int len = RoartLeafArrayPage.slotLength(page, s);
                    int kLen = SlottedPage.getUnsignedShort(page, off);
                    visitor.visit(page, off + 2, kLen, off + 2 + kLen, len - 2 - kLen);
                }
            } finally {
                pool.unpin(frame);
            }
            return;
        }

        // TAG_INTERNAL: read metadata and unpin BEFORE recursing (max 1 pinned frame at any instant!)
        InternalNode node = readInternalNode(ref);
        int pLen = node.prefix.length;
        boolean nextOnLo = onLo;
        boolean nextOnHi = onHi;

        if (nextOnLo) {
            for (int i = 0; i < pLen; i++) {
                if (depth + i >= fromInc.length) {
                    nextOnLo = false;
                    break;
                }
                int pb = node.prefix[i] & 0xFF;
                int fb = fromInc[depth + i] & 0xFF;
                if (pb < fb) {
                    return; // Entire subtree < fromInc
                }
                if (pb > fb) {
                    nextOnLo = false;
                    break;
                }
            }
        }
        if (nextOnHi) {
            for (int i = 0; i < pLen; i++) {
                if (depth + i >= toExc.length) {
                    return; // Entire subtree >= toExc (formally proven in prune_upper_bound_sound)
                }
                int pb = node.prefix[i] & 0xFF;
                int tb = toExc[depth + i] & 0xFF;
                if (pb > tb) {
                    return; // Entire subtree > toExc
                }
                if (pb < tb) {
                    nextOnHi = false;
                    break;
                }
            }
        }

        int newDepth = depth + pLen;
        if (nextOnHi && newDepth >= toExc.length) {
            return;
        }

        // 1. Exact-prefix key comes before all children
        if (node.prefixLeafRef != NO_REF) {
            boolean okLo = !nextOnLo || newDepth >= fromInc.length;
            if (okLo) {
                scanSubtree(node.prefixLeafRef, newDepth, fromInc, toExc, false, false, visitor);
            }
        }

        // 2. Visit children in tight ascending unsigned byte range [minByte .. maxByte]
        int minByte = (nextOnLo && newDepth < fromInc.length) ? (fromInc[newDepth] & 0xFF) : 0;
        int maxByte = (nextOnHi && newDepth < toExc.length) ? (toExc[newDepth] & 0xFF) : 255;

        for (int i = 0; i < node.childCount; i++) {
            int b = node.childBytes[i] & 0xFF;
            if (b < minByte) {
                continue;
            }
            if (b > maxByte) {
                break;
            }
            boolean cLo = nextOnLo && newDepth < fromInc.length && b == minByte;
            boolean cHi = nextOnHi && newDepth < toExc.length && b == maxByte;
            scanSubtree(node.childRefs[i], newDepth + 1, fromInc, toExc, cLo, cHi, visitor);
        }
    }

    private static boolean keyInRange(byte[] page, int kOff, int kLen, byte[] fromInc, byte[] toExc) {
        if (fromInc != null && Arrays.compareUnsigned(page, kOff, kOff + kLen, fromInc, 0, fromInc.length) < 0) {
            return false;
        }
        if (toExc != null && Arrays.compareUnsigned(page, kOff, kOff + kLen, toExc, 0, toExc.length) >= 0) {
            return false;
        }
        return true;
    }

    /**
     * Stateless cursor helper: returns {@code [key, value]} for the smallest key strictly greater
     * than {@code afterKey} (or the minimum key if {@code afterKey == null}), or {@code null}.
     */
    public byte[][] nextEntryAfter(byte[] afterKey) {
        ensureOpen();
        if (rootRef == NO_REF) {
            return null;
        }
        return findNextAfter(rootRef, 0, afterKey, afterKey != null);
    }

    private byte[][] findNextAfter(long ref, int depth, byte[] afterKey, boolean onBound) {
        int tag = refTag(ref);
        if (tag == TAG_SINGLE_LEAF) {
            byte[][] kv = readSingleLeaf(ref);
            if (!onBound || Arrays.compareUnsigned(kv[0], afterKey) > 0) {
                return kv;
            }
            return null;
        }
        if (tag == TAG_LEAF_ARRAY) {
            int frame = pool.pin(refPageId(ref));
            try {
                byte[] page = pool.frameData(frame);
                long bm = RoartLeafArrayPage.bitmap(page);
                int bestSlot = -1;
                int bestOff = 0;
                int bestKLen = 0;
                while (bm != 0L) {
                    int s = Long.numberOfTrailingZeros(bm);
                    bm &= (bm - 1L);
                    int off = RoartLeafArrayPage.slotOffset(page, s);
                    int kLen = SlottedPage.getUnsignedShort(page, off);
                    if (onBound && Arrays.compareUnsigned(page, off + 2, off + 2 + kLen,
                            afterKey, 0, afterKey.length) <= 0) {
                        continue;
                    }
                    if (bestSlot < 0 || Arrays.compareUnsigned(page, off + 2, off + 2 + kLen,
                            page, bestOff + 2, bestOff + 2 + bestKLen) < 0) {
                        bestSlot = s;
                        bestOff = off;
                        bestKLen = kLen;
                    }
                }
                if (bestSlot < 0) {
                    return null;
                }
                return new byte[][]{
                        RoartLeafArrayPage.readKey(page, bestSlot),
                        RoartLeafArrayPage.readValue(page, bestSlot)
                };
            } finally {
                pool.unpin(frame);
            }
        }

        // TAG_INTERNAL
        InternalNode node = readInternalNode(ref);
        int pLen = node.prefix.length;
        boolean nextOnBound = onBound;
        if (nextOnBound) {
            for (int i = 0; i < pLen; i++) {
                if (depth + i >= afterKey.length) {
                    nextOnBound = false;
                    break;
                }
                int pb = node.prefix[i] & 0xFF;
                int ab = afterKey[depth + i] & 0xFF;
                if (pb < ab) {
                    return null;
                }
                if (pb > ab) {
                    nextOnBound = false;
                    break;
                }
            }
        }
        int newDepth = depth + pLen;
        if (node.prefixLeafRef != NO_REF && !nextOnBound) {
            return readSingleLeaf(node.prefixLeafRef);
        }
        int startByte = (nextOnBound && newDepth < afterKey.length) ? (afterKey[newDepth] & 0xFF) : 0;
        for (int i = 0; i < node.childCount; i++) {
            int b = node.childBytes[i] & 0xFF;
            if (b < startByte) {
                continue;
            }
            boolean cBound = nextOnBound && newDepth < afterKey.length && b == startByte;
            byte[][] res = findNextAfter(node.childRefs[i], newDepth + 1, afterKey, cBound);
            if (res != null) {
                return res;
            }
        }
        return null;
    }

    // -------------------------------------------------------------------------
    // Clear, Flush, Sync, Close
    // -------------------------------------------------------------------------

    @Override
    public void clear() {
        ensureOpen();
        pool.resetAndTruncate(1);
        this.rootRef = NO_REF;
        this.entryCount = 0L;
        this.freeListHead = SlottedPage.NO_PAGE;
        this.freePageCount = 0;
        this.totalPages = 1;
        this.activeSmallSlabPage = SlottedPage.NO_PAGE;
        this.activeLargeSlabPage = SlottedPage.NO_PAGE;
        this.metaDirty = true;
        persistMetaIfDirty();
    }

    @Override
    public void flush() {
        ensureOpen();
        persistMetaIfDirty();
        pool.flushAll();
    }

    @Override
    public void sync() {
        ensureOpen();
        persistMetaIfDirty();
        pool.sync();
    }

    @Override
    public void close() {
        if (!closed) {
            try {
                persistMetaIfDirty();
            } finally {
                closed = true;
                pool.close();
            }
        }
    }

    // -------------------------------------------------------------------------
    // Exhaustive Structural Invariant Verifier (Tests & Fuzzing)
    // -------------------------------------------------------------------------

    public void verifyInvariants() {
        ensureOpen();
        if (pool.pinnedFrameCount() != 0) {
            throw new AssertionError("Leaked pinned frames: " + pool.pinnedFrameCount());
        }
        BitSet visitedPages = new BitSet(totalPages);
        visitedPages.set(META_PAGE_ID);
        int[] slabLiveRefs = new int[totalPages];

        // Verify free list
        int curFree = freeListHead;
        int countedFree = 0;
        while (curFree != SlottedPage.NO_PAGE) {
            if (curFree <= 0 || curFree >= totalPages) {
                throw new AssertionError("Invalid free page id " + curFree);
            }
            if (visitedPages.get(curFree)) {
                throw new AssertionError("Duplicate page in free list: " + curFree);
            }
            visitedPages.set(curFree);
            countedFree++;
            int f = pool.pin(curFree);
            try {
                byte[] page = pool.frameData(f);
                if (SlottedPage.pageType(page) != SlottedPage.TYPE_FREE) {
                    throw new AssertionError("Free page " + curFree + " has wrong type " + SlottedPage.pageType(page));
                }
                curFree = SlottedPage.rightSibling(page);
            } finally {
                pool.unpin(f);
            }
        }
        if (countedFree != freePageCount) {
            throw new AssertionError("freePageCount=" + freePageCount + " != counted=" + countedFree);
        }

        long[] countedEntries = {0L};
        if (rootRef != NO_REF) {
            verifySubtree(rootRef, new byte[0], visitedPages, slabLiveRefs, countedEntries);
        } else if (entryCount != 0L) {
            throw new AssertionError("Empty rootRef with non-zero entryCount=" + entryCount);
        }

        if (countedEntries[0] != entryCount) {
            throw new AssertionError("entryCount=" + entryCount + " != counted=" + countedEntries[0]);
        }

        // Verify every slab page's liveCount matches actual references from tree
        for (int pid = 1; pid < totalPages; pid++) {
            if (slabLiveRefs[pid] > 0) {
                int f = pool.pin(pid);
                try {
                    int live = RoartSlabPage.liveCount(pool.frameData(f));
                    if (live != slabLiveRefs[pid]) {
                        throw new AssertionError("Slab page " + pid + " liveCount=" + live
                                + " != reachable refs=" + slabLiveRefs[pid]);
                    }
                } finally {
                    pool.unpin(f);
                }
            }
        }

        // Exact page conservation: Meta + Free + Tree pages == totalPages
        if (visitedPages.cardinality() != totalPages) {
            throw new AssertionError("Page conservation violated: visited="
                    + visitedPages.cardinality() + ", totalPages=" + totalPages);
        }
        if (pool.pinnedFrameCount() != 0) {
            throw new AssertionError("Leaked pinned frames after verify: " + pool.pinnedFrameCount());
        }
    }

    private void verifySubtree(
            long ref,
            byte[] path,
            BitSet visitedPages,
            int[] slabLiveRefs,
            long[] countedEntries) {
        int tag = refTag(ref);
        int pid = refPageId(ref);
        if (pid <= 0 || pid >= totalPages) {
            throw new AssertionError("Invalid pageId " + pid + " in ref");
        }
        visitedPages.set(pid);

        if (tag == TAG_SINGLE_LEAF) {
            slabLiveRefs[pid]++;
            byte[][] kv = readSingleLeaf(ref);
            if (kv[0].length < path.length || !Arrays.equals(kv[0], 0, path.length, path, 0, path.length)) {
                throw new AssertionError("SingleLeaf key does not match path prefix");
            }
            countedEntries[0]++;
        } else if (tag == TAG_LEAF_ARRAY) {
            int f = pool.pin(pid);
            try {
                byte[] page = pool.frameData(f);
                if (RoartLeafArrayPage.pageType(page) != RoartLeafArrayPage.TYPE_LEAF_ARRAY) {
                    throw new AssertionError("Expected TYPE_LEAF_ARRAY at page " + pid);
                }
                long bm = RoartLeafArrayPage.bitmap(page);
                int cnt = RoartLeafArrayPage.count(page);
                if (Long.bitCount(bm) != cnt) {
                    throw new AssertionError("LeafArray bitmap popcount != count");
                }
                for (int s = 0; s < RoartLeafArrayPage.MAX_ENTRIES; s++) {
                    boolean occ = ((bm >>> s) & 1L) != 0L;
                    byte fp = RoartLeafArrayPage.fingerprintAt(page, s);
                    if (!occ) {
                        if (fp != 0) {
                            throw new AssertionError("Empty LeafArray slot has non-zero fp");
                        }
                    } else {
                        byte[] k = RoartLeafArrayPage.readKey(page, s);
                        if (k.length < path.length || !Arrays.equals(k, 0, path.length, path, 0, path.length)) {
                            throw new AssertionError("LeafArray key does not match path prefix");
                        }
                        if (fp != RoartLeafArrayPage.computeTag(k, 0, k.length)) {
                            throw new AssertionError("LeafArray fingerprint mismatch");
                        }
                    }
                }
                countedEntries[0] += cnt;
            } finally {
                pool.unpin(f);
            }
        } else if (tag == TAG_INTERNAL) {
            slabLiveRefs[pid]++;
            InternalNode node = readInternalNode(ref);
            byte[] fullPfx = new byte[path.length + node.prefix.length];
            System.arraycopy(path, 0, fullPfx, 0, path.length);
            System.arraycopy(node.prefix, 0, fullPfx, path.length, node.prefix.length);

            if (node.prefixLeafRef != NO_REF) {
                byte[][] pkv = readSingleLeaf(node.prefixLeafRef);
                if (!Arrays.equals(pkv[0], fullPfx)) {
                    throw new AssertionError("prefixLeaf key != fullPfx");
                }
                verifySubtree(node.prefixLeafRef, fullPfx, visitedPages, slabLiveRefs, countedEntries);
            }
            for (int i = 0; i < node.childCount; i++) {
                int b = node.childBytes[i] & 0xFF;
                if (i > 0 && (node.childBytes[i - 1] & 0xFF) >= b) {
                    throw new AssertionError("Internal child bytes not strictly sorted");
                }
                byte[] childPath = Arrays.copyOf(fullPfx, fullPfx.length + 1);
                childPath[fullPfx.length] = (byte) b;
                verifySubtree(node.childRefs[i], childPath, visitedPages, slabLiveRefs, countedEntries);
            }
        } else {
            throw new AssertionError("Unknown ref tag: " + tag);
        }
    }

    // -------------------------------------------------------------------------
    // Internal Node Fast Lookup & Codec (Node4 / Node16 / Node48 / Node256)
    // -------------------------------------------------------------------------

    private static long lookupInternalChild(byte[] page, int off, int pLen, int keyByte) {
        byte kind = page[off];
        int count = SlottedPage.getUnsignedShort(page, off + 2);
        int body = off + INTERNAL_HEADER_SIZE + pLen;
        return switch (kind) {
            case KIND_NODE4 -> {
                for (int i = 0; i < count; i++) {
                    if ((page[body + i] & 0xFF) == keyByte) {
                        yield (long) LONG_BE.get(page, body + 4 + (i << 3));
                    }
                }
                yield NO_REF;
            }
            case KIND_NODE16 -> {
                int lo = 0;
                int hi = count - 1;
                while (lo <= hi) {
                    int mid = (lo + hi) >>> 1;
                    int kb = page[body + mid] & 0xFF;
                    if (kb < keyByte) {
                        lo = mid + 1;
                    } else if (kb > keyByte) {
                        hi = mid - 1;
                    } else {
                        yield (long) LONG_BE.get(page, body + 16 + (mid << 3));
                    }
                }
                yield NO_REF;
            }
            case KIND_NODE48 -> {
                int idx = page[body + keyByte];
                yield (idx < 0) ? NO_REF : (long) LONG_BE.get(page, body + 256 + (idx << 3));
            }
            case KIND_NODE256 -> (long) LONG_BE.get(page, body + (keyByte << 3));
            default -> throw new IllegalStateException("Corrupt internal node kind: " + kind);
        };
    }

    private InternalNode readInternalNode(long ref) {
        int frame = pool.pin(refPageId(ref));
        try {
            byte[] page = pool.frameData(frame);
            int off = RoartSlabPage.slotOffset(page, refSlotId(ref));
            byte kind = page[off];
            int count = SlottedPage.getUnsignedShort(page, off + 2);
            int pLen = SlottedPage.getUnsignedShort(page, off + 4);
            long pLeaf = (long) LONG_BE.get(page, off + 8);
            byte[] pfx = Arrays.copyOfRange(page, off + INTERNAL_HEADER_SIZE, off + INTERNAL_HEADER_SIZE + pLen);
            int body = off + INTERNAL_HEADER_SIZE + pLen;

            InternalNode node = new InternalNode(pfx, pLeaf, count);
            switch (kind) {
                case KIND_NODE4 -> {
                    for (int i = 0; i < count; i++) {
                        node.childBytes[i] = page[body + i];
                        node.childRefs[i] = (long) LONG_BE.get(page, body + 4 + (i << 3));
                    }
                }
                case KIND_NODE16 -> {
                    for (int i = 0; i < count; i++) {
                        node.childBytes[i] = page[body + i];
                        node.childRefs[i] = (long) LONG_BE.get(page, body + 16 + (i << 3));
                    }
                }
                case KIND_NODE48 -> {
                    int out = 0;
                    for (int b = 0; b < 256; b++) {
                        int idx = page[body + b];
                        if (idx >= 0) {
                            node.childBytes[out] = (byte) b;
                            node.childRefs[out] = (long) LONG_BE.get(page, body + 256 + (idx << 3));
                            out++;
                        }
                    }
                }
                case KIND_NODE256 -> {
                    int out = 0;
                    for (int b = 0; b < 256; b++) {
                        long ch = (long) LONG_BE.get(page, body + (b << 3));
                        if (ch != NO_REF) {
                            node.childBytes[out] = (byte) b;
                            node.childRefs[out] = ch;
                            out++;
                        }
                    }
                }
                default -> throw new IllegalStateException("Corrupt internal node kind: " + kind);
            }
            return node;
        } finally {
            pool.unpin(frame);
        }
    }

    /**
     * In-memory decoded view of an ART internal node for clean mutations & exact-fit re-encoding
     * into {@code Node4 / Node16 / Node48 / Node256}.
     */
    private static final class InternalNode {
        byte[] prefix;
        long prefixLeafRef;
        int childCount;
        byte[] childBytes;
        long[] childRefs;

        InternalNode(byte[] prefix) {
            this.prefix = prefix;
            this.prefixLeafRef = NO_REF;
            this.childCount = 0;
            this.childBytes = new byte[4];
            this.childRefs = new long[4];
        }

        InternalNode(byte[] prefix, long prefixLeafRef, int childCount) {
            this.prefix = prefix;
            this.prefixLeafRef = prefixLeafRef;
            this.childCount = childCount;
            int cap = Math.max(4, childCount);
            this.childBytes = new byte[cap];
            this.childRefs = new long[cap];
        }

        long getChild(int b) {
            int pos = findPos(b);
            return (pos >= 0) ? childRefs[pos] : NO_REF;
        }

        void setChild(int b, long ref) {
            int pos = findPos(b);
            if (pos < 0) {
                throw new IllegalStateException("Child byte " + b + " not found");
            }
            childRefs[pos] = ref;
        }

        void addChild(int b, long ref) {
            int pos = findPos(b);
            if (pos >= 0) {
                childRefs[pos] = ref;
                return;
            }
            int ins = -pos - 1;
            if (childCount == childBytes.length) {
                int newCap = Math.min(256, childBytes.length * 2);
                childBytes = Arrays.copyOf(childBytes, newCap);
                childRefs = Arrays.copyOf(childRefs, newCap);
            }
            if (ins < childCount) {
                System.arraycopy(childBytes, ins, childBytes, ins + 1, childCount - ins);
                System.arraycopy(childRefs, ins, childRefs, ins + 1, childCount - ins);
            }
            childBytes[ins] = (byte) b;
            childRefs[ins] = ref;
            childCount++;
        }

        void removeChild(int b) {
            int pos = findPos(b);
            if (pos < 0) {
                throw new IllegalStateException("Child byte " + b + " not found for removal");
            }
            int tail = childCount - pos - 1;
            if (tail > 0) {
                System.arraycopy(childBytes, pos + 1, childBytes, pos, tail);
                System.arraycopy(childRefs, pos + 1, childRefs, pos, tail);
            }
            childCount--;
        }

        int firstChildByte() {
            return childBytes[0] & 0xFF;
        }

        private int findPos(int b) {
            int lo = 0;
            int hi = childCount - 1;
            while (lo <= hi) {
                int mid = (lo + hi) >>> 1;
                int mb = childBytes[mid] & 0xFF;
                if (mb < b) {
                    lo = mid + 1;
                } else if (mb > b) {
                    hi = mid - 1;
                } else {
                    return mid;
                }
            }
            return -(lo + 1);
        }

        byte[] encode() {
            byte kind;
            int bodySize;
            if (childCount <= 4) {
                kind = KIND_NODE4;
                bodySize = 4 + 4 * 8; // 36
            } else if (childCount <= 16) {
                kind = KIND_NODE16;
                bodySize = 16 + 16 * 8; // 144
            } else if (childCount <= 48) {
                kind = KIND_NODE48;
                bodySize = 256 + 48 * 8; // 640
            } else {
                kind = KIND_NODE256;
                bodySize = 256 * 8; // 2048
            }

            int pLen = prefix.length;
            byte[] out = new byte[INTERNAL_HEADER_SIZE + pLen + bodySize];
            out[0] = kind;
            SlottedPage.putUnsignedShort(out, 2, childCount);
            SlottedPage.putUnsignedShort(out, 4, pLen);
            LONG_BE.set(out, 8, prefixLeafRef);
            if (pLen > 0) {
                System.arraycopy(prefix, 0, out, INTERNAL_HEADER_SIZE, pLen);
            }
            int body = INTERNAL_HEADER_SIZE + pLen;
            switch (kind) {
                case KIND_NODE4 -> {
                    for (int i = 0; i < childCount; i++) {
                        out[body + i] = childBytes[i];
                        LONG_BE.set(out, body + 4 + (i << 3), childRefs[i]);
                    }
                }
                case KIND_NODE16 -> {
                    for (int i = 0; i < childCount; i++) {
                        out[body + i] = childBytes[i];
                        LONG_BE.set(out, body + 16 + (i << 3), childRefs[i]);
                    }
                }
                case KIND_NODE48 -> {
                    Arrays.fill(out, body, body + 256, (byte) -1);
                    for (int i = 0; i < childCount; i++) {
                        int b = childBytes[i] & 0xFF;
                        out[body + b] = (byte) i;
                        LONG_BE.set(out, body + 256 + (i << 3), childRefs[i]);
                    }
                }
                case KIND_NODE256 -> {
                    for (int i = 0; i < childCount; i++) {
                        int b = childBytes[i] & 0xFF;
                        LONG_BE.set(out, body + (b << 3), childRefs[i]);
                    }
                }
            }
            return out;
        }
    }

    private void validateEntrySizes(byte[] key, byte[] value) {
        Objects.requireNonNull(key, "key");
        Objects.requireNonNull(value, "value");
        if (key.length > maxKeyLength) {
            throw new IllegalArgumentException(
                    "Key length " + key.length + " exceeds maxKeyLength " + maxKeyLength);
        }
        int recLen = 2 + key.length + value.length;
        if (recLen > maxLeafRecordLength) {
            throw new IllegalArgumentException(
                    "Record length " + recLen + " exceeds maxLeafRecordLength " + maxLeafRecordLength);
        }
    }

    private void ensureOpen() {
        if (closed) {
            throw new IllegalStateException("RoartEngine is closed");
        }
    }
}

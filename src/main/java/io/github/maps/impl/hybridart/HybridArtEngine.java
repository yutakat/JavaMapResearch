package io.github.maps.impl.hybridart;

import io.github.maps.disk.BufferPool;
import io.github.maps.disk.OrderedByteStore;
import io.github.maps.disk.PageStore;
import io.github.maps.disk.SlabPage;
import io.github.maps.disk.SlottedPage;
import io.github.maps.impl.bptree.BPlusTreeEngine;
import io.github.maps.impl.hope.HopeEncoder;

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
 * Hybrid On-Disk ART ({@code HybridArtEngine}, i.e. On-Disk ArtWormhole / Disk-ROART-Sorted):
 * combines a tiny paged-slab <b>Path-Compressed Anchor ART</b> (indexing only {@code ~N/120..N/290}
 * leaf anchor keys with 256-bit O(1) predecessor bitmaps on {@code Node48/256}) with
 * <b>4 KiB doubly-linked per-leaf LCP prefix-compressed sorted slotted leaves</b>
 * ({@link PrefixLeafPage}).
 *
 * <h3>Why Hybrid Disk-ART?</h3>
 * <ul>
 *   <li><b>Tiny internal index</b>: Because the Anchor ART only indexes leaf anchors (not individual
 *       keys), the entire internal index fits in a handful of slab pages even for 65k+ entries—staying
 *       hot inside tiny buffer pools while preserving O(k) radix prefix skipping.</li>
 *   <li><b>4× denser URL leaves &amp; faster in-leaf search</b>: Per-leaf LCP compression stores the
 *       shared leaf prefix once, packing ~120 128-byte URLs per 4 KiB leaf page and comparing the
 *       shared prefix only once per lookup (proven in {@code formal/hybridart/HybridArt/PrefixLeaf.lean}).</li>
 *   <li><b>Sequential B+-Tree-speed range scans</b>: One Anchor ART {@code floorLeaf} descent lands
 *       directly on the starting leaf page, then streams forward across the doubly-linked leaf chain
 *       with zero per-leaf sorting.</li>
 * </ul>
 */
public final class HybridArtEngine implements OrderedByteStore {

    private static final int MAGIC = 0x48415231; // "HAR1"
    private static final int FORMAT_VERSION = 1;
    private static final int META_PAGE_ID = 0;

    // Meta page offsets
    private static final int META_OFF_MAGIC = 0;
    private static final int META_OFF_VERSION = 4;
    private static final int META_OFF_PAGE_SIZE = 8;
    private static final int META_OFF_ART_ROOT = 12;
    private static final int META_OFF_FIRST_LEAF = 20;
    private static final int META_OFF_ENTRY_COUNT = 24;
    private static final int META_OFF_FREE_HEAD = 32;
    private static final int META_OFF_FREE_COUNT = 36;
    private static final int META_OFF_TOTAL_PAGES = 40;
    private static final int META_OFF_SMALL_SLAB = 44;
    private static final int META_OFF_LARGE_SLAB = 48;
    private static final int META_OFF_FLAGS = 52;
    private static final int META_OFF_CRC32 = 56;

    private static final int FLAG_SUFFIX_HOPE = 1;

    // Tagged 64-bit NodeRef for Anchor ART
    private static final long NO_REF = 0L;
    private static final int TAG_ANCHOR_LEAF = 1; // Slab slot: [i32 leafPageId][u16 anchorLen][anchorBytes]
    private static final int TAG_INTERNAL = 2;    // Slab slot: Node4 / Node16 / Node48 / Node256
    private static final int TAG_LEAF_ID = 3;     // Direct leafPageId carrier used only in floorLeaf tracking

    private static final byte KIND_NODE4 = 1;
    private static final byte KIND_NODE16 = 2;
    private static final byte KIND_NODE48 = 3;
    private static final byte KIND_NODE256 = 4;
    private static final byte KIND_NODE8 = 5;   // 64-bit SWAR sorted node (1..8 children, 8 + count*8 B)
    private static final byte KIND_NODEP = 6;   // Variable 256-bit Bitmap + POPCNT (9..256 children, 36 + count*8 B)

    private static final long SWAR_ONES = 0x0101_0101_0101_0101L;
    private static final long SWAR_HIGH = 0x8080_8080_8080_8080L;

    private static final int INTERNAL_HEADER_SIZE = 16;
    private static final int LARGE_SLAB_THRESHOLD = 400;
    private static final int MAX_KEY_LENGTH = 512;
    private static final int MAX_PATH_DEPTH = MAX_KEY_LENGTH + 4;
    private static final byte[] EMPTY_ANCHOR = new byte[0];

    private static final VarHandle LONG_BE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.BIG_ENDIAN);
    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private final BufferPool pool;
    private final HopeEncoder suffixEncoder;
    private final int pageSize;
    private final int maxKeyLength;
    private final int maxLeafRecordLength;
    private final int minLeafUsedBytes;

    // Reusable single-thread buffers
    private final byte[] scratch;
    private final byte[] keyDecodeBuf;
    private final byte[] hopeScratch;
    private final long[] pathRefs = new long[MAX_PATH_DEPTH];
    private final int[] pathBytes = new int[MAX_PATH_DEPTH];

    // Persistent metadata
    private long artRootRef;
    private int firstLeafPageId;
    private long entryCount;
    private int freeListHead;
    private int freePageCount;
    private int totalPages;
    private int activeSmallSlabPage;
    private int activeLargeSlabPage;
    private boolean metaDirty;
    private boolean closed;

    public static HybridArtEngine open(Path file, HybridArtConfig config) {
        Objects.requireNonNull(file, "file");
        Objects.requireNonNull(config, "config");
        PageStore store = PageStore.open(file, config.storageMode(), config.pageSize());
        return new HybridArtEngine(new BufferPool(store, config.bufferPoolPages()), config.suffixEncoder());
    }

    public static HybridArtEngine open(PageStore store, int bufferPoolPages) {
        Objects.requireNonNull(store, "store");
        return new HybridArtEngine(new BufferPool(store, bufferPoolPages), null);
    }

    public HybridArtEngine(BufferPool pool) {
        this(pool, null);
    }

    public HybridArtEngine(BufferPool pool, HopeEncoder suffixEncoder) {
        this.pool = Objects.requireNonNull(pool, "pool");
        if (suffixEncoder != null && !suffixEncoder.isAllFastAscii()) {
            throw new IllegalArgumentException(
                    "HybridArt suffix-only HOPE requires a fast-ASCII HopeEncoder");
        }
        this.suffixEncoder = suffixEncoder;
        this.pageSize = pool.pageSize();
        if (pageSize < 4096) {
            throw new IllegalArgumentException("HybridArt requires pageSize >= 4096, got " + pageSize);
        }
        this.maxKeyLength = MAX_KEY_LENGTH;
        this.maxLeafRecordLength = ((pageSize - PrefixLeafPage.HEADER_SIZE - 2 * MAX_KEY_LENGTH) / 3)
                - PrefixLeafPage.SLOT_SIZE;
        this.minLeafUsedBytes = ((pageSize - PrefixLeafPage.HEADER_SIZE) * 2) / 5;
        this.scratch = new byte[pageSize];
        this.keyDecodeBuf = new byte[MAX_KEY_LENGTH * 2 + 64];
        this.hopeScratch = new byte[MAX_KEY_LENGTH * 3 + 32];

        if (pool.storePageCount() == 0) {
            initNewStore();
        } else {
            loadMetaPage();
        }
    }

    public HopeEncoder suffixEncoder() {
        return suffixEncoder;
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
    // NodeRef Helpers
    // -------------------------------------------------------------------------

    private static long makeRef(int tag, int pageId, int slotId) {
        return (((long) tag) << 56) | ((pageId & 0xFFFF_FFFFL) << 16) | (slotId & 0xFFFFL);
    }

    private static long makeLeafIdRef(int leafPageId) {
        return (((long) TAG_LEAF_ID) << 56) | ((leafPageId & 0xFFFF_FFFFL) << 16);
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
        this.artRootRef = NO_REF;
        this.firstLeafPageId = SlottedPage.NO_PAGE;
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
                        String.format("Invalid HybridArt file magic: 0x%08x (expected 0x%08x)", magic, MAGIC));
            }
            int version = SlottedPage.getInt(buf, META_OFF_VERSION);
            if (version != FORMAT_VERSION) {
                throw new IllegalStateException("Unsupported HybridArt format version: " + version);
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
                        String.format("HybridArt meta page checksum mismatch: stored 0x%08x != computed 0x%08x",
                                expectedCrc, actualCrc));
            }
            this.artRootRef = (long) LONG_BE.get(buf, META_OFF_ART_ROOT);
            this.firstLeafPageId = SlottedPage.getInt(buf, META_OFF_FIRST_LEAF);
            this.entryCount = (long) LONG_BE.get(buf, META_OFF_ENTRY_COUNT);
            this.freeListHead = SlottedPage.getInt(buf, META_OFF_FREE_HEAD);
            this.freePageCount = SlottedPage.getInt(buf, META_OFF_FREE_COUNT);
            this.totalPages = SlottedPage.getInt(buf, META_OFF_TOTAL_PAGES);
            this.activeSmallSlabPage = SlottedPage.getInt(buf, META_OFF_SMALL_SLAB);
            this.activeLargeSlabPage = SlottedPage.getInt(buf, META_OFF_LARGE_SLAB);
            int flags = SlottedPage.getInt(buf, META_OFF_FLAGS);
            boolean storedSuffixHope = (flags & FLAG_SUFFIX_HOPE) != 0;
            if (storedSuffixHope != (suffixEncoder != null)) {
                throw new IllegalStateException(
                        "HybridArt suffix-HOPE configuration mismatch on reopen: file has suffixHope="
                                + storedSuffixHope + ", opened with suffixEncoder=" + (suffixEncoder != null));
            }
            if (this.totalPages > pool.storePageCount()) {
                throw new IllegalStateException(
                        "Truncated HybridArt file: meta totalPages=" + totalPages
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
        LONG_BE.set(buf, META_OFF_ART_ROOT, artRootRef);
        SlottedPage.putInt(buf, META_OFF_FIRST_LEAF, firstLeafPageId);
        LONG_BE.set(buf, META_OFF_ENTRY_COUNT, entryCount);
        SlottedPage.putInt(buf, META_OFF_FREE_HEAD, freeListHead);
        SlottedPage.putInt(buf, META_OFF_FREE_COUNT, freePageCount);
        SlottedPage.putInt(buf, META_OFF_TOTAL_PAGES, totalPages);
        SlottedPage.putInt(buf, META_OFF_SMALL_SLAB, activeSmallSlabPage);
        SlottedPage.putInt(buf, META_OFF_LARGE_SLAB, activeLargeSlabPage);
        SlottedPage.putInt(buf, META_OFF_FLAGS, (suffixEncoder != null) ? FLAG_SUFFIX_HOPE : 0);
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

    private long allocSlabObject(int tag, byte[] recordBytes) {
        int recLen = recordBytes.length;
        boolean large = recLen >= LARGE_SLAB_THRESHOLD;
        int activePage = large ? activeLargeSlabPage : activeSmallSlabPage;

        if (activePage != SlottedPage.NO_PAGE) {
            int frame = pool.pin(activePage);
            byte[] page = pool.frameData(frame);
            int slotId = SlabPage.allocate(page, recLen, scratch);
            if (slotId >= 0) {
                int off = SlabPage.slotOffset(page, slotId);
                System.arraycopy(recordBytes, 0, page, off, recLen);
                pool.unpinDirty(frame);
                return makeRef(tag, activePage, slotId);
            }
            pool.unpin(frame);
        }

        int newFrame = allocRawPageFrame();
        int newPageId = pool.pageId(newFrame);
        byte[] page = pool.frameData(newFrame);
        SlabPage.init(page);
        int slotId = SlabPage.allocate(page, recLen, scratch);
        if (slotId < 0) {
            pool.unpinDirty(newFrame);
            throw new IllegalStateException("Record length " + recLen + " exceeds slab page capacity");
        }
        int off = SlabPage.slotOffset(page, slotId);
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

    private long updateOrReallocSlabObject(long oldRef, byte[] newRecordBytes) {
        int tag = refTag(oldRef);
        int pid = refPageId(oldRef);
        int slotId = refSlotId(oldRef);
        int frame = pool.pin(pid);
        byte[] page = pool.frameData(frame);
        int off = SlabPage.updateInPlace(page, slotId, newRecordBytes.length, scratch);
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
        int remaining = SlabPage.freeSlot(pool.frameData(frame), slotId);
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

    private long allocAnchorLeaf(byte[] anchor, int leafPageId) {
        byte[] rec = encodeAnchorLeaf(anchor, leafPageId);
        return allocSlabObject(TAG_ANCHOR_LEAF, rec);
    }

    private static byte[] encodeAnchorLeaf(byte[] anchor, int leafPageId) {
        byte[] rec = new byte[6 + anchor.length];
        SlottedPage.putInt(rec, 0, leafPageId);
        SlottedPage.putUnsignedShort(rec, 4, anchor.length);
        if (anchor.length > 0) {
            System.arraycopy(anchor, 0, rec, 6, anchor.length);
        }
        return rec;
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

    public <R> R getDecoded(byte[] key, int keyOff, int keyLen, BPlusTreeEngine.SliceDecoder<R> decoder) {
        ensureOpen();
        Objects.requireNonNull(key, "key");
        if (artRootRef == NO_REF) {
            return null;
        }
        int leafPid = floorLeafPageId(key, keyOff, keyLen);
        int frame = pool.pin(leafPid);
        try {
            byte[] page = pool.frameData(frame);
            int slot = PrefixLeafPage.binarySearch(page, key, keyOff, keyLen, suffixEncoder, hopeScratch);
            if (slot < 0) {
                return null;
            }
            int vOff = PrefixLeafPage.valueOffset(page, slot);
            int vLen = PrefixLeafPage.valueLength(page, slot);
            return decoder.decode(page, vOff, vLen);
        } finally {
            pool.unpin(frame);
        }
    }

    // -------------------------------------------------------------------------
    // Zero-Backtracking Anchor ART Floor Routing
    // -------------------------------------------------------------------------

    /**
     * Finds the {@code leafPageId} whose anchor is the largest anchor {@code <= key[keyOff..keyOff+keyLen)}.
     * Zero heap allocation, zero backtracking, touches only Anchor ART slab pages.
     */
    private int floorLeafPageId(byte[] key, int keyOff, int keyLen) {
        long curRef = artRootRef;
        long lastFloor = NO_REF;
        int depth = 0;

        while (true) {
            int tag = refTag(curRef);
            if (tag == TAG_ANCHOR_LEAF) {
                int frame = pool.pin(refPageId(curRef));
                int leafPid;
                int cmp;
                try {
                    byte[] page = pool.frameData(frame);
                    int off = SlabPage.slotOffset(page, refSlotId(curRef));
                    leafPid = SlottedPage.getInt(page, off);
                    int aLen = SlottedPage.getUnsignedShort(page, off + 4);
                    cmp = Arrays.compareUnsigned(page, off + 6, off + 6 + aLen, key, keyOff, keyOff + keyLen);
                } finally {
                    pool.unpin(frame);
                }
                return (cmp <= 0) ? leafPid : maxLeafPageId(lastFloor);
            }

            // TAG_INTERNAL
            int frame = pool.pin(refPageId(curRef));
            long nextChild = NO_REF;
            int doneResult = SlottedPage.NO_PAGE;
            long maxOfRef = NO_REF;
            try {
                byte[] page = pool.frameData(frame);
                int off = SlabPage.slotOffset(page, refSlotId(curRef));
                int pLen = SlottedPage.getUnsignedShort(page, off + 4);
                int pLeafPid = SlottedPage.getInt(page, off + 8);
                int pBase = off + INTERNAL_HEADER_SIZE;

                int remLen = keyLen - depth;
                if (pLen > 0) {
                    int cmpLen = Math.min(pLen, remLen);
                    int m = Arrays.mismatch(page, pBase, pBase + cmpLen, key, keyOff + depth, keyOff + depth + cmpLen);
                    if (m >= 0) {
                        int pb = page[pBase + m] & 0xFF;
                        int kb = key[keyOff + depth + m] & 0xFF;
                        maxOfRef = (pb < kb) ? curRef : lastFloor;
                    } else if (remLen < pLen) {
                        maxOfRef = lastFloor;
                    }
                }

                if (maxOfRef == NO_REF) {
                    depth += pLen;
                    if (depth == keyLen) {
                        if (pLeafPid != SlottedPage.NO_PAGE) {
                            doneResult = pLeafPid;
                        } else {
                            maxOfRef = lastFloor;
                        }
                    } else {
                        int b = key[keyOff + depth] & 0xFF;
                        long prevChild = lookupInternalPrevChild(page, off, pLen, b);
                        if (prevChild != NO_REF) {
                            lastFloor = prevChild;
                        } else if (pLeafPid != SlottedPage.NO_PAGE) {
                            lastFloor = makeLeafIdRef(pLeafPid);
                        }
                        nextChild = lookupInternalChild(page, off, pLen, b);
                        if (nextChild == NO_REF) {
                            maxOfRef = lastFloor;
                        }
                        depth++;
                    }
                }
            } finally {
                pool.unpin(frame);
            }

            if (doneResult != SlottedPage.NO_PAGE) {
                return doneResult;
            }
            if (maxOfRef != NO_REF) {
                return maxLeafPageId(maxOfRef);
            }
            curRef = nextChild;
        }
    }

    /** Returns the rightmost (maximum anchor) {@code leafPageId} in subtree {@code ref}. */
    private int maxLeafPageId(long ref) {
        long cur = ref;
        while (true) {
            int tag = refTag(cur);
            if (tag == TAG_LEAF_ID) {
                return refPageId(cur);
            }
            if (tag == TAG_ANCHOR_LEAF) {
                int frame = pool.pin(refPageId(cur));
                try {
                    byte[] page = pool.frameData(frame);
                    int off = SlabPage.slotOffset(page, refSlotId(cur));
                    return SlottedPage.getInt(page, off);
                } finally {
                    pool.unpin(frame);
                }
            }
            // TAG_INTERNAL
            int frame = pool.pin(refPageId(cur));
            long next;
            int exactPid = SlottedPage.NO_PAGE;
            try {
                byte[] page = pool.frameData(frame);
                int off = SlabPage.slotOffset(page, refSlotId(cur));
                int count = SlottedPage.getUnsignedShort(page, off + 2);
                if (count == 0) {
                    exactPid = SlottedPage.getInt(page, off + 8);
                    next = NO_REF;
                } else {
                    int pLen = SlottedPage.getUnsignedShort(page, off + 4);
                    next = lookupInternalMaxChild(page, off, pLen);
                }
            } finally {
                pool.unpin(frame);
            }
            if (exactPid != SlottedPage.NO_PAGE) {
                return exactPid;
            }
            cur = next;
        }
    }

    // -------------------------------------------------------------------------
    // Insert, Update, Prefix-Compressed Leaf Split
    // -------------------------------------------------------------------------

    @Override
    public byte[] putBytes(byte[] key, byte[] value) {
        ensureOpen();
        validateEntrySizes(key, value);

        if (artRootRef == NO_REF) {
            int leafFrame = allocRawPageFrame();
            int leafPid = pool.pageId(leafFrame);
            byte[] leafPage = pool.frameData(leafFrame);
            PrefixLeafPage.init(leafPage, EMPTY_ANCHOR, EMPTY_ANCHOR, 0);
            boolean ok = PrefixLeafPage.insertWithPrefix(
                    leafPage, 0, key, value, suffixEncoder, hopeScratch, scratch);
            pool.unpinDirty(leafFrame);
            if (!ok) {
                throw new IllegalStateException("Failed to insert into empty PrefixLeafPage");
            }
            this.firstLeafPageId = leafPid;
            this.artRootRef = allocAnchorLeaf(EMPTY_ANCHOR, leafPid);
            this.entryCount = 1L;
            this.metaDirty = true;
            return null;
        }

        int leafPid = floorLeafPageId(key, 0, key.length);
        int leafFrame = pool.pin(leafPid);
        byte[] leafPage = pool.frameData(leafFrame);

        int pos = PrefixLeafPage.binarySearch(leafPage, key, 0, key.length, suffixEncoder, hopeScratch);
        if (pos == PrefixLeafPage.ABSENT_UNENCODABLE) {
            pool.unpin(leafFrame);
            throw new IllegalArgumentException("Key suffix contains byte absent from suffix HopeEncoder");
        }
        if (pos >= 0) {
            // Existing key update
            byte[] oldVal = PrefixLeafPage.readValue(leafPage, pos);
            if (PrefixLeafPage.updateAtSlot(leafPage, pos, key, value, suffixEncoder, hopeScratch, scratch)) {
                pool.unpinDirty(leafFrame);
                return oldVal;
            }
            // Grown value overflowed leaf -> split leaf with replacement
            splitLeaf(leafFrame, leafPid, pos, true, key, value);
            return oldVal;
        }

        int insertSlot = -pos - 1;
        int curPfxLen = PrefixLeafPage.prefixLen(leafPage);
        int commonPfx = PrefixLeafPage.commonPrefixWithLeaf(leafPage, key, 0, key.length);

        if (commonPfx == curPfxLen) {
            if (PrefixLeafPage.insertWithPrefix(
                    leafPage, insertSlot, key, value, suffixEncoder, hopeScratch, scratch)) {
                pool.unpinDirty(leafFrame);
                entryCount++;
                metaDirty = true;
                return null;
            }
            // Leaf full -> split
            splitLeaf(leafFrame, leafPid, insertSlot, false, key, value);
            entryCount++;
            metaDirty = true;
            return null;
        }

        // Key diverged from leafPrefix -> rebuild with shrunk prefix; if that overflows, split!
        int oldCount = PrefixLeafPage.slotCount(leafPage);
        byte[] anchor = PrefixLeafPage.readAnchor(leafPage);
        int leftSib = PrefixLeafPage.leftSibling(leafPage);
        int rightSib = PrefixLeafPage.rightSibling(leafPage);

        byte[][] keys = new byte[oldCount + 1][];
        byte[][] vals = new byte[oldCount + 1][];
        int src = 0;
        for (int dst = 0; dst <= oldCount; dst++) {
            if (dst == insertSlot) {
                keys[dst] = key;
                vals[dst] = value;
            } else {
                keys[dst] = PrefixLeafPage.readFullKey(leafPage, src, suffixEncoder, keyDecodeBuf);
                vals[dst] = PrefixLeafPage.readValue(leafPage, src);
                src++;
            }
        }
        if (PrefixLeafPage.rebuildFromSorted(
                leafPage, anchor, keys, vals, 0, oldCount + 1, leftSib, rightSib,
                suffixEncoder, hopeScratch, scratch)) {
            pool.unpinDirty(leafFrame);
            entryCount++;
            metaDirty = true;
            return null;
        }
        splitLeafFromExtracted(leafFrame, leafPid, anchor, leftSib, rightSib, keys, vals, oldCount + 1);
        entryCount++;
        metaDirty = true;
        return null;
    }

    private void splitLeaf(
            int leftFrame, int leftPid, int targetSlot, boolean isReplace, byte[] newKey, byte[] newValue) {
        byte[] leftPage = pool.frameData(leftFrame);
        int oldCount = PrefixLeafPage.slotCount(leftPage);
        int total = isReplace ? oldCount : oldCount + 1;
        byte[] oldAnchor = PrefixLeafPage.readAnchor(leftPage);
        int oldLeftSib = PrefixLeafPage.leftSibling(leftPage);
        int oldRightSib = PrefixLeafPage.rightSibling(leftPage);

        byte[][] keys = new byte[total][];
        byte[][] vals = new byte[total][];
        int src = 0;
        for (int dst = 0; dst < total; dst++) {
            if (dst == targetSlot) {
                keys[dst] = newKey;
                vals[dst] = newValue;
                if (isReplace) {
                    src++;
                }
            } else {
                keys[dst] = PrefixLeafPage.readFullKey(leftPage, src, suffixEncoder, keyDecodeBuf);
                vals[dst] = PrefixLeafPage.readValue(leftPage, src);
                src++;
            }
        }
        splitLeafFromExtracted(leftFrame, leftPid, oldAnchor, oldLeftSib, oldRightSib, keys, vals, total);
    }

    private void splitLeafFromExtracted(
            int leftFrame,
            int leftPid,
            byte[] oldAnchor,
            int oldLeftSib,
            int oldRightSib,
            byte[][] keys,
            byte[][] vals,
            int total) {
        // Compute a byte-balanced split point; if a dramatic leafPrefix shrink expanded
        // one leaf into >2 pages, recursively partition until every resulting leaf fits in 1 page.
        java.util.List<int[]> ranges = new java.util.ArrayList<>(4);
        partitionIntoFittingRanges(keys, vals, 0, total, oldAnchor, ranges);

        int numPages = ranges.size();
        int[] pids = new int[numPages];
        byte[][] anchors = new byte[numPages][];
        pids[0] = leftPid;
        anchors[0] = oldAnchor;
        for (int i = 1; i < numPages; i++) {
            int f = allocRawPageFrame();
            pids[i] = pool.pageId(f);
            pool.unpinDirty(f);
            anchors[i] = keys[ranges.get(i)[0]];
        }

        // Write page 0 (already pinned at leftFrame)
        int[] r0 = ranges.get(0);
        int right0 = (numPages > 1) ? pids[1] : oldRightSib;
        boolean ok0 = PrefixLeafPage.rebuildFromSorted(
                pool.frameData(leftFrame), anchors[0], keys, vals, r0[0], r0[1],
                oldLeftSib, right0, suffixEncoder, hopeScratch, scratch);
        pool.unpinDirty(leftFrame);
        if (!ok0) {
            throw new IllegalStateException("PrefixLeafPage overflow on partition 0");
        }

        // Write newly allocated pages 1 .. numPages - 1
        for (int i = 1; i < numPages; i++) {
            int[] ri = ranges.get(i);
            int lSib = pids[i - 1];
            int rSib = (i + 1 < numPages) ? pids[i + 1] : oldRightSib;
            int f = pool.pin(pids[i]);
            boolean ok = PrefixLeafPage.rebuildFromSorted(
                    pool.frameData(f), anchors[i], keys, vals, ri[0], ri[1],
                    lSib, rSib, suffixEncoder, hopeScratch, scratch);
            pool.unpinDirty(f);
            if (!ok) {
                throw new IllegalStateException("PrefixLeafPage overflow on partition " + i);
            }
        }

        int lastPid = pids[numPages - 1];
        if (oldRightSib != SlottedPage.NO_PAGE) {
            int rrFrame = pool.pin(oldRightSib);
            try {
                PrefixLeafPage.setLeftSibling(pool.frameData(rrFrame), lastPid);
                pool.markDirty(rrFrame);
            } finally {
                pool.unpin(rrFrame);
            }
        }

        for (int i = 1; i < numPages; i++) {
            anchorPut(anchors[i], pids[i]);
        }
    }

    /**
     * Recursively partitions {@code [from .. to)} into contiguous subranges each guaranteed to fit
     * inside a single {@link PrefixLeafPage} with its own tight LCP (and optional suffix-HOPE).
     */
    private void partitionIntoFittingRanges(
            byte[][] keys,
            byte[][] vals,
            int from,
            int to,
            byte[] anchor,
            java.util.List<int[]> outRanges) {
        int count = to - from;
        if (count <= 1 || fitsInPrefixLeaf(keys, vals, from, to, anchor)) {
            outRanges.add(new int[]{from, to});
            return;
        }
        // Choose a byte-balanced midpoint in [from + 1, to - 1]
        int totalBytes = 0;
        for (int i = from; i < to; i++) {
            totalBytes += PrefixLeafPage.SLOT_SIZE + 2 + keys[i].length + vals[i].length;
        }
        int halfBytes = totalBytes / 2;
        int acc = 0;
        int mid = from + 1;
        for (int i = from; i < to - 1; i++) {
            int entryBytes = PrefixLeafPage.SLOT_SIZE + 2 + keys[i].length + vals[i].length;
            if (i > from && acc + entryBytes > halfBytes) {
                break;
            }
            acc += entryBytes;
            mid = i + 1;
        }
        partitionIntoFittingRanges(keys, vals, from, mid, anchor, outRanges);
        partitionIntoFittingRanges(keys, vals, mid, to, keys[mid], outRanges);
    }

    private boolean fitsInPrefixLeaf(byte[][] keys, byte[][] vals, int from, int to, byte[] anchor) {
        int count = to - from;
        int pfxLen = 0;
        if (count >= 2) {
            byte[] first = keys[from];
            byte[] last = keys[to - 1];
            int limit = Math.min(first.length, last.length);
            int m = Arrays.mismatch(first, 0, limit, last, 0, limit);
            pfxLen = (m < 0) ? limit : m;
        }
        int needed = PrefixLeafPage.HEADER_SIZE + anchor.length + pfxLen + count * PrefixLeafPage.SLOT_SIZE;
        for (int i = from; i < to; i++) {
            byte[] k = keys[i];
            int sufLen;
            if (suffixEncoder == null) {
                sufLen = k.length - pfxLen;
            } else {
                sufLen = suffixEncoder.encodeBytes(k, pfxLen, k.length - pfxLen, hopeScratch);
                if (sufLen < 0) {
                    throw new IllegalArgumentException("Key suffix contains byte absent from suffix HopeEncoder");
                }
            }
            needed += 2 + sufLen + vals[i].length;
            if (needed > pageSize) {
                return false;
            }
        }
        return true;
    }

    // -------------------------------------------------------------------------
    // Delete & Leaf Merge with Anchor ART Maintenance
    // -------------------------------------------------------------------------

    @Override
    public byte[] removeBytes(byte[] key) {
        ensureOpen();
        Objects.requireNonNull(key, "key");
        if (artRootRef == NO_REF) {
            return null;
        }

        int leafPid = floorLeafPageId(key, 0, key.length);
        int leafFrame = pool.pin(leafPid);
        byte[] leafPage = pool.frameData(leafFrame);

        int slot = PrefixLeafPage.binarySearch(leafPage, key, 0, key.length, suffixEncoder, hopeScratch);
        if (slot < 0) {
            pool.unpin(leafFrame);
            return null;
        }

        byte[] oldVal = PrefixLeafPage.readValue(leafPage, slot);
        PrefixLeafPage.deleteSlot(leafPage, slot);
        entryCount--;
        metaDirty = true;

        int remaining = PrefixLeafPage.slotCount(leafPage);
        int used = PrefixLeafPage.usedBytes(leafPage);
        int leftSib = PrefixLeafPage.leftSibling(leafPage);
        int rightSib = PrefixLeafPage.rightSibling(leafPage);

        if (remaining == 0 && leftSib == SlottedPage.NO_PAGE && rightSib == SlottedPage.NO_PAGE) {
            // Last entry in the entire tree removed
            pool.unpin(leafFrame);
            freeRawPage(leafPid);
            anchorRemove(EMPTY_ANCHOR);
            firstLeafPageId = SlottedPage.NO_PAGE;
            artRootRef = NO_REF;
            metaDirty = true;
            return oldVal;
        }

        if (remaining == 0 && leftSib == SlottedPage.NO_PAGE) {
            // Leftmost leaf (anchor = []) became empty while rightSib exists -> promote rightSib to anchor []
            pool.unpin(leafFrame);
            promoteRightToFirstLeaf(leafPid, rightSib);
            return oldVal;
        }

        pool.unpinDirty(leafFrame);

        if (remaining == 0 || used < minLeafUsedBytes) {
            if (leftSib != SlottedPage.NO_PAGE && tryMergeLeaves(leftSib, leafPid)) {
                return oldVal;
            }
            if (rightSib != SlottedPage.NO_PAGE) {
                tryMergeLeaves(leafPid, rightSib);
            }
        }
        return oldVal;
    }

    private void promoteRightToFirstLeaf(int oldFirstPid, int rightPid) {
        int rFrame = pool.pin(rightPid);
        byte[] rPage = pool.frameData(rFrame);
        byte[] oldRightAnchor = PrefixLeafPage.readAnchor(rPage);
        int rCount = PrefixLeafPage.slotCount(rPage);
        int rrSib = PrefixLeafPage.rightSibling(rPage);
        byte[][] keys = new byte[rCount][];
        byte[][] vals = new byte[rCount][];
        for (int i = 0; i < rCount; i++) {
            keys[i] = PrefixLeafPage.readFullKey(rPage, i, suffixEncoder, keyDecodeBuf);
            vals[i] = PrefixLeafPage.readValue(rPage, i);
        }
        boolean ok = PrefixLeafPage.rebuildFromSorted(
                rPage, EMPTY_ANCHOR, keys, vals, 0, rCount, SlottedPage.NO_PAGE, rrSib,
                suffixEncoder, hopeScratch, scratch);
        pool.unpinDirty(rFrame);
        if (!ok) {
            throw new IllegalStateException("Promoting right leaf to empty anchor failed");
        }
        firstLeafPageId = rightPid;
        metaDirty = true;
        anchorRemove(oldRightAnchor);
        anchorPut(EMPTY_ANCHOR, rightPid);
        freeRawPage(oldFirstPid);
    }

    /** Merges {@code rightPid} into {@code leftPid}, removes {@code rightPid}'s anchor, and frees {@code rightPid}. */
    private boolean tryMergeLeaves(int leftPid, int rightPid) {
        int lFrame = pool.pin(leftPid);
        int rFrame = pool.pin(rightPid);
        byte[] rightAnchor;
        int rrSib;
        try {
            byte[] lPage = pool.frameData(lFrame);
            byte[] rPage = pool.frameData(rFrame);
            int lCount = PrefixLeafPage.slotCount(lPage);
            int rCount = PrefixLeafPage.slotCount(rPage);
            int total = lCount + rCount;
            byte[] leftAnchor = PrefixLeafPage.readAnchor(lPage);
            rightAnchor = PrefixLeafPage.readAnchor(rPage);
            int llSib = PrefixLeafPage.leftSibling(lPage);
            rrSib = PrefixLeafPage.rightSibling(rPage);

            byte[][] keys = new byte[total][];
            byte[][] vals = new byte[total][];
            for (int i = 0; i < lCount; i++) {
                keys[i] = PrefixLeafPage.readFullKey(lPage, i, suffixEncoder, keyDecodeBuf);
                vals[i] = PrefixLeafPage.readValue(lPage, i);
            }
            for (int i = 0; i < rCount; i++) {
                keys[lCount + i] = PrefixLeafPage.readFullKey(rPage, i, suffixEncoder, keyDecodeBuf);
                vals[lCount + i] = PrefixLeafPage.readValue(rPage, i);
            }
            if (!PrefixLeafPage.rebuildFromSorted(
                    lPage, leftAnchor, keys, vals, 0, total, llSib, rrSib,
                    suffixEncoder, hopeScratch, scratch)) {
                return false;
            }
            pool.markDirty(lFrame);
        } finally {
            pool.unpin(rFrame);
            pool.unpin(lFrame);
        }

        if (rrSib != SlottedPage.NO_PAGE) {
            int rrFrame = pool.pin(rrSib);
            try {
                PrefixLeafPage.setLeftSibling(pool.frameData(rrFrame), leftPid);
                pool.markDirty(rrFrame);
            } finally {
                pool.unpin(rrFrame);
            }
        }

        anchorRemove(rightAnchor);
        freeRawPage(rightPid);
        return true;
    }

    // -------------------------------------------------------------------------
    // Anchor ART Insert / Replace / Remove (only ~N/120..N/290 anchors!)
    // -------------------------------------------------------------------------

    private void anchorPut(byte[] anchor, int leafPageId) {
        if (artRootRef == NO_REF) {
            artRootRef = allocAnchorLeaf(anchor, leafPageId);
            metaDirty = true;
            return;
        }
        long curRef = artRootRef;
        int depth = 0;
        int pathLen = 0;

        while (true) {
            int tag = refTag(curRef);
            if (tag == TAG_ANCHOR_LEAF) {
                int existingPid;
                byte[] existingAnchor;
                int f = pool.pin(refPageId(curRef));
                try {
                    byte[] page = pool.frameData(f);
                    int off = SlabPage.slotOffset(page, refSlotId(curRef));
                    existingPid = SlottedPage.getInt(page, off);
                    int aLen = SlottedPage.getUnsignedShort(page, off + 4);
                    existingAnchor = Arrays.copyOfRange(page, off + 6, off + 6 + aLen);
                } finally {
                    pool.unpin(f);
                }

                if (Arrays.equals(existingAnchor, anchor)) {
                    long updated = updateOrReallocSlabObject(curRef, encodeAnchorLeaf(anchor, leafPageId));
                    if (updated != curRef) {
                        replaceAnchorChildAlongPath(pathLen, updated);
                    }
                    return;
                }

                // Split two distinct anchors into an InternalNode at their LCP >= depth
                int limit = Math.min(existingAnchor.length, anchor.length);
                int m = Arrays.mismatch(existingAnchor, depth, limit, anchor, depth, limit);
                int lcp = (m < 0) ? limit : (depth + m);
                byte[] pfx = Arrays.copyOfRange(existingAnchor, depth, lcp);

                AnchorInternal node = new AnchorInternal(pfx);
                if (existingAnchor.length == lcp) {
                    node.prefixLeafPageId = existingPid;
                    freeSlabObject(curRef);
                } else {
                    node.addChild(existingAnchor[lcp] & 0xFF, curRef);
                }
                if (anchor.length == lcp) {
                    node.prefixLeafPageId = leafPageId;
                } else {
                    node.addChild(anchor[lcp] & 0xFF, allocAnchorLeaf(anchor, leafPageId));
                }
                long newNodeRef = allocSlabObject(TAG_INTERNAL, node.encode());
                replaceAnchorChildAlongPath(pathLen, newNodeRef);
                return;
            }

            // TAG_INTERNAL
            AnchorInternal node = readAnchorInternal(curRef);
            int pLen = node.prefix.length;
            int maxCmp = Math.min(pLen, anchor.length - depth);
            int mismatch = 0;
            while (mismatch < maxCmp && node.prefix[mismatch] == anchor[depth + mismatch]) {
                mismatch++;
            }

            if (mismatch < pLen) {
                byte[] commonPfx = Arrays.copyOf(node.prefix, mismatch);
                int oldByte = node.prefix[mismatch] & 0xFF;
                node.prefix = Arrays.copyOfRange(node.prefix, mismatch + 1, pLen);
                long updatedOld = updateOrReallocSlabObject(curRef, node.encode());

                AnchorInternal parent = new AnchorInternal(commonPfx);
                parent.addChild(oldByte, updatedOld);
                if (depth + mismatch == anchor.length) {
                    parent.prefixLeafPageId = leafPageId;
                } else {
                    parent.addChild(anchor[depth + mismatch] & 0xFF, allocAnchorLeaf(anchor, leafPageId));
                }
                long parentRef = allocSlabObject(TAG_INTERNAL, parent.encode());
                replaceAnchorChildAlongPath(pathLen, parentRef);
                return;
            }

            depth += pLen;
            if (depth == anchor.length) {
                node.prefixLeafPageId = leafPageId;
                long updated = updateOrReallocSlabObject(curRef, node.encode());
                if (updated != curRef) {
                    replaceAnchorChildAlongPath(pathLen, updated);
                }
                return;
            }

            int b = anchor[depth] & 0xFF;
            long childRef = node.getChild(b);
            if (childRef == NO_REF) {
                node.addChild(b, allocAnchorLeaf(anchor, leafPageId));
                long updated = updateOrReallocSlabObject(curRef, node.encode());
                if (updated != curRef) {
                    replaceAnchorChildAlongPath(pathLen, updated);
                }
                return;
            }

            pathRefs[pathLen] = curRef;
            pathBytes[pathLen] = b;
            pathLen++;
            curRef = childRef;
            depth++;
        }
    }

    private void anchorRemove(byte[] anchor) {
        if (artRootRef == NO_REF) {
            return;
        }
        long curRef = artRootRef;
        int depth = 0;
        int pathLen = 0;

        while (curRef != NO_REF) {
            int tag = refTag(curRef);
            if (tag == TAG_ANCHOR_LEAF) {
                freeSlabObject(curRef);
                removeAnchorChildAlongPath(pathLen);
                return;
            }

            AnchorInternal node = readAnchorInternal(curRef);
            depth += node.prefix.length;
            if (depth == anchor.length) {
                node.prefixLeafPageId = SlottedPage.NO_PAGE;
                updateOrCollapseAnchorInternal(curRef, node, pathLen);
                return;
            }
            int b = anchor[depth] & 0xFF;
            long nextRef = node.getChild(b);
            pathRefs[pathLen] = curRef;
            pathBytes[pathLen] = b;
            pathLen++;
            curRef = nextRef;
            depth++;
        }
    }

    private void replaceAnchorChildAlongPath(int pathLen, long newChildRef) {
        long childRef = newChildRef;
        for (int i = pathLen - 1; i >= 0; i--) {
            long parentRef = pathRefs[i];
            int b = pathBytes[i];
            AnchorInternal parent = readAnchorInternal(parentRef);
            parent.setChild(b, childRef);
            long updated = updateOrReallocSlabObject(parentRef, parent.encode());
            if (updated == parentRef) {
                return;
            }
            childRef = updated;
        }
        artRootRef = childRef;
        metaDirty = true;
    }

    private void removeAnchorChildAlongPath(int pathLen) {
        if (pathLen == 0) {
            artRootRef = NO_REF;
            metaDirty = true;
            return;
        }
        long parentRef = pathRefs[pathLen - 1];
        int b = pathBytes[pathLen - 1];
        AnchorInternal parent = readAnchorInternal(parentRef);
        parent.removeChild(b);
        updateOrCollapseAnchorInternal(parentRef, parent, pathLen - 1);
    }

    private void updateOrCollapseAnchorInternal(long nodeRef, AnchorInternal node, int nodeDepthInPath) {
        if (node.childCount == 0 && node.prefixLeafPageId == SlottedPage.NO_PAGE) {
            freeSlabObject(nodeRef);
            removeAnchorChildAlongPath(nodeDepthInPath);
            return;
        }
        if (node.childCount == 0 && node.prefixLeafPageId != SlottedPage.NO_PAGE) {
            // Only exact-prefix anchor remains; reconstruct full anchor from the leaf page itself!
            int leafPid = node.prefixLeafPageId;
            byte[] fullAnchor;
            int lf = pool.pin(leafPid);
            try {
                fullAnchor = PrefixLeafPage.readAnchor(pool.frameData(lf));
            } finally {
                pool.unpin(lf);
            }
            long replacement = allocAnchorLeaf(fullAnchor, leafPid);
            freeSlabObject(nodeRef);
            replaceAnchorChildAlongPath(nodeDepthInPath, replacement);
            return;
        }
        if (node.childCount == 1 && node.prefixLeafPageId == SlottedPage.NO_PAGE) {
            int onlyByte = node.childBytes[0] & 0xFF;
            long onlyChild = node.childRefs[0];
            if (refTag(onlyChild) == TAG_INTERNAL) {
                AnchorInternal child = readAnchorInternal(onlyChild);
                int mergedLen = node.prefix.length + 1 + child.prefix.length;
                if (mergedLen <= maxKeyLength) {
                    byte[] merged = new byte[mergedLen];
                    System.arraycopy(node.prefix, 0, merged, 0, node.prefix.length);
                    merged[node.prefix.length] = (byte) onlyByte;
                    System.arraycopy(child.prefix, 0, merged, node.prefix.length + 1, child.prefix.length);
                    child.prefix = merged;
                    long updatedChild = updateOrReallocSlabObject(onlyChild, child.encode());
                    freeSlabObject(nodeRef);
                    replaceAnchorChildAlongPath(nodeDepthInPath, updatedChild);
                    return;
                }
            } else {
                freeSlabObject(nodeRef);
                replaceAnchorChildAlongPath(nodeDepthInPath, onlyChild);
                return;
            }
        }
        long updated = updateOrReallocSlabObject(nodeRef, node.encode());
        if (updated != nodeRef) {
            replaceAnchorChildAlongPath(nodeDepthInPath, updated);
        }
    }

    // -------------------------------------------------------------------------
    // Sequential Leaf-Chain Full Scan, Range Scan & Stateless Cursor
    // -------------------------------------------------------------------------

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

    @FunctionalInterface
    public interface DecodedEntryVisitor {
        void visit(byte[] keyBuf, int keyOff, int keyLen, byte[] valBuf, int valOff, int valLen);
    }

    /**
     * Zero-allocation sequential leaf-chain scan: routes once via Anchor ART {@code floorLeafPageId}
     * to the starting leaf, then walks {@code rightSibling} pointers decoding full keys into
     * {@code keyDecodeBuf} (zero intermediate {@code byte[]} allocations!).
     */
    public void scanRangeDecoded(byte[] fromInclusive, byte[] toExclusive, DecodedEntryVisitor visitor) {
        ensureOpen();
        Objects.requireNonNull(visitor, "visitor");
        if (artRootRef == NO_REF) {
            return;
        }
        if (fromInclusive != null && toExclusive != null
                && Arrays.compareUnsigned(fromInclusive, toExclusive) >= 0) {
            return;
        }

        int curLeafPid;
        int startSlot;
        if (fromInclusive == null) {
            curLeafPid = firstLeafPageId;
            startSlot = 0;
        } else {
            curLeafPid = floorLeafPageId(fromInclusive, 0, fromInclusive.length);
            int frame = pool.pin(curLeafPid);
            try {
                byte[] p = pool.frameData(frame);
                int pos = PrefixLeafPage.binarySearch(
                        p, fromInclusive, 0, fromInclusive.length, suffixEncoder, hopeScratch);
                if (pos == PrefixLeafPage.ABSENT_UNENCODABLE) {
                    startSlot = PrefixLeafPage.findLowerBoundRaw(p, fromInclusive, false, suffixEncoder, keyDecodeBuf);
                } else {
                    startSlot = (pos >= 0) ? pos : (-pos - 1);
                }
            } finally {
                pool.unpin(frame);
            }
        }

        while (curLeafPid != SlottedPage.NO_PAGE) {
            int frame = pool.pin(curLeafPid);
            int nextLeafPid;
            try {
                byte[] page = pool.frameData(frame);
                int count = PrefixLeafPage.slotCount(page);
                int aLen = PrefixLeafPage.anchorLen(page);
                int pLen = PrefixLeafPage.prefixLen(page);
                int dir = PrefixLeafPage.HEADER_SIZE + aLen + pLen;
                if (pLen > 0) {
                    System.arraycopy(page, PrefixLeafPage.HEADER_SIZE + aLen, keyDecodeBuf, 0, pLen);
                }
                for (int i = startSlot; i < count; i++) {
                    int off = SlottedPage.getUnsignedShort(page, dir + i * PrefixLeafPage.SLOT_SIZE);
                    int len = SlottedPage.getUnsignedShort(page, dir + i * PrefixLeafPage.SLOT_SIZE + 2);
                    int sLen = SlottedPage.getUnsignedShort(page, off);
                    int rawSufLen;
                    if (suffixEncoder == null) {
                        if (sLen > 0) {
                            System.arraycopy(page, off + 2, keyDecodeBuf, pLen, sLen);
                        }
                        rawSufLen = sLen;
                    } else {
                        rawSufLen = suffixEncoder.decodeBytesInto(page, off + 2, sLen, keyDecodeBuf, pLen);
                    }
                    int fullKeyLen = pLen + rawSufLen;
                    if (toExclusive != null
                            && Arrays.compareUnsigned(keyDecodeBuf, 0, fullKeyLen,
                                    toExclusive, 0, toExclusive.length) >= 0) {
                        return;
                    }
                    visitor.visit(keyDecodeBuf, 0, fullKeyLen, page, off + 2 + sLen, len - 2 - sLen);
                }
                nextLeafPid = PrefixLeafPage.rightSibling(page);
            } finally {
                pool.unpin(frame);
            }
            curLeafPid = nextLeafPid;
            startSlot = 0;
        }
    }

    /** Stateless cursor helper for {@link HybridArtDiskMap#entrySet()}. */
    public byte[][] nextEntryAfter(byte[] afterKey) {
        ensureOpen();
        if (artRootRef == NO_REF) {
            return null;
        }
        int curLeafPid;
        int slotIdx;
        if (afterKey == null) {
            curLeafPid = firstLeafPageId;
            slotIdx = 0;
        } else {
            curLeafPid = floorLeafPageId(afterKey, 0, afterKey.length);
            int frame = pool.pin(curLeafPid);
            try {
                byte[] p = pool.frameData(frame);
                int pos = PrefixLeafPage.binarySearch(
                        p, afterKey, 0, afterKey.length, suffixEncoder, hopeScratch);
                if (pos == PrefixLeafPage.ABSENT_UNENCODABLE) {
                    slotIdx = PrefixLeafPage.findLowerBoundRaw(p, afterKey, true, suffixEncoder, keyDecodeBuf);
                } else {
                    slotIdx = (pos >= 0) ? (pos + 1) : (-pos - 1);
                }
            } finally {
                pool.unpin(frame);
            }
        }

        while (curLeafPid != SlottedPage.NO_PAGE) {
            int frame = pool.pin(curLeafPid);
            int nextPid;
            try {
                byte[] page = pool.frameData(frame);
                int count = PrefixLeafPage.slotCount(page);
                if (slotIdx < count) {
                    return new byte[][]{
                            PrefixLeafPage.readFullKey(page, slotIdx, suffixEncoder, keyDecodeBuf),
                            PrefixLeafPage.readValue(page, slotIdx)
                    };
                }
                nextPid = PrefixLeafPage.rightSibling(page);
            } finally {
                pool.unpin(frame);
            }
            curLeafPid = nextPid;
            slotIdx = 0;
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
        this.artRootRef = NO_REF;
        this.firstLeafPageId = SlottedPage.NO_PAGE;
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

        // 1. Free list check
        int curFree = freeListHead;
        int countedFree = 0;
        while (curFree != SlottedPage.NO_PAGE) {
            if (curFree <= 0 || curFree >= totalPages || visitedPages.get(curFree)) {
                throw new AssertionError("Invalid or duplicate free page " + curFree);
            }
            visitedPages.set(curFree);
            countedFree++;
            int f = pool.pin(curFree);
            try {
                byte[] page = pool.frameData(f);
                if (SlottedPage.pageType(page) != SlottedPage.TYPE_FREE) {
                    throw new AssertionError("Free page wrong type at " + curFree);
                }
                curFree = SlottedPage.rightSibling(page);
            } finally {
                pool.unpin(f);
            }
        }
        if (countedFree != freePageCount) {
            throw new AssertionError("freePageCount mismatch");
        }

        if (artRootRef == NO_REF) {
            if (entryCount != 0L || firstLeafPageId != SlottedPage.NO_PAGE) {
                throw new AssertionError("Empty tree metadata mismatch");
            }
            if (visitedPages.cardinality() != totalPages) {
                throw new AssertionError("Orphan pages in empty HybridArt");
            }
            return;
        }

        // 2. Walk Anchor ART and collect anchored leaves in sorted anchor order
        java.util.List<byte[]> artAnchors = new java.util.ArrayList<>();
        java.util.List<Integer> artLeafIds = new java.util.ArrayList<>();
        verifyAnchorSubtree(artRootRef, EMPTY_ANCHOR, visitedPages, slabLiveRefs, artAnchors, artLeafIds);

        if (artAnchors.isEmpty() || artAnchors.getFirst().length != 0) {
            throw new AssertionError("First anchor in Anchor ART must be empty []");
        }

        // 3. Walk doubly-linked leaf chain and confirm exact 1-to-1 match with Anchor ART + prefix bounds
        int curLeaf = firstLeafPageId;
        int prevLeaf = SlottedPage.NO_PAGE;
        int leafIdx = 0;
        long countedEntries = 0L;
        while (curLeaf != SlottedPage.NO_PAGE) {
            if (leafIdx >= artLeafIds.size() || artLeafIds.get(leafIdx) != curLeaf) {
                throw new AssertionError("Leaf chain mismatch with Anchor ART at index " + leafIdx);
            }
            if (visitedPages.get(curLeaf)) {
                throw new AssertionError("Duplicate leaf page " + curLeaf);
            }
            visitedPages.set(curLeaf);
            int f = pool.pin(curLeaf);
            try {
                byte[] page = pool.frameData(f);
                if (PrefixLeafPage.pageType(page) != PrefixLeafPage.TYPE_PREFIX_LEAF) {
                    throw new AssertionError("Leaf page wrong type at " + curLeaf);
                }
                if (PrefixLeafPage.leftSibling(page) != prevLeaf) {
                    throw new AssertionError("Leaf leftSibling mismatch at " + curLeaf);
                }
                byte[] anchor = PrefixLeafPage.readAnchor(page);
                if (!Arrays.equals(anchor, artAnchors.get(leafIdx))) {
                    throw new AssertionError("Leaf anchor mismatch with Anchor ART at " + curLeaf);
                }
                byte[] nextAnchor = (leafIdx + 1 < artAnchors.size()) ? artAnchors.get(leafIdx + 1) : null;
                int count = PrefixLeafPage.slotCount(page);
                byte[] prevKey = null;
                for (int i = 0; i < count; i++) {
                    byte[] k = PrefixLeafPage.readFullKey(page, i, suffixEncoder, keyDecodeBuf);
                    if (Arrays.compareUnsigned(k, anchor) < 0) {
                        throw new AssertionError("Leaf key < anchor at leaf " + curLeaf);
                    }
                    if (nextAnchor != null && Arrays.compareUnsigned(k, nextAnchor) >= 0) {
                        throw new AssertionError("Leaf key >= nextAnchor at leaf " + curLeaf);
                    }
                    if (prevKey != null && Arrays.compareUnsigned(prevKey, k) >= 0) {
                        throw new AssertionError("Leaf keys not strictly sorted at leaf " + curLeaf);
                    }
                    // Verify floorLeafPageId routes this key directly to curLeaf!
                    prevKey = k;
                }
                countedEntries += count;
                prevLeaf = curLeaf;
                curLeaf = PrefixLeafPage.rightSibling(page);
            } finally {
                pool.unpin(f);
            }
            leafIdx++;
        }

        if (leafIdx != artLeafIds.size()) {
            throw new AssertionError("Anchor ART has " + artLeafIds.size() + " leaves != chain length " + leafIdx);
        }
        if (countedEntries != entryCount) {
            throw new AssertionError("entryCount=" + entryCount + " != counted=" + countedEntries);
        }

        // 4. Verify slab live counts & exact page conservation
        for (int pid = 1; pid < totalPages; pid++) {
            if (slabLiveRefs[pid] > 0) {
                int f = pool.pin(pid);
                try {
                    int live = SlabPage.liveCount(pool.frameData(f));
                    if (live != slabLiveRefs[pid]) {
                        throw new AssertionError("Slab page " + pid + " liveCount=" + live
                                + " != reachable=" + slabLiveRefs[pid]);
                    }
                } finally {
                    pool.unpin(f);
                }
            }
        }
        if (visitedPages.cardinality() != totalPages) {
            throw new AssertionError("Page conservation violated: visited="
                    + visitedPages.cardinality() + ", totalPages=" + totalPages);
        }
        if (pool.pinnedFrameCount() != 0) {
            throw new AssertionError("Leaked pinned frames after verify");
        }
    }

    private void verifyAnchorSubtree(
            long ref,
            byte[] path,
            BitSet visitedPages,
            int[] slabLiveRefs,
            java.util.List<byte[]> anchorsOut,
            java.util.List<Integer> leafIdsOut) {
        int tag = refTag(ref);
        int pid = refPageId(ref);
        visitedPages.set(pid);
        slabLiveRefs[pid]++;

        if (tag == TAG_ANCHOR_LEAF) {
            int f = pool.pin(pid);
            try {
                byte[] page = pool.frameData(f);
                int off = SlabPage.slotOffset(page, refSlotId(ref));
                int leafPid = SlottedPage.getInt(page, off);
                int aLen = SlottedPage.getUnsignedShort(page, off + 4);
                byte[] anchor = Arrays.copyOfRange(page, off + 6, off + 6 + aLen);
                if (anchor.length < path.length || !Arrays.equals(anchor, 0, path.length, path, 0, path.length)) {
                    throw new AssertionError("AnchorLeaf does not match path prefix");
                }
                anchorsOut.add(anchor);
                leafIdsOut.add(leafPid);
            } finally {
                pool.unpin(f);
            }
            return;
        }

        AnchorInternal node = readAnchorInternal(ref);
        byte[] fullPfx = new byte[path.length + node.prefix.length];
        System.arraycopy(path, 0, fullPfx, 0, path.length);
        System.arraycopy(node.prefix, 0, fullPfx, path.length, node.prefix.length);

        if (node.prefixLeafPageId != SlottedPage.NO_PAGE) {
            anchorsOut.add(fullPfx);
            leafIdsOut.add(node.prefixLeafPageId);
        }
        for (int i = 0; i < node.childCount; i++) {
            int b = node.childBytes[i] & 0xFF;
            if (i > 0 && (node.childBytes[i - 1] & 0xFF) >= b) {
                throw new AssertionError("AnchorInternal childBytes not sorted");
            }
            byte[] nextPath = Arrays.copyOf(fullPfx, fullPfx.length + 1);
            nextPath[fullPfx.length] = (byte) b;
            verifyAnchorSubtree(node.childRefs[i], nextPath, visitedPages, slabLiveRefs, anchorsOut, leafIdsOut);
        }
    }

    // -------------------------------------------------------------------------
    // Anchor Internal Node Fast Bitmapped Lookup / Predecessor / Max
    // -------------------------------------------------------------------------

    private static long lookupInternalChild(byte[] page, int off, int pLen, int keyByte) {
        byte kind = page[off];
        int count = SlottedPage.getUnsignedShort(page, off + 2);
        int body = off + INTERNAL_HEADER_SIZE + pLen;
        return switch (kind) {
            case KIND_NODE8 -> {
                long w = (long) LONG_LE.get(page, body);
                long eq = w ^ ((keyByte & 0xFFL) * SWAR_ONES);
                long m = (eq - SWAR_ONES) & ~eq & SWAR_HIGH;
                if (m == 0L) yield NO_REF;
                int idx = Long.numberOfTrailingZeros(m) >>> 3;
                yield (idx < count) ? (long) LONG_BE.get(page, body + 8 + (idx << 3)) : NO_REF;
            }
            case KIND_NODEP -> {
                // body[0..3] = byte[4] prefixCnt; body[4..35] = long[4] bitmap256; body[36..] = long[count] childRefs
                int word = keyByte >>> 6;
                long w = (long) LONG_BE.get(page, body + 4 + (word << 3));
                if (((w >>> keyByte) & 1L) == 0L) yield NO_REF;
                int rank = (page[body + word] & 0xFF) + Long.bitCount(w & ((1L << keyByte) - 1L));
                yield (long) LONG_BE.get(page, body + 36 + (rank << 3));
            }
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
                // body[0..31] = 256-bit bitmap; body[32..287] = byte[256] idx; body[288..] = long[48]
                int idx = page[body + 32 + keyByte];
                yield (idx < 0) ? NO_REF : (long) LONG_BE.get(page, body + 288 + (idx << 3));
            }
            case KIND_NODE256 -> {
                // body[0..31] = 256-bit bitmap; body[32..] = long[256]
                yield (long) LONG_BE.get(page, body + 32 + (keyByte << 3));
            }
            default -> throw new IllegalStateException("Corrupt AnchorInternal kind " + kind);
        };
    }

    /** Returns child ref for the largest branch byte strictly {@code < keyByte}, or {@code NO_REF}. */
    private static long lookupInternalPrevChild(byte[] page, int off, int pLen, int keyByte) {
        if (keyByte == 0) {
            return NO_REF;
        }
        byte kind = page[off];
        int count = SlottedPage.getUnsignedShort(page, off + 2);
        if (count == 0) {
            return NO_REF;
        }
        int body = off + INTERNAL_HEADER_SIZE + pLen;
        return switch (kind) {
            case KIND_NODE8 -> {
                int best = -1;
                for (int i = 0; i < count; i++) {
                    if ((page[body + i] & 0xFF) < keyByte) {
                        best = i;
                    } else {
                        break;
                    }
                }
                yield (best < 0) ? NO_REF : (long) LONG_BE.get(page, body + 8 + (best << 3));
            }
            case KIND_NODEP -> {
                // Rank of keyByte = exact count of set bits strictly < keyByte -> predecessor is childRefs[rank - 1]!
                int word = keyByte >>> 6;
                long w = (long) LONG_BE.get(page, body + 4 + (word << 3));
                int rank = (page[body + word] & 0xFF) + Long.bitCount(w & ((1L << keyByte) - 1L));
                yield (rank == 0) ? NO_REF : (long) LONG_BE.get(page, body + 36 + ((rank - 1) << 3));
            }
            case KIND_NODE4 -> {
                int best = -1;
                for (int i = 0; i < count; i++) {
                    if ((page[body + i] & 0xFF) < keyByte) {
                        best = i;
                    } else {
                        break;
                    }
                }
                yield (best < 0) ? NO_REF : (long) LONG_BE.get(page, body + 4 + (best << 3));
            }
            case KIND_NODE16 -> {
                int lo = 0;
                int hi = count;
                while (lo < hi) {
                    int mid = (lo + hi) >>> 1;
                    if ((page[body + mid] & 0xFF) < keyByte) {
                        lo = mid + 1;
                    } else {
                        hi = mid;
                    }
                }
                int best = lo - 1;
                yield (best < 0) ? NO_REF : (long) LONG_BE.get(page, body + 16 + (best << 3));
            }
            case KIND_NODE48 -> {
                int prevB = prevBit256(page, body, keyByte);
                if (prevB < 0) {
                    yield NO_REF;
                }
                int idx = page[body + 32 + prevB];
                yield (long) LONG_BE.get(page, body + 288 + (idx << 3));
            }
            case KIND_NODE256 -> {
                int prevB = prevBit256(page, body, keyByte);
                yield (prevB < 0) ? NO_REF : (long) LONG_BE.get(page, body + 32 + (prevB << 3));
            }
            default -> throw new IllegalStateException("Corrupt AnchorInternal kind " + kind);
        };
    }

    /** Returns child ref for the maximum branch byte in this non-empty internal node. */
    private static long lookupInternalMaxChild(byte[] page, int off, int pLen) {
        byte kind = page[off];
        int count = SlottedPage.getUnsignedShort(page, off + 2);
        int body = off + INTERNAL_HEADER_SIZE + pLen;
        return switch (kind) {
            case KIND_NODE8 -> (long) LONG_BE.get(page, body + 8 + ((count - 1) << 3));
            case KIND_NODEP -> (long) LONG_BE.get(page, body + 36 + ((count - 1) << 3));
            case KIND_NODE4 -> (long) LONG_BE.get(page, body + 4 + ((count - 1) << 3));
            case KIND_NODE16 -> (long) LONG_BE.get(page, body + 16 + ((count - 1) << 3));
            case KIND_NODE48 -> {
                int maxB = maxBit256(page, body);
                int idx = page[body + 32 + maxB];
                yield (long) LONG_BE.get(page, body + 288 + (idx << 3));
            }
            case KIND_NODE256 -> {
                int maxB = maxBit256(page, body);
                yield (long) LONG_BE.get(page, body + 32 + (maxB << 3));
            }
            default -> throw new IllegalStateException("Corrupt AnchorInternal kind " + kind);
        };
    }

    /** O(1) largest set bit strictly {@code < keyByte} in a 256-bit bitmap stored as 4 BE longs at {@code bmOff}. */
    private static int prevBit256(byte[] page, int bmOff, int keyByte) {
        int b = keyByte - 1;
        int wIdx = b >>> 6;
        int bit = b & 63;
        long w = ((long) LONG_BE.get(page, bmOff + (wIdx << 3))) & (-1L >>> (63 - bit));
        if (w != 0L) {
            return (wIdx << 6) | (63 - Long.numberOfLeadingZeros(w));
        }
        for (int i = wIdx - 1; i >= 0; i--) {
            long wi = (long) LONG_BE.get(page, bmOff + (i << 3));
            if (wi != 0L) {
                return (i << 6) | (63 - Long.numberOfLeadingZeros(wi));
            }
        }
        return -1;
    }

    private static int maxBit256(byte[] page, int bmOff) {
        for (int i = 3; i >= 0; i--) {
            long wi = (long) LONG_BE.get(page, bmOff + (i << 3));
            if (wi != 0L) {
                return (i << 6) | (63 - Long.numberOfLeadingZeros(wi));
            }
        }
        return -1;
    }

    private AnchorInternal readAnchorInternal(long ref) {
        int frame = pool.pin(refPageId(ref));
        try {
            byte[] page = pool.frameData(frame);
            int off = SlabPage.slotOffset(page, refSlotId(ref));
            byte kind = page[off];
            int count = SlottedPage.getUnsignedShort(page, off + 2);
            int pLen = SlottedPage.getUnsignedShort(page, off + 4);
            int pLeafPid = SlottedPage.getInt(page, off + 8);
            byte[] pfx = Arrays.copyOfRange(page, off + INTERNAL_HEADER_SIZE, off + INTERNAL_HEADER_SIZE + pLen);
            int body = off + INTERNAL_HEADER_SIZE + pLen;

            AnchorInternal node = new AnchorInternal(pfx, pLeafPid, count);
            switch (kind) {
                case KIND_NODE8 -> {
                    for (int i = 0; i < count; i++) {
                        node.childBytes[i] = page[body + i];
                        node.childRefs[i] = (long) LONG_BE.get(page, body + 8 + (i << 3));
                    }
                }
                case KIND_NODEP -> {
                    int out = 0;
                    for (int w = 0; w < 4; w++) {
                        long bits = (long) LONG_BE.get(page, body + 4 + (w << 3));
                        while (bits != 0L) {
                            int b = (w << 6) | Long.numberOfTrailingZeros(bits);
                            node.childBytes[out] = (byte) b;
                            node.childRefs[out] = (long) LONG_BE.get(page, body + 36 + (out << 3));
                            bits &= bits - 1L;
                            out++;
                        }
                    }
                }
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
                        int idx = page[body + 32 + b];
                        if (idx >= 0) {
                            node.childBytes[out] = (byte) b;
                            node.childRefs[out] = (long) LONG_BE.get(page, body + 288 + (idx << 3));
                            out++;
                        }
                    }
                }
                case KIND_NODE256 -> {
                    int out = 0;
                    for (int b = 0; b < 256; b++) {
                        long ch = (long) LONG_BE.get(page, body + 32 + (b << 3));
                        if (ch != NO_REF) {
                            node.childBytes[out] = (byte) b;
                            node.childRefs[out] = ch;
                            out++;
                        }
                    }
                }
                default -> throw new IllegalStateException("Corrupt AnchorInternal kind " + kind);
            }
            return node;
        } finally {
            pool.unpin(frame);
        }
    }

    private static final class AnchorInternal {
        byte[] prefix;
        int prefixLeafPageId;
        int childCount;
        byte[] childBytes;
        long[] childRefs;

        AnchorInternal(byte[] prefix) {
            this.prefix = prefix;
            this.prefixLeafPageId = SlottedPage.NO_PAGE;
            this.childCount = 0;
            this.childBytes = new byte[4];
            this.childRefs = new long[4];
        }

        AnchorInternal(byte[] prefix, int prefixLeafPageId, int childCount) {
            this.prefix = prefix;
            this.prefixLeafPageId = prefixLeafPageId;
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
                throw new IllegalStateException("Child byte " + b + " not found");
            }
            int tail = childCount - pos - 1;
            if (tail > 0) {
                System.arraycopy(childBytes, pos + 1, childBytes, pos, tail);
                System.arraycopy(childRefs, pos + 1, childRefs, pos, tail);
            }
            childCount--;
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
            if (childCount <= 8) {
                kind = KIND_NODE8;
                bodySize = 8 + childCount * 8;
            } else {
                kind = KIND_NODEP;
                bodySize = 36 + childCount * 8;
            }

            int pLen = prefix.length;
            byte[] out = new byte[INTERNAL_HEADER_SIZE + pLen + bodySize];
            out[0] = kind;
            SlottedPage.putUnsignedShort(out, 2, childCount);
            SlottedPage.putUnsignedShort(out, 4, pLen);
            SlottedPage.putInt(out, 8, prefixLeafPageId);
            if (pLen > 0) {
                System.arraycopy(prefix, 0, out, INTERNAL_HEADER_SIZE, pLen);
            }
            int body = INTERNAL_HEADER_SIZE + pLen;
            switch (kind) {
                case KIND_NODE8 -> {
                    for (int i = 0; i < childCount; i++) {
                        out[body + i] = childBytes[i];
                        LONG_BE.set(out, body + 8 + (i << 3), childRefs[i]);
                    }
                }
                case KIND_NODEP -> {
                    long bm0 = 0L, bm1 = 0L, bm2 = 0L, bm3 = 0L;
                    for (int i = 0; i < childCount; i++) {
                        int b = childBytes[i] & 0xFF;
                        switch (b >>> 6) {
                            case 0 -> bm0 |= (1L << (b & 63));
                            case 1 -> bm1 |= (1L << (b & 63));
                            case 2 -> bm2 |= (1L << (b & 63));
                            case 3 -> bm3 |= (1L << (b & 63));
                        }
                        LONG_BE.set(out, body + 36 + (i << 3), childRefs[i]);
                    }
                    int c0 = Long.bitCount(bm0);
                    int c1 = c0 + Long.bitCount(bm1);
                    int c2 = c1 + Long.bitCount(bm2);
                    out[body] = 0;
                    out[body + 1] = (byte) c0;
                    out[body + 2] = (byte) c1;
                    out[body + 3] = (byte) c2;
                    LONG_BE.set(out, body + 4, bm0);
                    LONG_BE.set(out, body + 12, bm1);
                    LONG_BE.set(out, body + 20, bm2);
                    LONG_BE.set(out, body + 28, bm3);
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
            throw new IllegalStateException("HybridArtEngine is closed");
        }
    }
}

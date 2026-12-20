package io.github.maps.impl.bptree;

import io.github.maps.disk.BufferPool;
import io.github.maps.disk.OrderedByteStore;
import io.github.maps.disk.PageStore;
import io.github.maps.disk.SlottedPage;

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
 * Standard on-disk B+-Tree engine operating on variable-length {@code byte[]} keys and values
 * over fixed-size slotted pages and a Clock {@link BufferPool}.
 *
 * <h3>Design Summary</h3>
 * <ul>
 *   <li><b>Page 0 (Meta Page)</b>: magic {@code "BPT1"}, format version, {@code pageSize},
 *       {@code rootPageId}, {@code firstLeafPageId}, {@code height}, {@code entryCount},
 *       {@code freeListHead}, {@code freePageCount}, {@code totalPages}, and CRC32 checksum.</li>
 *   <li><b>Leaf Pages</b>: sorted slotted pages linked in a doubly-linked chain
 *       ({@code leftSibling} / {@code rightSibling}) for O(1)-per-step sorted &amp; range scans.
 *       Record format: {@code [u16 keyLen][keyBytes][valueBytes]}.</li>
 *   <li><b>Internal Pages</b>: {@code extraInt = leftmostChild (p0)} plus sorted slots
 *       {@code [i32 rightChild][sepKeyBytes]}, matching the formal model in
 *       {@code formal/bptree/BPlusTree/Tree.lean}.</li>
 *   <li><b>Mutations</b>: byte-balanced splits on overflow; borrow-from-right, borrow-from-left,
 *       sibling merge, and root collapse on underflow; singly-linked free-page list for space reuse.</li>
 * </ul>
 */
public final class BPlusTreeEngine implements OrderedByteStore {

    private static final int MAGIC = 0x42505431; // "BPT1"
    private static final int FORMAT_VERSION = 1;
    private static final int META_PAGE_ID = 0;

    // Meta page field offsets
    private static final int META_OFF_MAGIC = 0;
    private static final int META_OFF_VERSION = 4;
    private static final int META_OFF_PAGE_SIZE = 8;
    private static final int META_OFF_ROOT = 12;
    private static final int META_OFF_FIRST_LEAF = 16;
    private static final int META_OFF_HEIGHT = 20;
    private static final int META_OFF_ENTRY_COUNT = 24;
    private static final int META_OFF_FREE_HEAD = 32;
    private static final int META_OFF_FREE_COUNT = 36;
    private static final int META_OFF_TOTAL_PAGES = 40;
    private static final int META_OFF_CRC32 = 44;

    private static final int MAX_TREE_HEIGHT = 32;

    private static final VarHandle LONG_BE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.BIG_ENDIAN);

    private final BufferPool pool;
    private final int pageSize;
    private final int usableCapacity;
    private final int minUsedBytes;
    private final int maxKeyLength;
    private final int maxLeafRecordLength;

    // Reusable per-engine buffers (single-threaded engine)
    private final byte[] scratch;
    private final int[] pathPages = new int[MAX_TREE_HEIGHT];
    private final int[] pathChildIdx = new int[MAX_TREE_HEIGHT];

    // Persistent tree metadata (flushed to Page 0 on flush/sync/close)
    private int rootPageId;
    private int firstLeafPageId;
    private int height;
    private long entryCount;
    private int freeListHead;
    private int freePageCount;
    private int totalPages;
    private boolean metaDirty;
    private boolean closed;

    public static BPlusTreeEngine open(Path file, BPlusTreeConfig config) {
        Objects.requireNonNull(file, "file");
        Objects.requireNonNull(config, "config");
        PageStore store = PageStore.open(file, config.storageMode(), config.pageSize());
        return new BPlusTreeEngine(new BufferPool(store, config.bufferPoolPages()));
    }

    public static BPlusTreeEngine open(PageStore store, int bufferPoolPages) {
        Objects.requireNonNull(store, "store");
        return new BPlusTreeEngine(new BufferPool(store, bufferPoolPages));
    }

    public BPlusTreeEngine(BufferPool pool) {
        this.pool = Objects.requireNonNull(pool, "pool");
        this.pageSize = pool.pageSize();
        this.usableCapacity = SlottedPage.usableCapacity(pageSize);
        this.minUsedBytes = (usableCapacity * 2) / 5; // 40% occupancy threshold for hysteresis
        this.maxKeyLength = Math.min(512, (usableCapacity / 8) - 8);
        this.maxLeafRecordLength = (usableCapacity / 3) - SlottedPage.SLOT_SIZE;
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

    public int height() {
        return height;
    }

    public int freePageCount() {
        return freePageCount;
    }

    public int maxKeyLength() {
        return maxKeyLength;
    }

    public int maxLeafRecordLength() {
        return maxLeafRecordLength;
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
    // Meta Page Initialization & Persistence
    // -------------------------------------------------------------------------

    private void initNewStore() {
        int metaFrame = pool.allocateNewPage();
        int pid = pool.pageId(metaFrame);
        if (pid != META_PAGE_ID) {
            pool.unpin(metaFrame);
            throw new IllegalStateException("Expected meta page id 0, got " + pid);
        }
        this.rootPageId = SlottedPage.NO_PAGE;
        this.firstLeafPageId = SlottedPage.NO_PAGE;
        this.height = 0;
        this.entryCount = 0;
        this.freeListHead = SlottedPage.NO_PAGE;
        this.freePageCount = 0;
        this.totalPages = 1;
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
                        String.format("Invalid B+-Tree file magic: 0x%08x (expected 0x%08x)", magic, MAGIC));
            }
            int version = SlottedPage.getInt(buf, META_OFF_VERSION);
            if (version != FORMAT_VERSION) {
                throw new IllegalStateException("Unsupported B+-Tree format version: " + version);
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
                        String.format("Meta page checksum mismatch: stored 0x%08x != computed 0x%08x",
                                expectedCrc, actualCrc));
            }
            this.rootPageId = SlottedPage.getInt(buf, META_OFF_ROOT);
            this.firstLeafPageId = SlottedPage.getInt(buf, META_OFF_FIRST_LEAF);
            this.height = SlottedPage.getInt(buf, META_OFF_HEIGHT);
            this.entryCount = (long) LONG_BE.get(buf, META_OFF_ENTRY_COUNT);
            this.freeListHead = SlottedPage.getInt(buf, META_OFF_FREE_HEAD);
            this.freePageCount = SlottedPage.getInt(buf, META_OFF_FREE_COUNT);
            this.totalPages = SlottedPage.getInt(buf, META_OFF_TOTAL_PAGES);
            if (this.totalPages > pool.storePageCount()) {
                throw new IllegalStateException(
                        "Truncated B+-Tree file: meta totalPages=" + totalPages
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
        SlottedPage.putInt(buf, META_OFF_ROOT, rootPageId);
        SlottedPage.putInt(buf, META_OFF_FIRST_LEAF, firstLeafPageId);
        SlottedPage.putInt(buf, META_OFF_HEIGHT, height);
        LONG_BE.set(buf, META_OFF_ENTRY_COUNT, entryCount);
        SlottedPage.putInt(buf, META_OFF_FREE_HEAD, freeListHead);
        SlottedPage.putInt(buf, META_OFF_FREE_COUNT, freePageCount);
        SlottedPage.putInt(buf, META_OFF_TOTAL_PAGES, totalPages);
        SlottedPage.putInt(buf, META_OFF_CRC32, computeMetaCrc(buf));
    }

    private static int computeMetaCrc(byte[] buf) {
        CRC32 crc = new CRC32();
        crc.update(buf, 0, META_OFF_CRC32);
        return (int) crc.getValue();
    }

    // -------------------------------------------------------------------------
    // Page Allocation & Free-List Reuse (matching formal/bptree/BPlusTree/PageAlloc.lean)
    // -------------------------------------------------------------------------

    /**
     * Allocates and pins a fresh page initialized with {@code pageType}, reusing from the
     * free-page list when non-empty. Caller must unpin the returned frame.
     */
    private int allocTreePage(short pageType) {
        int frame;
        if (freeListHead != SlottedPage.NO_PAGE) {
            int reusedId = freeListHead;
            frame = pool.pin(reusedId);
            byte[] page = pool.frameData(frame);
            freeListHead = SlottedPage.rightSibling(page);
            freePageCount--;
            SlottedPage.init(page, pageType);
            pool.markDirty(frame);
        } else {
            frame = pool.allocateNewPage();
            SlottedPage.init(pool.frameData(frame), pageType);
            totalPages++;
        }
        metaDirty = true;
        return frame;
    }

    /** Returns an unpinned page to the head of the singly-linked free-page list. */
    private void freeTreePage(int pageId) {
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

    // -------------------------------------------------------------------------
    // Point Lookup & Contains
    // -------------------------------------------------------------------------

    @Override
    public byte[] getBytes(byte[] key) {
        ensureOpen();
        Objects.requireNonNull(key, "key");
        return getBytes(key, 0, key.length);
    }

    public byte[] getBytes(byte[] key, int keyOff, int keyLen) {
        ensureOpen();
        Objects.requireNonNull(key, "key");
        if (rootPageId == SlottedPage.NO_PAGE) {
            return null;
        }
        int leafFrame = descendToLeaf(key, keyOff, keyLen);
        try {
            byte[] page = pool.frameData(leafFrame);
            int idx = binarySearchLeaf(page, key, keyOff, keyLen);
            if (idx < 0) {
                return null;
            }
            return readLeafValue(page, idx);
        } finally {
            pool.unpin(leafFrame);
        }
    }

    @Override
    public boolean containsKeyBytes(byte[] key) {
        ensureOpen();
        Objects.requireNonNull(key, "key");
        return containsKeyBytes(key, 0, key.length);
    }

    public boolean containsKeyBytes(byte[] key, int keyOff, int keyLen) {
        ensureOpen();
        Objects.requireNonNull(key, "key");
        if (rootPageId == SlottedPage.NO_PAGE) {
            return false;
        }
        int leafFrame = descendToLeaf(key, keyOff, keyLen);
        try {
            return binarySearchLeaf(pool.frameData(leafFrame), key, keyOff, keyLen) >= 0;
        } finally {
            pool.unpin(leafFrame);
        }
    }

    /**
     * Looks up {@code key[keyOff .. keyOff + keyLen - 1]} and invokes a zero-copy decoder directly
     * on the pinned leaf page buffer, avoiding intermediate {@code byte[]} allocations.
     */
    public <R> R getDecoded(byte[] key, int keyOff, int keyLen, SliceDecoder<R> decoder) {
        ensureOpen();
        Objects.requireNonNull(key, "key");
        if (rootPageId == SlottedPage.NO_PAGE) {
            return null;
        }
        int leafFrame = descendToLeaf(key, keyOff, keyLen);
        try {
            byte[] page = pool.frameData(leafFrame);
            int idx = binarySearchLeaf(page, key, keyOff, keyLen);
            if (idx < 0) {
                return null;
            }
            int off = SlottedPage.slotOffset(page, idx);
            int len = SlottedPage.slotLength(page, idx);
            int kLen = SlottedPage.getUnsignedShort(page, off);
            return decoder.decode(page, off + 2 + kLen, len - 2 - kLen);
        } finally {
            pool.unpin(leafFrame);
        }
    }

    public <R> R getDecoded(byte[] key, SliceDecoder<R> decoder) {
        Objects.requireNonNull(key, "key");
        return getDecoded(key, 0, key.length, decoder);
    }

    @FunctionalInterface
    public interface SliceDecoder<R> {
        R decode(byte[] buf, int offset, int length);
    }

    /** Descends from root to leaf without recording path (only 1 frame pinned at any instant). */
    private int descendToLeaf(byte[] key, int keyOff, int keyLen) {
        int curPageId = rootPageId;
        while (true) {
            int frame = pool.pin(curPageId);
            byte[] page = pool.frameData(frame);
            short type = SlottedPage.pageType(page);
            if (type == SlottedPage.TYPE_LEAF) {
                return frame;
            }
            if (type != SlottedPage.TYPE_INTERNAL) {
                pool.unpin(frame);
                throw new IllegalStateException("Corrupt page " + curPageId + ": type=" + type);
            }
            int childIdx = routeInternalChild(page, key, keyOff, keyLen);
            int nextPageId = internalChildAt(page, childIdx);
            pool.unpin(frame);
            curPageId = nextPageId;
        }
    }

    private int descendToLeaf(byte[] key) {
        return descendToLeaf(key, 0, key.length);
    }

    /**
     * Descends from root to leaf, recording {@code pathPages[0..depth]} and
     * {@code pathChildIdx[0..depth-1]}. Returns {@code depth} ({@code 0} when root is a leaf).
     */
    private int descendWithPath(byte[] key) {
        int curPageId = rootPageId;
        int depth = 0;
        while (true) {
            pathPages[depth] = curPageId;
            int frame = pool.pin(curPageId);
            byte[] page = pool.frameData(frame);
            short type = SlottedPage.pageType(page);
            if (type == SlottedPage.TYPE_LEAF) {
                pool.unpin(frame);
                return depth;
            }
            if (type != SlottedPage.TYPE_INTERNAL) {
                pool.unpin(frame);
                throw new IllegalStateException("Corrupt page " + curPageId + ": type=" + type);
            }
            int childIdx = routeInternalChild(page, key);
            pathChildIdx[depth] = childIdx;
            int nextPageId = internalChildAt(page, childIdx);
            pool.unpin(frame);
            curPageId = nextPageId;
            depth++;
            if (depth >= MAX_TREE_HEIGHT) {
                throw new IllegalStateException("B+-Tree exceeded max height " + MAX_TREE_HEIGHT);
            }
        }
    }

    // -------------------------------------------------------------------------
    // Insert & Update
    // -------------------------------------------------------------------------

    @Override
    public byte[] putBytes(byte[] key, byte[] value) {
        ensureOpen();
        validateEntrySizes(key, value);

        int recordLen = 2 + key.length + value.length;

        if (rootPageId == SlottedPage.NO_PAGE) {
            int rootFrame = allocTreePage(SlottedPage.TYPE_LEAF);
            int pid = pool.pageId(rootFrame);
            try {
                byte[] page = pool.frameData(rootFrame);
                int off = SlottedPage.allocateSlotForInsert(page, 0, recordLen, scratch);
                writeLeafRecord(page, off, key, value);
                pool.markDirty(rootFrame);
            } finally {
                pool.unpin(rootFrame);
            }
            rootPageId = pid;
            firstLeafPageId = pid;
            height = 1;
            entryCount = 1;
            metaDirty = true;
            return null;
        }

        int depth = descendWithPath(key);
        int leafPageId = pathPages[depth];
        int leafFrame = pool.pin(leafPageId);
        byte[] leafPage = pool.frameData(leafFrame);

        int pos = binarySearchLeaf(leafPage, key);
        if (pos >= 0) {
            // Existing key: return old value, update in-place or split if value grew past page capacity
            byte[] oldVal = readLeafValue(leafPage, pos);
            int off = SlottedPage.allocateSlotForUpdate(leafPage, pos, recordLen, scratch);
            if (off >= 0) {
                writeLeafRecord(leafPage, off, key, value);
                pool.unpinDirty(leafFrame);
                return oldVal;
            }
            // Value grew too large for current leaf -> split leaf with replacement
            splitLeafAndPropagate(leafFrame, leafPageId, depth, pos, true, key, value);
            return oldVal;
        }

        // New key insertion
        int insertSlot = -pos - 1;
        int off = SlottedPage.allocateSlotForInsert(leafPage, insertSlot, recordLen, scratch);
        if (off >= 0) {
            writeLeafRecord(leafPage, off, key, value);
            pool.unpinDirty(leafFrame);
            entryCount++;
            metaDirty = true;
            return null;
        }

        // Leaf full -> split leaf and propagate separator upward
        splitLeafAndPropagate(leafFrame, leafPageId, depth, insertSlot, false, key, value);
        entryCount++;
        metaDirty = true;
        return null;
    }

    /**
     * Splits {@code leftPageId} (currently pinned at {@code leftFrame}) while either replacing
     * {@code targetSlot} ({@code isReplace = true}) or inserting at {@code targetSlot}
     * ({@code isReplace = false}). Unpins {@code leftFrame} before returning.
     */
    private void splitLeafAndPropagate(
            int leftFrame,
            int leftPageId,
            int depth,
            int targetSlot,
            boolean isReplace,
            byte[] newKey,
            byte[] newValue) {
        byte[] leftPage = pool.frameData(leftFrame);
        int oldCount = SlottedPage.slotCount(leftPage);
        int total = isReplace ? oldCount : oldCount + 1;

        byte[][] keys = new byte[total][];
        byte[][] vals = new byte[total][];
        int totalPayloadBytes = 0;

        int src = 0;
        for (int dst = 0; dst < total; dst++) {
            if (dst == targetSlot) {
                keys[dst] = newKey;
                vals[dst] = newValue;
                if (isReplace) {
                    src++;
                }
            } else {
                keys[dst] = readLeafKey(leftPage, src);
                vals[dst] = readLeafValue(leftPage, src);
                src++;
            }
            totalPayloadBytes += SlottedPage.SLOT_SIZE + 2 + keys[dst].length + vals[dst].length;
        }

        // Byte-balanced split point clamped to [1, total - 1]
        int halfBytes = totalPayloadBytes / 2;
        int acc = 0;
        int splitIdx = 1;
        for (int i = 0; i < total - 1; i++) {
            int entryBytes = SlottedPage.SLOT_SIZE + 2 + keys[i].length + vals[i].length;
            if (i >= 1 && acc + entryBytes > halfBytes) {
                break;
            }
            acc += entryBytes;
            splitIdx = i + 1;
        }

        int oldLeftSib = SlottedPage.leftSibling(leftPage);
        int oldRightSib = SlottedPage.rightSibling(leftPage);

        int rightFrame = allocTreePage(SlottedPage.TYPE_LEAF);
        int rightPageId = pool.pageId(rightFrame);
        byte[] rightPage = pool.frameData(rightFrame);

        // Rebuild left leaf [0 .. splitIdx - 1]
        SlottedPage.init(leftPage, SlottedPage.TYPE_LEAF);
        SlottedPage.setLeftSibling(leftPage, oldLeftSib);
        SlottedPage.setRightSibling(leftPage, rightPageId);
        for (int i = 0; i < splitIdx; i++) {
            int recLen = 2 + keys[i].length + vals[i].length;
            int off = SlottedPage.allocateSlotForInsert(leftPage, i, recLen, scratch);
            if (off < 0) {
                pool.unpinDirty(rightFrame);
                pool.unpinDirty(leftFrame);
                throw new IllegalStateException("Left leaf overflow during split");
            }
            writeLeafRecord(leftPage, off, keys[i], vals[i]);
        }

        // Populate right leaf [splitIdx .. total - 1]
        SlottedPage.setLeftSibling(rightPage, leftPageId);
        SlottedPage.setRightSibling(rightPage, oldRightSib);
        for (int i = splitIdx; i < total; i++) {
            int recLen = 2 + keys[i].length + vals[i].length;
            int off = SlottedPage.allocateSlotForInsert(rightPage, i - splitIdx, recLen, scratch);
            if (off < 0) {
                pool.unpinDirty(rightFrame);
                pool.unpinDirty(leftFrame);
                throw new IllegalStateException("Right leaf overflow during split");
            }
            writeLeafRecord(rightPage, off, keys[i], vals[i]);
        }

        byte[] sepKey = keys[splitIdx];

        pool.unpinDirty(rightFrame);
        pool.unpinDirty(leftFrame);

        // Update oldRightSib.leftSibling -> rightPageId
        if (oldRightSib != SlottedPage.NO_PAGE) {
            int oldRightFrame = pool.pin(oldRightSib);
            try {
                SlottedPage.setLeftSibling(pool.frameData(oldRightFrame), rightPageId);
                pool.markDirty(oldRightFrame);
            } finally {
                pool.unpin(oldRightFrame);
            }
        }

        insertSeparatorUpward(depth - 1, leftPageId, sepKey, rightPageId);
    }

    /**
     * Inserts {@code (sepKey, rightChildId)} into the parent at {@code parentDepth}
     * (or allocates a new root if {@code parentDepth < 0}).
     */
    private void insertSeparatorUpward(int parentDepth, int leftChildId, byte[] sepKey, int rightChildId) {
        if (parentDepth < 0) {
            int newRootFrame = allocTreePage(SlottedPage.TYPE_INTERNAL);
            int newRootId = pool.pageId(newRootFrame);
            try {
                byte[] rootPage = pool.frameData(newRootFrame);
                SlottedPage.setExtraInt(rootPage, leftChildId);
                int off = SlottedPage.allocateSlotForInsert(rootPage, 0, 4 + sepKey.length, scratch);
                writeInternalRecord(rootPage, off, rightChildId, sepKey);
                pool.markDirty(newRootFrame);
            } finally {
                pool.unpin(newRootFrame);
            }
            rootPageId = newRootId;
            height++;
            metaDirty = true;
            return;
        }

        int parentPageId = pathPages[parentDepth];
        int insertSlot = pathChildIdx[parentDepth];
        int parentFrame = pool.pin(parentPageId);
        byte[] parentPage = pool.frameData(parentFrame);

        int recLen = 4 + sepKey.length;
        int off = SlottedPage.allocateSlotForInsert(parentPage, insertSlot, recLen, scratch);
        if (off >= 0) {
            writeInternalRecord(parentPage, off, rightChildId, sepKey);
            pool.unpinDirty(parentFrame);
            return;
        }

        // Parent internal node full -> split internal node around middle separator
        splitInternalAndPropagate(parentFrame, parentPageId, parentDepth, insertSlot, false, sepKey, rightChildId);
    }

    /**
     * Splits an internal node at {@code nodeDepth} while inserting or replacing at {@code targetSlot}.
     * Unpins {@code nodeFrame} before returning.
     */
    private void splitInternalAndPropagate(
            int nodeFrame,
            int nodePageId,
            int nodeDepth,
            int targetSlot,
            boolean isReplace,
            byte[] newSepKey,
            int newRightChild) {
        byte[] leftPage = pool.frameData(nodeFrame);
        int oldCount = SlottedPage.slotCount(leftPage);
        int p0 = SlottedPage.extraInt(leftPage);
        int total = isReplace ? oldCount : oldCount + 1;

        byte[][] keys = new byte[total][];
        int[] rightChildren = new int[total];
        int totalBytes = 0;

        int src = 0;
        for (int dst = 0; dst < total; dst++) {
            if (dst == targetSlot) {
                keys[dst] = newSepKey;
                rightChildren[dst] = newRightChild;
                if (isReplace) {
                    src++;
                }
            } else {
                keys[dst] = readInternalKey(leftPage, src);
                rightChildren[dst] = internalRightChild(leftPage, src);
                src++;
            }
            totalBytes += SlottedPage.SLOT_SIZE + 4 + keys[dst].length;
        }

        // Choose byte-balanced middle separator index in [1, total - 2]
        int halfBytes = totalBytes / 2;
        int acc = 0;
        int mid = 1;
        for (int i = 0; i < total - 2; i++) {
            int entryBytes = SlottedPage.SLOT_SIZE + 4 + keys[i].length;
            if (i >= 1 && acc + entryBytes > halfBytes) {
                break;
            }
            acc += entryBytes;
            mid = i + 1;
        }

        byte[] promotedKey = keys[mid];
        int rightP0 = rightChildren[mid];

        int rightFrame = allocTreePage(SlottedPage.TYPE_INTERNAL);
        int rightPageId = pool.pageId(rightFrame);
        byte[] rightPage = pool.frameData(rightFrame);

        // Rebuild left internal node: p0 + [0 .. mid - 1]
        SlottedPage.init(leftPage, SlottedPage.TYPE_INTERNAL);
        SlottedPage.setExtraInt(leftPage, p0);
        for (int i = 0; i < mid; i++) {
            int off = SlottedPage.allocateSlotForInsert(leftPage, i, 4 + keys[i].length, scratch);
            writeInternalRecord(leftPage, off, rightChildren[i], keys[i]);
        }

        // Populate right internal node: rightP0 + [mid + 1 .. total - 1]
        SlottedPage.setExtraInt(rightPage, rightP0);
        for (int i = mid + 1; i < total; i++) {
            int off = SlottedPage.allocateSlotForInsert(rightPage, i - (mid + 1), 4 + keys[i].length, scratch);
            writeInternalRecord(rightPage, off, rightChildren[i], keys[i]);
        }

        pool.unpinDirty(rightFrame);
        pool.unpinDirty(nodeFrame);

        insertSeparatorUpward(nodeDepth - 1, nodePageId, promotedKey, rightPageId);
    }

    // -------------------------------------------------------------------------
    // Delete with Borrow, Merge & Root Collapse
    // -------------------------------------------------------------------------

    @Override
    public byte[] removeBytes(byte[] key) {
        ensureOpen();
        Objects.requireNonNull(key, "key");
        if (rootPageId == SlottedPage.NO_PAGE) {
            return null;
        }
        int depth = descendWithPath(key);
        int leafPageId = pathPages[depth];
        int leafFrame = pool.pin(leafPageId);
        byte[] leafPage = pool.frameData(leafFrame);

        int idx = binarySearchLeaf(leafPage, key);
        if (idx < 0) {
            pool.unpin(leafFrame);
            return null;
        }

        byte[] oldVal = readLeafValue(leafPage, idx);
        SlottedPage.deleteSlot(leafPage, idx);
        entryCount--;
        metaDirty = true;

        int remaining = SlottedPage.slotCount(leafPage);
        int used = SlottedPage.usedBytes(leafPage);

        if (depth == 0) {
            // Root is a leaf
            if (remaining == 0) {
                pool.unpin(leafFrame);
                freeTreePage(leafPageId);
                rootPageId = SlottedPage.NO_PAGE;
                firstLeafPageId = SlottedPage.NO_PAGE;
                height = 0;
            } else {
                pool.unpinDirty(leafFrame);
            }
            return oldVal;
        }

        pool.unpinDirty(leafFrame);

        if (remaining == 0 || used < minUsedBytes) {
            rebalanceLeaf(depth);
        }
        return oldVal;
    }

    private void rebalanceLeaf(int depth) {
        int leafPageId = pathPages[depth];
        int parentDepth = depth - 1;
        int parentPageId = pathPages[parentDepth];
        int childIdx = pathChildIdx[parentDepth];

        int parentFrame = pool.pin(parentPageId);
        byte[] parentPage = pool.frameData(parentFrame);
        int parentSlots = SlottedPage.slotCount(parentPage);
        int rightSibId = (childIdx < parentSlots) ? internalChildAt(parentPage, childIdx + 1) : SlottedPage.NO_PAGE;
        int leftSibId = (childIdx > 0) ? internalChildAt(parentPage, childIdx - 1) : SlottedPage.NO_PAGE;
        pool.unpin(parentFrame);

        // 1. Try borrow from right sibling
        if (rightSibId != SlottedPage.NO_PAGE && tryBorrowLeafFromRight(leafPageId, rightSibId, parentDepth, childIdx)) {
            return;
        }

        // 2. Try borrow from left sibling
        if (leftSibId != SlottedPage.NO_PAGE && tryBorrowLeafFromLeft(leafPageId, leftSibId, parentDepth, childIdx)) {
            return;
        }

        // 3. Try merge into left sibling
        if (leftSibId != SlottedPage.NO_PAGE && tryMergeLeaves(leftSibId, leafPageId, parentDepth, childIdx - 1)) {
            return;
        }

        // 4. Try merge right sibling into this leaf
        if (rightSibId != SlottedPage.NO_PAGE) {
            tryMergeLeaves(leafPageId, rightSibId, parentDepth, childIdx);
        }
    }

    private boolean tryBorrowLeafFromRight(int leafId, int rightId, int parentDepth, int sepSlotIdx) {
        int leafFrame = pool.pin(leafId);
        int rightFrame = pool.pin(rightId);
        try {
            byte[] leafPage = pool.frameData(leafFrame);
            byte[] rightPage = pool.frameData(rightFrame);
            int rightCount = SlottedPage.slotCount(rightPage);
            if (rightCount <= 1) {
                return false;
            }
            int moveRecLen = SlottedPage.slotLength(rightPage, 0);
            int rightAfter = SlottedPage.usedBytes(rightPage) - (SlottedPage.SLOT_SIZE + moveRecLen);
            if (rightAfter < minUsedBytes) {
                return false;
            }
            if (!SlottedPage.canInsert(leafPage, moveRecLen)) {
                return false;
            }
            byte[] moveKey = readLeafKey(rightPage, 0);
            byte[] moveVal = readLeafValue(rightPage, 0);
            byte[] newSepKey = readLeafKey(rightPage, 1);

            int leafCount = SlottedPage.slotCount(leafPage);
            int off = SlottedPage.allocateSlotForInsert(leafPage, leafCount, moveRecLen, scratch);
            writeLeafRecord(leafPage, off, moveKey, moveVal);
            SlottedPage.deleteSlot(rightPage, 0);

            pool.markDirty(leafFrame);
            pool.markDirty(rightFrame);

            // Unpin leaf/right before touching parent (keeps max pinned frames small & avoids parent split hazards)
            pool.unpin(rightFrame);
            rightFrame = -1;
            pool.unpin(leafFrame);
            leafFrame = -1;

            replaceInternalSeparator(parentDepth, sepSlotIdx, newSepKey);
            return true;
        } finally {
            if (rightFrame >= 0) {
                pool.unpin(rightFrame);
            }
            if (leafFrame >= 0) {
                pool.unpin(leafFrame);
            }
        }
    }

    private boolean tryBorrowLeafFromLeft(int leafId, int leftId, int parentDepth, int childIdx) {
        int leafFrame = pool.pin(leafId);
        int leftFrame = pool.pin(leftId);
        try {
            byte[] leafPage = pool.frameData(leafFrame);
            byte[] leftPage = pool.frameData(leftFrame);
            int leftCount = SlottedPage.slotCount(leftPage);
            if (leftCount <= 1) {
                return false;
            }
            int lastSlot = leftCount - 1;
            int moveRecLen = SlottedPage.slotLength(leftPage, lastSlot);
            int leftAfter = SlottedPage.usedBytes(leftPage) - (SlottedPage.SLOT_SIZE + moveRecLen);
            if (leftAfter < minUsedBytes) {
                return false;
            }
            if (!SlottedPage.canInsert(leafPage, moveRecLen)) {
                return false;
            }
            byte[] moveKey = readLeafKey(leftPage, lastSlot);
            byte[] moveVal = readLeafValue(leftPage, lastSlot);

            int off = SlottedPage.allocateSlotForInsert(leafPage, 0, moveRecLen, scratch);
            writeLeafRecord(leafPage, off, moveKey, moveVal);
            SlottedPage.deleteSlot(leftPage, lastSlot);

            pool.markDirty(leafFrame);
            pool.markDirty(leftFrame);

            pool.unpin(leftFrame);
            leftFrame = -1;
            pool.unpin(leafFrame);
            leafFrame = -1;

            replaceInternalSeparator(parentDepth, childIdx - 1, moveKey);
            return true;
        } finally {
            if (leftFrame >= 0) {
                pool.unpin(leftFrame);
            }
            if (leafFrame >= 0) {
                pool.unpin(leafFrame);
            }
        }
    }

    /** Merges {@code rightId} into {@code leftId}, frees {@code rightId}, and removes {@code sepSlotIdx} from parent. */
    private boolean tryMergeLeaves(int leftId, int rightId, int parentDepth, int sepSlotIdx) {
        int leftFrame = pool.pin(leftId);
        int rightFrame = pool.pin(rightId);
        int rightRightId;
        try {
            byte[] leftPage = pool.frameData(leftFrame);
            byte[] rightPage = pool.frameData(rightFrame);
            if (SlottedPage.usedBytes(leftPage) + SlottedPage.usedBytes(rightPage) > usableCapacity) {
                return false;
            }
            int rightCount = SlottedPage.slotCount(rightPage);
            int leftCount = SlottedPage.slotCount(leftPage);
            for (int i = 0; i < rightCount; i++) {
                int srcOff = SlottedPage.slotOffset(rightPage, i);
                int srcLen = SlottedPage.slotLength(rightPage, i);
                int dstOff = SlottedPage.allocateSlotForInsert(leftPage, leftCount + i, srcLen, scratch);
                System.arraycopy(rightPage, srcOff, leftPage, dstOff, srcLen);
            }
            rightRightId = SlottedPage.rightSibling(rightPage);
            SlottedPage.setRightSibling(leftPage, rightRightId);
            pool.markDirty(leftFrame);
        } finally {
            pool.unpin(rightFrame);
            pool.unpin(leftFrame);
        }

        if (rightRightId != SlottedPage.NO_PAGE) {
            int rrFrame = pool.pin(rightRightId);
            try {
                SlottedPage.setLeftSibling(pool.frameData(rrFrame), leftId);
                pool.markDirty(rrFrame);
            } finally {
                pool.unpin(rrFrame);
            }
        }

        freeTreePage(rightId);

        int parentPageId = pathPages[parentDepth];
        int parentFrame = pool.pin(parentPageId);
        byte[] parentPage = pool.frameData(parentFrame);
        SlottedPage.deleteSlot(parentPage, sepSlotIdx);
        int remaining = SlottedPage.slotCount(parentPage);
        int used = SlottedPage.usedBytes(parentPage);
        pool.unpinDirty(parentFrame);

        if (parentDepth == 0) {
            if (remaining == 0) {
                collapseRoot(parentPageId);
            }
        } else if (remaining == 0 || used < minUsedBytes) {
            rebalanceInternal(parentDepth);
        }
        return true;
    }

    private void rebalanceInternal(int depth) {
        int nodePageId = pathPages[depth];
        if (depth == 0) {
            int frame = pool.pin(nodePageId);
            int remaining = SlottedPage.slotCount(pool.frameData(frame));
            pool.unpin(frame);
            if (remaining == 0) {
                collapseRoot(nodePageId);
            }
            return;
        }

        int parentDepth = depth - 1;
        int parentPageId = pathPages[parentDepth];
        int childIdx = pathChildIdx[parentDepth];

        int parentFrame = pool.pin(parentPageId);
        byte[] parentPage = pool.frameData(parentFrame);
        int parentSlots = SlottedPage.slotCount(parentPage);
        int rightSibId = (childIdx < parentSlots) ? internalChildAt(parentPage, childIdx + 1) : SlottedPage.NO_PAGE;
        int leftSibId = (childIdx > 0) ? internalChildAt(parentPage, childIdx - 1) : SlottedPage.NO_PAGE;
        byte[] rightParentSep = (childIdx < parentSlots) ? readInternalKey(parentPage, childIdx) : null;
        byte[] leftParentSep = (childIdx > 0) ? readInternalKey(parentPage, childIdx - 1) : null;
        pool.unpin(parentFrame);

        // 1. Try borrow from right internal sibling
        if (rightSibId != SlottedPage.NO_PAGE
                && tryBorrowInternalFromRight(nodePageId, rightSibId, parentDepth, childIdx, rightParentSep)) {
            return;
        }

        // 2. Try borrow from left internal sibling
        if (leftSibId != SlottedPage.NO_PAGE
                && tryBorrowInternalFromLeft(nodePageId, leftSibId, parentDepth, childIdx, leftParentSep)) {
            return;
        }

        // 3. Try merge into left internal sibling
        if (leftSibId != SlottedPage.NO_PAGE
                && tryMergeInternals(leftSibId, nodePageId, parentDepth, childIdx - 1, leftParentSep)) {
            return;
        }

        // 4. Try merge right internal sibling into this node
        if (rightSibId != SlottedPage.NO_PAGE) {
            tryMergeInternals(nodePageId, rightSibId, parentDepth, childIdx, rightParentSep);
        }
    }

    private boolean tryBorrowInternalFromRight(
            int nodeId, int rightId, int parentDepth, int sepSlotIdx, byte[] parentSep) {
        int nodeFrame = pool.pin(nodeId);
        int rightFrame = pool.pin(rightId);
        try {
            byte[] nodePage = pool.frameData(nodeFrame);
            byte[] rightPage = pool.frameData(rightFrame);
            int rightCount = SlottedPage.slotCount(rightPage);
            if (rightCount <= 1) {
                return false;
            }
            int firstRecLen = SlottedPage.slotLength(rightPage, 0);
            int rightAfter = SlottedPage.usedBytes(rightPage) - (SlottedPage.SLOT_SIZE + firstRecLen);
            // Allow borrowing down to 1 key if node itself is completely empty (0 keys)
            if (SlottedPage.slotCount(nodePage) > 0 && rightAfter < minUsedBytes) {
                return false;
            }
            int pullDownLen = 4 + parentSep.length;
            if (!SlottedPage.canInsert(nodePage, pullDownLen)) {
                return false;
            }

            int movedChild = SlottedPage.extraInt(rightPage);
            byte[] promotedKey = readInternalKey(rightPage, 0);
            int newRightP0 = internalRightChild(rightPage, 0);

            int nodeCount = SlottedPage.slotCount(nodePage);
            int off = SlottedPage.allocateSlotForInsert(nodePage, nodeCount, pullDownLen, scratch);
            writeInternalRecord(nodePage, off, movedChild, parentSep);

            SlottedPage.deleteSlot(rightPage, 0);
            SlottedPage.setExtraInt(rightPage, newRightP0);

            pool.markDirty(nodeFrame);
            pool.markDirty(rightFrame);

            pool.unpin(rightFrame);
            rightFrame = -1;
            pool.unpin(nodeFrame);
            nodeFrame = -1;

            replaceInternalSeparator(parentDepth, sepSlotIdx, promotedKey);
            return true;
        } finally {
            if (rightFrame >= 0) {
                pool.unpin(rightFrame);
            }
            if (nodeFrame >= 0) {
                pool.unpin(nodeFrame);
            }
        }
    }

    private boolean tryBorrowInternalFromLeft(
            int nodeId, int leftId, int parentDepth, int childIdx, byte[] parentSep) {
        int nodeFrame = pool.pin(nodeId);
        int leftFrame = pool.pin(leftId);
        try {
            byte[] nodePage = pool.frameData(nodeFrame);
            byte[] leftPage = pool.frameData(leftFrame);
            int leftCount = SlottedPage.slotCount(leftPage);
            if (leftCount <= 1) {
                return false;
            }
            int lastSlot = leftCount - 1;
            int lastRecLen = SlottedPage.slotLength(leftPage, lastSlot);
            int leftAfter = SlottedPage.usedBytes(leftPage) - (SlottedPage.SLOT_SIZE + lastRecLen);
            if (SlottedPage.slotCount(nodePage) > 0 && leftAfter < minUsedBytes) {
                return false;
            }
            int pullDownLen = 4 + parentSep.length;
            if (!SlottedPage.canInsert(nodePage, pullDownLen)) {
                return false;
            }

            byte[] promotedKey = readInternalKey(leftPage, lastSlot);
            int movedChild = internalRightChild(leftPage, lastSlot);
            int oldNodeP0 = SlottedPage.extraInt(nodePage);

            int off = SlottedPage.allocateSlotForInsert(nodePage, 0, pullDownLen, scratch);
            writeInternalRecord(nodePage, off, oldNodeP0, parentSep);
            SlottedPage.setExtraInt(nodePage, movedChild);

            SlottedPage.deleteSlot(leftPage, lastSlot);

            pool.markDirty(nodeFrame);
            pool.markDirty(leftFrame);

            pool.unpin(leftFrame);
            leftFrame = -1;
            pool.unpin(nodeFrame);
            nodeFrame = -1;

            replaceInternalSeparator(parentDepth, childIdx - 1, promotedKey);
            return true;
        } finally {
            if (leftFrame >= 0) {
                pool.unpin(leftFrame);
            }
            if (nodeFrame >= 0) {
                pool.unpin(nodeFrame);
            }
        }
    }

    private boolean tryMergeInternals(
            int leftId, int rightId, int parentDepth, int sepSlotIdx, byte[] parentSep) {
        int leftFrame = pool.pin(leftId);
        int rightFrame = pool.pin(rightId);
        try {
            byte[] leftPage = pool.frameData(leftFrame);
            byte[] rightPage = pool.frameData(rightFrame);
            int sepEntryBytes = SlottedPage.SLOT_SIZE + 4 + parentSep.length;
            if (SlottedPage.usedBytes(leftPage) + sepEntryBytes + SlottedPage.usedBytes(rightPage) > usableCapacity) {
                return false;
            }
            int leftCount = SlottedPage.slotCount(leftPage);
            int rightP0 = SlottedPage.extraInt(rightPage);
            int off = SlottedPage.allocateSlotForInsert(leftPage, leftCount, 4 + parentSep.length, scratch);
            writeInternalRecord(leftPage, off, rightP0, parentSep);

            int rightCount = SlottedPage.slotCount(rightPage);
            for (int i = 0; i < rightCount; i++) {
                int srcOff = SlottedPage.slotOffset(rightPage, i);
                int srcLen = SlottedPage.slotLength(rightPage, i);
                int dstOff = SlottedPage.allocateSlotForInsert(leftPage, leftCount + 1 + i, srcLen, scratch);
                System.arraycopy(rightPage, srcOff, leftPage, dstOff, srcLen);
            }
            pool.markDirty(leftFrame);
        } finally {
            pool.unpin(rightFrame);
            pool.unpin(leftFrame);
        }

        freeTreePage(rightId);

        int parentPageId = pathPages[parentDepth];
        int parentFrame = pool.pin(parentPageId);
        byte[] parentPage = pool.frameData(parentFrame);
        SlottedPage.deleteSlot(parentPage, sepSlotIdx);
        int remaining = SlottedPage.slotCount(parentPage);
        int used = SlottedPage.usedBytes(parentPage);
        pool.unpinDirty(parentFrame);

        if (parentDepth == 0) {
            if (remaining == 0) {
                collapseRoot(parentPageId);
            }
        } else if (remaining == 0 || used < minUsedBytes) {
            rebalanceInternal(parentDepth);
        }
        return true;
    }

    private void collapseRoot(int oldRootId) {
        int frame = pool.pin(oldRootId);
        int newRootId = SlottedPage.extraInt(pool.frameData(frame));
        pool.unpin(frame);
        freeTreePage(oldRootId);
        rootPageId = newRootId;
        height--;
        metaDirty = true;
    }

    /**
     * Replaces separator key at {@code sepSlotIdx} in internal page {@code pathPages[parentDepth]}.
     * If the replacement key is longer and overflows the parent page, cleanly splits the parent.
     */
    private void replaceInternalSeparator(int parentDepth, int sepSlotIdx, byte[] newSepKey) {
        int parentPageId = pathPages[parentDepth];
        int parentFrame = pool.pin(parentPageId);
        byte[] parentPage = pool.frameData(parentFrame);
        int rightChild = internalRightChild(parentPage, sepSlotIdx);
        int newRecLen = 4 + newSepKey.length;
        int off = SlottedPage.allocateSlotForUpdate(parentPage, sepSlotIdx, newRecLen, scratch);
        if (off >= 0) {
            writeInternalRecord(parentPage, off, rightChild, newSepKey);
            pool.unpinDirty(parentFrame);
            return;
        }
        // Rare: longer replacement separator overflowed parent -> split parent cleanly
        splitInternalAndPropagate(parentFrame, parentPageId, parentDepth, sepSlotIdx, true, newSepKey, rightChild);
    }

    // -------------------------------------------------------------------------
    // Sorted Full Scan & Range Scan
    // -------------------------------------------------------------------------

    @Override
    public void forEachBytes(BiConsumer<byte[], byte[]> action) {
        Objects.requireNonNull(action, "action");
        scanRangeBytes(null, null, action);
    }

    @Override
    public void scanRangeBytes(byte[] fromInclusive, byte[] toExclusive, BiConsumer<byte[], byte[]> action) {
        ensureOpen();
        Objects.requireNonNull(action, "action");
        if (rootPageId == SlottedPage.NO_PAGE) {
            return;
        }
        if (fromInclusive != null && toExclusive != null
                && Arrays.compareUnsigned(fromInclusive, toExclusive) >= 0) {
            return;
        }

        int curLeafId;
        int startSlot;
        if (fromInclusive == null) {
            curLeafId = firstLeafPageId;
            startSlot = 0;
        } else {
            int frame = descendToLeaf(fromInclusive);
            byte[] page = pool.frameData(frame);
            int pos = binarySearchLeaf(page, fromInclusive);
            startSlot = (pos >= 0) ? pos : (-pos - 1);
            curLeafId = pool.pageId(frame);
            pool.unpin(frame);
        }

        while (curLeafId != SlottedPage.NO_PAGE) {
            int frame = pool.pin(curLeafId);
            int nextLeafId;
            // Copy matching entries or invoke callback while carefully avoiding re-entrant pin issues.
            // Keeping the leaf pinned during read-only scan is safe (1 frame pinned).
            try {
                byte[] page = pool.frameData(frame);
                int count = SlottedPage.slotCount(page);
                for (int i = startSlot; i < count; i++) {
                    int off = SlottedPage.slotOffset(page, i);
                    int len = SlottedPage.slotLength(page, i);
                    int kLen = SlottedPage.getUnsignedShort(page, off);
                    if (toExclusive != null
                            && Arrays.compareUnsigned(page, off + 2, off + 2 + kLen,
                                    toExclusive, 0, toExclusive.length) >= 0) {
                        return;
                    }
                    byte[] k = Arrays.copyOfRange(page, off + 2, off + 2 + kLen);
                    byte[] v = Arrays.copyOfRange(page, off + 2 + kLen, off + len);
                    action.accept(k, v);
                }
                nextLeafId = SlottedPage.rightSibling(page);
            } finally {
                pool.unpin(frame);
            }
            curLeafId = nextLeafId;
            startSlot = 0;
        }
    }

    /**
     * Zero-copy slice range scan: invokes {@code visitor} directly with slices into the pinned
     * leaf buffer so typed {@link BPlusTreeDiskMap} scans decode directly without intermediate
     * {@code byte[]} allocations.
     */
    public void scanRangeSlices(byte[] fromInclusive, byte[] toExclusive, EntrySliceVisitor visitor) {
        ensureOpen();
        Objects.requireNonNull(visitor, "visitor");
        if (rootPageId == SlottedPage.NO_PAGE) {
            return;
        }
        if (fromInclusive != null && toExclusive != null
                && Arrays.compareUnsigned(fromInclusive, toExclusive) >= 0) {
            return;
        }

        int curLeafId;
        int startSlot;
        if (fromInclusive == null) {
            curLeafId = firstLeafPageId;
            startSlot = 0;
        } else {
            int frame = descendToLeaf(fromInclusive);
            byte[] page = pool.frameData(frame);
            int pos = binarySearchLeaf(page, fromInclusive);
            startSlot = (pos >= 0) ? pos : (-pos - 1);
            curLeafId = pool.pageId(frame);
            pool.unpin(frame);
        }

        while (curLeafId != SlottedPage.NO_PAGE) {
            int frame = pool.pin(curLeafId);
            int nextLeafId;
            try {
                byte[] page = pool.frameData(frame);
                int count = SlottedPage.slotCount(page);
                for (int i = startSlot; i < count; i++) {
                    int off = SlottedPage.slotOffset(page, i);
                    int len = SlottedPage.slotLength(page, i);
                    int kLen = SlottedPage.getUnsignedShort(page, off);
                    if (toExclusive != null
                            && Arrays.compareUnsigned(page, off + 2, off + 2 + kLen,
                                    toExclusive, 0, toExclusive.length) >= 0) {
                        return;
                    }
                    visitor.visit(page, off + 2, kLen, off + 2 + kLen, len - 2 - kLen);
                }
                nextLeafId = SlottedPage.rightSibling(page);
            } finally {
                pool.unpin(frame);
            }
            curLeafId = nextLeafId;
            startSlot = 0;
        }
    }

    @FunctionalInterface
    public interface EntrySliceVisitor {
        void visit(byte[] page, int keyOff, int keyLen, int valOff, int valLen);
    }

    /**
     * Finds the smallest key strictly greater than {@code afterKey} (or the first key if
     * {@code afterKey == null}), returning {@code [key, value]} or {@code null} if none exists.
     * Used by {@link BPlusTreeDiskMap}'s cursor iterator so iterators never hold pinned frames
     * across {@code next()} calls and support {@code Iterator.remove()} cleanly.
     */
    public byte[][] nextEntryAfter(byte[] afterKey) {
        ensureOpen();
        if (rootPageId == SlottedPage.NO_PAGE) {
            return null;
        }
        int curLeafId;
        int slotIdx;
        if (afterKey == null) {
            curLeafId = firstLeafPageId;
            slotIdx = 0;
        } else {
            int frame = descendToLeaf(afterKey);
            byte[] page = pool.frameData(frame);
            int pos = binarySearchLeaf(page, afterKey);
            slotIdx = (pos >= 0) ? (pos + 1) : (-pos - 1);
            curLeafId = pool.pageId(frame);
            pool.unpin(frame);
        }

        while (curLeafId != SlottedPage.NO_PAGE) {
            int frame = pool.pin(curLeafId);
            int nextLeafId;
            try {
                byte[] page = pool.frameData(frame);
                int count = SlottedPage.slotCount(page);
                if (slotIdx < count) {
                    return new byte[][]{readLeafKey(page, slotIdx), readLeafValue(page, slotIdx)};
                }
                nextLeafId = SlottedPage.rightSibling(page);
            } finally {
                pool.unpin(frame);
            }
            curLeafId = nextLeafId;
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
        this.rootPageId = SlottedPage.NO_PAGE;
        this.firstLeafPageId = SlottedPage.NO_PAGE;
        this.height = 0;
        this.entryCount = 0;
        this.freeListHead = SlottedPage.NO_PAGE;
        this.freePageCount = 0;
        this.totalPages = 1;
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
    // Structural Invariant Verifier (for Tests & Fuzzing)
    // -------------------------------------------------------------------------

    /**
     * Exhaustively verifies all B+-Tree structural and storage invariants:
     * <ul>
     *   <li>Zero leaked pinned frames in the buffer pool.</li>
     *   <li>Uniform height from root to every leaf.</li>
     *   <li>Strict key ordering inside every leaf and internal page, and strict separator bounds
     *       {@code [lo, hi)} matching {@code formal/bptree/BPlusTree/Tree.lean}.</li>
     *   <li>Doubly-linked leaf chain matches in-order DFS traversal and {@code firstLeafPageId}.</li>
     *   <li>Exact page conservation: {@code livePages + freePageCount + 1 == totalPages} with
     *       zero duplicate or orphan pages (matching {@code formal/bptree/BPlusTree/PageAlloc.lean}).</li>
     * </ul>
     */
    public void verifyInvariants() {
        ensureOpen();
        if (pool.pinnedFrameCount() != 0) {
            throw new AssertionError("Leaked pinned frames: " + pool.pinnedFrameCount());
        }
        BitSet visited = new BitSet(totalPages);
        visited.set(META_PAGE_ID);

        // Verify free list
        int freeCur = freeListHead;
        int countedFree = 0;
        while (freeCur != SlottedPage.NO_PAGE) {
            if (freeCur <= 0 || freeCur >= totalPages) {
                throw new AssertionError("Invalid free page id: " + freeCur);
            }
            if (visited.get(freeCur)) {
                throw new AssertionError("Cycle or duplicate page in free list: " + freeCur);
            }
            visited.set(freeCur);
            countedFree++;
            int f = pool.pin(freeCur);
            try {
                byte[] page = pool.frameData(f);
                if (SlottedPage.pageType(page) != SlottedPage.TYPE_FREE) {
                    throw new AssertionError("Free list page " + freeCur + " has wrong type " + SlottedPage.pageType(page));
                }
                freeCur = SlottedPage.rightSibling(page);
            } finally {
                pool.unpin(f);
            }
        }
        if (countedFree != freePageCount) {
            throw new AssertionError("freePageCount=" + freePageCount + " != counted=" + countedFree);
        }

        if (rootPageId == SlottedPage.NO_PAGE) {
            if (entryCount != 0 || height != 0 || firstLeafPageId != SlottedPage.NO_PAGE) {
                throw new AssertionError("Empty tree meta mismatch");
            }
            if (visited.cardinality() != totalPages) {
                throw new AssertionError("Orphan pages in empty tree: visited="
                        + visited.cardinality() + ", total=" + totalPages);
            }
            return;
        }

        int[] prevLeaf = {SlottedPage.NO_PAGE};
        long[] countedEntries = {0L};
        verifySubtree(rootPageId, 1, null, null, visited, prevLeaf, countedEntries);

        // Last leaf must have rightSibling == NO_PAGE
        if (prevLeaf[0] != SlottedPage.NO_PAGE) {
            int f = pool.pin(prevLeaf[0]);
            try {
                if (SlottedPage.rightSibling(pool.frameData(f)) != SlottedPage.NO_PAGE) {
                    throw new AssertionError("Last leaf rightSibling != NO_PAGE");
                }
            } finally {
                pool.unpin(f);
            }
        }

        if (countedEntries[0] != entryCount) {
            throw new AssertionError("entryCount=" + entryCount + " != counted=" + countedEntries[0]);
        }
        if (visited.cardinality() != totalPages) {
            throw new AssertionError("Page conservation violated: visited="
                    + visited.cardinality() + ", totalPages=" + totalPages);
        }
        if (pool.pinnedFrameCount() != 0) {
            throw new AssertionError("Leaked pinned frames after verify: " + pool.pinnedFrameCount());
        }
    }

    private void verifySubtree(
            int pageId,
            int level,
            byte[] loInclusive,
            byte[] hiExclusive,
            BitSet visited,
            int[] prevLeaf,
            long[] countedEntries) {
        if (pageId <= 0 || pageId >= totalPages) {
            throw new AssertionError("Invalid tree pageId " + pageId);
        }
        if (visited.get(pageId)) {
            throw new AssertionError("Duplicate/shared pageId in tree: " + pageId);
        }
        visited.set(pageId);

        int frame = pool.pin(pageId);
        short type;
        int slotCount;
        int p0;
        byte[][] keys;
        int[] children;
        int leftSib;
        int rightSib;
        try {
            byte[] page = pool.frameData(frame);
            type = SlottedPage.pageType(page);
            slotCount = SlottedPage.slotCount(page);
            leftSib = SlottedPage.leftSibling(page);
            rightSib = SlottedPage.rightSibling(page);
            p0 = SlottedPage.extraInt(page);
            keys = new byte[slotCount][];
            children = (type == SlottedPage.TYPE_INTERNAL) ? new int[slotCount] : null;
            for (int i = 0; i < slotCount; i++) {
                if (type == SlottedPage.TYPE_LEAF) {
                    keys[i] = readLeafKey(page, i);
                } else if (type == SlottedPage.TYPE_INTERNAL) {
                    keys[i] = readInternalKey(page, i);
                    children[i] = internalRightChild(page, i);
                }
            }
        } finally {
            pool.unpin(frame);
        }

        if (type == SlottedPage.TYPE_LEAF) {
            if (level != height) {
                throw new AssertionError("Non-uniform leaf height: leaf at level " + level + ", height=" + height);
            }
            if (prevLeaf[0] == SlottedPage.NO_PAGE) {
                if (pageId != firstLeafPageId) {
                    throw new AssertionError("firstLeafPageId=" + firstLeafPageId + " != leftmost leaf " + pageId);
                }
                if (leftSib != SlottedPage.NO_PAGE) {
                    throw new AssertionError("Leftmost leaf has leftSibling=" + leftSib);
                }
            } else {
                if (leftSib != prevLeaf[0]) {
                    throw new AssertionError("Leaf " + pageId + " leftSibling=" + leftSib + " != prevLeaf=" + prevLeaf[0]);
                }
                int prevF = pool.pin(prevLeaf[0]);
                try {
                    int prevRight = SlottedPage.rightSibling(pool.frameData(prevF));
                    if (prevRight != pageId) {
                        throw new AssertionError("Prev leaf " + prevLeaf[0] + " rightSibling=" + prevRight + " != " + pageId);
                    }
                } finally {
                    pool.unpin(prevF);
                }
            }
            prevLeaf[0] = pageId;

            for (int i = 0; i < slotCount; i++) {
                byte[] k = keys[i];
                if (loInclusive != null && Arrays.compareUnsigned(k, loInclusive) < 0) {
                    throw new AssertionError("Leaf key below lo bound");
                }
                if (hiExclusive != null && Arrays.compareUnsigned(k, hiExclusive) >= 0) {
                    throw new AssertionError("Leaf key >= hi bound");
                }
                if (i > 0 && Arrays.compareUnsigned(keys[i - 1], k) >= 0) {
                    throw new AssertionError("Leaf keys not strictly sorted");
                }
            }
            countedEntries[0] += slotCount;
        } else if (type == SlottedPage.TYPE_INTERNAL) {
            if (level >= height) {
                throw new AssertionError("Internal node at level " + level + " >= height " + height);
            }
            if (slotCount == 0) {
                throw new AssertionError("Internal node " + pageId + " has 0 separator keys");
            }
            for (int i = 0; i < slotCount; i++) {
                byte[] k = keys[i];
                if (loInclusive != null && Arrays.compareUnsigned(k, loInclusive) <= 0) {
                    throw new AssertionError("Internal separator <= lo bound");
                }
                if (hiExclusive != null && Arrays.compareUnsigned(k, hiExclusive) >= 0) {
                    throw new AssertionError("Internal separator >= hi bound");
                }
                if (i > 0 && Arrays.compareUnsigned(keys[i - 1], k) >= 0) {
                    throw new AssertionError("Internal separators not strictly sorted");
                }
            }
            verifySubtree(p0, level + 1, loInclusive, keys[0], visited, prevLeaf, countedEntries);
            for (int i = 0; i < slotCount; i++) {
                byte[] nextHi = (i + 1 < slotCount) ? keys[i + 1] : hiExclusive;
                verifySubtree(children[i], level + 1, keys[i], nextHi, visited, prevLeaf, countedEntries);
            }
        } else {
            throw new AssertionError("Unexpected pageType " + type + " at page " + pageId);
        }
    }

    // -------------------------------------------------------------------------
    // Low-Level Slotted Record Helpers
    // -------------------------------------------------------------------------

    private int binarySearchLeaf(byte[] page, byte[] key) {
        return binarySearchLeaf(page, key, 0, key.length);
    }

    private int binarySearchLeaf(byte[] page, byte[] key, int keyOff, int keyLen) {
        int lo = 0;
        int hi = SlottedPage.slotCount(page) - 1;
        while (lo <= hi) {
            int mid = (lo + hi) >>> 1;
            int off = SlottedPage.slotOffset(page, mid);
            int kLen = SlottedPage.getUnsignedShort(page, off);
            int cmp = Arrays.compareUnsigned(page, off + 2, off + 2 + kLen, key, keyOff, keyOff + keyLen);
            if (cmp < 0) {
                lo = mid + 1;
            } else if (cmp > 0) {
                hi = mid - 1;
            } else {
                return mid;
            }
        }
        return -(lo + 1);
    }

    /**
     * Upper-bound routing inside an internal page: returns {@code childIdx ∈ [0 .. slotCount]}.
     * Matches {@code routeChild} in {@code formal/bptree/BPlusTree/Tree.lean}.
     */
    private int routeInternalChild(byte[] page, byte[] key) {
        return routeInternalChild(page, key, 0, key.length);
    }

    private int routeInternalChild(byte[] page, byte[] key, int keyOff, int keyLen) {
        int lo = 0;
        int hi = SlottedPage.slotCount(page);
        while (lo < hi) {
            int mid = (lo + hi) >>> 1;
            int off = SlottedPage.slotOffset(page, mid);
            int len = SlottedPage.slotLength(page, mid);
            int cmp = Arrays.compareUnsigned(page, off + 4, off + len, key, keyOff, keyOff + keyLen);
            if (cmp <= 0) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        return lo;
    }

    private static int internalChildAt(byte[] page, int childIdx) {
        if (childIdx == 0) {
            return SlottedPage.extraInt(page);
        }
        return internalRightChild(page, childIdx - 1);
    }

    private static int internalRightChild(byte[] page, int slotIdx) {
        return SlottedPage.getInt(page, SlottedPage.slotOffset(page, slotIdx));
    }

    private static byte[] readInternalKey(byte[] page, int slotIdx) {
        int off = SlottedPage.slotOffset(page, slotIdx);
        int len = SlottedPage.slotLength(page, slotIdx);
        return Arrays.copyOfRange(page, off + 4, off + len);
    }

    private static void writeInternalRecord(byte[] page, int off, int rightChildId, byte[] sepKey) {
        SlottedPage.putInt(page, off, rightChildId);
        System.arraycopy(sepKey, 0, page, off + 4, sepKey.length);
    }

    private static byte[] readLeafKey(byte[] page, int slotIdx) {
        int off = SlottedPage.slotOffset(page, slotIdx);
        int kLen = SlottedPage.getUnsignedShort(page, off);
        return Arrays.copyOfRange(page, off + 2, off + 2 + kLen);
    }

    private static byte[] readLeafValue(byte[] page, int slotIdx) {
        int off = SlottedPage.slotOffset(page, slotIdx);
        int len = SlottedPage.slotLength(page, slotIdx);
        int kLen = SlottedPage.getUnsignedShort(page, off);
        return Arrays.copyOfRange(page, off + 2 + kLen, off + len);
    }

    private static void writeLeafRecord(byte[] page, int off, byte[] key, byte[] value) {
        SlottedPage.putUnsignedShort(page, off, key.length);
        System.arraycopy(key, 0, page, off + 2, key.length);
        System.arraycopy(value, 0, page, off + 2 + key.length, value.length);
    }

    private void validateEntrySizes(byte[] key, byte[] value) {
        Objects.requireNonNull(key, "key");
        Objects.requireNonNull(value, "value");
        if (key.length > maxKeyLength) {
            throw new IllegalArgumentException(
                    "Key length " + key.length + " exceeds maxKeyLength " + maxKeyLength
                            + " for pageSize " + pageSize);
        }
        int recLen = 2 + key.length + value.length;
        if (recLen > maxLeafRecordLength) {
            throw new IllegalArgumentException(
                    "Record length " + recLen + " exceeds maxLeafRecordLength " + maxLeafRecordLength
                            + " for pageSize " + pageSize);
        }
    }

    private void ensureOpen() {
        if (closed) {
            throw new IllegalStateException("BPlusTreeEngine is closed");
        }
    }
}

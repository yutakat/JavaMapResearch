package io.github.maps.disk;

import java.util.Arrays;
import java.util.Objects;

/**
 * Fixed-capacity page buffer pool with Clock (second-chance) eviction and a zero-allocation
 * primitive open-addressed page table using backward-shift deletion.
 *
 * <p>Callers obtain a frame handle ({@code int frameIdx}) via {@link #pin(int)} or
 * {@link #allocateNewPage()}, read/write directly into {@link #frameData(int)}, mark dirty
 * via {@link #markDirty(int)}, and release via {@link #unpin(int)}.
 * Cache hits incur zero heap allocations.
 */
public final class BufferPool implements AutoCloseable {

    private static final int EMPTY = -1;

    private final PageStore store;
    private final int pageSize;
    private final int capacityPages;

    // Frame storage and parallel metadata arrays
    private final byte[][] frames;
    private final int[] framePageId;
    private final int[] pinCount;
    private final boolean[] dirty;
    private final boolean[] refBit;
    private int usedFrames;
    private int clockHand;

    // Open-addressed hash table: pageId -> frameIdx (load <= 0.5, backward-shift delete)
    private final int[] tableKeys;
    private final int[] tableVals;
    private final int tableMask;

    // Reusable buffer for sorted flushAll()
    private final long[] dirtySortBuf;

    // Diagnostics / benchmark counters
    private long hits;
    private long misses;
    private long evictions;
    private long diskReads;
    private long diskWrites;

    public BufferPool(PageStore store, int capacityPages) {
        this.store = Objects.requireNonNull(store, "store");
        if (capacityPages < 4) {
            throw new IllegalArgumentException("capacityPages must be >= 4, got " + capacityPages);
        }
        this.pageSize = store.pageSize();
        this.capacityPages = capacityPages;
        this.frames = new byte[capacityPages][];
        this.framePageId = new int[capacityPages];
        this.pinCount = new int[capacityPages];
        this.dirty = new boolean[capacityPages];
        this.refBit = new boolean[capacityPages];
        Arrays.fill(this.framePageId, EMPTY);

        int tableSize = nextPowerOfTwo(Math.max(16, capacityPages * 2));
        this.tableKeys = new int[tableSize];
        this.tableVals = new int[tableSize];
        Arrays.fill(this.tableKeys, EMPTY);
        this.tableMask = tableSize - 1;

        this.dirtySortBuf = new long[capacityPages];
    }

    public PageStore store() {
        return store;
    }

    public int pageSize() {
        return pageSize;
    }

    public int capacityPages() {
        return capacityPages;
    }

    public int storePageCount() {
        return store.pageCount();
    }

    /**
     * Pins {@code pageId} in the buffer pool, reading it from the {@link PageStore} on cache miss,
     * and returns its frame index. Every {@code pin} must be paired with an {@link #unpin(int)}.
     */
    public int pin(int pageId) {
        int frameIdx = tableGet(pageId);
        if (frameIdx >= 0) {
            hits++;
            pinCount[frameIdx]++;
            refBit[frameIdx] = true;
            return frameIdx;
        }
        misses++;
        frameIdx = acquireFreeFrame();
        byte[] buf = frames[frameIdx];
        store.readPage(pageId, buf, 0);
        diskReads++;
        framePageId[frameIdx] = pageId;
        pinCount[frameIdx] = 1;
        dirty[frameIdx] = false;
        refBit[frameIdx] = true;
        tablePut(pageId, frameIdx);
        return frameIdx;
    }

    /**
     * Allocates a new zeroed page from the {@link PageStore}, pins it in a frame, marks it dirty,
     * and returns its frame index. Call {@link #pageId(int)} to retrieve the assigned page ID.
     */
    public int allocateNewPage() {
        int frameIdx = acquireFreeFrame();
        int newPageId = store.allocatePage();
        byte[] buf = frames[frameIdx];
        Arrays.fill(buf, (byte) 0);
        framePageId[frameIdx] = newPageId;
        pinCount[frameIdx] = 1;
        dirty[frameIdx] = true;
        refBit[frameIdx] = true;
        tablePut(newPageId, frameIdx);
        return frameIdx;
    }

    /** Returns the raw {@code byte[pageSize]} backing {@code frameIdx}. */
    public byte[] frameData(int frameIdx) {
        return frames[frameIdx];
    }

    /** Returns the {@code pageId} currently held in {@code frameIdx}. */
    public int pageId(int frameIdx) {
        return framePageId[frameIdx];
    }

    /** Marks {@code frameIdx} as dirty so it will be written back on eviction or {@link #flushAll()}. */
    public void markDirty(int frameIdx) {
        dirty[frameIdx] = true;
    }

    /** Decrements the pin count of {@code frameIdx}. */
    public void unpin(int frameIdx) {
        int p = pinCount[frameIdx];
        if (p <= 0) {
            throw new IllegalStateException("Unpinning non-pinned frame " + frameIdx);
        }
        pinCount[frameIdx] = p - 1;
    }

    /** Convenience method combining {@link #markDirty(int)} and {@link #unpin(int)}. */
    public void unpinDirty(int frameIdx) {
        dirty[frameIdx] = true;
        unpin(frameIdx);
    }

    /** Writes all dirty frames to the underlying {@link PageStore} in ascending {@code pageId} order. */
    public void flushAll() {
        int count = 0;
        for (int i = 0; i < usedFrames; i++) {
            if (dirty[i] && framePageId[i] != EMPTY) {
                // Pack (pageId << 32) | frameIdx for sequential write ordering
                dirtySortBuf[count++] = (((long) framePageId[i]) << 32) | (i & 0xFFFF_FFFFL);
            }
        }
        if (count == 0) {
            return;
        }
        Arrays.sort(dirtySortBuf, 0, count);
        for (int i = 0; i < count; i++) {
            long packed = dirtySortBuf[i];
            int pid = (int) (packed >>> 32);
            int frameIdx = (int) packed;
            store.writePage(pid, frames[frameIdx], 0);
            dirty[frameIdx] = false;
            diskWrites++;
        }
    }

    /** Flushes all dirty pages and forces durability on the backing {@link PageStore}. */
    public void sync() {
        flushAll();
        store.sync();
    }

    /**
     * Drops all buffered pages (requiring zero pinned frames) and truncates the backing store.
     */
    public void resetAndTruncate(int newPageCount) {
        for (int i = 0; i < usedFrames; i++) {
            if (pinCount[i] != 0) {
                throw new IllegalStateException(
                        "Cannot reset BufferPool while page " + framePageId[i] + " is pinned");
            }
            framePageId[i] = EMPTY;
            dirty[i] = false;
            refBit[i] = false;
        }
        Arrays.fill(tableKeys, EMPTY);
        usedFrames = 0;
        clockHand = 0;
        store.truncate(newPageCount);
    }

    /** Asserts that no frames are currently pinned (useful for tests/invariants). */
    public int pinnedFrameCount() {
        int pinned = 0;
        for (int i = 0; i < usedFrames; i++) {
            if (pinCount[i] > 0) {
                pinned++;
            }
        }
        return pinned;
    }

    public long hits() {
        return hits;
    }

    public long misses() {
        return misses;
    }

    public long evictions() {
        return evictions;
    }

    public long diskReads() {
        return diskReads;
    }

    public long diskWrites() {
        return diskWrites;
    }

    public void resetStats() {
        hits = 0;
        misses = 0;
        evictions = 0;
        diskReads = 0;
        diskWrites = 0;
    }

    @Override
    public void close() {
        try {
            flushAll();
        } finally {
            store.close();
        }
    }

    private int acquireFreeFrame() {
        if (usedFrames < capacityPages) {
            int idx = usedFrames++;
            if (frames[idx] == null) {
                frames[idx] = new byte[pageSize];
            }
            return idx;
        }
        // Clock (second-chance) sweep: at most 2 * capacityPages steps to clear refBits and pick a victim
        int maxSteps = capacityPages * 2;
        for (int step = 0; step < maxSteps; step++) {
            int idx = clockHand;
            clockHand = (idx + 1 == capacityPages) ? 0 : idx + 1;
            if (pinCount[idx] > 0) {
                continue;
            }
            if (refBit[idx]) {
                refBit[idx] = false;
                continue;
            }
            // Evict frame idx
            int oldPageId = framePageId[idx];
            if (oldPageId != EMPTY) {
                if (dirty[idx]) {
                    store.writePage(oldPageId, frames[idx], 0);
                    dirty[idx] = false;
                    diskWrites++;
                }
                tableRemove(oldPageId);
                framePageId[idx] = EMPTY;
                evictions++;
            }
            return idx;
        }
        throw new IllegalStateException(
                "BufferPool exhausted (capacity=" + capacityPages + "): all frames are pinned");
    }

    private int tableGet(int pageId) {
        int slot = mix(pageId) & tableMask;
        while (true) {
            int k = tableKeys[slot];
            if (k == pageId) {
                return tableVals[slot];
            }
            if (k == EMPTY) {
                return EMPTY;
            }
            slot = (slot + 1) & tableMask;
        }
    }

    private void tablePut(int pageId, int frameIdx) {
        int slot = mix(pageId) & tableMask;
        while (true) {
            int k = tableKeys[slot];
            if (k == EMPTY || k == pageId) {
                tableKeys[slot] = pageId;
                tableVals[slot] = frameIdx;
                return;
            }
            slot = (slot + 1) & tableMask;
        }
    }

    /** Backward-shift deletion preserves probe chains without tombstones. */
    private void tableRemove(int pageId) {
        int slot = mix(pageId) & tableMask;
        while (true) {
            int k = tableKeys[slot];
            if (k == pageId) {
                break;
            }
            if (k == EMPTY) {
                return;
            }
            slot = (slot + 1) & tableMask;
        }
        int hole = slot;
        int cur = (hole + 1) & tableMask;
        while (true) {
            int k = tableKeys[cur];
            if (k == EMPTY) {
                tableKeys[hole] = EMPTY;
                return;
            }
            int home = mix(k) & tableMask;
            // Move k into hole if hole lies cyclically between home and cur
            if (((cur - home) & tableMask) >= ((cur - hole) & tableMask)) {
                tableKeys[hole] = k;
                tableVals[hole] = tableVals[cur];
                hole = cur;
            }
            cur = (cur + 1) & tableMask;
        }
    }

    private static int mix(int x) {
        x ^= (x >>> 16);
        x *= 0x85EBCA6B;
        x ^= (x >>> 13);
        x *= 0xC2B2AE35;
        return x ^ (x >>> 16);
    }

    private static int nextPowerOfTwo(int v) {
        int n = Integer.highestOneBit(v - 1) << 1;
        return Math.max(16, n);
    }
}

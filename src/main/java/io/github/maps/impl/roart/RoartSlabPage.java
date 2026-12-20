package io.github.maps.impl.roart;

import io.github.maps.disk.SlottedPage;

import java.util.Arrays;

/**
 * Paged slotted-slab layout with <b>stable slot IDs</b> for packing variable-sized ROART
 * objects ({@code SingleLeaf}, {@code Node4}, {@code Node16}, {@code Node48}, {@code Node256})
 * densely into 4 KiB pages.
 *
 * <p>Unlike {@link SlottedPage} (which shifts slots on delete to maintain sorted order),
 * {@code RoartSlabPage} marks deleted slots with {@code length == 0} and preserves every live
 * {@code slotId} across inserts, deletes, and in-page payload compaction. This allows parent
 * nodes to address children stably via {@code (tag, pageId, slotId)}.
 *
 * <h3>Page Binary Layout</h3>
 * <pre>
 * Header (24 bytes):
 *   [0..1]   short pageType        (TYPE_SLAB = 4)
 *   [2..3]   short slotCount       (high-water slot directory size)
 *   [4..5]   short freeSpaceOffset (lowest payload byte; grows downward from pageSize)
 *   [6..7]   short fragmentedBytes (dead bytes in payload area)
 *   [8..11]  int   nextPage        (reserved / -1)
 *   [12..15] int   liveCount       (number of live slots with length > 0)
 *   [16..23] long  reserved
 *
 * Slot Directory (4 bytes per slot starting at offset 24):
 *   slot i: [u16 offset][u16 length]  (length == 0 means free reusable slot)
 * </pre>
 */
final class RoartSlabPage {

    static final short TYPE_SLAB = 4;
    static final int HEADER_SIZE = 24;
    static final int SLOT_SIZE = 4;

    private static final int OFF_PAGE_TYPE = 0;
    private static final int OFF_SLOT_COUNT = 2;
    private static final int OFF_FREE_SPACE_OFFSET = 4;
    private static final int OFF_FRAGMENTED_BYTES = 6;
    private static final int OFF_LIVE_COUNT = 12;

    private RoartSlabPage() {
    }

    static void init(byte[] page) {
        Arrays.fill(page, (byte) 0);
        SlottedPage.putUnsignedShort(page, OFF_PAGE_TYPE, TYPE_SLAB);
        SlottedPage.putUnsignedShort(page, OFF_SLOT_COUNT, 0);
        SlottedPage.putUnsignedShort(page, OFF_FREE_SPACE_OFFSET, page.length);
        SlottedPage.putUnsignedShort(page, OFF_FRAGMENTED_BYTES, 0);
        SlottedPage.putInt(page, 8, SlottedPage.NO_PAGE);
        SlottedPage.putInt(page, OFF_LIVE_COUNT, 0);
    }

    static short pageType(byte[] page) {
        return (short) SlottedPage.getUnsignedShort(page, OFF_PAGE_TYPE);
    }

    static int slotCount(byte[] page) {
        return SlottedPage.getUnsignedShort(page, OFF_SLOT_COUNT);
    }

    static int freeSpaceOffset(byte[] page) {
        return SlottedPage.getUnsignedShort(page, OFF_FREE_SPACE_OFFSET);
    }

    static int fragmentedBytes(byte[] page) {
        return SlottedPage.getUnsignedShort(page, OFF_FRAGMENTED_BYTES);
    }

    static int liveCount(byte[] page) {
        return SlottedPage.getInt(page, OFF_LIVE_COUNT);
    }

    static int slotOffset(byte[] page, int slotId) {
        return SlottedPage.getUnsignedShort(page, HEADER_SIZE + slotId * SLOT_SIZE);
    }

    static int slotLength(byte[] page, int slotId) {
        return SlottedPage.getUnsignedShort(page, HEADER_SIZE + slotId * SLOT_SIZE + 2);
    }

    private static void setSlot(byte[] page, int slotId, int off, int len) {
        int base = HEADER_SIZE + slotId * SLOT_SIZE;
        SlottedPage.putUnsignedShort(page, base, off);
        SlottedPage.putUnsignedShort(page, base + 2, len);
    }

    static int contiguousFreeSpace(byte[] page) {
        int dirEnd = HEADER_SIZE + slotCount(page) * SLOT_SIZE;
        return freeSpaceOffset(page) - dirEnd;
    }

    static int totalFreeSpace(byte[] page) {
        return contiguousFreeSpace(page) + fragmentedBytes(page);
    }

    /**
     * Allocates a slot for {@code recordLen} bytes (must be {@code > 0}), reusing a free slot ID
     * if available or appending a new slot. Returns {@code slotId >= 0}, or {@code -1} if this
     * page cannot fit {@code recordLen}.
     */
    static int allocate(byte[] page, int recordLen, byte[] scratch) {
        if (recordLen <= 0) {
            throw new IllegalArgumentException("recordLen must be > 0, got " + recordLen);
        }
        int slots = slotCount(page);
        int live = liveCount(page);
        boolean hasFreeSlot = (live < slots);
        int needed = hasFreeSlot ? recordLen : (SLOT_SIZE + recordLen);
        if (totalFreeSpace(page) < needed) {
            return -1;
        }
        if (contiguousFreeSpace(page) < needed) {
            compact(page, scratch);
        }

        int targetSlot;
        if (hasFreeSlot) {
            targetSlot = -1;
            for (int i = 0; i < slots; i++) {
                if (slotLength(page, i) == 0) {
                    targetSlot = i;
                    break;
                }
            }
            if (targetSlot < 0) {
                throw new IllegalStateException("liveCount < slotCount but no free slot found");
            }
        } else {
            targetSlot = slots;
            SlottedPage.putUnsignedShort(page, OFF_SLOT_COUNT, slots + 1);
        }

        int newOff = freeSpaceOffset(page) - recordLen;
        SlottedPage.putUnsignedShort(page, OFF_FREE_SPACE_OFFSET, newOff);
        setSlot(page, targetSlot, newOff, recordLen);
        SlottedPage.putInt(page, OFF_LIVE_COUNT, live + 1);
        return targetSlot;
    }

    /**
     * Updates an existing live slot in-place with {@code newRecordLen} bytes.
     * Returns the new payload offset {@code >= 0}, or {@code -1} if the grown record does not fit.
     */
    static int updateInPlace(byte[] page, int slotId, int newRecordLen, byte[] scratch) {
        int oldOff = slotOffset(page, slotId);
        int oldLen = slotLength(page, slotId);
        if (oldLen == 0) {
            throw new IllegalStateException("Updating free slab slot " + slotId);
        }
        if (newRecordLen <= oldLen) {
            int slack = oldLen - newRecordLen;
            setSlot(page, slotId, oldOff, newRecordLen);
            if (slack > 0) {
                SlottedPage.putUnsignedShort(page, OFF_FRAGMENTED_BYTES, fragmentedBytes(page) + slack);
            }
            return oldOff;
        }
        int extra = newRecordLen - oldLen;
        if (totalFreeSpace(page) < extra) {
            return -1;
        }
        setSlot(page, slotId, oldOff, 0);
        SlottedPage.putUnsignedShort(page, OFF_FRAGMENTED_BYTES, fragmentedBytes(page) + oldLen);
        if (contiguousFreeSpace(page) < newRecordLen) {
            compact(page, scratch);
        }
        int newOff = freeSpaceOffset(page) - newRecordLen;
        SlottedPage.putUnsignedShort(page, OFF_FREE_SPACE_OFFSET, newOff);
        setSlot(page, slotId, newOff, newRecordLen);
        return newOff;
    }

    /**
     * Frees {@code slotId} without shifting any other slot IDs. Returns the updated {@code liveCount}.
     */
    static int freeSlot(byte[] page, int slotId) {
        int oldOff = slotOffset(page, slotId);
        int oldLen = slotLength(page, slotId);
        if (oldLen == 0) {
            throw new IllegalStateException("Double-free of slab slot " + slotId);
        }
        setSlot(page, slotId, 0, 0);
        if (oldOff == freeSpaceOffset(page)) {
            SlottedPage.putUnsignedShort(page, OFF_FREE_SPACE_OFFSET, oldOff + oldLen);
        } else {
            SlottedPage.putUnsignedShort(page, OFF_FRAGMENTED_BYTES, fragmentedBytes(page) + oldLen);
        }
        int newLive = liveCount(page) - 1;
        SlottedPage.putInt(page, OFF_LIVE_COUNT, newLive);
        // Trim trailing free slots to reclaim directory space when possible
        int slots = slotCount(page);
        while (slots > 0 && slotLength(page, slots - 1) == 0) {
            slots--;
        }
        SlottedPage.putUnsignedShort(page, OFF_SLOT_COUNT, slots);
        return newLive;
    }

    /** Compacts live payloads densely at top of page while keeping every live {@code slotId} unchanged. */
    static void compact(byte[] page, byte[] scratch) {
        int slots = slotCount(page);
        int dirBytes = HEADER_SIZE + slots * SLOT_SIZE;
        System.arraycopy(page, 0, scratch, 0, dirBytes);
        int writePos = page.length;
        for (int i = 0; i < slots; i++) {
            int len = slotLength(page, i);
            if (len > 0) {
                int off = slotOffset(page, i);
                writePos -= len;
                System.arraycopy(page, off, scratch, writePos, len);
                setSlot(scratch, i, writePos, len);
            } else {
                setSlot(scratch, i, 0, 0);
            }
        }
        SlottedPage.putUnsignedShort(scratch, OFF_FREE_SPACE_OFFSET, writePos);
        SlottedPage.putUnsignedShort(scratch, OFF_FRAGMENTED_BYTES, 0);
        Arrays.fill(scratch, dirBytes, writePos, (byte) 0);
        System.arraycopy(scratch, 0, page, 0, page.length);
    }
}

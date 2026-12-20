package io.github.maps.disk;

import java.util.Arrays;

/**
 * Shared paged slotted-slab utility with <b>stable slot IDs</b> for densely packing
 * variable-sized index nodes (such as ART {@code Node4/16/48/256} and anchor leaves)
 * inside fixed-size 4 KiB pages.
 *
 * <p>Deleted slots are marked with {@code length == 0} rather than shifted, keeping every live
 * {@code slotId} invariant across inserts, deletes, and in-page payload compaction.
 */
public final class SlabPage {

    public static final short TYPE_SLAB = 4;
    public static final int HEADER_SIZE = 24;
    public static final int SLOT_SIZE = 4;

    private static final int OFF_PAGE_TYPE = 0;
    private static final int OFF_SLOT_COUNT = 2;
    private static final int OFF_FREE_SPACE_OFFSET = 4;
    private static final int OFF_FRAGMENTED_BYTES = 6;
    private static final int OFF_LIVE_COUNT = 12;

    private SlabPage() {
    }

    public static void init(byte[] page) {
        Arrays.fill(page, (byte) 0);
        SlottedPage.putUnsignedShort(page, OFF_PAGE_TYPE, TYPE_SLAB);
        SlottedPage.putUnsignedShort(page, OFF_SLOT_COUNT, 0);
        SlottedPage.putUnsignedShort(page, OFF_FREE_SPACE_OFFSET, page.length);
        SlottedPage.putUnsignedShort(page, OFF_FRAGMENTED_BYTES, 0);
        SlottedPage.putInt(page, 8, SlottedPage.NO_PAGE);
        SlottedPage.putInt(page, OFF_LIVE_COUNT, 0);
    }

    public static short pageType(byte[] page) {
        return (short) SlottedPage.getUnsignedShort(page, OFF_PAGE_TYPE);
    }

    public static int slotCount(byte[] page) {
        return SlottedPage.getUnsignedShort(page, OFF_SLOT_COUNT);
    }

    public static int freeSpaceOffset(byte[] page) {
        return SlottedPage.getUnsignedShort(page, OFF_FREE_SPACE_OFFSET);
    }

    public static int fragmentedBytes(byte[] page) {
        return SlottedPage.getUnsignedShort(page, OFF_FRAGMENTED_BYTES);
    }

    public static int liveCount(byte[] page) {
        return SlottedPage.getInt(page, OFF_LIVE_COUNT);
    }

    public static int slotOffset(byte[] page, int slotId) {
        return SlottedPage.getUnsignedShort(page, HEADER_SIZE + slotId * SLOT_SIZE);
    }

    public static int slotLength(byte[] page, int slotId) {
        return SlottedPage.getUnsignedShort(page, HEADER_SIZE + slotId * SLOT_SIZE + 2);
    }

    private static void setSlot(byte[] page, int slotId, int off, int len) {
        int base = HEADER_SIZE + slotId * SLOT_SIZE;
        SlottedPage.putUnsignedShort(page, base, off);
        SlottedPage.putUnsignedShort(page, base + 2, len);
    }

    public static int contiguousFreeSpace(byte[] page) {
        int dirEnd = HEADER_SIZE + slotCount(page) * SLOT_SIZE;
        return freeSpaceOffset(page) - dirEnd;
    }

    public static int totalFreeSpace(byte[] page) {
        return contiguousFreeSpace(page) + fragmentedBytes(page);
    }

    public static int allocate(byte[] page, int recordLen, byte[] scratch) {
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

    public static int updateInPlace(byte[] page, int slotId, int newRecordLen, byte[] scratch) {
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

    public static int freeSlot(byte[] page, int slotId) {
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
        int slots = slotCount(page);
        while (slots > 0 && slotLength(page, slots - 1) == 0) {
            slots--;
        }
        SlottedPage.putUnsignedShort(page, OFF_SLOT_COUNT, slots);
        return newLive;
    }

    public static void compact(byte[] page, byte[] scratch) {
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

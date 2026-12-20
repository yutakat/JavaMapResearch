package io.github.maps.disk;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.util.Arrays;

/**
 * Reusable fixed-size slotted page layout utility for on-disk index and table structures.
 *
 * <h3>Page Binary Layout</h3>
 * <pre>
 * Header (24 bytes):
 *   [0..1]   short pageType        (0=META, 1=LEAF, 2=INTERNAL, 3=FREE)
 *   [2..3]   short slotCount       (number of entries in the slot directory)
 *   [4..5]   short freeSpaceOffset (start of payload area; begins at pageSize, grows downward)
 *   [6..7]   short fragmentedBytes (reclaimable dead bytes within payload area)
 *   [8..11]  int   rightSibling    (-1 if none; also nextFreePageId for FREE pages)
 *   [12..15] int   leftSibling     (-1 if none)
 *   [16..19] int   extraInt        (e.g., leftmostChild p0 for B+-Tree internal nodes)
 *   [20..23] int   reserved
 *
 * Slot Directory (4 bytes per slot, starting at offset 24, growing upward):
 *   slot i at offset 24 + 4*i:
 *     [0..1] unsigned short recordOffset
 *     [2..3] unsigned short recordLength
 *
 * Free Space:
 *   [24 + 4*slotCount .. freeSpaceOffset - 1]
 *
 * Payload Area (grows downward from pageSize):
 *   [freeSpaceOffset .. pageSize - 1]
 * </pre>
 */
public final class SlottedPage {

    public static final int HEADER_SIZE = 24;
    public static final int SLOT_SIZE = 4;

    public static final short TYPE_META = 0;
    public static final short TYPE_LEAF = 1;
    public static final short TYPE_INTERNAL = 2;
    public static final short TYPE_FREE = 3;

    public static final int NO_PAGE = -1;

    private static final int OFF_PAGE_TYPE = 0;
    private static final int OFF_SLOT_COUNT = 2;
    private static final int OFF_FREE_SPACE_OFFSET = 4;
    private static final int OFF_FRAGMENTED_BYTES = 6;
    private static final int OFF_RIGHT_SIBLING = 8;
    private static final int OFF_LEFT_SIBLING = 12;
    private static final int OFF_EXTRA_INT = 16;
    private static final int OFF_RESERVED = 20;

    private static final VarHandle SHORT_BE =
            MethodHandles.byteArrayViewVarHandle(short[].class, ByteOrder.BIG_ENDIAN);
    private static final VarHandle INT_BE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.BIG_ENDIAN);

    private SlottedPage() {
    }

    /** Initializes a blank slotted page of the given {@code pageType}. */
    public static void init(byte[] page, short pageType) {
        Arrays.fill(page, (byte) 0);
        setPageType(page, pageType);
        setSlotCount(page, 0);
        setFreeSpaceOffset(page, page.length);
        setFragmentedBytes(page, 0);
        setRightSibling(page, NO_PAGE);
        setLeftSibling(page, NO_PAGE);
        setExtraInt(page, NO_PAGE);
        setReserved(page, 0);
    }

    public static short pageType(byte[] page) {
        return (short) SHORT_BE.get(page, OFF_PAGE_TYPE);
    }

    public static void setPageType(byte[] page, short type) {
        SHORT_BE.set(page, OFF_PAGE_TYPE, type);
    }

    public static int slotCount(byte[] page) {
        return Short.toUnsignedInt((short) SHORT_BE.get(page, OFF_SLOT_COUNT));
    }

    public static void setSlotCount(byte[] page, int count) {
        SHORT_BE.set(page, OFF_SLOT_COUNT, (short) count);
    }

    public static int freeSpaceOffset(byte[] page) {
        return Short.toUnsignedInt((short) SHORT_BE.get(page, OFF_FREE_SPACE_OFFSET));
    }

    public static void setFreeSpaceOffset(byte[] page, int offset) {
        SHORT_BE.set(page, OFF_FREE_SPACE_OFFSET, (short) offset);
    }

    public static int fragmentedBytes(byte[] page) {
        return Short.toUnsignedInt((short) SHORT_BE.get(page, OFF_FRAGMENTED_BYTES));
    }

    public static void setFragmentedBytes(byte[] page, int bytes) {
        SHORT_BE.set(page, OFF_FRAGMENTED_BYTES, (short) bytes);
    }

    public static int rightSibling(byte[] page) {
        return (int) INT_BE.get(page, OFF_RIGHT_SIBLING);
    }

    public static void setRightSibling(byte[] page, int pageId) {
        INT_BE.set(page, OFF_RIGHT_SIBLING, pageId);
    }

    public static int leftSibling(byte[] page) {
        return (int) INT_BE.get(page, OFF_LEFT_SIBLING);
    }

    public static void setLeftSibling(byte[] page, int pageId) {
        INT_BE.set(page, OFF_LEFT_SIBLING, pageId);
    }

    public static int extraInt(byte[] page) {
        return (int) INT_BE.get(page, OFF_EXTRA_INT);
    }

    public static void setExtraInt(byte[] page, int value) {
        INT_BE.set(page, OFF_EXTRA_INT, value);
    }

    public static int reserved(byte[] page) {
        return (int) INT_BE.get(page, OFF_RESERVED);
    }

    public static void setReserved(byte[] page, int value) {
        INT_BE.set(page, OFF_RESERVED, value);
    }

    public static int slotOffset(byte[] page, int slotIdx) {
        return Short.toUnsignedInt((short) SHORT_BE.get(page, HEADER_SIZE + slotIdx * SLOT_SIZE));
    }

    public static int slotLength(byte[] page, int slotIdx) {
        return Short.toUnsignedInt((short) SHORT_BE.get(page, HEADER_SIZE + slotIdx * SLOT_SIZE + 2));
    }

    private static void setSlot(byte[] page, int slotIdx, int recordOffset, int recordLength) {
        int base = HEADER_SIZE + slotIdx * SLOT_SIZE;
        SHORT_BE.set(page, base, (short) recordOffset);
        SHORT_BE.set(page, base + 2, (short) recordLength);
    }

    /** Contiguous free bytes currently available between slot directory and payload area. */
    public static int contiguousFreeSpace(byte[] page) {
        int dirEnd = HEADER_SIZE + slotCount(page) * SLOT_SIZE;
        return freeSpaceOffset(page) - dirEnd;
    }

    /** Total free bytes including fragmented dead payload bytes reclaimable by {@link #compact}. */
    public static int totalFreeSpace(byte[] page) {
        return contiguousFreeSpace(page) + fragmentedBytes(page);
    }

    /** Live bytes currently occupied by slots + live records (excluding header). */
    public static int usedBytes(byte[] page) {
        return (page.length - HEADER_SIZE) - totalFreeSpace(page);
    }

    /** Maximum usable bytes on a page (excluding header). */
    public static int usableCapacity(int pageSize) {
        return pageSize - HEADER_SIZE;
    }

    /** Returns {@code true} if inserting a new record of {@code recordLen} bytes can fit (after compaction if needed). */
    public static boolean canInsert(byte[] page, int recordLen) {
        return totalFreeSpace(page) >= SLOT_SIZE + recordLen;
    }

    /**
     * Inserts a new record at slot position {@code slotIdx} (shifting slots {@code slotIdx .. n-1} right).
     * Automatically compacts the page if fragmented space must be reclaimed.
     *
     * @return the payload offset where the record must be written (caller writes {@code recordLen} bytes there),
     *         or {@code -1} if the page does not have enough total free space.
     */
    public static int allocateSlotForInsert(byte[] page, int slotIdx, int recordLen, byte[] scratch) {
        int needed = SLOT_SIZE + recordLen;
        if (totalFreeSpace(page) < needed) {
            return -1;
        }
        if (contiguousFreeSpace(page) < needed) {
            compact(page, scratch);
        }
        int n = slotCount(page);
        int newFreeOff = freeSpaceOffset(page) - recordLen;
        setFreeSpaceOffset(page, newFreeOff);
        // Shift slot directory entries right
        if (slotIdx < n) {
            int srcPos = HEADER_SIZE + slotIdx * SLOT_SIZE;
            System.arraycopy(page, srcPos, page, srcPos + SLOT_SIZE, (n - slotIdx) * SLOT_SIZE);
        }
        setSlot(page, slotIdx, newFreeOff, recordLen);
        setSlotCount(page, n + 1);
        return newFreeOff;
    }

    /**
     * Replaces the payload of an existing slot {@code slotIdx} with a new record of {@code newRecordLen} bytes.
     * Reuses the existing payload region in-place if {@code newRecordLen <= oldRecordLen}; otherwise allocates
     * a fresh payload region (compacting if necessary).
     *
     * @return the payload offset where the caller must write {@code newRecordLen} bytes,
     *         or {@code -1} if the updated record cannot fit on this page.
     */
    public static int allocateSlotForUpdate(byte[] page, int slotIdx, int newRecordLen, byte[] scratch) {
        int oldOff = slotOffset(page, slotIdx);
        int oldLen = slotLength(page, slotIdx);
        if (newRecordLen <= oldLen) {
            int slack = oldLen - newRecordLen;
            setSlot(page, slotIdx, oldOff, newRecordLen);
            if (slack > 0) {
                setFragmentedBytes(page, fragmentedBytes(page) + slack);
            }
            return oldOff;
        }
        int extra = newRecordLen - oldLen;
        if (totalFreeSpace(page) < extra) {
            return -1;
        }
        // Mark old payload as dead, then allocate newRecordLen (compacting if contiguous space is tight)
        setSlot(page, slotIdx, oldOff, 0);
        setFragmentedBytes(page, fragmentedBytes(page) + oldLen);
        if (contiguousFreeSpace(page) < newRecordLen) {
            compact(page, scratch);
        }
        int newFreeOff = freeSpaceOffset(page) - newRecordLen;
        setFreeSpaceOffset(page, newFreeOff);
        setSlot(page, slotIdx, newFreeOff, newRecordLen);
        return newFreeOff;
    }

    /** Deletes slot {@code slotIdx}, shifting subsequent slots left and recording freed payload as fragmented. */
    public static void deleteSlot(byte[] page, int slotIdx) {
        int n = slotCount(page);
        int oldOff = slotOffset(page, slotIdx);
        int oldLen = slotLength(page, slotIdx);
        if (slotIdx < n - 1) {
            int dstPos = HEADER_SIZE + slotIdx * SLOT_SIZE;
            System.arraycopy(page, dstPos + SLOT_SIZE, page, dstPos, (n - 1 - slotIdx) * SLOT_SIZE);
        }
        setSlotCount(page, n - 1);
        if (oldOff == freeSpaceOffset(page)) {
            setFreeSpaceOffset(page, oldOff + oldLen);
        } else {
            setFragmentedBytes(page, fragmentedBytes(page) + oldLen);
        }
    }

    /**
     * Compacts all live records densely at the top of the page, reclaiming all fragmented bytes.
     * Uses {@code scratch} (a caller-owned {@code byte[page.length]} buffer) to avoid allocations.
     */
    public static void compact(byte[] page, byte[] scratch) {
        int n = slotCount(page);
        int writePos = page.length;
        // Copy header + slot directory into scratch
        int dirBytes = HEADER_SIZE + n * SLOT_SIZE;
        System.arraycopy(page, 0, scratch, 0, dirBytes);
        for (int i = 0; i < n; i++) {
            int off = slotOffset(page, i);
            int len = slotLength(page, i);
            writePos -= len;
            if (len > 0) {
                System.arraycopy(page, off, scratch, writePos, len);
            }
            setSlot(scratch, i, writePos, len);
        }
        setFreeSpaceOffset(scratch, writePos);
        setFragmentedBytes(scratch, 0);
        // Zero free gap for clean determinism
        Arrays.fill(scratch, dirBytes, writePos, (byte) 0);
        System.arraycopy(scratch, 0, page, 0, page.length);
    }

    /** Reads an unsigned 16-bit big-endian integer from {@code buf[offset .. offset + 1]}. */
    public static int getUnsignedShort(byte[] buf, int offset) {
        return Short.toUnsignedInt((short) SHORT_BE.get(buf, offset));
    }

    /** Writes an unsigned 16-bit big-endian integer to {@code buf[offset .. offset + 1]}. */
    public static void putUnsignedShort(byte[] buf, int offset, int value) {
        SHORT_BE.set(buf, offset, (short) value);
    }

    /** Reads a 32-bit big-endian integer from {@code buf[offset .. offset + 3]}. */
    public static int getInt(byte[] buf, int offset) {
        return (int) INT_BE.get(buf, offset);
    }

    /** Writes a 32-bit big-endian integer to {@code buf[offset .. offset + 3]}. */
    public static void putInt(byte[] buf, int offset, int value) {
        INT_BE.set(buf, offset, value);
    }
}

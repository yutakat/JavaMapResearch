package io.github.maps.impl.roart;

import io.github.maps.disk.SlottedPage;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.util.Arrays;

/**
 * ROART 64-entry unsorted fingerprinted {@code LeafArray} page (Ma et al., USENIX ATC 2021)
 * with 8-byte SWAR fingerprint probing.
 *
 * <h3>Page Binary Layout (4 KiB default)</h3>
 * <pre>
 * Header (16 bytes):
 *   [0..1]   short pageType        (TYPE_LEAF_ARRAY = 5)
 *   [2..3]   short count           (number of live entries, 0..64)
 *   [4..5]   short freeSpaceOffset (lowest payload byte; grows downward from pageSize)
 *   [6..7]   short fragmentedBytes (dead bytes in payload area)
 *   [8..15]  long  bitmap          (bit i == 1 iff slot i is occupied)
 *
 * Fingerprint Vector (64 bytes, 1 cache line):
 *   [16..79] byte[64] fp           (0x00 if empty; (hash & 0x7F) | 0x80 if occupied)
 *
 * Fixed Slot Directory (256 bytes = 64 * 4 bytes):
 *   [80..335] slot i at 80 + 4*i: [u16 offset][u16 length]
 *
 * Payload Area (grows downward from pageSize):
 *   [336 .. pageSize - 1]
 *   Record format: [u16 keyLen][keyBytes][valueBytes]
 * </pre>
 */
final class RoartLeafArrayPage {

    static final short TYPE_LEAF_ARRAY = 5;
    static final int MAX_ENTRIES = 64;

    private static final int OFF_PAGE_TYPE = 0;
    private static final int OFF_COUNT = 2;
    private static final int OFF_FREE_SPACE_OFFSET = 4;
    private static final int OFF_FRAGMENTED_BYTES = 6;
    private static final int OFF_BITMAP = 8;
    private static final int OFF_FP = 16;
    private static final int OFF_SLOTS = 80;
    static final int PAYLOAD_MIN_OFFSET = OFF_SLOTS + MAX_ENTRIES * 4; // 336

    private static final long SWAR_LO = 0x0101_0101_0101_0101L;
    private static final long SWAR_HI = 0x8080_8080_8080_8080L;

    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LONG_BE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.BIG_ENDIAN);

    private RoartLeafArrayPage() {
    }

    static void init(byte[] page) {
        Arrays.fill(page, (byte) 0);
        SlottedPage.putUnsignedShort(page, OFF_PAGE_TYPE, TYPE_LEAF_ARRAY);
        SlottedPage.putUnsignedShort(page, OFF_COUNT, 0);
        SlottedPage.putUnsignedShort(page, OFF_FREE_SPACE_OFFSET, page.length);
        SlottedPage.putUnsignedShort(page, OFF_FRAGMENTED_BYTES, 0);
        LONG_BE.set(page, OFF_BITMAP, 0L);
    }

    static short pageType(byte[] page) {
        return (short) SlottedPage.getUnsignedShort(page, OFF_PAGE_TYPE);
    }

    static int count(byte[] page) {
        return SlottedPage.getUnsignedShort(page, OFF_COUNT);
    }

    static long bitmap(byte[] page) {
        return (long) LONG_BE.get(page, OFF_BITMAP);
    }

    static int freeSpaceOffset(byte[] page) {
        return SlottedPage.getUnsignedShort(page, OFF_FREE_SPACE_OFFSET);
    }

    static int fragmentedBytes(byte[] page) {
        return SlottedPage.getUnsignedShort(page, OFF_FRAGMENTED_BYTES);
    }

    static int contiguousFreeSpace(byte[] page) {
        return freeSpaceOffset(page) - PAYLOAD_MIN_OFFSET;
    }

    static int totalFreeSpace(byte[] page) {
        return contiguousFreeSpace(page) + fragmentedBytes(page);
    }

    static int slotOffset(byte[] page, int slot) {
        return SlottedPage.getUnsignedShort(page, OFF_SLOTS + slot * 4);
    }

    static int slotLength(byte[] page, int slot) {
        return SlottedPage.getUnsignedShort(page, OFF_SLOTS + slot * 4 + 2);
    }

    static byte fingerprintAt(byte[] page, int slot) {
        return page[OFF_FP + slot];
    }

    private static void setSlot(byte[] page, int slot, int off, int len) {
        int base = OFF_SLOTS + slot * 4;
        SlottedPage.putUnsignedShort(page, base, off);
        SlottedPage.putUnsignedShort(page, base + 2, len);
    }

    /**
     * Computes a 1-byte non-zero fingerprint with bit 7 always set ({@code [0x80..0xFF]}),
     * matching {@code makeTag} in {@code formal/roart/Roart/Swar.lean}.
     */
    static byte computeTag(byte[] key, int off, int len) {
        // Fast FNV-1a-like mix over key bytes (fast for both 4B ints and long URLs)
        int h = 0x811C9DC5 ^ len;
        for (int i = 0; i < len; i++) {
            h ^= (key[off + i] & 0xFF);
            h *= 0x01000193;
        }
        h ^= (h >>> 16);
        h ^= (h >>> 8);
        return (byte) (h | 0x80);
    }

    /**
     * SWAR fingerprint lookup across all 64 slots (8 x 8-byte words).
     * Returns matching {@code slot ∈ [0..63]}, or {@code -1} if absent.
     */
    static int findSlot(byte[] page, byte[] key, int keyOff, int keyLen) {
        byte tag = computeTag(key, keyOff, keyLen);
        long pattern = (tag & 0xFFL) * SWAR_LO;
        for (int w = 0; w < 8; w++) {
            long word = (long) LONG_LE.get(page, OFF_FP + (w << 3));
            long x = word ^ pattern;
            long eq = (x - SWAR_LO) & ~x & SWAR_HI;
            while (eq != 0L) {
                int lane = Long.numberOfTrailingZeros(eq) >>> 3;
                int slot = (w << 3) + lane;
                int off = slotOffset(page, slot);
                int kLen = SlottedPage.getUnsignedShort(page, off);
                if (kLen == keyLen && Arrays.equals(page, off + 2, off + 2 + kLen, key, keyOff, keyOff + keyLen)) {
                    return slot;
                }
                eq &= (eq - 1L);
            }
        }
        return -1;
    }

    /**
     * O(1) unsorted insert into the first free slot. Returns {@code true} on success, or
     * {@code false} if the LeafArray is full (64 entries or insufficient payload bytes).
     */
    static boolean insert(byte[] page, byte[] key, byte[] value, byte[] scratch) {
        long bm = bitmap(page);
        if (bm == -1L) {
            return false;
        }
        int recLen = 2 + key.length + value.length;
        if (totalFreeSpace(page) < recLen) {
            return false;
        }
        if (contiguousFreeSpace(page) < recLen) {
            compact(page, scratch);
        }
        int slot = Long.numberOfTrailingZeros(~bm);
        int newOff = freeSpaceOffset(page) - recLen;
        SlottedPage.putUnsignedShort(page, OFF_FREE_SPACE_OFFSET, newOff);
        writeRecord(page, newOff, key, value);
        setSlot(page, slot, newOff, recLen);
        page[OFF_FP + slot] = computeTag(key, 0, key.length);
        LONG_BE.set(page, OFF_BITMAP, bm | (1L << slot));
        SlottedPage.putUnsignedShort(page, OFF_COUNT, count(page) + 1);
        return true;
    }

    /**
     * Updates an existing slot in-place. Returns {@code false} if the grown record does not fit.
     */
    static boolean update(byte[] page, int slot, byte[] key, byte[] value, byte[] scratch) {
        int oldOff = slotOffset(page, slot);
        int oldLen = slotLength(page, slot);
        int newLen = 2 + key.length + value.length;
        if (newLen <= oldLen) {
            writeRecord(page, oldOff, key, value);
            setSlot(page, slot, oldOff, newLen);
            int slack = oldLen - newLen;
            if (slack > 0) {
                SlottedPage.putUnsignedShort(page, OFF_FRAGMENTED_BYTES, fragmentedBytes(page) + slack);
            }
            return true;
        }
        int extra = newLen - oldLen;
        if (totalFreeSpace(page) < extra) {
            return false;
        }
        setSlot(page, slot, oldOff, 0);
        SlottedPage.putUnsignedShort(page, OFF_FRAGMENTED_BYTES, fragmentedBytes(page) + oldLen);
        if (contiguousFreeSpace(page) < newLen) {
            compact(page, scratch);
        }
        int newOff = freeSpaceOffset(page) - newLen;
        SlottedPage.putUnsignedShort(page, OFF_FREE_SPACE_OFFSET, newOff);
        writeRecord(page, newOff, key, value);
        setSlot(page, slot, newOff, newLen);
        return true;
    }

    /** Deletes {@code slot} in O(1) and returns the updated live count. */
    static int delete(byte[] page, int slot) {
        long bm = bitmap(page);
        int oldOff = slotOffset(page, slot);
        int oldLen = slotLength(page, slot);
        page[OFF_FP + slot] = 0;
        setSlot(page, slot, 0, 0);
        LONG_BE.set(page, OFF_BITMAP, bm & ~(1L << slot));
        int newCount = count(page) - 1;
        SlottedPage.putUnsignedShort(page, OFF_COUNT, newCount);
        if (oldOff == freeSpaceOffset(page)) {
            SlottedPage.putUnsignedShort(page, OFF_FREE_SPACE_OFFSET, oldOff + oldLen);
        } else {
            SlottedPage.putUnsignedShort(page, OFF_FRAGMENTED_BYTES, fragmentedBytes(page) + oldLen);
        }
        return newCount;
    }

    /** Compacts payload bytes densely while preserving all 64 slot indices, {@code bitmap}, and {@code fp[]}. */
    static void compact(byte[] page, byte[] scratch) {
        System.arraycopy(page, 0, scratch, 0, PAYLOAD_MIN_OFFSET);
        long bm = bitmap(page);
        int writePos = page.length;
        long iter = bm;
        while (iter != 0L) {
            int slot = Long.numberOfTrailingZeros(iter);
            iter &= (iter - 1L);
            int len = slotLength(page, slot);
            if (len > 0) {
                int off = slotOffset(page, slot);
                writePos -= len;
                System.arraycopy(page, off, scratch, writePos, len);
                setSlot(scratch, slot, writePos, len);
            }
        }
        SlottedPage.putUnsignedShort(scratch, OFF_FREE_SPACE_OFFSET, writePos);
        SlottedPage.putUnsignedShort(scratch, OFF_FRAGMENTED_BYTES, 0);
        Arrays.fill(scratch, PAYLOAD_MIN_OFFSET, writePos, (byte) 0);
        System.arraycopy(scratch, 0, page, 0, page.length);
    }

    static byte[] readKey(byte[] page, int slot) {
        int off = slotOffset(page, slot);
        int kLen = SlottedPage.getUnsignedShort(page, off);
        return Arrays.copyOfRange(page, off + 2, off + 2 + kLen);
    }

    static byte[] readValue(byte[] page, int slot) {
        int off = slotOffset(page, slot);
        int len = slotLength(page, slot);
        int kLen = SlottedPage.getUnsignedShort(page, off);
        return Arrays.copyOfRange(page, off + 2 + kLen, off + len);
    }

    private static void writeRecord(byte[] page, int off, byte[] key, byte[] value) {
        SlottedPage.putUnsignedShort(page, off, key.length);
        System.arraycopy(key, 0, page, off + 2, key.length);
        System.arraycopy(value, 0, page, off + 2 + key.length, value.length);
    }
}

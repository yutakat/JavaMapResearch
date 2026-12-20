package io.github.maps.impl.lsm;

import io.github.maps.disk.SlottedPage;
import io.github.maps.impl.hope.HopeEncoder;

import java.util.Arrays;

/**
 * Immutable ~98%-full per-block LCP prefix-compressed SSTable data page, with optional
 * <b>suffix-only HOPE compression</b> (for bottom-level archive SSTables) and zero-overhead
 * per-entry tombstone tagging.
 *
 * <h3>Page Binary Layout (4 KiB default)</h3>
 * <pre>
 * Header (16 bytes):
 *   [0..1]   u16 pageType      (TYPE_SST_DATA = 10)
 *   [2..3]   u16 slotCount     (number of sorted entries in this block)
 *   [4..5]   u16 prefixLen     (shared raw LCP prefix length across all keys in this block)
 *   [6..7]   u16 flags         (bit 0 = FLAG_SUFFIX_HOPE)
 *   [8..11]  int nextDataPage  (next SSTable data block pageId, or -1 if last)
 *   [12..15] int reserved
 *
 * Shared Raw Block Prefix Bytes:
 *   [16 .. 16 + prefixLen - 1]
 *
 * Sorted Slot Directory (4 bytes/slot starting at dirStart = 16 + prefixLen):
 *   slot i: [u16 recOffset][u16 recLen]
 *
 * Payload Area (packed downward from pageSize):
 *   Record format: [u16 sufLenAndFlag][storedSufBytes][valueBytes]
 *   - bit 15 (0x8000) of sufLenAndFlag = TOMBSTONE flag (valueBytes empty)
 *   - bits 0..14 (0x7FFF) = storedSufLen
 *   - Raw mode (suffixEncoder == null): storedSufBytes = key[prefixLen..]
 *   - Suffix-HOPE mode (suffixEncoder != null): storedSufBytes = HOPE(key[prefixLen..])
 * </pre>
 */
final class SstDataPage {

    static final short TYPE_SST_DATA = 10;
    static final int HEADER_SIZE = 16;
    static final int SLOT_SIZE = 4;

    static final int FLAG_SUFFIX_HOPE = 1;
    static final int TOMBSTONE_BIT = 0x8000;
    static final int SUF_LEN_MASK = 0x7FFF;

    /** Sentinel returned by {@link #binarySearch} when a query suffix is unencodable by HOPE. */
    static final int ABSENT_UNENCODABLE = Integer.MIN_VALUE;

    private static final int OFF_PAGE_TYPE = 0;
    private static final int OFF_SLOT_COUNT = 2;
    private static final int OFF_PREFIX_LEN = 4;
    private static final int OFF_FLAGS = 6;
    private static final int OFF_NEXT_DATA_PAGE = 8;

    private SstDataPage() {
    }

    static void init(byte[] page, byte[] prefixSrc, int prefixLen, boolean suffixHope, int nextDataPage) {
        Arrays.fill(page, (byte) 0);
        SlottedPage.putUnsignedShort(page, OFF_PAGE_TYPE, TYPE_SST_DATA);
        SlottedPage.putUnsignedShort(page, OFF_SLOT_COUNT, 0);
        SlottedPage.putUnsignedShort(page, OFF_PREFIX_LEN, prefixLen);
        SlottedPage.putUnsignedShort(page, OFF_FLAGS, suffixHope ? FLAG_SUFFIX_HOPE : 0);
        SlottedPage.putInt(page, OFF_NEXT_DATA_PAGE, nextDataPage);
        if (prefixLen > 0) {
            System.arraycopy(prefixSrc, 0, page, HEADER_SIZE, prefixLen);
        }
    }

    static short pageType(byte[] page) {
        return (short) SlottedPage.getUnsignedShort(page, OFF_PAGE_TYPE);
    }

    static int slotCount(byte[] page) {
        return SlottedPage.getUnsignedShort(page, OFF_SLOT_COUNT);
    }

    static int prefixLen(byte[] page) {
        return SlottedPage.getUnsignedShort(page, OFF_PREFIX_LEN);
    }

    static boolean isSuffixHope(byte[] page) {
        return (SlottedPage.getUnsignedShort(page, OFF_FLAGS) & FLAG_SUFFIX_HOPE) != 0;
    }

    static int nextDataPage(byte[] page) {
        return SlottedPage.getInt(page, OFF_NEXT_DATA_PAGE);
    }

    static void setNextDataPage(byte[] page, int pid) {
        SlottedPage.putInt(page, OFF_NEXT_DATA_PAGE, pid);
    }

    static int dirStart(byte[] page) {
        return HEADER_SIZE + prefixLen(page);
    }

    /**
     * Builds an immutable packed {@code SstDataPage} from sorted entries {@code [from, to)}.
     *
     * @param vals entry values; {@code vals[i] == null} indicates a tombstone.
     */
    static void buildFromSorted(
            byte[] page,
            byte[][] keys,
            byte[][] vals,
            int from,
            int to,
            int prefixLen,
            int nextDataPage,
            HopeEncoder suffixEncoder,
            byte[] hopeScratch) {
        int count = to - from;
        if (count <= 0) {
            throw new IllegalArgumentException("Empty SST data block");
        }
        init(page, keys[from], prefixLen, suffixEncoder != null, nextDataPage);
        int dir = HEADER_SIZE + prefixLen;
        int writePos = page.length;
        for (int i = 0; i < count; i++) {
            byte[] k = keys[from + i];
            byte[] v = vals[from + i];
            boolean tombstone = (v == null);
            byte[] sufBuf;
            int sufOff;
            int sufLen;
            if (suffixEncoder == null) {
                sufBuf = k;
                sufOff = prefixLen;
                sufLen = k.length - prefixLen;
            } else {
                sufLen = suffixEncoder.encodeBytes(k, prefixLen, k.length - prefixLen, hopeScratch);
                if (sufLen < 0) {
                    throw new IllegalStateException("Key suffix unencodable by archive HopeEncoder");
                }
                sufBuf = hopeScratch;
                sufOff = 0;
            }
            if (sufLen > SUF_LEN_MASK) {
                throw new IllegalArgumentException("Encoded suffix exceeds 32767 bytes: " + sufLen);
            }
            int vLen = tombstone ? 0 : v.length;
            int recLen = 2 + sufLen + vLen;
            writePos -= recLen;
            if (writePos < dir + count * SLOT_SIZE) {
                throw new IllegalStateException("SstDataPage overflow while building block");
            }
            int headerWord = sufLen | (tombstone ? TOMBSTONE_BIT : 0);
            SlottedPage.putUnsignedShort(page, writePos, headerWord);
            if (sufLen > 0) {
                System.arraycopy(sufBuf, sufOff, page, writePos + 2, sufLen);
            }
            if (vLen > 0) {
                System.arraycopy(v, 0, page, writePos + 2 + sufLen, vLen);
            }
            int slotBase = dir + i * SLOT_SIZE;
            SlottedPage.putUnsignedShort(page, slotBase, writePos);
            SlottedPage.putUnsignedShort(page, slotBase + 2, recLen);
        }
        SlottedPage.putUnsignedShort(page, OFF_SLOT_COUNT, count);
    }

    /**
     * Zero-allocation prefix-skipping binary search with optional suffix-only HOPE encoding.
     */
    static int binarySearch(
            byte[] page,
            byte[] key,
            int keyOff,
            int keyLen,
            HopeEncoder suffixEncoder,
            byte[] hopeScratch) {
        int count = slotCount(page);
        int pLen = prefixLen(page);
        if (pLen > 0) {
            int cmpLen = Math.min(pLen, keyLen);
            int m = Arrays.mismatch(page, HEADER_SIZE, HEADER_SIZE + cmpLen, key, keyOff, keyOff + cmpLen);
            if (m >= 0) {
                int pb = page[HEADER_SIZE + m] & 0xFF;
                int kb = key[keyOff + m] & 0xFF;
                return (kb < pb) ? -1 : -(count + 1);
            }
            if (keyLen < pLen) {
                return -1;
            }
        }

        int dir = HEADER_SIZE + pLen;
        byte[] targetBuf;
        int targetOff;
        int targetEnd;

        if (suffixEncoder == null) {
            targetBuf = key;
            targetOff = keyOff + pLen;
            targetEnd = keyOff + keyLen;
        } else {
            int encLen = suffixEncoder.encodeBytes(key, keyOff + pLen, keyLen - pLen, hopeScratch);
            if (encLen < 0) {
                return ABSENT_UNENCODABLE;
            }
            targetBuf = hopeScratch;
            targetOff = 0;
            targetEnd = encLen;
        }

        int lo = 0;
        int hi = count - 1;
        while (lo <= hi) {
            int mid = (lo + hi) >>> 1;
            int off = SlottedPage.getUnsignedShort(page, dir + mid * SLOT_SIZE);
            int sLen = SlottedPage.getUnsignedShort(page, off) & SUF_LEN_MASK;
            int cmp = Arrays.compareUnsigned(page, off + 2, off + 2 + sLen, targetBuf, targetOff, targetEnd);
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

    static int findLowerBoundRaw(
            byte[] page, byte[] boundKey, boolean strictGreater, HopeEncoder suffixEncoder, byte[] decodeBuf) {
        int count = slotCount(page);
        int pLen = prefixLen(page);
        int dir = HEADER_SIZE + pLen;
        if (pLen > 0) {
            System.arraycopy(page, HEADER_SIZE, decodeBuf, 0, pLen);
        }
        for (int i = 0; i < count; i++) {
            int off = SlottedPage.getUnsignedShort(page, dir + i * SLOT_SIZE);
            int sLen = SlottedPage.getUnsignedShort(page, off) & SUF_LEN_MASK;
            int rawSufLen;
            if (suffixEncoder == null) {
                if (sLen > 0) {
                    System.arraycopy(page, off + 2, decodeBuf, pLen, sLen);
                }
                rawSufLen = sLen;
            } else {
                rawSufLen = suffixEncoder.decodeBytesInto(page, off + 2, sLen, decodeBuf, pLen);
            }
            int cmp = Arrays.compareUnsigned(decodeBuf, 0, pLen + rawSufLen, boundKey, 0, boundKey.length);
            if (strictGreater ? (cmp > 0) : (cmp >= 0)) {
                return i;
            }
        }
        return count;
    }

    static boolean isTombstone(byte[] page, int slotIdx) {
        int dir = HEADER_SIZE + prefixLen(page);
        int off = SlottedPage.getUnsignedShort(page, dir + slotIdx * SLOT_SIZE);
        return (SlottedPage.getUnsignedShort(page, off) & TOMBSTONE_BIT) != 0;
    }

    static int valueOffset(byte[] page, int slotIdx) {
        int dir = HEADER_SIZE + prefixLen(page);
        int off = SlottedPage.getUnsignedShort(page, dir + slotIdx * SLOT_SIZE);
        int sLen = SlottedPage.getUnsignedShort(page, off) & SUF_LEN_MASK;
        return off + 2 + sLen;
    }

    static int valueLength(byte[] page, int slotIdx) {
        int dir = HEADER_SIZE + prefixLen(page);
        int base = dir + slotIdx * SLOT_SIZE;
        int off = SlottedPage.getUnsignedShort(page, base);
        int recLen = SlottedPage.getUnsignedShort(page, base + 2);
        int sLen = SlottedPage.getUnsignedShort(page, off) & SUF_LEN_MASK;
        return recLen - 2 - sLen;
    }

    static byte[] readValue(byte[] page, int slotIdx) {
        int dir = HEADER_SIZE + prefixLen(page);
        int base = dir + slotIdx * SLOT_SIZE;
        int off = SlottedPage.getUnsignedShort(page, base);
        int recLen = SlottedPage.getUnsignedShort(page, base + 2);
        int word = SlottedPage.getUnsignedShort(page, off);
        if ((word & TOMBSTONE_BIT) != 0) {
            return null;
        }
        int sLen = word & SUF_LEN_MASK;
        return Arrays.copyOfRange(page, off + 2 + sLen, off + recLen);
    }

    /** Decodes full key at {@code slotIdx} into {@code decodeBuf[0..)} and returns its length. */
    static int decodeFullKeyInto(
            byte[] page, int slotIdx, HopeEncoder suffixEncoder, byte[] decodeBuf) {
        int pLen = prefixLen(page);
        int dir = HEADER_SIZE + pLen;
        int off = SlottedPage.getUnsignedShort(page, dir + slotIdx * SLOT_SIZE);
        int sLen = SlottedPage.getUnsignedShort(page, off) & SUF_LEN_MASK;
        if (pLen > 0) {
            System.arraycopy(page, HEADER_SIZE, decodeBuf, 0, pLen);
        }
        if (suffixEncoder == null) {
            if (sLen > 0) {
                System.arraycopy(page, off + 2, decodeBuf, pLen, sLen);
            }
            return pLen + sLen;
        }
        int rawSufLen = suffixEncoder.decodeBytesInto(page, off + 2, sLen, decodeBuf, pLen);
        return pLen + rawSufLen;
    }

    static byte[] readFullKey(byte[] page, int slotIdx, HopeEncoder suffixEncoder, byte[] decodeBuf) {
        int len = decodeFullKeyInto(page, slotIdx, suffixEncoder, decodeBuf);
        return Arrays.copyOf(decodeBuf, len);
    }
}

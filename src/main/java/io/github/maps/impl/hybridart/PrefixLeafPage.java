package io.github.maps.impl.hybridart;

import io.github.maps.disk.SlottedPage;
import io.github.maps.impl.hope.HopeEncoder;

import java.util.Arrays;

/**
 * Per-leaf LCP prefix-compressed sorted slotted leaf page for Hybrid On-Disk ART
 * ({@link HybridArtEngine}), with optional <b>suffix-only HOPE compression</b>
 * (proven equivalent in {@code formal/hybridart/HybridArt/PrefixLeaf.lean}:
 * {@code PrefixLeaf.lookupSuffixEncoded_eq_decode} &amp; {@code encodeSuffixes_sorted_iff}).
 *
 * <h3>Page Binary Layout (4 KiB default)</h3>
 * <pre>
 * Header (24 bytes):
 *   [0..1]   short pageType        (TYPE_PREFIX_LEAF = 6)
 *   [2..3]   short slotCount       (number of sorted entries)
 *   [4..5]   short freeSpaceOffset (lowest payload byte; grows downward from pageSize)
 *   [6..7]   short fragmentedBytes (dead bytes in payload area)
 *   [8..11]  int   rightSibling    (-1 if none)
 *   [12..15] int   leftSibling     (-1 if none)
 *   [16..17] u16   anchorLen       (length of this leaf's raw Anchor ART key; 0 for leftmost leaf)
 *   [18..19] u16   prefixLen       (shared raw LCP prefix length across all keys in this leaf)
 *   [20..23] int   reserved
 *
 * Immutable Raw Anchor Bytes:
 *   [24 .. 24 + anchorLen - 1]
 *
 * Shared Raw Leaf Prefix Bytes:
 *   [24 + anchorLen .. 24 + anchorLen + prefixLen - 1]
 *
 * Sorted Slot Directory (4 bytes/slot starting at dirStart = 24 + anchorLen + prefixLen):
 *   slot i: [u16 offset][u16 length]
 *
 * Payload Area (grows downward from pageSize):
 *   Record format: [u16 storedSufLen][storedSufBytes][valueBytes]
 *   - Raw mode (suffixEncoder == null): storedSufBytes = key[prefixLen ..]
 *   - Suffix-HOPE mode (suffixEncoder != null): storedSufBytes = HOPE(key[prefixLen ..])
 * </pre>
 */
final class PrefixLeafPage {

    static final short TYPE_PREFIX_LEAF = 6;
    static final int HEADER_SIZE = 24;
    static final int SLOT_SIZE = 4;

    /** Sentinel returned by {@link #binarySearch} when a query suffix is unencodable by HOPE (guaranteed miss). */
    static final int ABSENT_UNENCODABLE = Integer.MIN_VALUE;

    private static final int OFF_PAGE_TYPE = 0;
    private static final int OFF_SLOT_COUNT = 2;
    private static final int OFF_FREE_SPACE_OFFSET = 4;
    private static final int OFF_FRAGMENTED_BYTES = 6;
    private static final int OFF_RIGHT_SIBLING = 8;
    private static final int OFF_LEFT_SIBLING = 12;
    private static final int OFF_ANCHOR_LEN = 16;
    private static final int OFF_PREFIX_LEN = 18;

    private PrefixLeafPage() {
    }

    static void init(byte[] page, byte[] anchor, byte[] prefix, int prefixLen) {
        Arrays.fill(page, (byte) 0);
        SlottedPage.putUnsignedShort(page, OFF_PAGE_TYPE, TYPE_PREFIX_LEAF);
        SlottedPage.putUnsignedShort(page, OFF_SLOT_COUNT, 0);
        SlottedPage.putUnsignedShort(page, OFF_FREE_SPACE_OFFSET, page.length);
        SlottedPage.putUnsignedShort(page, OFF_FRAGMENTED_BYTES, 0);
        SlottedPage.putInt(page, OFF_RIGHT_SIBLING, SlottedPage.NO_PAGE);
        SlottedPage.putInt(page, OFF_LEFT_SIBLING, SlottedPage.NO_PAGE);
        SlottedPage.putUnsignedShort(page, OFF_ANCHOR_LEN, anchor.length);
        SlottedPage.putUnsignedShort(page, OFF_PREFIX_LEN, prefixLen);
        if (anchor.length > 0) {
            System.arraycopy(anchor, 0, page, HEADER_SIZE, anchor.length);
        }
        if (prefixLen > 0) {
            System.arraycopy(prefix, 0, page, HEADER_SIZE + anchor.length, prefixLen);
        }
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

    static int rightSibling(byte[] page) {
        return SlottedPage.getInt(page, OFF_RIGHT_SIBLING);
    }

    static void setRightSibling(byte[] page, int pid) {
        SlottedPage.putInt(page, OFF_RIGHT_SIBLING, pid);
    }

    static int leftSibling(byte[] page) {
        return SlottedPage.getInt(page, OFF_LEFT_SIBLING);
    }

    static void setLeftSibling(byte[] page, int pid) {
        SlottedPage.putInt(page, OFF_LEFT_SIBLING, pid);
    }

    static int anchorLen(byte[] page) {
        return SlottedPage.getUnsignedShort(page, OFF_ANCHOR_LEN);
    }

    static int prefixLen(byte[] page) {
        return SlottedPage.getUnsignedShort(page, OFF_PREFIX_LEN);
    }

    static int prefixOffset(byte[] page) {
        return HEADER_SIZE + anchorLen(page);
    }

    static int dirStart(byte[] page) {
        return HEADER_SIZE + anchorLen(page) + prefixLen(page);
    }

    static byte[] readAnchor(byte[] page) {
        int aLen = anchorLen(page);
        return Arrays.copyOfRange(page, HEADER_SIZE, HEADER_SIZE + aLen);
    }

    private static void setSlot(byte[] page, int dirStart, int slotIdx, int off, int len) {
        int base = dirStart + slotIdx * SLOT_SIZE;
        SlottedPage.putUnsignedShort(page, base, off);
        SlottedPage.putUnsignedShort(page, base + 2, len);
    }

    static int contiguousFreeSpace(byte[] page) {
        int dirEnd = dirStart(page) + slotCount(page) * SLOT_SIZE;
        return freeSpaceOffset(page) - dirEnd;
    }

    static int totalFreeSpace(byte[] page) {
        return contiguousFreeSpace(page) + fragmentedBytes(page);
    }

    static int usedBytes(byte[] page) {
        return (page.length - dirStart(page)) - totalFreeSpace(page);
    }

    static int commonPrefixWithLeaf(byte[] page, byte[] key, int keyOff, int keyLen) {
        int pLen = prefixLen(page);
        if (pLen == 0) {
            return 0;
        }
        int pOff = prefixOffset(page);
        int cmpLen = Math.min(pLen, keyLen);
        int m = Arrays.mismatch(page, pOff, pOff + cmpLen, key, keyOff, keyOff + cmpLen);
        return (m < 0) ? cmpLen : m;
    }

    /**
     * Prefix-skipping binary search with optional suffix-only HOPE encoding.
     *
     * <ol>
     *   <li>Checks raw {@code leafPrefix} ONCE via {@code Arrays.mismatch}; if {@code key}
     *       diverges, returns immediately with <b>zero HOPE encoding</b>!</li>
     *   <li>If {@code suffixEncoder != null}, encodes ONLY {@code key[keyOff + pLen .. keyOff + keyLen)}
     *       into {@code hopeScratch} and binary searches the HOPE-encoded suffixes.</li>
     * </ol>
     *
     * @return {@code slotIdx >= 0} on hit, {@code -(insertionPoint + 1)} on miss, or
     *         {@link #ABSENT_UNENCODABLE} if {@code suffixEncoder} rejects a byte in the query suffix.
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
        int pOff = HEADER_SIZE + anchorLen(page);
        if (pLen > 0) {
            int cmpLen = Math.min(pLen, keyLen);
            int m = Arrays.mismatch(page, pOff, pOff + cmpLen, key, keyOff, keyOff + cmpLen);
            if (m >= 0) {
                int pb = page[pOff + m] & 0xFF;
                int kb = key[keyOff + m] & 0xFF;
                return (kb < pb) ? -1 : -(count + 1);
            }
            if (keyLen < pLen) {
                return -1;
            }
        }

        int dir = pOff + pLen;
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
            int sLen = SlottedPage.getUnsignedShort(page, off);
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

    /**
     * Fallback lower-bound slot finder used ONLY when a range-scan bound contains a character
     * outside a non-universal suffix HOPE dictionary.
     */
    static int findLowerBoundRaw(
            byte[] page, byte[] boundKey, boolean strictGreater, HopeEncoder suffixEncoder, byte[] decodeBuf) {
        int count = slotCount(page);
        int aLen = anchorLen(page);
        int pLen = prefixLen(page);
        int dir = HEADER_SIZE + aLen + pLen;
        if (pLen > 0) {
            System.arraycopy(page, HEADER_SIZE + aLen, decodeBuf, 0, pLen);
        }
        for (int i = 0; i < count; i++) {
            int off = SlottedPage.getUnsignedShort(page, dir + i * SLOT_SIZE);
            int sLen = SlottedPage.getUnsignedShort(page, off);
            int rawSufLen = (suffixEncoder == null)
                    ? copyRaw(page, off + 2, sLen, decodeBuf, pLen)
                    : suffixEncoder.decodeBytesInto(page, off + 2, sLen, decodeBuf, pLen);
            int cmp = Arrays.compareUnsigned(decodeBuf, 0, pLen + rawSufLen, boundKey, 0, boundKey.length);
            if (strictGreater ? (cmp > 0) : (cmp >= 0)) {
                return i;
            }
        }
        return count;
    }

    private static int copyRaw(byte[] src, int srcOff, int len, byte[] dst, int dstOff) {
        if (len > 0) {
            System.arraycopy(src, srcOff, dst, dstOff, len);
        }
        return len;
    }

    static boolean insertWithPrefix(
            byte[] page,
            int slotIdx,
            byte[] fullKey,
            byte[] value,
            HopeEncoder suffixEncoder,
            byte[] hopeScratch,
            byte[] scratch) {
        int pLen = prefixLen(page);
        byte[] sufBuf;
        int sufOff;
        int sufLen;
        if (suffixEncoder == null) {
            sufBuf = fullKey;
            sufOff = pLen;
            sufLen = fullKey.length - pLen;
        } else {
            sufLen = suffixEncoder.encodeBytes(fullKey, pLen, fullKey.length - pLen, hopeScratch);
            if (sufLen < 0) {
                throw new IllegalArgumentException("Key suffix contains byte absent from suffix HopeEncoder");
            }
            sufBuf = hopeScratch;
            sufOff = 0;
        }

        int recLen = 2 + sufLen + value.length;
        int needed = SLOT_SIZE + recLen;
        if (totalFreeSpace(page) < needed) {
            return false;
        }
        if (contiguousFreeSpace(page) < needed) {
            compact(page, scratch);
        }
        int dir = dirStart(page);
        int n = slotCount(page);
        int newOff = freeSpaceOffset(page) - recLen;
        SlottedPage.putUnsignedShort(page, OFF_FREE_SPACE_OFFSET, newOff);
        if (slotIdx < n) {
            int srcPos = dir + slotIdx * SLOT_SIZE;
            System.arraycopy(page, srcPos, page, srcPos + SLOT_SIZE, (n - slotIdx) * SLOT_SIZE);
        }
        writeSuffixRecord(page, newOff, sufBuf, sufOff, sufLen, value);
        setSlot(page, dir, slotIdx, newOff, recLen);
        SlottedPage.putUnsignedShort(page, OFF_SLOT_COUNT, n + 1);
        return true;
    }

    static boolean updateAtSlot(
            byte[] page,
            int slotIdx,
            byte[] fullKey,
            byte[] value,
            HopeEncoder suffixEncoder,
            byte[] hopeScratch,
            byte[] scratch) {
        int dir = dirStart(page);
        int pLen = prefixLen(page);
        byte[] sufBuf;
        int sufOff;
        int sufLen;
        if (suffixEncoder == null) {
            sufBuf = fullKey;
            sufOff = pLen;
            sufLen = fullKey.length - pLen;
        } else {
            sufLen = suffixEncoder.encodeBytes(fullKey, pLen, fullKey.length - pLen, hopeScratch);
            if (sufLen < 0) {
                throw new IllegalArgumentException("Key suffix contains byte absent from suffix HopeEncoder");
            }
            sufBuf = hopeScratch;
            sufOff = 0;
        }

        int newLen = 2 + sufLen + value.length;
        int oldOff = SlottedPage.getUnsignedShort(page, dir + slotIdx * SLOT_SIZE);
        int oldLen = SlottedPage.getUnsignedShort(page, dir + slotIdx * SLOT_SIZE + 2);
        if (newLen <= oldLen) {
            writeSuffixRecord(page, oldOff, sufBuf, sufOff, sufLen, value);
            setSlot(page, dir, slotIdx, oldOff, newLen);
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
        setSlot(page, dir, slotIdx, oldOff, 0);
        SlottedPage.putUnsignedShort(page, OFF_FRAGMENTED_BYTES, fragmentedBytes(page) + oldLen);
        if (contiguousFreeSpace(page) < newLen) {
            compact(page, scratch);
        }
        int newOff = freeSpaceOffset(page) - newLen;
        SlottedPage.putUnsignedShort(page, OFF_FREE_SPACE_OFFSET, newOff);
        writeSuffixRecord(page, newOff, sufBuf, sufOff, sufLen, value);
        setSlot(page, dir, slotIdx, newOff, newLen);
        return true;
    }

    static void deleteSlot(byte[] page, int slotIdx) {
        int dir = dirStart(page);
        int n = slotCount(page);
        int oldOff = SlottedPage.getUnsignedShort(page, dir + slotIdx * SLOT_SIZE);
        int oldLen = SlottedPage.getUnsignedShort(page, dir + slotIdx * SLOT_SIZE + 2);
        if (slotIdx < n - 1) {
            int dstPos = dir + slotIdx * SLOT_SIZE;
            System.arraycopy(page, dstPos + SLOT_SIZE, page, dstPos, (n - 1 - slotIdx) * SLOT_SIZE);
        }
        SlottedPage.putUnsignedShort(page, OFF_SLOT_COUNT, n - 1);
        if (oldOff == freeSpaceOffset(page)) {
            SlottedPage.putUnsignedShort(page, OFF_FREE_SPACE_OFFSET, oldOff + oldLen);
        } else {
            SlottedPage.putUnsignedShort(page, OFF_FRAGMENTED_BYTES, fragmentedBytes(page) + oldLen);
        }
    }

    static void compact(byte[] page, byte[] scratch) {
        int dir = dirStart(page);
        int n = slotCount(page);
        int dirEnd = dir + n * SLOT_SIZE;
        System.arraycopy(page, 0, scratch, 0, dirEnd);
        int writePos = page.length;
        for (int i = 0; i < n; i++) {
            int off = SlottedPage.getUnsignedShort(page, dir + i * SLOT_SIZE);
            int len = SlottedPage.getUnsignedShort(page, dir + i * SLOT_SIZE + 2);
            writePos -= len;
            if (len > 0) {
                System.arraycopy(page, off, scratch, writePos, len);
            }
            setSlot(scratch, dir, i, writePos, len);
        }
        SlottedPage.putUnsignedShort(scratch, OFF_FREE_SPACE_OFFSET, writePos);
        SlottedPage.putUnsignedShort(scratch, OFF_FRAGMENTED_BYTES, 0);
        Arrays.fill(scratch, dirEnd, writePos, (byte) 0);
        System.arraycopy(scratch, 0, page, 0, page.length);
    }

    /**
     * Rebuilds {@code page} from sorted raw full {@code (keys[from..to), vals[from..to))}, computing
     * the exact tight raw LCP across {@code keys[from..to)} and optionally HOPE-encoding each suffix.
     */
    static boolean rebuildFromSorted(
            byte[] page,
            byte[] anchor,
            byte[][] keys,
            byte[][] vals,
            int from,
            int to,
            int leftSib,
            int rightSib,
            HopeEncoder suffixEncoder,
            byte[] hopeScratch,
            byte[] scratch) {
        int count = to - from;
        int newPfxLen = 0;
        byte[] pfxSrc = anchor;
        if (count >= 2) {
            byte[] first = keys[from];
            byte[] last = keys[to - 1];
            int limit = Math.min(first.length, last.length);
            int m = Arrays.mismatch(first, 0, limit, last, 0, limit);
            newPfxLen = (m < 0) ? limit : m;
            pfxSrc = first;
        }

        int dir = HEADER_SIZE + anchor.length + newPfxLen;
        int needed = dir + count * SLOT_SIZE;
        byte[][] encodedSufs = (suffixEncoder != null) ? new byte[count][] : null;

        for (int i = 0; i < count; i++) {
            byte[] k = keys[from + i];
            int sufLen;
            if (suffixEncoder == null) {
                sufLen = k.length - newPfxLen;
            } else {
                sufLen = suffixEncoder.encodeBytes(k, newPfxLen, k.length - newPfxLen, hopeScratch);
                if (sufLen < 0) {
                    throw new IllegalArgumentException("Key suffix contains byte absent from suffix HopeEncoder");
                }
                encodedSufs[i] = Arrays.copyOf(hopeScratch, sufLen);
            }
            needed += 2 + sufLen + vals[from + i].length;
        }
        if (needed > page.length) {
            return false;
        }

        init(scratch, anchor, pfxSrc, newPfxLen);
        setLeftSibling(scratch, leftSib);
        setRightSibling(scratch, rightSib);
        int writePos = scratch.length;
        for (int i = 0; i < count; i++) {
            byte[] v = vals[from + i];
            byte[] sufBuf;
            int sufOff;
            int sufLen;
            if (suffixEncoder == null) {
                sufBuf = keys[from + i];
                sufOff = newPfxLen;
                sufLen = sufBuf.length - newPfxLen;
            } else {
                sufBuf = encodedSufs[i];
                sufOff = 0;
                sufLen = sufBuf.length;
            }
            int recLen = 2 + sufLen + v.length;
            writePos -= recLen;
            writeSuffixRecord(scratch, writePos, sufBuf, sufOff, sufLen, v);
            setSlot(scratch, dir, i, writePos, recLen);
        }
        SlottedPage.putUnsignedShort(scratch, OFF_SLOT_COUNT, count);
        SlottedPage.putUnsignedShort(scratch, OFF_FREE_SPACE_OFFSET, writePos);
        System.arraycopy(scratch, 0, page, 0, page.length);
        return true;
    }

    static byte[] readFullKey(byte[] page, int slotIdx, HopeEncoder suffixEncoder, byte[] decodeBuf) {
        int aLen = anchorLen(page);
        int pLen = prefixLen(page);
        int dir = HEADER_SIZE + aLen + pLen;
        int off = SlottedPage.getUnsignedShort(page, dir + slotIdx * SLOT_SIZE);
        int sLen = SlottedPage.getUnsignedShort(page, off);
        if (suffixEncoder == null) {
            byte[] out = new byte[pLen + sLen];
            if (pLen > 0) {
                System.arraycopy(page, HEADER_SIZE + aLen, out, 0, pLen);
            }
            if (sLen > 0) {
                System.arraycopy(page, off + 2, out, pLen, sLen);
            }
            return out;
        }
        if (pLen > 0) {
            System.arraycopy(page, HEADER_SIZE + aLen, decodeBuf, 0, pLen);
        }
        int rawSufLen = suffixEncoder.decodeBytesInto(page, off + 2, sLen, decodeBuf, pLen);
        return Arrays.copyOf(decodeBuf, pLen + rawSufLen);
    }

    static byte[] readValue(byte[] page, int slotIdx) {
        int dir = dirStart(page);
        int off = SlottedPage.getUnsignedShort(page, dir + slotIdx * SLOT_SIZE);
        int len = SlottedPage.getUnsignedShort(page, dir + slotIdx * SLOT_SIZE + 2);
        int sLen = SlottedPage.getUnsignedShort(page, off);
        return Arrays.copyOfRange(page, off + 2 + sLen, off + len);
    }

    static int valueOffset(byte[] page, int slotIdx) {
        int dir = dirStart(page);
        int off = SlottedPage.getUnsignedShort(page, dir + slotIdx * SLOT_SIZE);
        int sLen = SlottedPage.getUnsignedShort(page, off);
        return off + 2 + sLen;
    }

    static int valueLength(byte[] page, int slotIdx) {
        int dir = dirStart(page);
        int off = SlottedPage.getUnsignedShort(page, dir + slotIdx * SLOT_SIZE);
        int len = SlottedPage.getUnsignedShort(page, dir + slotIdx * SLOT_SIZE + 2);
        int sLen = SlottedPage.getUnsignedShort(page, off);
        return len - 2 - sLen;
    }

    private static void writeSuffixRecord(
            byte[] page, int off, byte[] sufBuf, int sufOff, int sufLen, byte[] value) {
        SlottedPage.putUnsignedShort(page, off, sufLen);
        if (sufLen > 0) {
            System.arraycopy(sufBuf, sufOff, page, off + 2, sufLen);
        }
        if (value.length > 0) {
            System.arraycopy(value, 0, page, off + 2 + sufLen, value.length);
        }
    }
}

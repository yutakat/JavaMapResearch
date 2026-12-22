package io.github.maps.impl.lsm;

import io.github.maps.disk.BufferPool;
import io.github.maps.disk.SlottedPage;
import io.github.maps.impl.bptree.BPlusTreeEngine;
import io.github.maps.impl.hope.HopeEncoder;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.IOException;
import java.io.UncheckedIOException;
import java.util.Arrays;

/**
 * Immutable on-disk SSTable stored entirely as 4 KiB pages inside the shared {@link BufferPool}.
 *
 * <p>Consists of:
 * <ul>
 *   <li>Linked {@link SstDataPage} blocks (~98%-full LCP prefix-compressed, optionally suffix-HOPE
 *       encoded for bottom archive {@code L_max}).</li>
 *   <li>Chained {@code TYPE_SST_META_BLOB} pages persisting the SSTable descriptor,
 *       {@link LsmBloomFilter}, {@link SstFenceIndex}, and optional {@link HopeEncoder}.</li>
 * </ul>
 */
final class SstTable {

    static final short TYPE_SST_META_BLOB = 11;
    static final int BLOB_HEADER_SIZE = 8; // [u16 type][u16 usedBytes][int nextBlobPage]

    /** Identity sentinel returned by {@link #lookupDecoded} when a key maps to a tombstone. */
    static final Object TOMBSTONE_SENTINEL = new Object();

    /** Identity sentinel returned by {@link #lookupBytes} when a key maps to a tombstone. */
    static final byte[] TOMBSTONE_BYTES = new byte[0];

    private static final int SST_MAGIC = 0x53535432; // "SST2" (tagged LsmFilter: Bloom or SuRF)

    final int id;
    final int level;
    final int metaHeadPageId;
    final int entryCount;
    final int tombstoneCount;
    final byte[] minKey;
    final byte[] maxKey;
    final LsmFilter filter;
    final SstFenceIndex index;
    final HopeEncoder suffixEncoder; // null for raw L0/L1, non-null for suffix-HOPE L_max
    final int[] metaBlobPageIds;

    SstTable(
            int id,
            int level,
            int metaHeadPageId,
            int entryCount,
            int tombstoneCount,
            byte[] minKey,
            byte[] maxKey,
            LsmFilter filter,
            SstFenceIndex index,
            HopeEncoder suffixEncoder,
            int[] metaBlobPageIds) {
        this.id = id;
        this.level = level;
        this.metaHeadPageId = metaHeadPageId;
        this.entryCount = entryCount;
        this.tombstoneCount = tombstoneCount;
        this.minKey = minKey;
        this.maxKey = maxKey;
        this.filter = filter;
        this.index = index;
        this.suffixEncoder = suffixEncoder;
        this.metaBlobPageIds = metaBlobPageIds;
    }

    boolean mightContainRange(byte[] fromInclusive, byte[] toExclusive) {
        if (fromInclusive != null && Arrays.compareUnsigned(fromInclusive, maxKey) > 0) {
            return false;
        }
        if (toExclusive != null && Arrays.compareUnsigned(toExclusive, minKey) <= 0) {
            return false;
        }
        return filter.mightContainRange(fromInclusive, toExclusive);
    }

    int dataBlockCount() {
        return index.blockCount();
    }

    int totalPageCount() {
        return index.blockCount() + metaBlobPageIds.length;
    }

    int firstDataPageId() {
        return index.blockPageId(0);
    }

    /**
     * Zero-allocation point lookup returning:
     * <ul>
     *   <li>{@code null} if absent from this SSTable</li>
     *   <li>{@link #TOMBSTONE_SENTINEL} if key is marked deleted in this SSTable</li>
     *   <li>Decoded {@code V} if present and live</li>
     * </ul>
     */
    <V> Object lookupDecoded(
            BufferPool pool,
            byte[] key,
            int keyOff,
            int keyLen,
            BPlusTreeEngine.SliceDecoder<V> decoder,
            byte[] hopeScratch) {
        if (Arrays.compareUnsigned(key, keyOff, keyOff + keyLen, minKey, 0, minKey.length) < 0
                || Arrays.compareUnsigned(key, keyOff, keyOff + keyLen, maxKey, 0, maxKey.length) > 0) {
            return null;
        }
        if (!filter.mightContain(key, keyOff, keyLen)) {
            return null;
        }
        int blockPid = index.locateBlockPageId(key, keyOff, keyLen);
        if (blockPid < 0) {
            return null;
        }
        int frame = pool.pin(blockPid);
        try {
            byte[] page = pool.frameData(frame);
            int pos = SstDataPage.binarySearch(page, key, keyOff, keyLen, suffixEncoder, hopeScratch);
            if (pos < 0) {
                return null;
            }
            if (SstDataPage.isTombstone(page, pos)) {
                return TOMBSTONE_SENTINEL;
            }
            int vOff = SstDataPage.valueOffset(page, pos);
            int vLen = SstDataPage.valueLength(page, pos);
            return decoder.decode(page, vOff, vLen);
        } finally {
            pool.unpin(frame);
        }
    }

    /**
     * Point lookup returning {@code null} if absent, {@link #TOMBSTONE_BYTES} if deleted,
     * or a copy of the value bytes if live.
     */
    byte[] lookupBytes(BufferPool pool, byte[] key, int keyOff, int keyLen, byte[] hopeScratch) {
        if (Arrays.compareUnsigned(key, keyOff, keyOff + keyLen, minKey, 0, minKey.length) < 0
                || Arrays.compareUnsigned(key, keyOff, keyOff + keyLen, maxKey, 0, maxKey.length) > 0) {
            return null;
        }
        if (!filter.mightContain(key, keyOff, keyLen)) {
            return null;
        }
        int blockPid = index.locateBlockPageId(key, keyOff, keyLen);
        if (blockPid < 0) {
            return null;
        }
        int frame = pool.pin(blockPid);
        try {
            byte[] page = pool.frameData(frame);
            int pos = SstDataPage.binarySearch(page, key, keyOff, keyLen, suffixEncoder, hopeScratch);
            if (pos < 0) {
                return null;
            }
            if (SstDataPage.isTombstone(page, pos)) {
                return TOMBSTONE_BYTES;
            }
            return SstDataPage.readValue(page, pos);
        } finally {
            pool.unpin(frame);
        }
    }

    /** Serializes this SSTable's descriptor (Filter + FenceIndex + optional HopeEncoder) to bytes. */
    byte[] serializeMetaBlob() {
        ByteArrayOutputStream baos = new ByteArrayOutputStream(filter.serializedSizeBytes() + 1024);
        try (DataOutputStream out = new DataOutputStream(baos)) {
            out.writeInt(SST_MAGIC);
            out.writeInt(id);
            out.writeInt(level);
            out.writeInt(entryCount);
            out.writeInt(tombstoneCount);
            out.writeInt(minKey.length);
            out.write(minKey);
            out.writeInt(maxKey.length);
            out.write(maxKey);
            filter.writeWithTag(out);
            index.writeTo(out);
            if (suffixEncoder != null) {
                byte[] hopeBytes = suffixEncoder.toBytes();
                out.writeInt(hopeBytes.length);
                out.write(hopeBytes);
            } else {
                out.writeInt(0);
            }
        } catch (IOException e) {
            throw new UncheckedIOException("Failed to serialize SSTable metadata", e);
        }
        return baos.toByteArray();
    }

    /** Restores an {@code SstTable} from its chained {@code TYPE_SST_META_BLOB} pages. */
    static SstTable loadFromPages(BufferPool pool, int metaHeadPageId) {
        ByteArrayOutputStream baos = new ByteArrayOutputStream(4096);
        int[] blobPids = new int[8];
        int blobCount = 0;
        int cur = metaHeadPageId;
        while (cur != SlottedPage.NO_PAGE) {
            if (blobCount == blobPids.length) {
                blobPids = Arrays.copyOf(blobPids, blobPids.length * 2);
            }
            blobPids[blobCount++] = cur;
            int frame = pool.pin(cur);
            try {
                byte[] page = pool.frameData(frame);
                short type = (short) SlottedPage.getUnsignedShort(page, 0);
                if (type != TYPE_SST_META_BLOB) {
                    throw new IllegalStateException("Corrupt SSTable meta blob page " + cur + ": type=" + type);
                }
                int used = SlottedPage.getUnsignedShort(page, 2);
                int next = SlottedPage.getInt(page, 4);
                if (used > page.length - BLOB_HEADER_SIZE) {
                    throw new IllegalStateException("Corrupt SSTable meta blob length: " + used);
                }
                baos.write(page, BLOB_HEADER_SIZE, used);
                cur = next;
            } finally {
                pool.unpin(frame);
            }
        }
        int[] exactBlobPids = Arrays.copyOf(blobPids, blobCount);
        try (DataInputStream in = new DataInputStream(new ByteArrayInputStream(baos.toByteArray()))) {
            int magic = in.readInt();
            if (magic != SST_MAGIC) {
                throw new IllegalStateException("Invalid SSTable magic: 0x" + Integer.toHexString(magic));
            }
            int id = in.readInt();
            int level = in.readInt();
            int entryCount = in.readInt();
            int tombstoneCount = in.readInt();
            int minLen = in.readInt();
            byte[] minKey = new byte[minLen];
            in.readFully(minKey);
            int maxLen = in.readInt();
            byte[] maxKey = new byte[maxLen];
            in.readFully(maxKey);
            LsmFilter filter = LsmFilter.readWithTag(in);
            SstFenceIndex index = SstFenceIndex.readFrom(in);
            int hopeLen = in.readInt();
            HopeEncoder suffixEncoder = null;
            if (hopeLen > 0) {
                byte[] hopeBytes = new byte[hopeLen];
                in.readFully(hopeBytes);
                suffixEncoder = HopeEncoder.fromBytes(hopeBytes);
            }
            return new SstTable(
                    id, level, metaHeadPageId, entryCount, tombstoneCount,
                    minKey, maxKey, filter, index, suffixEncoder, exactBlobPids);
        } catch (IOException e) {
            throw new UncheckedIOException("Failed to deserialize SSTable metadata", e);
        }
    }
}

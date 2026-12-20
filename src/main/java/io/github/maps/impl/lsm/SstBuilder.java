package io.github.maps.impl.lsm;

import io.github.maps.disk.BufferPool;
import io.github.maps.disk.SlottedPage;
import io.github.maps.impl.hope.HopeEncoder;

import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.function.IntSupplier;

/**
 * Builds ~98%-full immutable {@link SstTable}s from a strictly sorted stream of
 * {@code (key, valueOrNull)} entries.
 *
 * <ul>
 *   <li>Upper levels ({@code level < 2}): raw per-block LCP prefix compression (zero encode/decode CPU).</li>
 *   <li>Bottom archive ({@code level == 2}): automatically trains {@link HopeEncoder}
 *       ({@code SUFFIX_HOPE_ALM} or {@code SUFFIX_HOPE_SC}) on sampled post-LCP suffixes when all
 *       keys are fast-ASCII ({@code byte in [2..127]}), falling back cleanly to raw LCP blocks
 *       for integer/binary/non-ASCII keys.</li>
 * </ul>
 */
final class SstBuilder {

    private SstBuilder() {
    }

    static SstTable build(
            int id,
            int level,
            byte[][] keys,
            byte[][] vals,
            int count,
            int bloomBitsPerKey,
            LsmConfig.ArchiveCompression archiveCompression,
            BufferPool pool,
            IntSupplier pageAllocator,
            byte[] hopeScratch) {
        if (count <= 0) {
            return null;
        }
        int pageSize = pool.pageSize();

        // Train suffix-only HOPE encoder for bottom-level archive if configured and keys are fast-ASCII
        HopeEncoder suffixEncoder = null;
        if (level >= 2 && archiveCompression != LsmConfig.ArchiveCompression.RAW && count >= 4 && allFastAscii(keys, count)) {
            HopeEncoder.Mode mode = (archiveCompression == LsmConfig.ArchiveCompression.SUFFIX_HOPE_ALM)
                    ? HopeEncoder.Mode.ALM
                    : HopeEncoder.Mode.SINGLE_CHAR;
            suffixEncoder = trainArchiveSuffixEncoder(keys, count, mode);
        }

        // Build Bloom filter and count tombstones
        LsmBloomFilter bloom = LsmBloomFilter.create(count, bloomBitsPerKey);
        int tombstones = 0;
        for (int i = 0; i < count; i++) {
            bloom.add(keys[i], 0, keys[i].length);
            if (vals[i] == null) {
                tombstones++;
            }
        }

        // Partition sorted entries into greedily packed ~98%-full 4 KiB SstDataPage blocks
        List<int[]> blockRanges = partitionIntoBlocks(keys, vals, count, pageSize, suffixEncoder, hopeScratch);
        int numBlocks = blockRanges.size();

        int[] blockPageIds = new int[numBlocks];
        byte[][] blockFirstKeys = new byte[numBlocks][];
        for (int b = 0; b < numBlocks; b++) {
            blockPageIds[b] = pageAllocator.getAsInt();
        }

        for (int b = 0; b < numBlocks; b++) {
            int[] range = blockRanges.get(b);
            int from = range[0];
            int to = range[1];
            int pLen = range[2];
            int nextPid = (b + 1 < numBlocks) ? blockPageIds[b + 1] : SlottedPage.NO_PAGE;
            blockFirstKeys[b] = keys[from];

            int frame = pool.pin(blockPageIds[b]);
            try {
                SstDataPage.buildFromSorted(
                        pool.frameData(frame), keys, vals, from, to, pLen, nextPid, suffixEncoder, hopeScratch);
                pool.markDirty(frame);
            } finally {
                pool.unpin(frame);
            }
        }

        SstFenceIndex index = SstFenceIndex.build(blockFirstKeys, blockPageIds);
        byte[] minKey = keys[0].clone();
        byte[] maxKey = keys[count - 1].clone();

        // Serialize metadata blob (Bloom + FenceIndex + optional HopeEncoder) into chained blob pages
        SstTable temp = new SstTable(
                id, level, SlottedPage.NO_PAGE, count, tombstones,
                minKey, maxKey, bloom, index, suffixEncoder, new int[0]);
        byte[] blob = temp.serializeMetaBlob();

        int chunkCap = pageSize - SstTable.BLOB_HEADER_SIZE;
        int blobPageCount = Math.max(1, (blob.length + chunkCap - 1) / chunkCap);
        int[] blobPageIds = new int[blobPageCount];
        for (int i = 0; i < blobPageCount; i++) {
            blobPageIds[i] = pageAllocator.getAsInt();
        }
        int offset = 0;
        for (int i = 0; i < blobPageCount; i++) {
            int chunk = Math.min(chunkCap, blob.length - offset);
            int nextPid = (i + 1 < blobPageCount) ? blobPageIds[i + 1] : SlottedPage.NO_PAGE;
            int frame = pool.pin(blobPageIds[i]);
            try {
                byte[] page = pool.frameData(frame);
                Arrays.fill(page, (byte) 0);
                SlottedPage.putUnsignedShort(page, 0, SstTable.TYPE_SST_META_BLOB);
                SlottedPage.putUnsignedShort(page, 2, chunk);
                SlottedPage.putInt(page, 4, nextPid);
                if (chunk > 0) {
                    System.arraycopy(blob, offset, page, SstTable.BLOB_HEADER_SIZE, chunk);
                }
                pool.markDirty(frame);
            } finally {
                pool.unpin(frame);
            }
            offset += chunk;
        }

        return new SstTable(
                id, level, blobPageIds[0], count, tombstones,
                minKey, maxKey, bloom, index, suffixEncoder, blobPageIds);
    }

    /**
     * Greedily packs {@code [0, count)} into maximal blocks that fit within {@code pageSize}.
     * Each returned {@code int[3]} is {@code {from, to, prefixLen}}.
     */
    private static List<int[]> partitionIntoBlocks(
            byte[][] keys,
            byte[][] vals,
            int count,
            int pageSize,
            HopeEncoder suffixEncoder,
            byte[] hopeScratch) {
        List<int[]> blocks = new ArrayList<>(Math.max(1, count / 40));
        int start = 0;
        while (start < count) {
            int firstVLen = (vals[start] == null) ? 0 : vals[start].length;
            int firstSufLen;
            if (suffixEncoder == null) {
                firstSufLen = keys[start].length;
            } else {
                firstSufLen = suffixEncoder.encodeBytes(keys[start], 0, keys[start].length, hopeScratch);
                if (firstSufLen < 0) {
                    throw new IllegalStateException("Archive key unencodable by suffix HopeEncoder");
                }
            }
            int singleBytes = SstDataPage.HEADER_SIZE + SstDataPage.SLOT_SIZE + 2 + firstSufLen + firstVLen;
            if (singleBytes > pageSize) {
                throw new IllegalArgumentException(
                        "Single entry exceeds SST data page size: " + singleBytes + " > " + pageSize);
            }

            int end = start + 1;
            int bestPrefixLen = 0;

            if (suffixEncoder == null) {
                // Exact O(1) incremental byte accounting for raw LCP blocks
                long rawKeyValSum = keys[start].length + firstVLen;
                while (end < count) {
                    int n = end - start + 1;
                    int newLcp = lcp(keys[start], keys[end]);
                    int vLen = (vals[end] == null) ? 0 : vals[end].length;
                    long newSum = rawKeyValSum + keys[end].length + vLen;
                    long needed = SstDataPage.HEADER_SIZE
                            + (long) n * (SstDataPage.SLOT_SIZE + 2)
                            + newSum
                            - (long) (n - 1) * newLcp;
                    if (needed > pageSize) {
                        break;
                    }
                    rawKeyValSum = newSum;
                    bestPrefixLen = newLcp;
                    end++;
                }
            } else {
                // Fast O(1) when LCP stays constant; exact re-measure on LCP shrink
                int curLcp = -1; // not yet initialized for count >= 2
                long encAndValSum = 0;
                while (end < count) {
                    int n = end - start + 1;
                    int newLcp = lcp(keys[start], keys[end]);
                    int vLen = (vals[end] == null) ? 0 : vals[end].length;
                    if (newLcp == curLcp) {
                        int encLen = suffixEncoder.encodeBytes(
                                keys[end], curLcp, keys[end].length - curLcp, hopeScratch);
                        if (encLen < 0) {
                            throw new IllegalStateException("Archive key unencodable by suffix HopeEncoder");
                        }
                        long newSum = encAndValSum + encLen + vLen;
                        long needed = SstDataPage.HEADER_SIZE + curLcp
                                + (long) n * (SstDataPage.SLOT_SIZE + 2) + newSum;
                        if (needed > pageSize) {
                            break;
                        }
                        encAndValSum = newSum;
                        bestPrefixLen = curLcp;
                        end++;
                    } else {
                        long recomputed = measureSuffixHopePayload(
                                keys, vals, start, end + 1, newLcp, suffixEncoder, hopeScratch);
                        long needed = SstDataPage.HEADER_SIZE + newLcp
                                + (long) n * (SstDataPage.SLOT_SIZE + 2) + recomputed;
                        if (needed > pageSize) {
                            break;
                        }
                        curLcp = newLcp;
                        encAndValSum = recomputed;
                        bestPrefixLen = newLcp;
                        end++;
                    }
                }
            }

            blocks.add(new int[]{start, end, bestPrefixLen});
            start = end;
        }
        return blocks;
    }

    private static long measureSuffixHopePayload(
            byte[][] keys,
            byte[][] vals,
            int from,
            int to,
            int pLen,
            HopeEncoder encoder,
            byte[] hopeScratch) {
        long sum = 0;
        for (int i = from; i < to; i++) {
            int encLen = encoder.encodeBytes(keys[i], pLen, keys[i].length - pLen, hopeScratch);
            if (encLen < 0) {
                throw new IllegalStateException("Archive key unencodable by suffix HopeEncoder");
            }
            int vLen = (vals[i] == null) ? 0 : vals[i].length;
            sum += encLen + vLen;
        }
        return sum;
    }

    private static boolean allFastAscii(byte[][] keys, int count) {
        for (int i = 0; i < count; i++) {
            byte[] k = keys[i];
            for (int j = 0; j < k.length; j++) {
                int b = k[j] & 0xFF;
                if (b < 2 || b > 0x7F) {
                    return false;
                }
            }
        }
        return true;
    }

    /**
     * Trains a suffix-only {@link HopeEncoder} on contiguous 64-key sorted windows sampled
     * uniformly across the compaction stream so the training LCP matches real 4 KiB SST blocks.
     */
    private static HopeEncoder trainArchiveSuffixEncoder(byte[][] keys, int count, HopeEncoder.Mode mode) {
        final int maxSamples = 4096;
        final int windowSize = 64;
        String[] suffixes = new String[Math.min(count, maxSamples)];
        int outIdx = 0;

        if (count <= maxSamples) {
            for (int wStart = 0; wStart < count; wStart += windowSize) {
                int wEnd = Math.min(count, wStart + windowSize);
                int pLen = (wEnd - wStart >= 2) ? lcp(keys[wStart], keys[wEnd - 1]) : 0;
                for (int i = wStart; i < wEnd; i++) {
                    suffixes[outIdx++] = new String(
                            keys[i], pLen, keys[i].length - pLen, StandardCharsets.ISO_8859_1);
                }
            }
        } else {
            int numWindows = maxSamples / windowSize;
            int stride = Math.max(windowSize, (count - windowSize) / Math.max(1, numWindows - 1));
            for (int w = 0; w < numWindows && outIdx < maxSamples; w++) {
                int wStart = Math.min(w * stride, count - windowSize);
                int wEnd = Math.min(count, wStart + windowSize);
                int pLen = lcp(keys[wStart], keys[wEnd - 1]);
                for (int i = wStart; i < wEnd && outIdx < maxSamples; i++) {
                    suffixes[outIdx++] = new String(
                            keys[i], pLen, keys[i].length - pLen, StandardCharsets.ISO_8859_1);
                }
            }
        }
        return HopeEncoder.train(suffixes, outIdx, mode, true);
    }

    private static int lcp(byte[] a, byte[] b) {
        int lim = Math.min(a.length, b.length);
        int m = Arrays.mismatch(a, 0, lim, b, 0, lim);
        return (m < 0) ? lim : m;
    }
}

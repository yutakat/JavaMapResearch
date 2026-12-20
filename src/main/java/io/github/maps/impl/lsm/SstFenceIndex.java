package io.github.maps.impl.lsm;

import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.IOException;
import java.util.Arrays;

/**
 * Compact radix-accelerated fence-pointer index for an immutable SSTable.
 *
 * <p>Stores the first key of every data block ({@code blockCount} fence keys) concatenated in
 * a single flat {@code byte[] arena} after stripping the SSTable's shared {@code commonPrefix},
 * paired with a 256-entry 1-level radix bucket directory on the first discriminating byte
 * (an ART-style root dispatch narrowing block search to ~1-2 comparisons with zero allocations).
 */
final class SstFenceIndex {

    private final byte[] commonPrefix;
    private final byte[] fenceArena;
    private final int[] fenceOff;     // length = blockCount + 1
    private final int[] blockPageIds; // length = blockCount
    private final int[] radixBucket;  // length = 258: [0] = empty suffix, [1..256] = byte 0..255, [257] = sentinel

    private SstFenceIndex(
            byte[] commonPrefix,
            byte[] fenceArena,
            int[] fenceOff,
            int[] blockPageIds,
            int[] radixBucket) {
        this.commonPrefix = commonPrefix;
        this.fenceArena = fenceArena;
        this.fenceOff = fenceOff;
        this.blockPageIds = blockPageIds;
        this.radixBucket = radixBucket;
    }

    static SstFenceIndex build(byte[][] blockFirstKeys, int[] blockPageIds) {
        int n = blockFirstKeys.length;
        if (n == 0) {
            throw new IllegalArgumentException("Empty fence index");
        }
        byte[] first = blockFirstKeys[0];
        byte[] last = blockFirstKeys[n - 1];
        int pLen = 0;
        if (n >= 2) {
            int lim = Math.min(first.length, last.length);
            int m = Arrays.mismatch(first, 0, lim, last, 0, lim);
            pLen = (m < 0) ? lim : m;
        }
        byte[] commonPrefix = (pLen == 0) ? new byte[0] : Arrays.copyOf(first, pLen);

        int totalArena = 0;
        for (int i = 0; i < n; i++) {
            totalArena += blockFirstKeys[i].length - pLen;
        }
        byte[] arena = new byte[totalArena];
        int[] offs = new int[n + 1];
        int pos = 0;
        for (int i = 0; i < n; i++) {
            offs[i] = pos;
            int sLen = blockFirstKeys[i].length - pLen;
            if (sLen > 0) {
                System.arraycopy(blockFirstKeys[i], pLen, arena, pos, sLen);
                pos += sLen;
            }
        }
        offs[n] = pos;

        int[] radix = buildRadixTable(arena, offs, n);
        return new SstFenceIndex(commonPrefix, arena, offs, blockPageIds.clone(), radix);
    }

    private static int[] buildRadixTable(byte[] arena, int[] offs, int n) {
        int[] bucket = new int[258];
        Arrays.fill(bucket, -1);
        for (int i = 0; i < n; i++) {
            int sStart = offs[i];
            int sEnd = offs[i + 1];
            int bIdx = (sStart == sEnd) ? 0 : ((arena[sStart] & 0xFF) + 1);
            if (bucket[bIdx] < 0) {
                bucket[bIdx] = i;
            }
        }
        // Fill empty buckets from the right so bucket[b] is the first block with firstByte >= b
        int next = n;
        for (int b = 257; b >= 0; b--) {
            if (bucket[b] < 0) {
                bucket[b] = next;
            } else {
                next = bucket[b];
            }
        }
        return bucket;
    }

    int blockCount() {
        return blockPageIds.length;
    }

    int blockPageId(int blockIdx) {
        return blockPageIds[blockIdx];
    }

    int[] blockPageIds() {
        return blockPageIds;
    }

    /**
     * Returns the index {@code b in [0, blockCount - 1]} of the unique data block whose
     * key range can contain {@code key[keyOff .. keyOff + keyLen)}, or {@code -1} if
     * {@code key < blockFirstKeys[0]}. Zero allocations.
     */
    int locateBlockIndex(byte[] key, int keyOff, int keyLen) {
        int n = blockPageIds.length;
        if (n == 1) {
            return compareFence(0, key, keyOff, keyLen) <= 0 ? 0 : -1;
        }
        int pLen = commonPrefix.length;
        if (pLen > 0) {
            int cmpLen = Math.min(pLen, keyLen);
            int m = Arrays.mismatch(commonPrefix, 0, cmpLen, key, keyOff, keyOff + cmpLen);
            if (m >= 0) {
                int pb = commonPrefix[m] & 0xFF;
                int kb = key[keyOff + m] & 0xFF;
                return (kb < pb) ? -1 : (n - 1);
            }
            if (keyLen < pLen) {
                return -1;
            }
        }

        int rem = keyLen - pLen;
        int bIdx = (rem == 0) ? 0 : ((key[keyOff + pLen] & 0xFF) + 1);
        int lo = radixBucket[bIdx];
        int hi = radixBucket[bIdx + 1] - 1;

        if (lo > hi) {
            // No block starts with this exact byte; candidate is immediately preceding block lo - 1
            return lo - 1;
        }
        // Binary search within the narrow radix bucket [lo..hi] for largest i with fence[i] <= key
        int sufOff = keyOff + pLen;
        int sufEnd = keyOff + keyLen;
        int ans = lo - 1;
        while (lo <= hi) {
            int mid = (lo + hi) >>> 1;
            int cmp = Arrays.compareUnsigned(
                    fenceArena, fenceOff[mid], fenceOff[mid + 1],
                    key, sufOff, sufEnd);
            if (cmp <= 0) {
                ans = mid;
                lo = mid + 1;
            } else {
                hi = mid - 1;
            }
        }
        return ans;
    }

    int locateBlockPageId(byte[] key, int keyOff, int keyLen) {
        int idx = locateBlockIndex(key, keyOff, keyLen);
        return (idx < 0) ? -1 : blockPageIds[idx];
    }

    private int compareFence(int idx, byte[] key, int keyOff, int keyLen) {
        int pLen = commonPrefix.length;
        if (pLen > 0) {
            int cmpLen = Math.min(pLen, keyLen);
            int m = Arrays.mismatch(commonPrefix, 0, cmpLen, key, keyOff, keyOff + cmpLen);
            if (m >= 0) {
                return Integer.compare(commonPrefix[m] & 0xFF, key[keyOff + m] & 0xFF);
            }
            if (keyLen < pLen) {
                return 1;
            }
        }
        return Arrays.compareUnsigned(
                fenceArena, fenceOff[idx], fenceOff[idx + 1],
                key, keyOff + pLen, keyOff + keyLen);
    }

    void writeTo(DataOutputStream out) throws IOException {
        out.writeInt(commonPrefix.length);
        out.write(commonPrefix);
        out.writeInt(blockPageIds.length);
        for (int pid : blockPageIds) {
            out.writeInt(pid);
        }
        out.writeInt(fenceArena.length);
        out.write(fenceArena);
        for (int i = 0; i < fenceOff.length; i++) {
            out.writeInt(fenceOff[i]);
        }
    }

    static SstFenceIndex readFrom(DataInputStream in) throws IOException {
        int pLen = in.readInt();
        byte[] commonPrefix = new byte[pLen];
        in.readFully(commonPrefix);
        int n = in.readInt();
        int[] blockPageIds = new int[n];
        for (int i = 0; i < n; i++) {
            blockPageIds[i] = in.readInt();
        }
        int arenaLen = in.readInt();
        byte[] arena = new byte[arenaLen];
        in.readFully(arena);
        int[] offs = new int[n + 1];
        for (int i = 0; i <= n; i++) {
            offs[i] = in.readInt();
        }
        int[] radix = buildRadixTable(arena, offs, n);
        return new SstFenceIndex(commonPrefix, arena, offs, blockPageIds, radix);
    }
}

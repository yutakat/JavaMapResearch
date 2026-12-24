package io.github.maps.impl.lsm;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.util.Arrays;

/**
 * Zero-SIMD, zero-escaping byte-key {@code SWAR8_VARP} Adaptive Radix Tree MemTable for
 * {@link LsmEngine}: {@code Node1} (up to 16 B inline prefix) + {@code Node8} (64-bit SWAR,
 * sorted) + Variable {@code NodeP} (4-byte-aligned 256-bit Bitmap + {@code POPCNT}, {@code 9..256}
 * children) + {@code TAG_LEAF} (chunked suffix arena).
 *
 * <p>Every branch node carries an inline {@code prefixLeaf} handle so arbitrary {@code byte[]}
 * keys (including {@code 0x00} bytes and prefix-of-another-key pairs) are stored in exact unsigned
 * lexicographic order with <b>zero key escaping</b> and <b>zero-allocation</b> {@link #get} probes.
 */
final class BytePopcntArtMemTable {

    private static final VarHandle INT_LE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private static final long SWAR_ONES = 0x0101_0101_0101_0101L;
    private static final long SWAR_HIGH = 0x8080_8080_8080_8080L;

    private static final int TAG_SHIFT = 29;
    private static final int ID_MASK = (1 << TAG_SHIFT) - 1;

    private static final int TAG_EMPTY = 0;
    private static final int TAG_LEAF  = 1;
    private static final int TAG_NODE1 = 2;
    private static final int TAG_NODE8 = 3;
    private static final int TAG_NODEP = 4;

    private static final int LEAF_SHIFT = 10;
    private static final int LEAF_CHUNK = 1 << LEAF_SHIFT;
    private static final int LEAF_MASK = LEAF_CHUNK - 1;

    private static final int SUF_SHIFT = 16;
    private static final int SUF_CHUNK = 1 << SUF_SHIFT;
    private static final int SUF_MASK = SUF_CHUNK - 1;
    private static final int SUFFIX_EMPTY = -1;

    private static final int N1_STRIDE = 24;
    private static final int N1_SHIFT = 9;
    private static final int N1_CHUNK = 1 << N1_SHIFT;
    private static final int N1_MASK = N1_CHUNK - 1;

    // Node8 (48 B): [0..7] sorted keys | [8] count | [9..11] pad | [12..15] prefixLeaf | [16..47] int[8] children
    private static final int N8_STRIDE = 48;
    private static final int N8_SHIFT = 9;
    private static final int N8_CHUNK = 1 << N8_SHIFT;
    private static final int N8_MASK = N8_CHUNK - 1;

    // Variable NodeP (44 + cap*4 B):
    // [0..3] prefixCnt | [4..5] cnt | [6..7] cap | [8..11] prefixLeaf | [12..43] long[4] bitmap | [44..] int[cap] children
    private static final int NODEP_HDR = 44;
    private static final int NODEP_SHIFT = 14;
    private static final int NODEP_WORDS = 1 << NODEP_SHIFT;
    private static final int NODEP_WORD_MASK = NODEP_WORDS - 1;
    private static final int NODEP_CHUNK_BYTES = NODEP_WORDS << 2;

    private static final byte[] EMPTY_BYTES = new byte[0];

    private int root = TAG_EMPTY;
    private int size;

    private byte[][][] leafVals;
    private int[][] leafOff;
    private int leafNext;

    private byte[][] suffixChunks;
    private int sufChunkIdx;
    private int sufChunkPos;

    private byte[][] node1s;
    private int n1Next;
    private int n1Free = -1;

    private byte[][] node8s;
    private int n8Next;
    private int n8Free = -1;

    private byte[][] nodePChunks;
    private int nodePChunkIdx;
    private int nodePWordPos;

    private byte[] oldVal;
    private boolean found;

    int size() { return size; }
    boolean isEmpty() { return size == 0; }

    void clear() {
        root = TAG_EMPTY;
        size = 0;
        leafVals = null; leafOff = null; leafNext = 0;
        suffixChunks = null; sufChunkIdx = 0; sufChunkPos = 0;
        node1s = null; n1Next = 0; n1Free = -1;
        node8s = null; n8Next = 0; n8Free = -1;
        nodePChunks = null; nodePChunkIdx = 0; nodePWordPos = 0;
        oldVal = null; found = false;
    }

    /** Zero-allocation point lookup by byte slice. */
    byte[] get(byte[] key, int keyOff, int keyLen) {
        int cur = root;
        if (cur == TAG_EMPTY) return null;
        int depth = 0;
        while (true) {
            int tag = cur >>> TAG_SHIFT;
            int id = cur & ID_MASK;
            if (tag == TAG_LEAF) {
                return matchLeaf(id, key, keyOff, keyLen, depth)
                        ? leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK]
                        : null;
            }
            if (tag == TAG_NODE1) {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = (int) INT_LE.get(slab, base + 4);
                if (depth + len > keyLen) return null;
                long pfx0 = (long) LONG_LE.get(slab, base + 8);
                int n0 = Math.min(len, 8);
                for (int i = 0; i < n0; i++) {
                    if ((key[keyOff + depth + i] & 0xFF) != ((pfx0 >>> (56 - (i << 3))) & 0xFFL)) return null;
                }
                if (len > 8) {
                    long pfx1 = (long) LONG_LE.get(slab, base + 16);
                    for (int i = 8; i < len; i++) {
                        if ((key[keyOff + depth + i] & 0xFF) != ((pfx1 >>> (56 - ((i - 8) << 3))) & 0xFFL)) return null;
                    }
                }
                depth += len;
                cur = (int) INT_LE.get(slab, base);
            } else if (tag == TAG_NODE8) {
                byte[] slab = node8s[id >>> N8_SHIFT];
                int base = (id & N8_MASK) * N8_STRIDE;
                if (depth == keyLen) {
                    int pLeaf = (int) INT_LE.get(slab, base + 12);
                    return pLeaf == TAG_EMPTY ? null : leafVals[(pLeaf & ID_MASK) >>> LEAF_SHIFT][pLeaf & LEAF_MASK];
                }
                int b = key[keyOff + depth] & 0xFF;
                int cnt = slab[base + 8] & 0xFF;
                long w = (long) LONG_LE.get(slab, base);
                long eq = w ^ ((b & 0xFFL) * SWAR_ONES);
                long m = (eq - SWAR_ONES) & ~eq & SWAR_HIGH;
                if (m == 0L) return null;
                int idx = Long.numberOfTrailingZeros(m) >>> 3;
                if (idx >= cnt) return null;
                cur = (int) INT_LE.get(slab, base + 16 + (idx << 2));
                depth++;
            } else { // TAG_NODEP
                byte[] slab = nodePChunks[id >>> NODEP_SHIFT];
                int base = (id & NODEP_WORD_MASK) << 2;
                if (depth == keyLen) {
                    int pLeaf = (int) INT_LE.get(slab, base + 8);
                    return pLeaf == TAG_EMPTY ? null : leafVals[(pLeaf & ID_MASK) >>> LEAF_SHIFT][pLeaf & LEAF_MASK];
                }
                int b = key[keyOff + depth] & 0xFF;
                int word = b >>> 6;
                long w = (long) LONG_LE.get(slab, base + 12 + (word << 3));
                if (((w >>> b) & 1L) == 0L) return null;
                int rank = (slab[base + word] & 0xFF) + Long.bitCount(w & ((1L << b) - 1L));
                cur = (int) INT_LE.get(slab, base + NODEP_HDR + (rank << 2));
                depth++;
            }
        }
    }

    /** Inserts or updates {@code key -> value}, returning the previous value or {@code null}. */
    byte[] put(byte[] key, byte[] value) {
        found = false;
        oldVal = null;
        if (root == TAG_EMPTY) {
            int off = key.length > 0 ? allocSuffix(key, 0, key.length) : SUFFIX_EMPTY;
            root = allocLeaf(value, off);
            size = 1;
            return null;
        }
        root = insert(root, key, key.length, value, 0);
        if (!found) size++;
        return oldVal;
    }

    /** Removes {@code key[keyOff..keyOff+keyLen)}, returning the previous value or {@code null}. */
    byte[] remove(byte[] key, int keyOff, int keyLen) {
        if (root == TAG_EMPTY) return null;
        found = false;
        oldVal = null;
        root = delete(root, key, keyOff, keyLen, 0);
        if (found) size--;
        return oldVal;
    }

    /** Exports all entries in exact unsigned lexicographic order for SSTable flush. */
    int exportSorted(byte[][] outKeys, byte[][] outVals, byte[] tombstoneSentinel, boolean dropTombstones) {
        if (root == TAG_EMPTY) return 0;
        int[] outCount = new int[1];
        exportDfs(root, new byte[256], 0, outKeys, outVals, outCount, tombstoneSentinel, dropTombstones);
        return outCount[0];
    }

    /** Opens a sorted cursor positioned at the first key {@code >= startKey} (or {@code > startKey}). */
    Cursor cursor(byte[] startKey, boolean strictGreater) {
        return new Cursor(startKey, strictGreater);
    }

    /* ===================== Insert / Split ===================== */

    private int insert(int cur, byte[] key, int klen, byte[] val, int depth) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_LEAF) {
            return splitOrUpdateLeaf(cur, id, key, klen, val, depth);
        }
        if (tag == TAG_NODE1) {
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int len = (int) INT_LE.get(slab, base + 4);
            long pfx0 = (long) LONG_LE.get(slab, base + 8);
            long pfx1 = len > 8 ? (long) LONG_LE.get(slab, base + 16) : 0L;
            int max = Math.min(len, klen - depth);
            int mismatch = 0;
            while (mismatch < max && (key[depth + mismatch] & 0xFF) == node1ByteAt(pfx0, pfx1, mismatch)) {
                mismatch++;
            }
            if (mismatch < len) {
                return splitNode1(id, slab, base, len, pfx0, pfx1, mismatch, key, klen, val, depth);
            }
            int child = (int) INT_LE.get(slab, base);
            int nextChild = insert(child, key, klen, val, depth + len);
            if (nextChild != child) {
                INT_LE.set(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE, nextChild);
            }
            return cur;
        }
        if (tag == TAG_NODE8) {
            byte[] slab = node8s[id >>> N8_SHIFT];
            int base = (id & N8_MASK) * N8_STRIDE;
            if (depth == klen) {
                int pLeaf = (int) INT_LE.get(slab, base + 12);
                if (pLeaf != TAG_EMPTY) {
                    int lid = pLeaf & ID_MASK;
                    oldVal = leafVals[lid >>> LEAF_SHIFT][lid & LEAF_MASK];
                    leafVals[lid >>> LEAF_SHIFT][lid & LEAF_MASK] = val;
                    found = true;
                } else {
                    INT_LE.set(slab, base + 12, allocLeaf(val, SUFFIX_EMPTY));
                }
                return cur;
            }
            int b = key[depth] & 0xFF;
            int cnt = slab[base + 8] & 0xFF;
            int pos = findPosNode8(slab, base, cnt, b);
            if (pos >= 0) {
                int child = (int) INT_LE.get(slab, base + 16 + (pos << 2));
                int nextChild = insert(child, key, klen, val, depth + 1);
                if (nextChild != child) {
                    INT_LE.set(node8s[id >>> N8_SHIFT], (id & N8_MASK) * N8_STRIDE + 16 + (pos << 2), nextChild);
                }
                return cur;
            }
            int ins = -pos - 1;
            int off = (depth + 1 < klen) ? allocSuffix(key, depth + 1, klen - depth - 1) : SUFFIX_EMPTY;
            int newLeaf = allocLeaf(val, off);
            return addChildNode8(id, ins, b, newLeaf);
        }
        // TAG_NODEP
        byte[] slab = nodePChunks[id >>> NODEP_SHIFT];
        int base = (id & NODEP_WORD_MASK) << 2;
        if (depth == klen) {
            int pLeaf = (int) INT_LE.get(slab, base + 8);
            if (pLeaf != TAG_EMPTY) {
                int lid = pLeaf & ID_MASK;
                oldVal = leafVals[lid >>> LEAF_SHIFT][lid & LEAF_MASK];
                leafVals[lid >>> LEAF_SHIFT][lid & LEAF_MASK] = val;
                found = true;
            } else {
                INT_LE.set(slab, base + 8, allocLeaf(val, SUFFIX_EMPTY));
            }
            return cur;
        }
        int b = key[depth] & 0xFF;
        int word = b >>> 6;
        long w = (long) LONG_LE.get(slab, base + 12 + (word << 3));
        int rank = (slab[base + word] & 0xFF) + Long.bitCount(w & ((1L << b) - 1L));
        if (((w >>> b) & 1L) != 0L) {
            int child = (int) INT_LE.get(slab, base + NODEP_HDR + (rank << 2));
            int nextChild = insert(child, key, klen, val, depth + 1);
            if (nextChild != child) {
                INT_LE.set(nodePChunks[id >>> NODEP_SHIFT], ((id & NODEP_WORD_MASK) << 2) + NODEP_HDR + (rank << 2), nextChild);
            }
            return cur;
        }
        int off = (depth + 1 < klen) ? allocSuffix(key, depth + 1, klen - depth - 1) : SUFFIX_EMPTY;
        int newLeaf = allocLeaf(val, off);
        return addChildNodeP(id, b, word, w, rank, newLeaf);
    }

    private int splitOrUpdateLeaf(int leafHandle, int leafId, byte[] key, int klen, byte[] val, int depth) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        int remNew = klen - depth;
        int sufLen = 0; byte[] chunk = null; int dataPos = 0;
        if (off != SUFFIX_EMPTY) {
            chunk = suffixChunks[off >>> SUF_SHIFT];
            int pos = off & SUF_MASK;
            int b0 = chunk[pos] & 0xFF;
            sufLen = ((b0 & 0x80) == 0) ? b0 : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
            dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
        }
        int minLen = Math.min(sufLen, remNew);
        int lcp = 0;
        while (lcp < minLen && chunk[dataPos + lcp] == key[depth + lcp]) lcp++;
        if (lcp == sufLen && lcp == remNew) {
            oldVal = leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
            leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = val;
            found = true;
            return leafHandle;
        }
        int n8Id = allocNode8Id();
        byte[] slab = node8s[n8Id >>> N8_SHIFT];
        int base = (n8Id & N8_MASK) * N8_STRIDE;
        Arrays.fill(slab, base, base + N8_STRIDE, (byte) 0);
        if (lcp == sufLen) {
            // Existing leaf is a strict prefix of the new key
            leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = SUFFIX_EMPTY;
            INT_LE.set(slab, base + 12, leafHandle);
            int bNew = key[depth + lcp] & 0xFF;
            int newOff = (depth + lcp + 1 < klen) ? allocSuffix(key, depth + lcp + 1, klen - depth - lcp - 1) : SUFFIX_EMPTY;
            int newLeaf = allocLeaf(val, newOff);
            slab[base] = (byte) bNew;
            slab[base + 8] = 1;
            INT_LE.set(slab, base + 16, newLeaf);
        } else if (lcp == remNew) {
            // New key is a strict prefix of the existing leaf
            int bOld = chunk[dataPos + lcp] & 0xFF;
            trimLeafSuffix(leafId, off, sufLen, lcp + 1);
            INT_LE.set(slab, base + 12, allocLeaf(val, SUFFIX_EMPTY));
            slab[base] = (byte) bOld;
            slab[base + 8] = 1;
            INT_LE.set(slab, base + 16, leafHandle);
        } else {
            int bOld = chunk[dataPos + lcp] & 0xFF;
            int bNew = key[depth + lcp] & 0xFF;
            trimLeafSuffix(leafId, off, sufLen, lcp + 1);
            int newOff = (depth + lcp + 1 < klen) ? allocSuffix(key, depth + lcp + 1, klen - depth - lcp - 1) : SUFFIX_EMPTY;
            int newLeaf = allocLeaf(val, newOff);
            slab[base + 8] = 2;
            if (bOld < bNew) {
                slab[base] = (byte) bOld;
                slab[base + 1] = (byte) bNew;
                INT_LE.set(slab, base + 16, leafHandle);
                INT_LE.set(slab, base + 20, newLeaf);
            } else {
                slab[base] = (byte) bNew;
                slab[base + 1] = (byte) bOld;
                INT_LE.set(slab, base + 16, newLeaf);
                INT_LE.set(slab, base + 20, leafHandle);
            }
        }
        return wrapNode1Chain(makeHandle(TAG_NODE8, n8Id), key, depth, lcp);
    }

    private int splitNode1(int n1Id, byte[] slab, int base, int len, long pfx0, long pfx1,
                           int mismatch, byte[] key, int klen, byte[] val, int depth) {
        int child = (int) INT_LE.get(slab, base);
        int bOld = node1ByteAt(pfx0, pfx1, mismatch);
        int remOld = len - mismatch - 1;
        int oldBranchChild;
        if (remOld > 0) {
            byte[] remBytes = new byte[remOld];
            for (int i = 0; i < remOld; i++) remBytes[i] = (byte) node1ByteAt(pfx0, pfx1, mismatch + 1 + i);
            oldBranchChild = allocNode1(child, remBytes, 0, remOld);
        } else {
            oldBranchChild = child;
        }
        int n8Id = allocNode8Id();
        byte[] n8 = node8s[n8Id >>> N8_SHIFT];
        int n8Base = (n8Id & N8_MASK) * N8_STRIDE;
        Arrays.fill(n8, n8Base, n8Base + N8_STRIDE, (byte) 0);
        if (depth + mismatch == klen) {
            // New key terminates right at this split point
            INT_LE.set(n8, n8Base + 12, allocLeaf(val, SUFFIX_EMPTY));
            n8[n8Base] = (byte) bOld;
            n8[n8Base + 8] = 1;
            INT_LE.set(n8, n8Base + 16, oldBranchChild);
        } else {
            int bNew = key[depth + mismatch] & 0xFF;
            int newOff = (depth + mismatch + 1 < klen)
                    ? allocSuffix(key, depth + mismatch + 1, klen - depth - mismatch - 1)
                    : SUFFIX_EMPTY;
            int newLeaf = allocLeaf(val, newOff);
            n8[n8Base + 8] = 2;
            if (bOld < bNew) {
                n8[n8Base] = (byte) bOld;
                n8[n8Base + 1] = (byte) bNew;
                INT_LE.set(n8, n8Base + 16, oldBranchChild);
                INT_LE.set(n8, n8Base + 20, newLeaf);
            } else {
                n8[n8Base] = (byte) bNew;
                n8[n8Base + 1] = (byte) bOld;
                INT_LE.set(n8, n8Base + 16, newLeaf);
                INT_LE.set(n8, n8Base + 20, oldBranchChild);
            }
        }
        int branch = makeHandle(TAG_NODE8, n8Id);
        if (mismatch == 0) {
            freeNode1Id(n1Id);
            return branch;
        }
        byte[] topPfx = new byte[mismatch];
        for (int i = 0; i < mismatch; i++) topPfx[i] = (byte) node1ByteAt(pfx0, pfx1, i);
        byte[] curSlab = node1s[n1Id >>> N1_SHIFT];
        int curBase = (n1Id & N1_MASK) * N1_STRIDE;
        INT_LE.set(curSlab, curBase, branch);
        INT_LE.set(curSlab, curBase + 4, mismatch);
        LONG_LE.set(curSlab, curBase + 8, packPrefixBE64(topPfx, 0, Math.min(mismatch, 8)));
        LONG_LE.set(curSlab, curBase + 16, mismatch > 8 ? packPrefixBE64(topPfx, 8, mismatch - 8) : 0L);
        return makeHandle(TAG_NODE1, n1Id);
    }

    private int addChildNode8(int id, int ins, int b, int newChild) {
        byte[] slab = node8s[id >>> N8_SHIFT];
        int base = (id & N8_MASK) * N8_STRIDE;
        int cnt = slab[base + 8] & 0xFF;
        if (cnt < 8) {
            for (int i = cnt; i > ins; i--) {
                slab[base + i] = slab[base + i - 1];
                INT_LE.set(slab, base + 16 + (i << 2), (int) INT_LE.get(slab, base + 16 + ((i - 1) << 2)));
            }
            slab[base + ins] = (byte) b;
            INT_LE.set(slab, base + 16 + (ins << 2), newChild);
            slab[base + 8] = (byte) (cnt + 1);
            return makeHandle(TAG_NODE8, id);
        }
        // Promote Node8 -> NodeP(cap=16)
        int pLeaf = (int) INT_LE.get(slab, base + 12);
        int npId = allocNodeP(16);
        byte[] dst = nodePChunks[npId >>> NODEP_SHIFT];
        int dstBase = (npId & NODEP_WORD_MASK) << 2;
        long[] bm = new long[4];
        int out = 0;
        for (int i = 0; i < 8; i++) {
            if (i == ins) {
                bm[b >>> 6] |= (1L << b);
                INT_LE.set(dst, dstBase + NODEP_HDR + (out << 2), newChild);
                out++;
            }
            int k = slab[base + i] & 0xFF;
            bm[k >>> 6] |= (1L << k);
            INT_LE.set(dst, dstBase + NODEP_HDR + (out << 2), (int) INT_LE.get(slab, base + 16 + (i << 2)));
            out++;
        }
        if (ins == 8) {
            bm[b >>> 6] |= (1L << b);
            INT_LE.set(dst, dstBase + NODEP_HDR + (out << 2), newChild);
        }
        writeNodePHeader(dst, dstBase, 9, 16, pLeaf, bm);
        freeNode8Id(id);
        return makeHandle(TAG_NODEP, npId);
    }

    private int addChildNodeP(int id, int b, int word, long w, int rank, int newChild) {
        byte[] slab = nodePChunks[id >>> NODEP_SHIFT];
        int base = (id & NODEP_WORD_MASK) << 2;
        int cnt = readNodePCount(slab, base);
        int cap = readNodePCap(slab, base);
        if (cnt < cap) {
            for (int i = cnt; i > rank; i--) {
                INT_LE.set(slab, base + NODEP_HDR + (i << 2), (int) INT_LE.get(slab, base + NODEP_HDR + ((i - 1) << 2)));
            }
            INT_LE.set(slab, base + NODEP_HDR + (rank << 2), newChild);
            LONG_LE.set(slab, base + 12 + (word << 3), w | (1L << b));
            for (int j = word + 1; j < 4; j++) slab[base + j] = (byte) ((slab[base + j] & 0xFF) + 1);
            int nCnt = cnt + 1;
            slab[base + 4] = (byte) nCnt;
            slab[base + 5] = (byte) (nCnt >>> 8);
            return makeHandle(TAG_NODEP, id);
        }
        int newCap = nextNodePCap(cnt + 1);
        int nId = allocNodeP(newCap);
        byte[] dst = nodePChunks[nId >>> NODEP_SHIFT];
        int dstBase = (nId & NODEP_WORD_MASK) << 2;
        System.arraycopy(slab, base, dst, dstBase, NODEP_HDR);
        if (rank > 0) System.arraycopy(slab, base + NODEP_HDR, dst, dstBase + NODEP_HDR, rank << 2);
        INT_LE.set(dst, dstBase + NODEP_HDR + (rank << 2), newChild);
        if (cnt > rank) {
            System.arraycopy(slab, base + NODEP_HDR + (rank << 2),
                    dst, dstBase + NODEP_HDR + ((rank + 1) << 2), (cnt - rank) << 2);
        }
        LONG_LE.set(dst, dstBase + 12 + (word << 3), w | (1L << b));
        for (int j = word + 1; j < 4; j++) dst[dstBase + j] = (byte) ((dst[dstBase + j] & 0xFF) + 1);
        int nCnt = cnt + 1;
        dst[dstBase + 4] = (byte) nCnt;
        dst[dstBase + 5] = (byte) (nCnt >>> 8);
        dst[dstBase + 6] = (byte) newCap;
        dst[dstBase + 7] = (byte) (newCap >>> 8);
        return makeHandle(TAG_NODEP, nId);
    }

    /* ===================== Delete ===================== */

    private int delete(int cur, byte[] key, int keyOff, int keyLen, int depth) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_LEAF) {
            if (!matchLeaf(id, key, keyOff, keyLen, depth)) return cur;
            oldVal = leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK];
            leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK] = null;
            found = true;
            return TAG_EMPTY;
        }
        if (tag == TAG_NODE1) {
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int len = (int) INT_LE.get(slab, base + 4);
            if (depth + len > keyLen) return cur;
            long pfx0 = (long) LONG_LE.get(slab, base + 8);
            long pfx1 = len > 8 ? (long) LONG_LE.get(slab, base + 16) : 0L;
            for (int i = 0; i < len; i++) {
                if ((key[keyOff + depth + i] & 0xFF) != node1ByteAt(pfx0, pfx1, i)) return cur;
            }
            int child = (int) INT_LE.get(slab, base);
            int nextChild = delete(child, key, keyOff, keyLen, depth + len);
            if (!found) return cur;
            if (nextChild == TAG_EMPTY) { freeNode1Id(id); return TAG_EMPTY; }
            INT_LE.set(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE, nextChild);
            return cur;
        }
        if (tag == TAG_NODE8) {
            byte[] slab = node8s[id >>> N8_SHIFT];
            int base = (id & N8_MASK) * N8_STRIDE;
            int cnt = slab[base + 8] & 0xFF;
            if (depth == keyLen) {
                int pLeaf = (int) INT_LE.get(slab, base + 12);
                if (pLeaf == TAG_EMPTY) return cur;
                int lid = pLeaf & ID_MASK;
                oldVal = leafVals[lid >>> LEAF_SHIFT][lid & LEAF_MASK];
                leafVals[lid >>> LEAF_SHIFT][lid & LEAF_MASK] = null;
                found = true;
                INT_LE.set(slab, base + 12, TAG_EMPTY);
                if (cnt == 0) { freeNode8Id(id); return TAG_EMPTY; }
                return cur;
            }
            int b = key[keyOff + depth] & 0xFF;
            int pos = findPosNode8(slab, base, cnt, b);
            if (pos < 0) return cur;
            int child = (int) INT_LE.get(slab, base + 16 + (pos << 2));
            int nextChild = delete(child, key, keyOff, keyLen, depth + 1);
            if (!found) return cur;
            slab = node8s[id >>> N8_SHIFT];
            base = (id & N8_MASK) * N8_STRIDE;
            if (nextChild != TAG_EMPTY) {
                INT_LE.set(slab, base + 16 + (pos << 2), nextChild);
                return cur;
            }
            int nCnt = cnt - 1;
            for (int i = pos; i < nCnt; i++) {
                slab[base + i] = slab[base + i + 1];
                INT_LE.set(slab, base + 16 + (i << 2), (int) INT_LE.get(slab, base + 16 + ((i + 1) << 2)));
            }
            slab[base + nCnt] = 0;
            INT_LE.set(slab, base + 16 + (nCnt << 2), TAG_EMPTY);
            slab[base + 8] = (byte) nCnt;
            int pLeaf = (int) INT_LE.get(slab, base + 12);
            if (nCnt == 0 && pLeaf == TAG_EMPTY) { freeNode8Id(id); return TAG_EMPTY; }
            return cur;
        }
        // TAG_NODEP
        byte[] slab = nodePChunks[id >>> NODEP_SHIFT];
        int base = (id & NODEP_WORD_MASK) << 2;
        if (depth == keyLen) {
            int pLeaf = (int) INT_LE.get(slab, base + 8);
            if (pLeaf == TAG_EMPTY) return cur;
            int lid = pLeaf & ID_MASK;
            oldVal = leafVals[lid >>> LEAF_SHIFT][lid & LEAF_MASK];
            leafVals[lid >>> LEAF_SHIFT][lid & LEAF_MASK] = null;
            found = true;
            INT_LE.set(slab, base + 8, TAG_EMPTY);
            return readNodePCount(slab, base) == 0 ? TAG_EMPTY : cur;
        }
        int b = key[keyOff + depth] & 0xFF;
        int word = b >>> 6;
        long w = (long) LONG_LE.get(slab, base + 12 + (word << 3));
        if (((w >>> b) & 1L) == 0L) return cur;
        int rank = (slab[base + word] & 0xFF) + Long.bitCount(w & ((1L << b) - 1L));
        int child = (int) INT_LE.get(slab, base + NODEP_HDR + (rank << 2));
        int nextChild = delete(child, key, keyOff, keyLen, depth + 1);
        if (!found) return cur;
        slab = nodePChunks[id >>> NODEP_SHIFT];
        base = (id & NODEP_WORD_MASK) << 2;
        if (nextChild != TAG_EMPTY) {
            INT_LE.set(slab, base + NODEP_HDR + (rank << 2), nextChild);
            return cur;
        }
        int cnt = readNodePCount(slab, base) - 1;
        for (int i = rank; i < cnt; i++) {
            INT_LE.set(slab, base + NODEP_HDR + (i << 2), (int) INT_LE.get(slab, base + NODEP_HDR + ((i + 1) << 2)));
        }
        INT_LE.set(slab, base + NODEP_HDR + (cnt << 2), TAG_EMPTY);
        LONG_LE.set(slab, base + 12 + (word << 3), w & ~(1L << b));
        for (int j = word + 1; j < 4; j++) slab[base + j] = (byte) ((slab[base + j] & 0xFF) - 1);
        slab[base + 4] = (byte) cnt;
        slab[base + 5] = (byte) (cnt >>> 8);
        int pLeaf = (int) INT_LE.get(slab, base + 8);
        return (cnt == 0 && pLeaf == TAG_EMPTY) ? TAG_EMPTY : cur;
    }

    /* ===================== Sorted Export & Lazy Seek Cursor ===================== */

    private byte[] exportDfs(int cur, byte[] pathBuf, int depth,
                             byte[][] outKeys, byte[][] outVals, int[] outCount,
                             byte[] tomb, boolean dropTombs) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_LEAF) {
            byte[] v = leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK];
            if (v == tomb && dropTombs) return pathBuf;
            int off = leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK];
            byte[] full;
            if (off == SUFFIX_EMPTY) {
                full = depth > 0 ? Arrays.copyOf(pathBuf, depth) : EMPTY_BYTES;
            } else {
                byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
                int pos = off & SUF_MASK;
                int b0 = chunk[pos] & 0xFF;
                int sufLen = ((b0 & 0x80) == 0) ? b0 : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
                int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
                full = new byte[depth + sufLen];
                if (depth > 0) System.arraycopy(pathBuf, 0, full, 0, depth);
                System.arraycopy(chunk, dataPos, full, depth, sufLen);
            }
            int idx = outCount[0]++;
            outKeys[idx] = full;
            outVals[idx] = (v == tomb) ? null : v;
            return pathBuf;
        }
        if (tag == TAG_NODE1) {
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int len = (int) INT_LE.get(slab, base + 4);
            long pfx0 = (long) LONG_LE.get(slab, base + 8);
            long pfx1 = len > 8 ? (long) LONG_LE.get(slab, base + 16) : 0L;
            if (depth + len > pathBuf.length) pathBuf = Arrays.copyOf(pathBuf, Math.max(depth + len, pathBuf.length << 1));
            for (int i = 0; i < len; i++) pathBuf[depth + i] = (byte) node1ByteAt(pfx0, pfx1, i);
            return exportDfs((int) INT_LE.get(slab, base), pathBuf, depth + len, outKeys, outVals, outCount, tomb, dropTombs);
        }
        if (depth + 1 > pathBuf.length) pathBuf = Arrays.copyOf(pathBuf, pathBuf.length << 1);
        if (tag == TAG_NODE8) {
            byte[] slab = node8s[id >>> N8_SHIFT];
            int base = (id & N8_MASK) * N8_STRIDE;
            int pLeaf = (int) INT_LE.get(slab, base + 12);
            if (pLeaf != TAG_EMPTY) {
                pathBuf = exportDfs(pLeaf, pathBuf, depth, outKeys, outVals, outCount, tomb, dropTombs);
            }
            int cnt = slab[base + 8] & 0xFF;
            for (int i = 0; i < cnt; i++) {
                pathBuf[depth] = slab[base + i];
                pathBuf = exportDfs((int) INT_LE.get(slab, base + 16 + (i << 2)), pathBuf, depth + 1, outKeys, outVals, outCount, tomb, dropTombs);
            }
            return pathBuf;
        }
        // TAG_NODEP
        byte[] slab = nodePChunks[id >>> NODEP_SHIFT];
        int base = (id & NODEP_WORD_MASK) << 2;
        int pLeaf = (int) INT_LE.get(slab, base + 8);
        if (pLeaf != TAG_EMPTY) {
            pathBuf = exportDfs(pLeaf, pathBuf, depth, outKeys, outVals, outCount, tomb, dropTombs);
        }
        int rank = 0;
        for (int w = 0; w < 4; w++) {
            long bits = (long) LONG_LE.get(slab, base + 12 + (w << 3));
            while (bits != 0L) {
                int b = (w << 6) | Long.numberOfTrailingZeros(bits);
                pathBuf[depth] = (byte) b;
                pathBuf = exportDfs((int) INT_LE.get(slab, base + NODEP_HDR + (rank << 2)), pathBuf, depth + 1, outKeys, outVals, outCount, tomb, dropTombs);
                bits &= bits - 1L;
                rank++;
            }
        }
        return pathBuf;
    }

    /** Lazy O(depth) seek + O(1)-amortized forward cursor over sorted MemTable entries. */
    final class Cursor {
        private int[] handles = new int[64];
        private int[] depths = new int[64];
        private int[] nextIdx = new int[64]; // -1 = visit prefixLeaf next; >= 0 = next child rank/slot (or byte for NodeP)
        private int top = 0;

        private byte[] keyBuf = new byte[256];
        private int keyLen = 0;
        private byte[] curVal = null;

        Cursor(byte[] startKey, boolean strictGreater) {
            if (root == TAG_EMPTY) return;
            if (startKey == null) {
                pushAndDescendLeft(root, 0);
            } else {
                seek(startKey, strictGreater);
            }
        }

        boolean valid() { return curVal != null; }
        byte[] keyBuf() { return keyBuf; }
        int keyLength() { return keyLen; }
        byte[] value() { return curVal; }

        void advance() {
            curVal = null;
            while (top > 0) {
                int idx = top - 1;
                int h = handles[idx];
                int d = depths[idx];
                int ni = nextIdx[idx];
                int tag = h >>> TAG_SHIFT;
                int id = h & ID_MASK;
                if (tag == TAG_NODE8) {
                    byte[] slab = node8s[id >>> N8_SHIFT];
                    int base = (id & N8_MASK) * N8_STRIDE;
                    if (ni < 0) {
                        nextIdx[idx] = 0;
                        int pLeaf = (int) INT_LE.get(slab, base + 12);
                        if (pLeaf != TAG_EMPTY) {
                            emitLeaf(pLeaf & ID_MASK, d);
                            return;
                        }
                        ni = 0;
                    }
                    int cnt = slab[base + 8] & 0xFF;
                    if (ni < cnt) {
                        nextIdx[idx] = ni + 1;
                        ensureKeyBuf(d + 1);
                        keyBuf[d] = slab[base + ni];
                        int child = (int) INT_LE.get(slab, base + 16 + (ni << 2));
                        if (pushAndDescendLeft(child, d + 1)) return;
                        continue;
                    }
                    top--;
                } else { // TAG_NODEP (ni = next candidate byte 0..255, or -1 for prefixLeaf)
                    byte[] slab = nodePChunks[id >>> NODEP_SHIFT];
                    int base = (id & NODEP_WORD_MASK) << 2;
                    if (ni < 0) {
                        nextIdx[idx] = 0;
                        int pLeaf = (int) INT_LE.get(slab, base + 8);
                        if (pLeaf != TAG_EMPTY) {
                            emitLeaf(pLeaf & ID_MASK, d);
                            return;
                        }
                        ni = 0;
                    }
                    int nextB = nextSetBit(slab, base + 12, ni);
                    if (nextB >= 0) {
                        nextIdx[idx] = nextB + 1;
                        ensureKeyBuf(d + 1);
                        keyBuf[d] = (byte) nextB;
                        int word = nextB >>> 6;
                        long w = (long) LONG_LE.get(slab, base + 12 + (word << 3));
                        int rank = (slab[base + word] & 0xFF) + Long.bitCount(w & ((1L << nextB) - 1L));
                        int child = (int) INT_LE.get(slab, base + NODEP_HDR + (rank << 2));
                        if (pushAndDescendLeft(child, d + 1)) return;
                        continue;
                    }
                    top--;
                }
            }
        }

        private void seek(byte[] target, boolean strictGreater) {
            int cur = root;
            int d = 0;
            while (cur != TAG_EMPTY) {
                int tag = cur >>> TAG_SHIFT;
                int id = cur & ID_MASK;
                if (tag == TAG_LEAF) {
                    emitLeaf(id, d);
                    int cmp = Arrays.compareUnsigned(keyBuf, 0, keyLen, target, 0, target.length);
                    if (cmp > 0 || (!strictGreater && cmp == 0)) return;
                    advance();
                    return;
                }
                if (tag == TAG_NODE1) {
                    byte[] slab = node1s[id >>> N1_SHIFT];
                    int base = (id & N1_MASK) * N1_STRIDE;
                    int len = (int) INT_LE.get(slab, base + 4);
                    long pfx0 = (long) LONG_LE.get(slab, base + 8);
                    long pfx1 = len > 8 ? (long) LONG_LE.get(slab, base + 16) : 0L;
                    ensureKeyBuf(d + len);
                    for (int i = 0; i < len; i++) keyBuf[d + i] = (byte) node1ByteAt(pfx0, pfx1, i);
                    int max = Math.min(len, target.length - d);
                    int cmp = 0;
                    for (int i = 0; i < max; i++) {
                        int a = keyBuf[d + i] & 0xFF;
                        int b = target[d + i] & 0xFF;
                        if (a != b) { cmp = Integer.compare(a, b); break; }
                    }
                    if (cmp == 0 && len > target.length - d) {
                        // Node1 prefix is longer than remaining target -> every key in subtree > target!
                        pushAndDescendLeft((int) INT_LE.get(slab, base), d + len);
                        return;
                    }
                    if (cmp > 0) {
                        pushAndDescendLeft((int) INT_LE.get(slab, base), d + len);
                        return;
                    }
                    if (cmp < 0) {
                        advance();
                        return;
                    }
                    d += len;
                    cur = (int) INT_LE.get(slab, base);
                } else if (tag == TAG_NODE8) {
                    byte[] slab = node8s[id >>> N8_SHIFT];
                    int base = (id & N8_MASK) * N8_STRIDE;
                    int cnt = slab[base + 8] & 0xFF;
                    if (d == target.length) {
                        pushFrame(cur, d, 0);
                        if (!strictGreater) {
                            int pLeaf = (int) INT_LE.get(slab, base + 12);
                            if (pLeaf != TAG_EMPTY) {
                                emitLeaf(pLeaf & ID_MASK, d);
                                return;
                            }
                        }
                        advance();
                        return;
                    }
                    int tb = target[d] & 0xFF;
                    int pos = findPosNode8(slab, base, cnt, tb);
                    if (pos >= 0) {
                        pushFrame(cur, d, pos + 1);
                        ensureKeyBuf(d + 1);
                        keyBuf[d] = (byte) tb;
                        cur = (int) INT_LE.get(slab, base + 16 + (pos << 2));
                        d++;
                    } else {
                        int ins = -pos - 1;
                        if (ins < cnt) {
                            pushFrame(cur, d, ins);
                        }
                        advance();
                        return;
                    }
                } else { // TAG_NODEP
                    byte[] slab = nodePChunks[id >>> NODEP_SHIFT];
                    int base = (id & NODEP_WORD_MASK) << 2;
                    if (d == target.length) {
                        pushFrame(cur, d, 0);
                        if (!strictGreater) {
                            int pLeaf = (int) INT_LE.get(slab, base + 8);
                            if (pLeaf != TAG_EMPTY) {
                                emitLeaf(pLeaf & ID_MASK, d);
                                return;
                            }
                        }
                        advance();
                        return;
                    }
                    int tb = target[d] & 0xFF;
                    int word = tb >>> 6;
                    long w = (long) LONG_LE.get(slab, base + 12 + (word << 3));
                    if (((w >>> tb) & 1L) != 0L) {
                        pushFrame(cur, d, tb + 1);
                        ensureKeyBuf(d + 1);
                        keyBuf[d] = (byte) tb;
                        int rank = (slab[base + word] & 0xFF) + Long.bitCount(w & ((1L << tb) - 1L));
                        cur = (int) INT_LE.get(slab, base + NODEP_HDR + (rank << 2));
                        d++;
                    } else {
                        int nextB = nextSetBit(slab, base + 12, tb + 1);
                        if (nextB >= 0) {
                            pushFrame(cur, d, nextB);
                        }
                        advance();
                        return;
                    }
                }
            }
        }

        private boolean pushAndDescendLeft(int cur, int d) {
            while (cur != TAG_EMPTY) {
                int tag = cur >>> TAG_SHIFT;
                int id = cur & ID_MASK;
                if (tag == TAG_LEAF) {
                    emitLeaf(id, d);
                    return true;
                }
                if (tag == TAG_NODE1) {
                    byte[] slab = node1s[id >>> N1_SHIFT];
                    int base = (id & N1_MASK) * N1_STRIDE;
                    int len = (int) INT_LE.get(slab, base + 4);
                    long pfx0 = (long) LONG_LE.get(slab, base + 8);
                    long pfx1 = len > 8 ? (long) LONG_LE.get(slab, base + 16) : 0L;
                    ensureKeyBuf(d + len);
                    for (int i = 0; i < len; i++) keyBuf[d + i] = (byte) node1ByteAt(pfx0, pfx1, i);
                    d += len;
                    cur = (int) INT_LE.get(slab, base);
                } else {
                    pushFrame(cur, d, -1);
                    advance();
                    return curVal != null;
                }
            }
            return false;
        }

        private void emitLeaf(int leafId, int d) {
            int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
            if (off == SUFFIX_EMPTY) {
                keyLen = d;
            } else {
                byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
                int pos = off & SUF_MASK;
                int b0 = chunk[pos] & 0xFF;
                int sufLen = ((b0 & 0x80) == 0) ? b0 : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
                int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
                ensureKeyBuf(d + sufLen);
                System.arraycopy(chunk, dataPos, keyBuf, d, sufLen);
                keyLen = d + sufLen;
            }
            curVal = leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        }

        private void pushFrame(int h, int d, int ni) {
            if (top == handles.length) {
                int nc = handles.length << 1;
                handles = Arrays.copyOf(handles, nc);
                depths = Arrays.copyOf(depths, nc);
                nextIdx = Arrays.copyOf(nextIdx, nc);
            }
            handles[top] = h;
            depths[top] = d;
            nextIdx[top] = ni;
            top++;
        }

        private void ensureKeyBuf(int need) {
            if (keyBuf.length < need) keyBuf = Arrays.copyOf(keyBuf, Math.max(need, keyBuf.length << 1));
        }
    }

    private static int nextSetBit(byte[] slab, int bmBase, int fromByte) {
        if (fromByte >= 256) return -1;
        int wIdx = fromByte >>> 6;
        long w = ((long) LONG_LE.get(slab, bmBase + (wIdx << 3))) & (-1L << (fromByte & 63));
        if (w != 0L) return (wIdx << 6) | Long.numberOfTrailingZeros(w);
        for (int i = wIdx + 1; i < 4; i++) {
            long wi = (long) LONG_LE.get(slab, bmBase + (i << 3));
            if (wi != 0L) return (i << 6) | Long.numberOfTrailingZeros(wi);
        }
        return -1;
    }

    /* ===================== Node & Arena Helpers ===================== */

    private static int findPosNode8(byte[] slab, int base, int cnt, int b) {
        int lo = 0, hi = cnt - 1;
        while (lo <= hi) {
            int mid = (lo + hi) >>> 1;
            int mb = slab[base + mid] & 0xFF;
            if (mb < b) lo = mid + 1;
            else if (mb > b) hi = mid - 1;
            else return mid;
        }
        return -(lo + 1);
    }

    private static int readNodePCount(byte[] slab, int base) {
        return (slab[base + 4] & 0xFF) | ((slab[base + 5] & 0xFF) << 8);
    }

    private static int readNodePCap(byte[] slab, int base) {
        return (slab[base + 6] & 0xFF) | ((slab[base + 7] & 0xFF) << 8);
    }

    private static void writeNodePHeader(byte[] slab, int base, int cnt, int cap, int prefixLeaf, long[] bm) {
        int c0 = Long.bitCount(bm[0]);
        int c1 = c0 + Long.bitCount(bm[1]);
        int c2 = c1 + Long.bitCount(bm[2]);
        slab[base] = 0;
        slab[base + 1] = (byte) c0;
        slab[base + 2] = (byte) c1;
        slab[base + 3] = (byte) c2;
        slab[base + 4] = (byte) cnt;
        slab[base + 5] = (byte) (cnt >>> 8);
        slab[base + 6] = (byte) cap;
        slab[base + 7] = (byte) (cap >>> 8);
        INT_LE.set(slab, base + 8, prefixLeaf);
        LONG_LE.set(slab, base + 12, bm[0]);
        LONG_LE.set(slab, base + 20, bm[1]);
        LONG_LE.set(slab, base + 28, bm[2]);
        LONG_LE.set(slab, base + 36, bm[3]);
    }

    private static int nextNodePCap(int need) {
        if (need <= 16) return 16;
        if (need <= 24) return 24;
        if (need <= 32) return 32;
        if (need <= 48) return 48;
        if (need <= 64) return 64;
        if (need <= 96) return 96;
        if (need <= 128) return 128;
        if (need <= 192) return 192;
        return 256;
    }

    private int allocNodeP(int cap) {
        int words = (NODEP_HDR >>> 2) + cap;
        if (nodePChunks == null) {
            nodePChunks = new byte[4][];
            nodePChunks[0] = new byte[NODEP_CHUNK_BYTES];
            nodePChunkIdx = 0;
            nodePWordPos = 0;
        }
        if (nodePWordPos + words > NODEP_WORDS) {
            nodePChunkIdx++;
            if (nodePChunkIdx >= nodePChunks.length) {
                nodePChunks = Arrays.copyOf(nodePChunks, nodePChunks.length << 1);
            }
            nodePChunks[nodePChunkIdx] = new byte[NODEP_CHUNK_BYTES];
            nodePWordPos = 0;
        }
        int wordOff = nodePWordPos;
        nodePWordPos += words;
        return (nodePChunkIdx << NODEP_SHIFT) | wordOff;
    }

    private int wrapNode1Chain(int child, byte[] src, int off, int len) {
        int cur = child, pos = off + len;
        while (pos > off) {
            int seg = Math.min(16, pos - off);
            pos -= seg;
            cur = allocNode1(cur, src, pos, seg);
        }
        return cur;
    }

    private int allocNode1(int child, byte[] src, int off, int len) {
        int id = allocNode1Id();
        byte[] slab = node1s[id >>> N1_SHIFT];
        int base = (id & N1_MASK) * N1_STRIDE;
        INT_LE.set(slab, base, child);
        INT_LE.set(slab, base + 4, len);
        LONG_LE.set(slab, base + 8, packPrefixBE64(src, off, Math.min(len, 8)));
        LONG_LE.set(slab, base + 16, len > 8 ? packPrefixBE64(src, off + 8, len - 8) : 0L);
        return makeHandle(TAG_NODE1, id);
    }

    private static int node1ByteAt(long pfx0, long pfx1, int i) {
        return i < 8 ? (int) ((pfx0 >>> (56 - (i << 3))) & 0xFFL)
                     : (int) ((pfx1 >>> (56 - ((i - 8) << 3))) & 0xFFL);
    }

    private static long packPrefixBE64(byte[] src, int off, int len) {
        long w = 0L;
        for (int i = 0; i < len; i++) w |= ((long) (src[off + i] & 0xFF)) << (56 - (i << 3));
        return w;
    }

    private boolean matchLeaf(int leafId, byte[] key, int keyOff, int keyLen, int depth) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (off == SUFFIX_EMPTY) return depth == keyLen;
        int rem = keyLen - depth;
        if (rem <= 0) return false;
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int pos = off & SUF_MASK;
        int b0 = chunk[pos] & 0xFF;
        int sufLen = ((b0 & 0x80) == 0) ? b0 : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
        int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
        return sufLen == rem && Arrays.equals(chunk, dataPos, dataPos + sufLen, key, keyOff + depth, keyOff + keyLen);
    }

    private int allocSuffix(byte[] src, int off, int len) {
        int hdr = len < 128 ? 1 : 3;
        int need = hdr + len;
        if (suffixChunks == null) {
            suffixChunks = new byte[4][];
            suffixChunks[0] = new byte[Math.max(SUF_CHUNK, need)];
            sufChunkIdx = 0; sufChunkPos = 0;
        } else if (sufChunkPos + need > suffixChunks[sufChunkIdx].length) {
            sufChunkIdx++;
            if (sufChunkIdx >= suffixChunks.length) suffixChunks = Arrays.copyOf(suffixChunks, suffixChunks.length << 1);
            suffixChunks[sufChunkIdx] = new byte[Math.max(SUF_CHUNK, need)];
            sufChunkPos = 0;
        }
        byte[] chunk = suffixChunks[sufChunkIdx];
        int pos = sufChunkPos;
        if (hdr == 1) chunk[pos] = (byte) len;
        else { chunk[pos] = (byte) (0x80 | (len & 0x7F)); chunk[pos + 1] = (byte) ((len >>> 7) & 0xFF); chunk[pos + 2] = (byte) ((len >>> 15) & 0xFF); }
        System.arraycopy(src, off, chunk, pos + hdr, len);
        sufChunkPos = pos + need;
        return (sufChunkIdx << SUF_SHIFT) | pos;
    }

    private void trimLeafSuffix(int leafId, int oldOff, int oldLen, int trimCount) {
        int newLen = oldLen - trimCount;
        if (newLen <= 0) {
            leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = SUFFIX_EMPTY;
            return;
        }
        byte[] chunk = suffixChunks[oldOff >>> SUF_SHIFT];
        int oldPos = oldOff & SUF_MASK;
        int oldHdr = oldLen < 128 ? 1 : 3;
        int newHdr = newLen < 128 ? 1 : 3;
        int newDataPos = oldPos + oldHdr + trimCount;
        int newPos = newDataPos - newHdr;
        if (newHdr == 1) chunk[newPos] = (byte) newLen;
        else {
            chunk[newPos] = (byte) (0x80 | (newLen & 0x7F));
            chunk[newPos + 1] = (byte) ((newLen >>> 7) & 0xFF);
            chunk[newPos + 2] = (byte) ((newLen >>> 15) & 0xFF);
        }
        leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = (oldOff & ~SUF_MASK) | newPos;
    }

    private int allocLeaf(byte[] value, int suffixOffset) {
        int id = leafNext++;
        int c = id >>> LEAF_SHIFT;
        if (leafVals == null) { leafVals = new byte[4][][]; leafOff = new int[4][]; }
        else if (c >= leafVals.length) {
            leafVals = Arrays.copyOf(leafVals, leafVals.length << 1);
            leafOff = Arrays.copyOf(leafOff, leafOff.length << 1);
        }
        if (leafVals[c] == null) { leafVals[c] = new byte[LEAF_CHUNK][]; leafOff[c] = new int[LEAF_CHUNK]; }
        leafVals[c][id & LEAF_MASK] = value;
        leafOff[c][id & LEAF_MASK] = suffixOffset;
        return makeHandle(TAG_LEAF, id);
    }

    private int allocNode1Id() {
        if (n1Free >= 0) { int id = n1Free; n1Free = (int) INT_LE.get(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE); return id; }
        int id = n1Next++; int c = id >>> N1_SHIFT;
        if (node1s == null) node1s = new byte[4][]; else if (c >= node1s.length) node1s = Arrays.copyOf(node1s, node1s.length << 1);
        if (node1s[c] == null) node1s[c] = new byte[N1_CHUNK * N1_STRIDE];
        return id;
    }
    private void freeNode1Id(int id) { INT_LE.set(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE, n1Free); n1Free = id; }

    private int allocNode8Id() {
        if (n8Free >= 0) { int id = n8Free; n8Free = (int) INT_LE.get(node8s[id >>> N8_SHIFT], (id & N8_MASK) * N8_STRIDE + 16); return id; }
        int id = n8Next++; int c = id >>> N8_SHIFT;
        if (node8s == null) node8s = new byte[4][]; else if (c >= node8s.length) node8s = Arrays.copyOf(node8s, node8s.length << 1);
        if (node8s[c] == null) node8s[c] = new byte[N8_CHUNK * N8_STRIDE];
        return id;
    }
    private void freeNode8Id(int id) { INT_LE.set(node8s[id >>> N8_SHIFT], (id & N8_MASK) * N8_STRIDE + 16, n8Free); n8Free = id; }

    private static int makeHandle(int tag, int id) { return (tag << TAG_SHIFT) | id; }
}

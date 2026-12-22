package io.github.maps.impl.lsm;

import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.IOException;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

/**
 * Path-Compressed LOUDS-Sparse **SuRF** (Succinct Range Filter, Zhang et al., SIGMOD 2018)
 * with zero-allocation point and half-open {@code [fromInclusive, toExclusive)} range filtering
 * (formally verified in {@code formal/lsm/Lsm/Surf.lean}:
 * {@code surf_point_no_false_negatives}, {@code lookupRunWithSurf_eq},
 * {@code surf_range_no_false_negatives}).
 *
 * <h3>Suffix Modes</h3>
 * <ul>
 *   <li>{@code SURF_BASE}: truncated minimal prefix trie only (0 suffix bits/leaf).</li>
 *   <li>{@code SURF_HASH}: +8-bit hash suffix per leaf (256× lower point FPR + range filtering).</li>
 *   <li>{@code SURF_REAL}: +8-bit real suffix byte per leaf (tighter point &amp; range FPR).</li>
 *   <li>{@code SURF_MIXED}: +4-bit hash + 4-bit real suffix per leaf (balanced point &amp; range FPR).</li>
 * </ul>
 *
 * <h3>Path Compression</h3>
 * Single-child internal chains (such as ~105-byte shared URL prefixes) are collapsed into a flat
 * {@code pathArena} indexed via a per-internal-node {@code hasPath} bitvector + {@code rank1},
 * shrinking both trie size and deep-prefix lookup depth from ~110 hops down to ~4 hops while
 * preserving exact LOUDS-Sparse succinctness and O(1) BMI2 {@code Long.expand} {@code select1}.
 */
final class LsmSurfFilter implements LsmFilter {

    static final int TAG_SURF_BASE = 1;
    static final int TAG_SURF_HASH = 2;
    static final int TAG_SURF_REAL = 3;
    static final int TAG_SURF_MIXED = 4;

    private final int tag;
    private final int edgeCount;
    private final int internalCount;
    private final int leafCount;

    // LOUDS-Sparse edge arrays (length = edgeCount)
    private final byte[] labels;
    private final long[] hasChildBits;
    private final int[] hasChildRank;
    private final long[] isLoudsBits; // persisted on disk; decoded into nodeStart[] in RAM for O(1) lookup
    private final int[] nodeStart;    // length = internalCount + 1: exact [start, end) edge slice per node

    // Optional terminator bitvector (allocated only if any key is a strict prefix of another key)
    private final long[] isTermBits; // null when no prefix-keys exist

    // Per-internal-node path compression (length = internalCount)
    private final long[] hasPathBits; // null when no compressed paths exist
    private final int[] hasPathRank;
    private final int maxPathNodeId;
    private final byte[] pathArena;
    private final int[] pathOff;

    // Per-leaf 1-byte suffix array (null for SURF_BASE; length = leafCount otherwise)
    private final byte[] suffixes;

    private LsmSurfFilter(
            int tag,
            int edgeCount,
            int internalCount,
            int leafCount,
            byte[] labels,
            long[] hasChildBits,
            long[] isLoudsBits,
            long[] isTermBits,
            long[] hasPathBits,
            byte[] pathArena,
            int[] pathOff,
            byte[] suffixes) {
        this.tag = tag;
        this.edgeCount = edgeCount;
        this.internalCount = internalCount;
        this.leafCount = leafCount;
        this.labels = labels;
        this.hasChildBits = hasChildBits;
        this.hasChildRank = buildRankTable(hasChildBits);
        this.isLoudsBits = isLoudsBits;
        this.nodeStart = buildNodeStartTable(isLoudsBits, internalCount, edgeCount);
        this.isTermBits = isTermBits;
        this.hasPathBits = hasPathBits;
        this.hasPathRank = (hasPathBits == null) ? null : buildRankTable(hasPathBits);
        this.maxPathNodeId = findLastSetBit(hasPathBits, internalCount);
        this.pathArena = pathArena;
        this.pathOff = pathOff;
        this.suffixes = suffixes;
    }

    static LsmSurfFilter build(byte[][] sortedKeys, int count, LsmConfig.FilterType filterType) {
        int tag = switch (filterType) {
            case SURF_BASE -> TAG_SURF_BASE;
            case SURF_HASH -> TAG_SURF_HASH;
            case SURF_REAL -> TAG_SURF_REAL;
            case SURF_MIXED -> TAG_SURF_MIXED;
            default -> throw new IllegalArgumentException("Not a SuRF filter type: " + filterType);
        };
        if (count <= 0) {
            return new LsmSurfFilter(tag, 0, 0, 0,
                    new byte[0], new long[0], new long[0], null, null, new byte[0], new int[0], null);
        }

        // Step 1: Build temporary pointer trie of minimal distinguishing prefixes
        BuildNode root = buildTempTrie(sortedKeys, count, tag);

        // Step 2: Collapse single-child internal chains into per-node compressed paths
        compressPaths(root);

        // Step 3: BFS serialize into Path-Compressed LOUDS-Sparse arrays
        return serializeToLouds(root, count, tag);
    }

    /* ===================== Construction (Temp Trie -> Path Compression -> LOUDS) ===================== */

    private static final class BuildNode {
        byte[] path; // compressed path bytes before branching (null or empty if none)
        boolean hasTerm;
        byte termSuffix;
        int childCount;
        byte[] edgeBytes;
        BuildNode[] childNodes; // null entry means leaf edge!
        byte[] leafSuffixes;    // valid when childNodes[i] == null

        void addLeafEdge(byte b, byte suffix) {
            ensureCap(childCount + 1);
            edgeBytes[childCount] = b;
            childNodes[childCount] = null;
            leafSuffixes[childCount] = suffix;
            childCount++;
        }

        BuildNode getOrAddInternalEdge(byte b) {
            if (childCount > 0 && edgeBytes[childCount - 1] == b) {
                BuildNode existing = childNodes[childCount - 1];
                if (existing != null) {
                    return existing;
                }
            }
            ensureCap(childCount + 1);
            BuildNode child = new BuildNode();
            edgeBytes[childCount] = b;
            childNodes[childCount] = child;
            childCount++;
            return child;
        }

        private void ensureCap(int needed) {
            if (edgeBytes == null) {
                int cap = Math.max(4, needed);
                edgeBytes = new byte[cap];
                childNodes = new BuildNode[cap];
                leafSuffixes = new byte[cap];
            } else if (needed > edgeBytes.length) {
                int cap = Math.max(needed, edgeBytes.length << 1);
                edgeBytes = Arrays.copyOf(edgeBytes, cap);
                childNodes = Arrays.copyOf(childNodes, cap);
                leafSuffixes = Arrays.copyOf(leafSuffixes, cap);
            }
        }
    }

    private static BuildNode buildTempTrie(byte[][] keys, int count, int tag) {
        BuildNode root = new BuildNode();
        if (count == 1) {
            byte[] k = keys[0];
            if (k.length == 0) {
                root.hasTerm = true;
                root.termSuffix = computeSuffix(k, 0, tag);
            } else {
                root.addLeafEdge(k[0], computeSuffix(k, 1, tag));
            }
            return root;
        }

        // Precompute minimal distinguishing prefix length for each sorted key
        int[] lcpWithNext = new int[count];
        for (int i = 0; i < count - 1; i++) {
            lcpWithNext[i] = lcp(keys[i], keys[i + 1]);
        }

        for (int i = 0; i < count; i++) {
            byte[] k = keys[i];
            int lcpL = (i == 0) ? 0 : lcpWithNext[i - 1];
            int lcpR = (i == count - 1) ? 0 : lcpWithNext[i];
            int maxLcp = Math.max(lcpL, lcpR);

            BuildNode cur = root;
            for (int d = 0; d < maxLcp; d++) {
                cur = cur.getOrAddInternalEdge(k[d]);
            }
            if (k.length == maxLcp) {
                // k is a strict prefix of keys[i + 1]
                cur.hasTerm = true;
                cur.termSuffix = computeSuffix(k, maxLcp, tag);
            } else {
                // Normal distinguishing byte at position maxLcp
                cur.addLeafEdge(k[maxLcp], computeSuffix(k, maxLcp + 1, tag));
            }
        }
        return root;
    }

    private static void compressPaths(BuildNode node) {
        // Collapse single-child internal chain starting at this node
        if (!node.hasTerm && node.childCount == 1 && node.childNodes[0] != null) {
            int len = 0;
            BuildNode cur = node;
            while (!cur.hasTerm && cur.childCount == 1 && cur.childNodes[0] != null) {
                len++;
                cur = cur.childNodes[0];
            }
            byte[] p = new byte[len];
            cur = node;
            for (int i = 0; i < len; i++) {
                p[i] = cur.edgeBytes[0];
                cur = cur.childNodes[0];
            }
            node.path = p;
            node.hasTerm = cur.hasTerm;
            node.termSuffix = cur.termSuffix;
            node.childCount = cur.childCount;
            node.edgeBytes = cur.edgeBytes;
            node.childNodes = cur.childNodes;
            node.leafSuffixes = cur.leafSuffixes;
        }
        for (int i = 0; i < node.childCount; i++) {
            if (node.childNodes[i] != null) {
                compressPaths(node.childNodes[i]);
            }
        }
    }

    private static LsmSurfFilter serializeToLouds(BuildNode root, int expectedLeaves, int tag) {
        // BFS over internal nodes
        List<BuildNode> queue = new ArrayList<>(Math.max(16, expectedLeaves / 3));
        queue.add(root);
        int totalEdges = 0;
        int pathNodeCount = 0;
        int totalPathBytes = 0;
        boolean anyTerm = false;

        for (int q = 0; q < queue.size(); q++) {
            BuildNode u = queue.get(q);
            if (u.path != null && u.path.length > 0) {
                pathNodeCount++;
                totalPathBytes += u.path.length;
            }
            if (u.hasTerm) {
                totalEdges++;
                anyTerm = true;
            }
            totalEdges += u.childCount;
            for (int i = 0; i < u.childCount; i++) {
                if (u.childNodes[i] != null) {
                    queue.add(u.childNodes[i]);
                }
            }
        }

        int internalCount = queue.size();
        int edgeWords = (totalEdges + 63) >>> 6;
        byte[] labels = new byte[totalEdges];
        long[] hasChildBits = new long[edgeWords];
        long[] isLoudsBits = new long[edgeWords];
        long[] isTermBits = anyTerm ? new long[edgeWords] : null;

        long[] hasPathBits = (pathNodeCount > 0) ? new long[(internalCount + 63) >>> 6] : null;
        byte[] pathArena = new byte[totalPathBytes];
        int[] pathOff = (pathNodeCount > 0) ? new int[pathNodeCount + 1] : new int[0];

        byte[] suffixes = (tag == TAG_SURF_BASE) ? null : new byte[expectedLeaves];

        int edgePos = 0;
        int leafPos = 0;
        int pIdx = 0;
        int pBytePos = 0;

        for (int uIdx = 0; uIdx < internalCount; uIdx++) {
            BuildNode u = queue.get(uIdx);
            if (u.path != null && u.path.length > 0) {
                setBit(hasPathBits, uIdx);
                pathOff[pIdx++] = pBytePos;
                System.arraycopy(u.path, 0, pathArena, pBytePos, u.path.length);
                pBytePos += u.path.length;
            }
            boolean firstEdgeOfNode = true;
            if (u.hasTerm) {
                setBit(isLoudsBits, edgePos);
                setBit(isTermBits, edgePos);
                if (suffixes != null) {
                    suffixes[leafPos] = u.termSuffix;
                }
                leafPos++;
                edgePos++;
                firstEdgeOfNode = false;
            }
            for (int i = 0; i < u.childCount; i++) {
                if (firstEdgeOfNode) {
                    setBit(isLoudsBits, edgePos);
                    firstEdgeOfNode = false;
                }
                labels[edgePos] = u.edgeBytes[i];
                if (u.childNodes[i] != null) {
                    setBit(hasChildBits, edgePos);
                } else {
                    if (suffixes != null) {
                        suffixes[leafPos] = u.leafSuffixes[i];
                    }
                    leafPos++;
                }
                edgePos++;
            }
        }
        if (pathNodeCount > 0) {
            pathOff[pIdx] = pBytePos;
        }
        if (leafPos != expectedLeaves) {
            throw new IllegalStateException("SuRF leaf count mismatch: " + leafPos + " vs " + expectedLeaves);
        }

        return new LsmSurfFilter(
                tag, totalEdges, internalCount, leafPos,
                labels, hasChildBits, isLoudsBits, isTermBits,
                hasPathBits, pathArena, pathOff, suffixes);
    }

    /* ===================== Point Lookup (Zero Allocations) ===================== */

    @Override
    public boolean mightContain(byte[] key, int off, int len) {
        if (edgeCount == 0) {
            return false;
        }
        int nodeId = 0;
        int depth = 0;

        while (true) {
            // Check compressed path if present on nodeId
            if (nodeId <= maxPathNodeId && getBit(hasPathBits, nodeId)) {
                int pIdx = rank1(hasPathBits, hasPathRank, nodeId);
                int pStart = pathOff[pIdx];
                int pEnd = pathOff[pIdx + 1];
                int pLen = pEnd - pStart;
                if (len - depth < pLen) {
                    return false;
                }
                if (Arrays.mismatch(pathArena, pStart, pEnd, key, off + depth, off + depth + pLen) >= 0) {
                    return false;
                }
                depth += pLen;
            }

            int start = nodeStart[nodeId];
            int end = nodeStart[nodeId + 1];
            boolean hasTermEdge = (isTermBits != null && getBit(isTermBits, start));

            if (depth == len) {
                if (!hasTermEdge) {
                    return false;
                }
                return checkPointSuffix(start, key, off, len, depth);
            }

            int byteStart = hasTermEdge ? (start + 1) : start;
            int target = key[off + depth] & 0xFF;
            int matchPos = findEdge(byteStart, end, target);
            if (matchPos < 0) {
                return false;
            }
            depth++;
            if (!getBit(hasChildBits, matchPos)) {
                return checkPointSuffix(matchPos, key, off, len, depth);
            }
            // Child internal node ID = 1 + rank1(hasChildBits, matchPos) (root is node 0)
            nodeId = 1 + rank1(hasChildBits, hasChildRank, matchPos);
        }
    }

    private boolean checkPointSuffix(int edgePos, byte[] key, int off, int len, int truncLen) {
        if (tag == TAG_SURF_BASE) {
            return true;
        }
        int leafIdx = edgePos - rank1(hasChildBits, hasChildRank, edgePos);
        int stored = suffixes[leafIdx] & 0xFF;
        return switch (tag) {
            case TAG_SURF_HASH -> stored == hash8(key, off, len);
            case TAG_SURF_REAL -> {
                int realByte = (truncLen < len) ? (key[off + truncLen] & 0xFF) : 0;
                yield stored == realByte;
            }
            case TAG_SURF_MIXED -> {
                int realHi4 = (truncLen < len) ? ((key[off + truncLen] & 0xFF) >>> 4) : 0;
                int expected = ((hash8(key, off, len) & 0x0F) << 4) | realHi4;
                yield stored == expected;
            }
            default -> true;
        };
    }

    /* ===================== Half-Open [fromInclusive, toExclusive) Range Filter ===================== */

    @Override
    public boolean mightContainRange(byte[] fromInclusive, byte[] toExclusive) {
        if (edgeCount == 0) {
            return false;
        }
        if (fromInclusive != null && toExclusive != null
                && Arrays.compareUnsigned(fromInclusive, toExclusive) >= 0) {
            return false;
        }
        if (fromInclusive == null && toExclusive == null) {
            return true;
        }
        return existsInSubtree(0, 0, fromInclusive, fromInclusive != null, toExclusive, toExclusive != null);
    }

    private boolean existsInSubtree(
            int nodeId,
            int depth,
            byte[] lo,
            boolean loBound,
            byte[] hi,
            boolean hiBound) {
        if (!loBound && !hiBound) {
            return true;
        }

        // Step 1: Advance across compressed path (if any) on nodeId
        if (nodeId <= maxPathNodeId && getBit(hasPathBits, nodeId)) {
            int pIdx = rank1(hasPathBits, hasPathRank, nodeId);
            int pStart = pathOff[pIdx];
            int pEnd = pathOff[pIdx + 1];
            int pLen = pEnd - pStart;

            if (loBound) {
                int loRem = lo.length - depth;
                int cmpLen = Math.min(pLen, loRem);
                int m = Arrays.mismatch(pathArena, pStart, pStart + cmpLen, lo, depth, depth + cmpLen);
                if (m >= 0) {
                    int pb = pathArena[pStart + m] & 0xFF;
                    int lb = lo[depth + m] & 0xFF;
                    if (pb < lb) {
                        return false; // entire subtree < lo
                    }
                    loBound = false; // entire subtree > lo
                } else if (loRem < pLen) {
                    // lo ends strictly inside P, so every key in subtree > lo
                    loBound = false;
                }
            }

            if (hiBound) {
                int hiRem = hi.length - depth;
                int cmpLen = Math.min(pLen, hiRem);
                int m = Arrays.mismatch(pathArena, pStart, pStart + cmpLen, hi, depth, depth + cmpLen);
                if (m >= 0) {
                    int pb = pathArena[pStart + m] & 0xFF;
                    int hb = hi[depth + m] & 0xFF;
                    if (pb > hb) {
                        return false; // entire subtree > hi
                    }
                    hiBound = false; // entire subtree < hi
                } else if (hiRem <= pLen) {
                    // hi is a prefix of P (or equals P): every key in subtree starts with P >= hi
                    return false;
                }
            }

            depth += pLen;
            if (!loBound && !hiBound) {
                return true;
            }
        }

        // If hi ended at this exact depth, every key in this subtree has length >= depth == hi.length -> >= hi
        if (hiBound && depth == hi.length) {
            return false;
        }

        int start = nodeStart[nodeId];
        int end = nodeStart[nodeId + 1];
        boolean hasTermEdge = (isTermBits != null && getBit(isTermBits, start));

        // Step 2a: Check terminator edge (represents exact key of length == depth)
        if (hasTermEdge) {
            // Terminator key has length == depth:
            //   - >= lo iff !loBound || depth == lo.length
            //   - < hi always here (since hiBound => depth < hi.length was checked above!)
            if (!loBound || depth == lo.length) {
                return true;
            }
        }

        int byteStart = hasTermEdge ? (start + 1) : start;
        if (byteStart >= end) {
            return false;
        }

        // Determine inclusive edge-byte bounds [minByte, maxByte]
        int minByte = (loBound && depth < lo.length) ? (lo[depth] & 0xFF) : 0;
        int maxByte = hiBound ? (hi[depth] & 0xFF) : 255;
        if (minByte > maxByte) {
            return false;
        }

        // Locate first edge >= minByte
        int pos = lowerBoundEdge(byteStart, end, minByte);
        for (; pos < end; pos++) {
            int eb = labels[pos] & 0xFF;
            if (eb > maxByte) {
                break;
            }
            boolean childLo = loBound && (depth < lo.length) && (eb == minByte);
            boolean childHi = hiBound && (eb == maxByte);

            if (!childLo && !childHi) {
                // Strictly inside (lo, hi) -> guaranteed non-empty!
                return true;
            }

            int nextDepth = depth + 1;
            if (getBit(hasChildBits, pos)) {
                int childNodeId = 1 + rank1(hasChildBits, hasChildRank, pos);
                if (existsInSubtree(childNodeId, nextDepth, lo, childLo, hi, childHi)) {
                    return true;
                }
            } else {
                // Leaf edge: truncPrefix has length == nextDepth
                if (leafMatchesRange(pos, nextDepth, lo, childLo, hi, childHi)) {
                    return true;
                }
            }
        }
        return false;
    }

    private boolean leafMatchesRange(
            int edgePos, int truncLen, byte[] lo, boolean loBound, byte[] hi, boolean hiBound) {
        // If hiBound and truncLen == hi.length, then truncPrefix == hi -> full key >= hi -> outside [lo, hi)
        if (hiBound && truncLen == hi.length) {
            return false;
        }
        if (tag != TAG_SURF_REAL && tag != TAG_SURF_MIXED) {
            return true;
        }
        int leafIdx = edgePos - rank1(hasChildBits, hasChildRank, edgePos);
        int stored = suffixes[leafIdx] & 0xFF;
        if (tag == TAG_SURF_REAL) {
            if (loBound && lo.length > truncLen) {
                if (stored < (lo[truncLen] & 0xFF)) {
                    return false;
                }
            }
            if (hiBound && hi.length > truncLen) {
                if (stored > (hi[truncLen] & 0xFF)) {
                    return false;
                }
            }
            return true;
        } else {
            // TAG_SURF_MIXED: low 4 bits hold top 4 bits of real suffix byte
            int storedRealHi4 = stored & 0x0F;
            if (loBound && lo.length > truncLen) {
                if (storedRealHi4 < ((lo[truncLen] & 0xFF) >>> 4)) {
                    return false;
                }
            }
            if (hiBound && hi.length > truncLen) {
                if (storedRealHi4 > ((hi[truncLen] & 0xFF) >>> 4)) {
                    return false;
                }
            }
            return true;
        }
    }

    /* ===================== LOUDS Primitives (O(1) Rank & BMI2 Select) ===================== */

    private static int[] buildNodeStartTable(long[] loudsWords, int internalCount, int edgeCount) {
        int[] starts = new int[internalCount + 1];
        int idx = 0;
        for (int w = 0; w < loudsWords.length && idx < internalCount; w++) {
            long word = loudsWords[w];
            int base = w << 6;
            while (word != 0L && idx < internalCount) {
                starts[idx++] = base + Long.numberOfTrailingZeros(word);
                word &= (word - 1L);
            }
        }
        starts[internalCount] = edgeCount;
        return starts;
    }

    private static int findLastSetBit(long[] words, int limit) {
        if (words == null || limit <= 0) {
            return -1;
        }
        for (int w = words.length - 1; w >= 0; w--) {
            long word = words[w];
            if (word != 0L) {
                int bit = (w << 6) + (63 - Long.numberOfLeadingZeros(word));
                if (bit < limit) {
                    return bit;
                }
            }
        }
        return -1;
    }

    private int findEdge(int lo, int hi, int targetByte) {
        int len = hi - lo;
        if (len <= 8) {
            for (int i = lo; i < hi; i++) {
                int b = labels[i] & 0xFF;
                if (b == targetByte) return i;
                if (b > targetByte) return -1;
            }
            return -1;
        }
        int l = lo;
        int r = hi - 1;
        while (l <= r) {
            int mid = (l + r) >>> 1;
            int b = labels[mid] & 0xFF;
            if (b < targetByte) {
                l = mid + 1;
            } else if (b > targetByte) {
                r = mid - 1;
            } else {
                return mid;
            }
        }
        return -1;
    }

    private int lowerBoundEdge(int lo, int hi, int targetByte) {
        int len = hi - lo;
        if (len <= 8) {
            int i = lo;
            while (i < hi && (labels[i] & 0xFF) < targetByte) {
                i++;
            }
            return i;
        }
        int l = lo;
        int r = hi;
        while (l < r) {
            int mid = (l + r) >>> 1;
            if ((labels[mid] & 0xFF) < targetByte) {
                l = mid + 1;
            } else {
                r = mid;
            }
        }
        return l;
    }

    private static void setBit(long[] words, int idx) {
        words[idx >>> 6] |= (1L << (idx & 63));
    }

    private static boolean getBit(long[] words, int idx) {
        return (words[idx >>> 6] & (1L << (idx & 63))) != 0L;
    }

    /** Count of 1-bits strictly before {@code pos} (in {@code [0, pos)}). */
    private static int rank1(long[] words, int[] cumRank, int pos) {
        int w = pos >>> 6;
        int bit = pos & 63;
        long mask = (1L << bit) - 1L;
        return cumRank[w] + Long.bitCount(words[w] & mask);
    }

    private static int[] buildRankTable(long[] words) {
        int[] rank = new int[words.length + 1];
        int sum = 0;
        for (int i = 0; i < words.length; i++) {
            rank[i] = sum;
            sum += Long.bitCount(words[i]);
        }
        rank[words.length] = sum;
        return rank;
    }

    /* ===================== Suffix Computation & Serialization ===================== */

    private static byte computeSuffix(byte[] key, int truncLen, int tag) {
        return switch (tag) {
            case TAG_SURF_BASE -> 0;
            case TAG_SURF_HASH -> (byte) hash8(key, 0, key.length);
            case TAG_SURF_REAL -> (truncLen < key.length) ? key[truncLen] : 0;
            case TAG_SURF_MIXED -> {
                int realHi4 = (truncLen < key.length) ? ((key[truncLen] & 0xFF) >>> 4) : 0;
                yield (byte) (((hash8(key, 0, key.length) & 0x0F) << 4) | realHi4);
            }
            default -> 0;
        };
    }

    private static int hash8(byte[] key, int off, int len) {
        long h = 0x9E3779B97F4A7C15L ^ (len * 0xBF58476D1CE4E5B9L);
        int i = off;
        int end = off + len;
        while (i + 8 <= end) {
            long k = ((long) (key[i] & 0xFF))
                    | ((long) (key[i + 1] & 0xFF) << 8)
                    | ((long) (key[i + 2] & 0xFF) << 16)
                    | ((long) (key[i + 3] & 0xFF) << 24)
                    | ((long) (key[i + 4] & 0xFF) << 32)
                    | ((long) (key[i + 5] & 0xFF) << 40)
                    | ((long) (key[i + 6] & 0xFF) << 48)
                    | ((long) (key[i + 7] & 0xFF) << 56);
            k *= 0xBF58476D1CE4E5B9L;
            k = Long.rotateLeft(k, 31) * 0x94D049BB133111EBL;
            h ^= k;
            h = Long.rotateLeft(h, 27) * 5L + 0x52DCE729L;
            i += 8;
        }
        long tail = 0L;
        int shift = 0;
        while (i < end) {
            tail |= ((long) (key[i] & 0xFF)) << shift;
            shift += 8;
            i++;
        }
        if (shift > 0) {
            tail *= 0xBF58476D1CE4E5B9L;
            tail = Long.rotateLeft(tail, 31) * 0x94D049BB133111EBL;
            h ^= tail;
        }
        h ^= len;
        h ^= (h >>> 33);
        h *= 0xFF51AFD7ED558CCDL;
        h ^= (h >>> 33);
        return (int) (h & 0xFFL);
    }

    private static int lcp(byte[] a, byte[] b) {
        int lim = Math.min(a.length, b.length);
        int m = Arrays.mismatch(a, 0, lim, b, 0, lim);
        return (m < 0) ? lim : m;
    }

    @Override
    public int serializedSizeBytes() {
        int sz = 1 + 16
                + labels.length
                + hasChildBits.length * 8
                + isLoudsBits.length * 8
                + (isTermBits == null ? 0 : isTermBits.length * 8)
                + (hasPathBits == null ? 0 : hasPathBits.length * 8 + pathArena.length + pathOff.length * 4)
                + (suffixes == null ? 0 : suffixes.length);
        return sz;
    }

    @Override
    public void writeWithTag(DataOutputStream out) throws IOException {
        out.writeByte(tag);
        out.writeInt(edgeCount);
        out.writeInt(internalCount);
        out.writeInt(leafCount);
        out.writeInt(labels.length);
        out.write(labels);
        writeLongArray(out, hasChildBits);
        writeLongArray(out, isLoudsBits);
        writeLongArray(out, isTermBits);
        writeLongArray(out, hasPathBits);
        out.writeInt(pathArena.length);
        out.write(pathArena);
        out.writeInt(pathOff.length);
        for (int o : pathOff) {
            out.writeInt(o);
        }
        if (suffixes == null) {
            out.writeInt(-1);
        } else {
            out.writeInt(suffixes.length);
            out.write(suffixes);
        }
    }

    static LsmSurfFilter readFrom(DataInputStream in, int tag) throws IOException {
        int edgeCount = in.readInt();
        int internalCount = in.readInt();
        int leafCount = in.readInt();
        int labelLen = in.readInt();
        byte[] labels = new byte[labelLen];
        in.readFully(labels);
        long[] hasChildBits = readLongArray(in);
        long[] isLoudsBits = readLongArray(in);
        long[] isTermBits = readLongArray(in);
        long[] hasPathBits = readLongArray(in);
        int pathArenaLen = in.readInt();
        byte[] pathArena = new byte[pathArenaLen];
        in.readFully(pathArena);
        int pathOffLen = in.readInt();
        int[] pathOff = new int[pathOffLen];
        for (int i = 0; i < pathOffLen; i++) {
            pathOff[i] = in.readInt();
        }
        int sufLen = in.readInt();
        byte[] suffixes = null;
        if (sufLen >= 0) {
            suffixes = new byte[sufLen];
            in.readFully(suffixes);
        }
        return new LsmSurfFilter(
                tag, edgeCount, internalCount, leafCount,
                labels, hasChildBits, isLoudsBits, isTermBits,
                hasPathBits, pathArena, pathOff, suffixes);
    }

    private static void writeLongArray(DataOutputStream out, long[] a) throws IOException {
        if (a == null) {
            out.writeInt(-1);
            return;
        }
        out.writeInt(a.length);
        for (long v : a) {
            out.writeLong(v);
        }
    }

    private static long[] readLongArray(DataInputStream in) throws IOException {
        int len = in.readInt();
        if (len < 0) return null;
        long[] a = new long[len];
        for (int i = 0; i < len; i++) {
            a[i] = in.readLong();
        }
        return a;
    }
}

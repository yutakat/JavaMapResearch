package io.github.maps.impl.hot;

import java.util.AbstractMap;
import java.util.AbstractSet;
import java.util.Iterator;
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.Set;
import java.util.function.BiConsumer;

/**
 * Height Optimized Trie (HOT) implementation of {@link java.util.Map}, directly translated
 * from the Lean 4 formal model in {@code formal/hot/}.
 *
 * <p>Key characteristics:
 * <ul>
 *   <li>Order-preserving key iteration (keys visited in ascending encoded binary order).</li>
 *   <li>Zero-allocation {@link #get}, {@link #containsKey}, and {@link #forEach} lookups.</li>
 *   <li>Inline leaves inside 32-byte {@link HotNode.SingleMaskNode}s (zero {@code Leaf} wrapper objects).</li>
 *   <li>SWAR 8/16/32-bit SPK matching with {@link Long#compress} movemask and
 *       BiNode-free {@code PEXT}/{@code PDEP} insert/split/delete/sibling-merge.</li>
 * </ul>
 *
 * <p>Null keys are not supported (consistent with ordered maps and {@code Map.of}).
 */
public final class HotMap<K, V> extends AbstractMap<K, V> {

    static final Object NOT_FOUND = new Object();

    private KeyEncoder<K> encoder;
    /** Either {@code null} (empty), {@code HotNode} (size &ge; 2), or the sole key (size == 1). */
    private Object root;
    /** When {@code size == 1}, holds the sole value directly (zero extra node allocation!). */
    private Object singleValue;
    /** Scratch slot for {@link #remove} (fits in existing 4-byte alignment gap -> 0 B overhead). */
    Object removedTmp;
    private int size;

    /** Creates an empty {@code HotMap} with an explicit zero-allocation {@link KeyEncoder}. */
    public HotMap(KeyEncoder<K> encoder) {
        this.encoder = Objects.requireNonNull(encoder, "encoder");
    }

    /**
     * Creates an empty {@code HotMap} that automatically infers the built-in {@link KeyEncoder}
     * ({@code String}, {@code Integer}, or {@code Long}) on the first insertion.
     */
    public HotMap() {
        this.encoder = null;
    }

    public static <V> HotMap<String, V> forStrings() {
        return new HotMap<>(KeyEncoder.STRING);
    }

    public static <V> HotMap<Integer, V> forIntegers() {
        return new HotMap<>(KeyEncoder.INTEGER);
    }

    public static <V> HotMap<Long, V> forLongs() {
        return new HotMap<>(KeyEncoder.LONG);
    }

    /**
     * Bulk-constructs a height-optimal, exact-sized {@code HotMap} from parallel key/value arrays
     * via O(N log N) sort + O(N) Cartesian Patricia trie + greedy 32-fanout compound-node packing.
     */
    @SuppressWarnings("unchecked")
    public static <K, V> HotMap<K, V> fromArrays(K[] keys, V[] values) {
        if (keys.length != values.length) {
            throw new IllegalArgumentException("keys and values length mismatch");
        }
        int n = keys.length;
        HotMap<K, V> map = new HotMap<>();
        if (n == 0) {
            return map;
        }
        K k0 = Objects.requireNonNull(keys[0], "HotMap does not support null keys");
        KeyEncoder<K> enc = map.ensureEncoder(k0);
        if (n == 1) {
            map.root = k0;
            map.singleValue = values[0];
            map.size = 1;
            return map;
        }
        // Primitive index quicksort/insertion-sort (zero Integer[] boxing!)
        int[] order = new int[n];
        boolean fastAsciiStrings = (enc == KeyEncoder.STRING);
        for (int i = 0; i < n; i++) {
            K k = Objects.requireNonNull(keys[i], "HotMap does not support null keys");
            order[i] = i;
            if (fastAsciiStrings && !enc.isFastKey(k)) {
                fastAsciiStrings = false;
            }
        }
        if (fastAsciiStrings) {
            sortStringIndices(order, 0, n - 1, (Object[]) keys);
        } else {
            sortIndices(order, 0, n - 1, keys, enc);
        }

        Object[] sk = new Object[n];
        Object[] sv = new Object[n];
        int[] lcp = new int[n - 1];
        int unique = 0;
        for (int i = 0; i < n; i++) {
            int idx = order[i];
            K k = keys[idx];
            V v = values[idx];
            if (unique == 0) {
                sk[0] = k;
                sv[0] = v;
                unique = 1;
            } else {
                int d = enc.firstDiffBit((K) sk[unique - 1], k);
                if (d < 0) {
                    // Duplicate key: keep larger original index (Map.put semantics)
                    sk[unique - 1] = k;
                    sv[unique - 1] = v;
                } else {
                    lcp[unique - 1] = d;
                    sk[unique] = k;
                    sv[unique] = v;
                    unique++;
                }
            }
        }
        return finishBulkBuild(map, sk, sv, lcp, unique);
    }

    /** Fast AVX2-intrinsic {@link String#compareTo} index sort when all keys are fast ASCII. */
    private static void sortStringIndices(int[] order, int lo, int hi, Object[] keys) {
        while (hi - lo > 16) {
            int mid = (lo + hi) >>> 1;
            if (compareStrIdx(order[mid], order[lo], keys) < 0) {
                int t = order[lo]; order[lo] = order[mid]; order[mid] = t;
            }
            if (compareStrIdx(order[hi], order[lo], keys) < 0) {
                int t = order[lo]; order[lo] = order[hi]; order[hi] = t;
            }
            if (compareStrIdx(order[hi], order[mid], keys) < 0) {
                int t = order[mid]; order[mid] = order[hi]; order[hi] = t;
            }
            int pivot = order[mid];
            int i = lo, j = hi;
            while (i <= j) {
                while (compareStrIdx(order[i], pivot, keys) < 0) i++;
                while (compareStrIdx(order[j], pivot, keys) > 0) j--;
                if (i <= j) {
                    int t = order[i]; order[i] = order[j]; order[j] = t;
                    i++;
                    j--;
                }
            }
            if (j - lo < hi - i) {
                if (lo < j) sortStringIndices(order, lo, j, keys);
                lo = i;
            } else {
                if (i < hi) sortStringIndices(order, i, hi, keys);
                hi = j;
            }
        }
        for (int i = lo + 1; i <= hi; i++) {
            int cur = order[i];
            int j = i - 1;
            while (j >= lo && compareStrIdx(order[j], cur, keys) > 0) {
                order[j + 1] = order[j];
                j--;
            }
            order[j + 1] = cur;
        }
    }

    private static int compareStrIdx(int a, int b, Object[] keys) {
        int c = ((String) keys[a]).compareTo((String) keys[b]);
        return c != 0 ? c : Integer.compare(a, b);
    }

    /** Stable-tie-broken 3-way/quicksort on index array (ties broken by original index to preserve last duplicate). */
    private static <K> void sortIndices(int[] order, int lo, int hi, K[] keys, KeyEncoder<K> enc) {
        while (hi - lo > 16) {
            int mid = (lo + hi) >>> 1;
            // Median-of-three pivot
            if (compareIdx(order[mid], order[lo], keys, enc) < 0) {
                int t = order[lo]; order[lo] = order[mid]; order[mid] = t;
            }
            if (compareIdx(order[hi], order[lo], keys, enc) < 0) {
                int t = order[lo]; order[lo] = order[hi]; order[hi] = t;
            }
            if (compareIdx(order[hi], order[mid], keys, enc) < 0) {
                int t = order[mid]; order[mid] = order[hi]; order[hi] = t;
            }
            int pivot = order[mid];
            int i = lo, j = hi;
            while (i <= j) {
                while (compareIdx(order[i], pivot, keys, enc) < 0) i++;
                while (compareIdx(order[j], pivot, keys, enc) > 0) j--;
                if (i <= j) {
                    int t = order[i]; order[i] = order[j]; order[j] = t;
                    i++;
                    j--;
                }
            }
            if (j - lo < hi - i) {
                if (lo < j) sortIndices(order, lo, j, keys, enc);
                lo = i;
            } else {
                if (i < hi) sortIndices(order, i, hi, keys, enc);
                hi = j;
            }
        }
        for (int i = lo + 1; i <= hi; i++) {
            int cur = order[i];
            int j = i - 1;
            while (j >= lo && compareIdx(order[j], cur, keys, enc) > 0) {
                order[j + 1] = order[j];
                j--;
            }
            order[j + 1] = cur;
        }
    }

    private static <K> int compareIdx(int a, int b, K[] keys, KeyEncoder<K> enc) {
        int c = enc.compare(keys[a], keys[b]);
        return c != 0 ? c : Integer.compare(a, b);
    }

    /**
     * Bulk-constructs a height-optimal, exact-sized {@code HotMap} from an entry array.
     */
    @SuppressWarnings("unchecked")
    public static <K, V> HotMap<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
        int n = entries.length;
        HotMap<K, V> map = new HotMap<>();
        if (n == 0) {
            return map;
        }
        K k0 = Objects.requireNonNull(entries[0].getKey(), "HotMap does not support null keys");
        KeyEncoder<K> enc = map.ensureEncoder(k0);
        if (n == 1) {
            map.root = k0;
            map.singleValue = entries[0].getValue();
            map.size = 1;
            return map;
        }
        Map.Entry<K, V>[] sorted = entries.clone();
        boolean fastAsciiStrings = (enc == KeyEncoder.STRING);
        for (int i = 0; i < n; i++) {
            K k = Objects.requireNonNull(sorted[i].getKey(), "HotMap does not support null keys");
            if (fastAsciiStrings && !enc.isFastKey(k)) {
                fastAsciiStrings = false;
            }
        }
        if (fastAsciiStrings) {
            java.util.Arrays.sort(sorted, (a, b) -> ((String) a.getKey()).compareTo((String) b.getKey()));
        } else {
            java.util.Arrays.sort(sorted, (a, b) -> enc.compare(a.getKey(), b.getKey()));
        }

        Object[] sk = new Object[n];
        Object[] sv = new Object[n];
        int[] lcp = new int[n - 1];
        int unique = 0;
        for (int i = 0; i < n; i++) {
            K k = sorted[i].getKey();
            V v = sorted[i].getValue();
            if (unique == 0) {
                sk[0] = k;
                sv[0] = v;
                unique = 1;
            } else {
                int d = enc.firstDiffBit((K) sk[unique - 1], k);
                if (d < 0) {
                    sk[unique - 1] = k;
                    sv[unique - 1] = v;
                } else {
                    lcp[unique - 1] = d;
                    sk[unique] = k;
                    sv[unique] = v;
                    unique++;
                }
            }
        }
        return finishBulkBuild(map, sk, sv, lcp, unique);
    }

    private static <K, V> HotMap<K, V> finishBulkBuild(
            HotMap<K, V> map, Object[] sk, Object[] sv, int[] lcp, int unique) {
        if (unique == 1) {
            map.root = sk[0];
            map.singleValue = sv[0];
            map.size = 1;
            return map;
        }
        int m = unique - 1; // number of internal BiNodes
        int[] left = new int[m];
        int[] right = new int[m];
        int[] stack = new int[m];
        int top = 0;
        for (int i = 0; i < m; i++) {
            int curBit = lcp[i];
            int lastPopped = -1;
            while (top > 0 && lcp[stack[top - 1]] > curBit) {
                lastPopped = stack[--top];
            }
            left[i] = (lastPopped >= 0) ? ~lastPopped : i;
            right[i] = i + 1;
            if (top > 0) {
                right[stack[top - 1]] = ~i;
            }
            stack[top++] = i;
        }
        int rootBi = ~stack[0];

        // Compute subtree leaf counts in post-order (iterative stack, zero recursion overflow)
        int[] subLeaves = new int[m];
        int[] postStack = new int[m];
        int[] postOrder = new int[m];
        int pTop = 0;
        int outPos = 0;
        postStack[pTop++] = ~rootBi;
        while (pTop > 0) {
            int u = postStack[--pTop];
            postOrder[outPos++] = u;
            if (left[u] < 0) {
                postStack[pTop++] = ~left[u];
            }
            if (right[u] < 0) {
                postStack[pTop++] = ~right[u];
            }
        }
        for (int i = outPos - 1; i >= 0; i--) {
            int u = postOrder[i];
            int lc = (left[u] < 0) ? subLeaves[~left[u]] : 1;
            int rc = (right[u] < 0) ? subLeaves[~right[u]] : 1;
            subLeaves[u] = lc + rc;
        }

        // Scratch buffers reused across recursive compound-node packing
        int[] discScratch = new int[HotNode.MAX_FANOUT];
        int[] spkScratch = new int[HotNode.MAX_FANOUT];
        map.root = packBiNode(rootBi, sk, sv, lcp, left, right, subLeaves, discScratch, spkScratch);
        map.size = unique;
        return map;
    }

    /**
     * Greedily packs a Patricia BiNode subtree rooted at {@code rootId} ({@code < 0}) into a
     * height-optimal {@link HotNode} of fanout up to {@link HotNode#MAX_FANOUT}.
     */
    private static HotNode packBiNode(
            int rootId, Object[] sk, Object[] sv,
            int[] lcp, int[] left, int[] right, int[] subLeaves,
            int[] discScratch, int[] spkScratch) {
        // Frontier of slots in left-to-right order (each slot is leaf >= 0 or BiNode < 0)
        int[] frontier = new int[HotNode.MAX_FANOUT];
        int fCount = 1;
        frontier[0] = rootId;

        // Track internal BiNode cut-tree (up to 31 internal nodes)
        int[] cutBit = new int[HotNode.MAX_FANOUT - 1];
        int[] cutLeft = new int[HotNode.MAX_FANOUT - 1];
        int[] cutRight = new int[HotNode.MAX_FANOUT - 1];
        int cutNodes = 0;

        // Map each frontier position to its parent cut-tree slot (encoded as (nodeIdx << 1) | side)
        int[] fParent = new int[HotNode.MAX_FANOUT];
        fParent[0] = -1;

        if (subLeaves[~rootId] <= HotNode.MAX_FANOUT) {
            // Entire subtree fits in a single compound node: expand all BiNodes to leaves
            while (true) {
                int target = -1;
                for (int i = 0; i < fCount; i++) {
                    if (frontier[i] < 0) {
                        target = i;
                        break;
                    }
                }
                if (target < 0) {
                    break;
                }
                fCount = expandFrontierSlot(
                        target, fCount, frontier, fParent, cutBit, cutLeft, cutRight, cutNodes++, lcp, left, right);
            }
        } else {
            // Phase A: expand only subtrees exceeding MAX_FANOUT (never needlessly split leaf-sized subtrees!)
            while (fCount < HotNode.MAX_FANOUT) {
                int bestPos = -1;
                int bestSize = HotNode.MAX_FANOUT;
                for (int i = 0; i < fCount; i++) {
                    int id = frontier[i];
                    if (id < 0) {
                        int sz = subLeaves[~id];
                        if (sz > bestSize) {
                            bestSize = sz;
                            bestPos = i;
                        }
                    }
                }
                if (bestPos < 0) {
                    break;
                }
                fCount = expandFrontierSlot(
                        bestPos, fCount, frontier, fParent, cutBit, cutLeft, cutRight, cutNodes++, lcp, left, right);
            }

            // Phase B: absorb any small BiNode subtrees whose entire leaf set fits within remaining fanout budget
            while (fCount < HotNode.MAX_FANOUT) {
                int budget = HotNode.MAX_FANOUT - fCount;
                int bestPos = -1;
                int bestSize = Integer.MAX_VALUE;
                for (int i = 0; i < fCount; i++) {
                    int id = frontier[i];
                    if (id < 0) {
                        int sz = subLeaves[~id];
                        if (sz - 1 <= budget && sz < bestSize) {
                            bestSize = sz;
                            bestPos = i;
                        }
                    }
                }
                if (bestPos < 0) {
                    break;
                }
                // Expand this entire BiNode subtree completely into the frontier
                int leavesToAbsorb = subLeaves[~frontier[bestPos]];
                int endPos = bestPos + leavesToAbsorb;
                while (bestPos < endPos) {
                    if (frontier[bestPos] < 0) {
                        fCount = expandFrontierSlot(
                                bestPos, fCount, frontier, fParent, cutBit, cutLeft, cutRight, cutNodes++, lcp, left, right);
                    } else {
                        bestPos++;
                    }
                }
            }
        }

        // Build flat entries array (recursively packing any remaining BiNode frontier slots)
        Object[] entries = new Object[fCount << 1];
        for (int i = 0; i < fCount; i++) {
            int id = frontier[i];
            if (id >= 0) {
                entries[i << 1] = sk[id];
                entries[(i << 1) + 1] = sv[id];
            } else {
                entries[i << 1] = null;
                entries[(i << 1) + 1] = packBiNode(id, sk, sv, lcp, left, right, subLeaves, discScratch, spkScratch);
            }
        }

        // Fast path: direct-shift SingleMaskNode with ZERO Integer.expand and ZERO sorting!
        int minBit = cutBit[0];
        int maxBit = minBit;
        for (int i = 1; i < cutNodes; i++) {
            int b = cutBit[i];
            if (b < minBit) minBit = b;
            if (b > maxBit) maxBit = b;
        }
        int minByte = minBit >>> 3;
        int maxByte = maxBit >>> 3;
        int span = maxBit - minBit + 1;
        if (maxByte - minByte < 8 && minByte < (1 << 17) && span <= 31) {
            int baseBit = minByte << 3;
            long wordMask = 0L;
            for (int i = 0; i < cutNodes; i++) {
                wordMask |= 1L << (63 - (cutBit[i] - baseBit));
            }
            int tz = Long.numberOfTrailingZeros(wordMask);
            int spkW = HotNode.spkWidthForBits(span);
            long[] packed = new long[HotNode.spkWordsForCapacity(fCount, spkW)];
            compileCutSpksDirect(0, 0, cutBit, cutLeft, cutRight, baseBit, tz, packed, spkW, 0);
            int meta = fCount | (spkW << 6) | (tz << 8) | HotNode.DIRECT_SHIFT_BIT | (minByte << 15);
            return new HotNode.SingleMaskNode(meta, wordMask, packed, entries);
        }

        // General fallback (span > 31 or MultiMask): sort unique discBits and use HotNode.create
        System.arraycopy(cutBit, 0, discScratch, 0, cutNodes);
        java.util.Arrays.sort(discScratch, 0, cutNodes);
        int discCount = 0;
        for (int i = 0; i < cutNodes; i++) {
            if (discCount == 0 || discScratch[i] != discScratch[discCount - 1]) {
                discScratch[discCount++] = discScratch[i];
            }
        }
        int[] discBits = java.util.Arrays.copyOf(discScratch, discCount);
        int[] rawSpks = new int[fCount];
        int[] slotCursor = {0};
        compileCutSpks(0, 0, cutBit, cutLeft, cutRight, discBits, discCount, rawSpks, slotCursor);
        return HotNode.create(discBits, discCount, rawSpks, entries, fCount);
    }

    private static int compileCutSpksDirect(
            int cutIdx, int prefixSpk,
            int[] cutBit, int[] cutLeft, int[] cutRight,
            int baseBit, int tz,
            long[] packed, int spkW, int cursor) {
        int bitMask = 1 << ((63 - (cutBit[cutIdx] - baseBit)) - tz);
        int l = cutLeft[cutIdx];
        if (l >= 0) {
            cursor = compileCutSpksDirect(l, prefixSpk, cutBit, cutLeft, cutRight, baseBit, tz, packed, spkW, cursor);
        } else {
            HotNode.writePackedSpk(packed, spkW, cursor++, prefixSpk);
        }
        int r = cutRight[cutIdx];
        if (r >= 0) {
            cursor = compileCutSpksDirect(r, prefixSpk | bitMask, cutBit, cutLeft, cutRight, baseBit, tz, packed, spkW, cursor);
        } else {
            HotNode.writePackedSpk(packed, spkW, cursor++, prefixSpk | bitMask);
        }
        return cursor;
    }

    private static int expandFrontierSlot(
            int pos, int fCount, int[] frontier, int[] fParent,
            int[] cutBit, int[] cutLeft, int[] cutRight, int cIdx,
            int[] lcp, int[] left, int[] right) {
        int u = ~frontier[pos];
        cutBit[cIdx] = lcp[u];
        cutLeft[cIdx] = -1;
        cutRight[cIdx] = -1;

        int p = fParent[pos];
        if (p >= 0) {
            if ((p & 1) == 0) {
                cutLeft[p >>> 1] = cIdx;
            } else {
                cutRight[p >>> 1] = cIdx;
            }
        }
        System.arraycopy(frontier, pos + 1, frontier, pos + 2, fCount - pos - 1);
        System.arraycopy(fParent, pos + 1, fParent, pos + 2, fCount - pos - 1);
        frontier[pos] = left[u];
        fParent[pos] = cIdx << 1;
        frontier[pos + 1] = right[u];
        fParent[pos + 1] = (cIdx << 1) | 1;
        return fCount + 1;
    }

    private static void compileCutSpks(
            int cutIdx, int prefixSpk,
            int[] cutBit, int[] cutLeft, int[] cutRight,
            int[] discBits, int discCount,
            int[] rawSpks, int[] cursor) {
        int b = cutBit[cutIdx];
        int pos = 0;
        while (discBits[pos] < b) {
            pos++;
        }
        int bitMask = 1 << (discCount - 1 - pos);

        int l = cutLeft[cutIdx];
        if (l >= 0) {
            compileCutSpks(l, prefixSpk, cutBit, cutLeft, cutRight, discBits, discCount, rawSpks, cursor);
        } else {
            rawSpks[cursor[0]++] = prefixSpk;
        }
        int r = cutRight[cutIdx];
        if (r >= 0) {
            compileCutSpks(r, prefixSpk | bitMask, cutBit, cutLeft, cutRight, discBits, discCount, rawSpks, cursor);
        } else {
            rawSpks[cursor[0]++] = prefixSpk | bitMask;
        }
    }

    @Override
    public int size() {
        return size;
    }

    @Override
    public boolean isEmpty() {
        return size == 0;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V get(Object key) {
        if (key == null || size == 0) {
            return null;
        }
        if (size == 1) {
            return root.equals(key) ? (V) singleValue : null;
        }
        KeyEncoder<K> enc = this.encoder;
        K k = (K) key;
        HotNode node = (HotNode) root;
        if (!enc.isFastKey(k)) {
            return getSlow(node, k, enc);
        }
        while (true) {
            int dense = node.extractDenseFast(k, enc);
            int idx = node.searchSpk(dense);
            Object[] entries = node.entries;
            Object slotKey = entries[idx << 1];
            if (slotKey != null) {
                return slotKey.equals(key) ? (V) entries[(idx << 1) + 1] : null;
            }
            node = (HotNode) entries[(idx << 1) + 1];
        }
    }

    @SuppressWarnings("unchecked")
    private V getSlow(HotNode node, K k, KeyEncoder<K> enc) {
        while (true) {
            int dense = node.extractDense(k, enc);
            int idx = node.searchSpk(dense);
            Object[] entries = node.entries;
            Object slotKey = entries[idx << 1];
            if (slotKey != null) {
                return slotKey.equals(k) ? (V) entries[(idx << 1) + 1] : null;
            }
            node = (HotNode) entries[(idx << 1) + 1];
        }
    }

    @Override
    @SuppressWarnings("unchecked")
    public boolean containsKey(Object key) {
        if (key == null || size == 0) {
            return false;
        }
        if (size == 1) {
            return root.equals(key);
        }
        KeyEncoder<K> enc = this.encoder;
        K k = (K) key;
        HotNode node = (HotNode) root;
        if (!enc.isFastKey(k)) {
            return containsKeySlow(node, k, enc);
        }
        while (true) {
            int dense = node.extractDenseFast(k, enc);
            int idx = node.searchSpk(dense);
            Object[] entries = node.entries;
            Object slotKey = entries[idx << 1];
            if (slotKey != null) {
                return slotKey.equals(key);
            }
            node = (HotNode) entries[(idx << 1) + 1];
        }
    }

    private boolean containsKeySlow(HotNode node, K k, KeyEncoder<K> enc) {
        while (true) {
            int dense = node.extractDense(k, enc);
            int idx = node.searchSpk(dense);
            Object[] entries = node.entries;
            Object slotKey = entries[idx << 1];
            if (slotKey != null) {
                return slotKey.equals(k);
            }
            node = (HotNode) entries[(idx << 1) + 1];
        }
    }

    @Override
    @SuppressWarnings("unchecked")
    public V put(K key, V value) {
        Objects.requireNonNull(key, "HotMap does not support null keys");
        KeyEncoder<K> enc = ensureEncoder(key);

        if (size == 0) {
            this.root = key;
            this.singleValue = value;
            this.size = 1;
            return null;
        }
        if (size == 1) {
            K existingKey = (K) root;
            int mBit = enc.firstDiffBit(existingKey, key);
            if (mBit < 0) {
                V old = (V) singleValue;
                this.root = key;
                this.singleValue = value;
                return old;
            }
            boolean newBit = enc.bitAt(key, mBit);
            this.root = newBit
                    ? HotNode.createTwoEntry(mBit, existingKey, singleValue, key, value)
                    : HotNode.createTwoEntry(mBit, key, value, existingKey, singleValue);
            this.singleValue = null;
            this.size = 2;
            return null;
        }

        // Phase 1: descend to candidate leaf (tracking parent for single-pass fast insert)
        HotNode rootNode = (HotNode) root;
        HotNode cur = rootNode;
        HotNode parent = null;
        int parentIdx = 0;
        int leafIdx;
        K existingKey;
        boolean fast = enc.isFastKey(key);
        while (true) {
            int dense = fast ? cur.extractDenseFast(key, enc) : cur.extractDense(key, enc);
            int idx = cur.searchSpk(dense);
            Object slotKey = cur.entries[idx << 1];
            if (slotKey != null) {
                existingKey = (K) slotKey;
                leafIdx = idx;
                break;
            }
            parent = cur;
            parentIdx = idx;
            cur = (HotNode) cur.entries[(idx << 1) + 1];
        }

        // Phase 2: exact key match -> in-place update (zero allocation!)
        int mBit = enc.firstDiffBit(existingKey, key);
        if (mBit < 0) {
            int valSlot = (leafIdx << 1) + 1;
            V old = (V) cur.entries[valSlot];
            cur.entries[leafIdx << 1] = key;
            cur.entries[valSlot] = value;
            return old;
        }

        // Phase 3: fast-path absorb directly into leaf's compound node (avoids second top-down descent!)
        if (cur.count() < HotNode.MAX_FANOUT && mBit >= cur.minDiscBit()) {
            HotNode updatedCur = (HotNode) cur.insertAt(mBit, key, value, enc, fast);
            if (updatedCur != cur) {
                if (parent == null) {
                    this.root = updatedCur;
                } else {
                    parent.entries[(parentIdx << 1) + 1] = updatedCur;
                }
            }
            this.size++;
            return null;
        }

        // General path: split or insert strictly above cur.minDiscBit()
        Object res = rootNode.insertAt(mBit, key, value, enc, fast);
        if (res instanceof HotNode updatedRoot) {
            this.root = updatedRoot;
        } else {
            this.root = HotNode.combineRootSplit((HotNode.SplitResult) res);
        }
        this.size++;
        return null;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V remove(Object key) {
        if (key == null || size == 0) {
            return null;
        }
        if (size == 1) {
            if (root.equals(key)) {
                V old = (V) singleValue;
                this.root = null;
                this.singleValue = null;
                this.size = 0;
                return old;
            }
            return null;
        }

        this.removedTmp = NOT_FOUND;
        HotNode rootNode = (HotNode) root;
        K k = (K) key;
        boolean fast = encoder.isFastKey(k);
        Object res = rootNode.delete(k, encoder, this, fast);
        Object removed = this.removedTmp;
        this.removedTmp = null;
        if (removed == NOT_FOUND) {
            return null;
        }
        this.size--;
        if (res instanceof HotNode.CollapsedLeaf leaf) {
            this.root = leaf.key;
            this.singleValue = leaf.val;
        } else {
            this.root = res;
        }
        return (V) removed;
    }

    @Override
    public void clear() {
        this.root = null;
        this.singleValue = null;
        this.size = 0;
    }

    @Override
    @SuppressWarnings("unchecked")
    public void forEach(BiConsumer<? super K, ? super V> action) {
        Objects.requireNonNull(action);
        if (size == 0) {
            return;
        }
        if (size == 1) {
            action.accept((K) root, (V) singleValue);
            return;
        }
        // Unrolled 4-level traversal covers up to ~200k+ entries without recursion,
        // enabling C2 escape analysis to eliminate capturing-lambda allocation (0 B/op).
        HotNode n0 = (HotNode) root;
        Object[] e0 = n0.entries;
        int l0 = n0.count() << 1;
        for (int i0 = 0; i0 < l0; i0 += 2) {
            Object k0 = e0[i0];
            Object v0 = e0[i0 + 1];
            if (k0 != null) {
                action.accept((K) k0, (V) v0);
            } else {
                HotNode n1 = (HotNode) v0;
                Object[] e1 = n1.entries;
                int l1 = n1.count() << 1;
                for (int i1 = 0; i1 < l1; i1 += 2) {
                    Object k1 = e1[i1];
                    Object v1 = e1[i1 + 1];
                    if (k1 != null) {
                        action.accept((K) k1, (V) v1);
                    } else {
                        HotNode n2 = (HotNode) v1;
                        Object[] e2 = n2.entries;
                        int l2 = n2.count() << 1;
                        for (int i2 = 0; i2 < l2; i2 += 2) {
                            Object k2 = e2[i2];
                            Object v2 = e2[i2 + 1];
                            if (k2 != null) {
                                action.accept((K) k2, (V) v2);
                            } else {
                                HotNode n3 = (HotNode) v2;
                                Object[] e3 = n3.entries;
                                int l3 = n3.count() << 1;
                                for (int i3 = 0; i3 < l3; i3 += 2) {
                                    Object k3 = e3[i3];
                                    Object v3 = e3[i3 + 1];
                                    if (k3 != null) {
                                        action.accept((K) k3, (V) v3);
                                    } else {
                                        forEachNode((HotNode) v3, action);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    @SuppressWarnings("unchecked")
    private static <K, V> void forEachNode(HotNode node, BiConsumer<? super K, ? super V> action) {
        Object[] entries = node.entries;
        int len = node.count() << 1;
        for (int i = 0; i < len; i += 2) {
            Object k = entries[i];
            Object v = entries[i + 1];
            if (k != null) {
                action.accept((K) k, (V) v);
            } else {
                forEachNode((HotNode) v, action);
            }
        }
    }

    /** Returns the height of the trie in compound-node levels (0 for size &le; 1). */
    public int height() {
        if (size <= 1) {
            return 0;
        }
        return nodeHeight((HotNode) root);
    }

    private static int nodeHeight(HotNode node) {
        int maxChild = 0;
        Object[] entries = node.entries;
        int len = node.count() << 1;
        for (int i = 0; i < len; i += 2) {
            if (entries[i] == null) {
                int ch = nodeHeight((HotNode) entries[i + 1]);
                if (ch > maxChild) {
                    maxChild = ch;
                }
            }
        }
        return 1 + maxChild;
    }

    @Override
    public Set<Entry<K, V>> entrySet() {
        return new EntrySet();
    }

    @SuppressWarnings("unchecked")
    private KeyEncoder<K> ensureEncoder(K key) {
        KeyEncoder<K> enc = this.encoder;
        if (enc != null) {
            return enc;
        }
        if (key instanceof String) {
            enc = (KeyEncoder<K>) KeyEncoder.STRING;
        } else if (key instanceof Integer) {
            enc = (KeyEncoder<K>) KeyEncoder.INTEGER;
        } else if (key instanceof Long) {
            enc = (KeyEncoder<K>) KeyEncoder.LONG;
        } else {
            throw new IllegalArgumentException(
                    "No default KeyEncoder for " + key.getClass().getName() + "; pass a KeyEncoder<K> to HotMap");
        }
        this.encoder = enc;
        return enc;
    }

    private final class EntrySet extends AbstractSet<Entry<K, V>> {
        @Override
        public int size() {
            return size;
        }

        @Override
        public void clear() {
            HotMap.this.clear();
        }

        @Override
        public Iterator<Entry<K, V>> iterator() {
            return new EntryIterator();
        }
    }

    /**
     * Explicit-stack in-order iterator over leaf entries (depth &le; 32 even for billions of keys).
     */
    private final class EntryIterator implements Iterator<Entry<K, V>> {
        private HotNode[] nodeStack;
        private int[] indexStack;
        private int depth;
        private boolean singlePending;

        EntryIterator() {
            if (size == 0) {
                this.depth = 0;
                this.singlePending = false;
            } else if (size == 1) {
                this.depth = 0;
                this.singlePending = true;
            } else {
                this.nodeStack = new HotNode[8];
                this.indexStack = new int[8];
                this.nodeStack[0] = (HotNode) root;
                this.indexStack[0] = 0;
                this.depth = 1;
                advanceToNextLeaf();
            }
        }

        private void advanceToNextLeaf() {
            while (depth > 0) {
                int top = depth - 1;
                HotNode cur = nodeStack[top];
                int idx = indexStack[top];
                int len = cur.count() << 1;
                if (idx >= len) {
                    depth--;
                    continue;
                }
                Object[] entries = cur.entries;
                if (entries[idx] != null) {
                    return; // Positioned at leaf (entries[idx], entries[idx + 1])
                }
                // Descend into child HotNode
                indexStack[top] = idx + 2;
                HotNode child = (HotNode) entries[idx + 1];
                if (depth == nodeStack.length) {
                    nodeStack = java.util.Arrays.copyOf(nodeStack, depth << 1);
                    indexStack = java.util.Arrays.copyOf(indexStack, depth << 1);
                }
                nodeStack[depth] = child;
                indexStack[depth] = 0;
                depth++;
            }
        }

        @Override
        public boolean hasNext() {
            return singlePending || depth > 0;
        }

        @Override
        @SuppressWarnings("unchecked")
        public Entry<K, V> next() {
            if (singlePending) {
                singlePending = false;
                return new SimpleEntry<>((K) root, (V) singleValue);
            }
            if (depth == 0) {
                throw new NoSuchElementException();
            }
            int top = depth - 1;
            HotNode cur = nodeStack[top];
            int idx = indexStack[top];
            K k = (K) cur.entries[idx];
            V v = (V) cur.entries[idx + 1];
            indexStack[top] = idx + 2;
            advanceToNextLeaf();
            return new SimpleEntry<>(k, v);
        }
    }
}

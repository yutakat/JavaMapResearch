package io.github.maps.impl.wormhole;

import io.github.maps.impl.art.StringArenaArtMap;
import io.github.maps.impl.hope.HopeEncoder;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.util.AbstractMap;
import java.util.AbstractSet;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.Set;
import java.util.function.BiConsumer;

/**
 * **Mutable, String-Absorbing, Per-Leaf LCP + Suffix-HOPE ART-backed Wormhole**
 * ({@code StringArtWormholeMap<V>}), backed by the Lean 4 formal proofs in
 * {@code formal/artwormhole/} ({@code AnchorArt.lean}, {@code LeafPartition.lean},
 * {@code LexOrder.lean}, {@code SuffixLeaf.lean}) and {@code formal/hybridart/HybridArt/PrefixLeaf.lean}.
 *
 * <p>Architecture highlights:
 * <ul>
 *   <li><b>Zero retained {@code String} key objects</b>: every 64-entry doubly-linked leaf stores
 *       ONE shared LCP {@code byte[] prefix} plus a compact packed {@code byte[] sufArena} storing
 *       only post-LCP suffixes — either {@link SuffixMode#RAW} or strictly order-preserving
 *       Suffix-HOPE ({@link SuffixMode#SUFFIX_HOPE_SC}, {@link SuffixMode#SUFFIX_HOPE_ALM},
 *       {@link SuffixMode#SUFFIX_OPT_HOPE}, {@link SuffixMode#SUFFIX_ONPAIR16_HOPE}).</li>
 *   <li><b>8-way SWAR 1-byte leaf fingerprints ({@code byte[64] tags})</b>: rejects mutated-tail
 *       late misses ({@code getMissLate}) inside the leaf in 8 SWAR loads with zero suffix decoding
 *       and {@code 0 B/op} allocation (proved in {@code ArtWormhole.swarSlotLookup_eq_fullSlotLookup}).</li>
 *   <li><b>Path-compressed Anchor ART</b> over only {@code ~N/56} leaf anchors (zero-backtracking
 *       {@code floorLeafAscii} in {@code 0 B/op}).</li>
 *   <li><b>Direct conversion from {@link StringArenaArtMap}</b> ({@link #fromStringArenaArt}):
 *       reuses the ART's compressed prefix branch depths to align leaf boundaries with natural ART
 *       subtrees, extracts the exact post-LCP suffix dictionary with zero sorting and zero
 *       {@code String} allocations, and returns a <b>100% mutable</b> map (universal-ASCII safe).</li>
 * </ul>
 */
public final class StringArtWormholeMap<V> extends AbstractMap<String, V> {

    public enum SuffixMode {
        RAW,
        SUFFIX_HOPE_SC,
        SUFFIX_HOPE_ALM,
        SUFFIX_OPT_HOPE,
        SUFFIX_ONPAIR16_HOPE
    }

    static final int MAX_LEAF_SIZE = 64;
    static final int BULK_LEAF_TARGET = 56;  // Leaves 8 free slots for immediate zero-split mutable puts
    static final int FOLD_MIN_FLUSH = 32;    // Minimum entries before flushing on an ART prefix drop
    static final int MERGE_THRESHOLD = 28;

    private static final int LEN_BITS = 12;
    private static final int LEN_MASK = (1 << LEN_BITS) - 1; // max 4095 B per suffix in packed int
    private static final int MAX_OFF = (1 << (31 - LEN_BITS)) - 1;

    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);
    private static final long SWAR_ONES = 0x0101_0101_0101_0101L;
    private static final long SWAR_HIGH = 0x8080_8080_8080_8080L;
    private static final byte[] EMPTY_BYTES = new byte[0];

    /** Compact mutable 64-entry prefix-compressed, SWAR-fingerprinted leaf. */
    private static final class Leaf {
        int id;
        int prev = -1;
        int next = -1;
        int count;
        int anchorOff;
        int anchorLen;
        byte[] prefix;
        final byte[] tags = new byte[MAX_LEAF_SIZE]; // 1..127 (0 = empty slot)
        int[] sufOffLen;    // (off << 12) | len
        Object[] vals;
        byte[] sufArena;
        int sufPos;
        int deadBytes;

        Leaf(int id, int initCap, int initArenaCap, byte[] prefix) {
            this.id = id;
            this.prefix = prefix;
            int cap = Math.max(4, Math.min(MAX_LEAF_SIZE, initCap));
            this.sufOffLen = new int[cap];
            this.vals = new Object[cap];
            this.sufArena = new byte[Math.max(16, initArenaCap)];
        }

        void ensureSlotCapacity(int needed) {
            if (needed <= sufOffLen.length) return;
            int newCap = Math.min(MAX_LEAF_SIZE, Math.max(needed, sufOffLen.length << 1));
            sufOffLen = Arrays.copyOf(sufOffLen, newCap);
            vals = Arrays.copyOf(vals, newCap);
        }

        int appendSuffix(byte[] src, int off, int len) {
            if (len > LEN_MASK) {
                throw new IllegalArgumentException("Suffix length exceeds 4095 bytes: " + len);
            }
            if (sufPos + len > sufArena.length) {
                if (deadBytes > (sufPos >>> 2)) {
                    compactArena(len);
                } else {
                    int newCap = Math.max(sufPos + len, sufArena.length << 1);
                    if (newCap > MAX_OFF) newCap = Math.min(MAX_OFF, sufPos + len + 64);
                    sufArena = Arrays.copyOf(sufArena, newCap);
                }
            }
            int dstOff = sufPos;
            if (len > 0) {
                System.arraycopy(src, off, sufArena, dstOff, len);
                sufPos += len;
            }
            return (dstOff << LEN_BITS) | len;
        }

        void compactArena(int extraSlack) {
            int live = 0;
            for (int i = 0; i < count; i++) {
                live += sufOffLen[i] & LEN_MASK;
            }
            byte[] nextArena = new byte[Math.max(16, live + extraSlack + 16)];
            int pos = 0;
            for (int i = 0; i < count; i++) {
                int ol = sufOffLen[i];
                int off = ol >>> LEN_BITS;
                int len = ol & LEN_MASK;
                if (len > 0) {
                    System.arraycopy(sufArena, off, nextArena, pos, len);
                }
                sufOffLen[i] = (pos << LEN_BITS) | len;
                pos += len;
            }
            this.sufArena = nextArena;
            this.sufPos = pos;
            this.deadBytes = 0;
        }

        void trimExact() {
            if (sufPos < sufArena.length) {
                sufArena = Arrays.copyOf(sufArena, sufPos);
            }
            if (count < sufOffLen.length) {
                sufOffLen = Arrays.copyOf(sufOffLen, count);
                vals = Arrays.copyOf(vals, count);
            }
            deadBytes = 0;
        }
    }

    private SuffixMode suffixMode;
    private HopeEncoder hopeEncoder; // null in RAW mode
    private boolean allFastAscii = true;
    private int size;
    private int leafCount;
    private int headLeafId = -1;
    private int tailLeafId = -1;

    private Leaf[] leaves;
    private int leafNext;
    private int leafFreeHead = -1;

    // Anchor ART state (exact verified algorithm from formal/artwormhole/ArtWormhole/AnchorArt.lean)
    private byte[] anchorArena;
    private int anchorPos;
    private Object artRoot;

    // Reusable scratch for mutation operations (single-threaded Map contract)
    private byte[] encodeScratch = new byte[256];
    private byte[] decodeScratch = new byte[256];

    public StringArtWormholeMap() {
        this(SuffixMode.RAW, null, true);
    }

    private StringArtWormholeMap(SuffixMode suffixMode, HopeEncoder hopeEncoder, boolean allFastAscii) {
        this.suffixMode = Objects.requireNonNull(suffixMode, "suffixMode");
        this.hopeEncoder = hopeEncoder;
        this.allFastAscii = allFastAscii;
    }

    /** Creates an empty mutable map backed by a pre-trained (universal-ASCII) Suffix-HOPE encoder. */
    public static <V> StringArtWormholeMap<V> withPretrainedEncoder(SuffixMode mode, HopeEncoder encoder) {
        Objects.requireNonNull(mode, "mode");
        if (mode != SuffixMode.RAW) {
            Objects.requireNonNull(encoder, "encoder required for non-RAW SuffixMode");
        }
        return new StringArtWormholeMap<>(mode, mode == SuffixMode.RAW ? null : encoder,
                encoder == null || encoder.isAllFastAscii());
    }

    public SuffixMode suffixMode() {
        return suffixMode;
    }

    public HopeEncoder hopeEncoder() {
        return hopeEncoder;
    }

    public int leafCount() {
        return leafCount;
    }

    /* ===================== Construction: Direct Conversion from StringArenaArtMap ===================== */

    /**
     * Converts a live {@link StringArenaArtMap} into a <b>mutable</b> {@code StringArtWormholeMap}
     * with <b>zero sorting</b> and <b>zero {@code String} allocations</b>:
     * <ol>
     *   <li>Reuses the ART's compressed prefix branch depths to align leaf boundaries with natural
     *       ART subtrees (flushing leaves when a prefix drop occurs and {@code count >= 32}).</li>
     *   <li>Extracts exact post-LCP suffix histograms and samples directly from the folded leaves
     *       to train a universal-ASCII Suffix-HOPE encoder (zero sampling bias on active bytes).</li>
     *   <li>Packs leaves to {@code ~56/64} (leaving immediate mutation headroom) and builds the
     *       compact Anchor ART.</li>
     * </ol>
     */
    public static <V> StringArtWormholeMap<V> fromStringArenaArt(StringArenaArtMap<V> art, SuffixMode mode) {
        return fromStringArenaArtInternal(art, mode, true, BULK_LEAF_TARGET);
    }

    /**
     * Same zero-sort ART conversion using fixed-size chunking instead of ART-prefix-aligned folding
     * (useful for A/B benchmarking ART-branch-aligned leaf folding vs. fixed chunking).
     */
    public static <V> StringArtWormholeMap<V> fromStringArenaArtFixedChunk(StringArenaArtMap<V> art, SuffixMode mode) {
        return fromStringArenaArtInternal(art, mode, false, BULK_LEAF_TARGET);
    }

    /**
     * Same zero-sort ART conversion packing leaves to full {@code 64/64} density (still 100% mutable;
     * first insert into a full leaf splits cleanly into two 32-entry leaves).
     */
    public static <V> StringArtWormholeMap<V> fromStringArenaArtPacked64(StringArenaArtMap<V> art, SuffixMode mode) {
        return fromStringArenaArtInternal(art, mode, true, MAX_LEAF_SIZE);
    }

    private static <V> StringArtWormholeMap<V> fromStringArenaArtInternal(
            StringArenaArtMap<V> art, SuffixMode mode, boolean prefixAlignedFold, int maxLeafTarget) {
        Objects.requireNonNull(art, "art");
        Objects.requireNonNull(mode, "mode");
        int n = art.size();
        boolean fastAscii = art.isAllFastAscii();
        if (n == 0) {
            return new StringArtWormholeMap<>(SuffixMode.RAW, null, true);
        }

        // Stream sorted raw keys + values once into flat staging buffers + record ART-aligned leaf cuts
        int[] rawOff = new int[n + 1];
        Object[] allVals = new Object[n];
        ByteArenaBuilder rawArena = new ByteArenaBuilder(Math.max(256, n * 24));
        int[] leafStarts = new int[Math.max(8, (n / 32) + 4)];
        int[] state = {0, 0, 0, Integer.MAX_VALUE}; // [entryCursor, numLeaves, curLeafCount, curLeafLcpEst]
        leafStarts[0] = 0;

        if (prefixAlignedFold) {
            int[][] lsRef = {leafStarts};
            art.forEachRawBytesWithBranchDepth((raw, rawLen, branchDepth, val) -> {
                int idx = state[0];
                int curCnt = state[2];
                int curLcp = state[3];
                // Flush leaf on natural ART prefix drop once leaf is reasonably populated
                boolean prefixDrop = curCnt >= FOLD_MIN_FLUSH && branchDepth + 4 <= curLcp;
                if (curCnt >= maxLeafTarget || prefixDrop) {
                    int nl = ++state[1];
                    if (nl + 1 >= lsRef[0].length) {
                        lsRef[0] = Arrays.copyOf(lsRef[0], lsRef[0].length << 1);
                    }
                    lsRef[0][nl] = idx;
                    curCnt = 0;
                    curLcp = rawLen;
                } else {
                    curLcp = (curCnt == 0) ? rawLen : Math.min(curLcp, branchDepth);
                }
                rawOff[idx] = rawArena.pos;
                rawArena.append(raw, 0, rawLen);
                allVals[idx] = val;
                state[0] = idx + 1;
                state[2] = curCnt + 1;
                state[3] = curLcp;
            });
            leafStarts = lsRef[0];
        } else {
            int[][] lsRef = {leafStarts};
            art.forEachRawBytes((raw, rawLen, val) -> {
                int idx = state[0];
                if (state[2] >= maxLeafTarget) {
                    int nl = ++state[1];
                    if (nl + 1 >= lsRef[0].length) {
                        lsRef[0] = Arrays.copyOf(lsRef[0], lsRef[0].length << 1);
                    }
                    lsRef[0][nl] = idx;
                    state[2] = 0;
                }
                rawOff[idx] = rawArena.pos;
                rawArena.append(raw, 0, rawLen);
                allVals[idx] = val;
                state[0] = idx + 1;
                state[2]++;
            });
            leafStarts = lsRef[0];
        }
        rawOff[n] = rawArena.pos;
        int numLeaves = state[1] + 1;
        if (numLeaves >= leafStarts.length) {
            leafStarts = Arrays.copyOf(leafStarts, numLeaves + 1);
        }
        leafStarts[numLeaves] = n;

        return buildBulkFromSortedRaw(mode, fastAscii, n, rawArena.buf, rawOff, allVals, leafStarts, numLeaves, null);
    }

    /* ===================== Construction: Pre-Sampled (Bulk & Dynamic) ===================== */

    /**
     * Builds a {@code StringArtWormholeMap} using a <b>pre-sampled</b> Suffix-HOPE dictionary
     * ({@link HopeEncoder#trainSuffixes} over up to 4,096 keys, universal-ASCII safe), then sorts
     * and bulk-packs leaves. Directly compares pre-sampled dictionaries against ART-extracted exact ones.
     */
    public static <V> StringArtWormholeMap<V> fromArraysPresampled(String[] keys, V[] values, SuffixMode mode) {
        Objects.requireNonNull(keys, "keys");
        Objects.requireNonNull(values, "values");
        Objects.requireNonNull(mode, "mode");
        if (keys.length != values.length) {
            throw new IllegalArgumentException("keys and values length mismatch");
        }
        int rawN = keys.length;
        if (rawN == 0) {
            return new StringArtWormholeMap<>(SuffixMode.RAW, null, true);
        }

        HopeEncoder preEnc = (mode == SuffixMode.RAW)
                ? null
                : HopeEncoder.trainSuffixes(keys, rawN, toHopeMode(mode), true);

        boolean fastAscii = true;
        for (int i = 0; i < rawN; i++) {
            String k = Objects.requireNonNull(keys[i], "StringArtWormholeMap does not support null keys");
            if (fastAscii && !HopeEncoder.isFastAsciiString(k)) {
                fastAscii = false;
            }
        }
        byte[][] canon = new byte[rawN][];
        int[] order = new int[rawN];
        for (int i = 0; i < rawN; i++) {
            order[i] = i;
            String s = keys[i];
            if (fastAscii) {
                int sl = s.length();
                byte[] b = new byte[sl];
                for (int j = 0; j < sl; j++) b[j] = (byte) s.charAt(j);
                canon[i] = b;
            } else {
                canon[i] = HopeEncoder.encodeCanonicalUtf8(s);
            }
        }
        int[] scratch = new int[rawN];
        mergeSort(order, scratch, 0, rawN, canon);

        int n = 0;
        for (int i = 0; i < rawN; i++) {
            int oi = order[i];
            if (n > 0 && Arrays.equals(canon[order[n - 1]], canon[oi])) {
                order[n - 1] = oi;
            } else {
                order[n++] = oi;
            }
        }
        int[] rawOff = new int[n + 1];
        Object[] allVals = new Object[n];
        ByteArenaBuilder rawArena = new ByteArenaBuilder(Math.max(256, n * 24));
        for (int i = 0; i < n; i++) {
            int oi = order[i];
            byte[] b = canon[oi];
            rawOff[i] = rawArena.pos;
            rawArena.append(b, 0, b.length);
            allVals[i] = values[oi];
        }
        rawOff[n] = rawArena.pos;

        int numLeaves = (n + BULK_LEAF_TARGET - 1) / BULK_LEAF_TARGET;
        int[] leafStarts = new int[numLeaves + 1];
        for (int l = 0; l < numLeaves; l++) {
            leafStarts[l] = l * BULK_LEAF_TARGET;
        }
        leafStarts[numLeaves] = n;
        return buildBulkFromSortedRaw(mode, fastAscii, n, rawArena.buf, rawOff, allVals, leafStarts, numLeaves, preEnc);
    }

    /**
     * Builds a {@code StringArtWormholeMap} using a <b>pre-sampled</b> universal-ASCII Suffix-HOPE
     * dictionary and inserting every key dynamically via {@link #put(String, Object)} (exercising
     * real dynamic leaf splits and {@code shrinkLeafPrefix}).
     */
    public static <V> StringArtWormholeMap<V> fromArraysDynamic(String[] keys, V[] values, SuffixMode mode) {
        Objects.requireNonNull(keys, "keys");
        Objects.requireNonNull(values, "values");
        Objects.requireNonNull(mode, "mode");
        if (keys.length != values.length) {
            throw new IllegalArgumentException("keys and values length mismatch");
        }
        int n = keys.length;
        if (n == 0) {
            return new StringArtWormholeMap<>(SuffixMode.RAW, null, true);
        }
        HopeEncoder preEnc = (mode == SuffixMode.RAW)
                ? null
                : HopeEncoder.trainSuffixes(keys, n, toHopeMode(mode), true);
        StringArtWormholeMap<V> map = withPretrainedEncoder(mode, preEnc);
        for (int i = 0; i < n; i++) {
            map.put(keys[i], values[i]);
        }
        return map;
    }

    private static <V> StringArtWormholeMap<V> buildBulkFromSortedRaw(
            SuffixMode mode, boolean fastAscii, int n,
            byte[] rawBuf, int[] rawOff, Object[] allVals,
            int[] leafStarts, int numLeaves, HopeEncoder pretrainedEncoder) {
        // Compute exact LCP for every leaf (first vs. last key in sorted order)
        int[] leafLcps = new int[numLeaves];
        for (int l = 0; l < numLeaves; l++) {
            int s = leafStarts[l];
            int e = leafStarts[l + 1];
            if (e - s <= 1) {
                leafLcps[l] = 0;
            } else {
                leafLcps[l] = lcpRaw(rawBuf, rawOff[s], rawOff[s + 1] - rawOff[s],
                        rawBuf, rawOff[e - 1], rawOff[e] - rawOff[e - 1]);
            }
        }

        // Train exact post-LCP suffix encoder if not pre-supplied
        HopeEncoder enc = pretrainedEncoder;
        if (mode != SuffixMode.RAW && enc == null) {
            enc = trainExactSuffixEncoder(mode, fastAscii, n, rawBuf, rawOff, leafStarts, leafLcps, numLeaves);
        }

        StringArtWormholeMap<V> map = new StringArtWormholeMap<>(mode, enc, fastAscii);
        map.leaves = new Leaf[Math.max(4, numLeaves)];
        map.leafNext = numLeaves;
        map.leafCount = numLeaves;
        map.size = n;
        map.headLeafId = 0;
        map.tailLeafId = numLeaves - 1;

        byte[] tmp = new byte[512];
        for (int l = 0; l < numLeaves; l++) {
            int s = leafStarts[l];
            int e = leafStarts[l + 1];
            int cnt = e - s;
            int lcp = leafLcps[l];
            byte[] prefix = (lcp == 0) ? EMPTY_BYTES : Arrays.copyOfRange(rawBuf, rawOff[s], rawOff[s] + lcp);

            int estArena = 0;
            for (int i = s; i < e; i++) {
                estArena += Math.max(2, (rawOff[i + 1] - rawOff[i] - lcp));
            }
            if (enc != null) estArena = Math.max(16, (estArena * 3) >>> 2);
            Leaf leaf = new Leaf(l, cnt, estArena, prefix);
            leaf.prev = l - 1;
            leaf.next = (l + 1 < numLeaves) ? (l + 1) : -1;
            leaf.count = cnt;

            for (int j = 0; j < cnt; j++) {
                int idx = s + j;
                int kOff = rawOff[idx];
                int kLen = rawOff[idx + 1] - kOff;
                leaf.tags[j] = tagOfRawBytes(rawBuf, kOff, kLen);
                leaf.vals[j] = allVals[idx];

                int sOff = kOff + lcp;
                int sLen = kLen - lcp;
                if (enc == null) {
                    leaf.sufOffLen[j] = leaf.appendSuffix(rawBuf, sOff, sLen);
                } else {
                    int need = sLen * 4 + 32;
                    if (need > tmp.length) tmp = new byte[need];
                    int eLen = enc.encodeBytes(rawBuf, sOff, sLen, tmp);
                    if (eLen < 0) {
                        // Unseen byte in pre-sampled encoder -> safely fall back to RAW for entire map
                        return buildBulkFromSortedRaw(SuffixMode.RAW, fastAscii, n,
                                rawBuf, rawOff, allVals, leafStarts, numLeaves, null);
                    }
                    leaf.sufOffLen[j] = leaf.appendSuffix(tmp, 0, eLen);
                }
            }
            leaf.trimExact();
            map.leaves[l] = leaf;

            // Anchor for leaf 0 is empty [] (routes everything < leaf[1].first to leaf 0);
            // Anchor for leaf l > 0 is exact shortest distinguishing prefix between leaf[l-1].last and leaf[l].first!
            if (l == 0) {
                leaf.anchorOff = 0;
                leaf.anchorLen = 0;
                map.insertAnchor(0, 0, 0);
            } else {
                int prevLast = s - 1;
                byte[] anchor = shortestAnchor(rawBuf, rawOff[prevLast], rawOff[prevLast + 1] - rawOff[prevLast],
                        rawBuf, rawOff[s], rawOff[s + 1] - rawOff[s]);
                int aOff = map.appendAnchorBytes(anchor, 0, anchor.length);
                leaf.anchorOff = aOff;
                leaf.anchorLen = anchor.length;
                map.insertAnchor(l, aOff, anchor.length);
            }
        }
        return map;
    }

    private static HopeEncoder trainExactSuffixEncoder(
            SuffixMode mode, boolean fastAscii, int n,
            byte[] rawBuf, int[] rawOff, int[] leafStarts, int[] leafLcps, int numLeaves) {
        long[] sufFreq = new long[256];
        sufFreq[0] = Math.max(1L, n);
        // Universal ASCII guarantee (weight 1 floor for 1..127) so future mutable puts always remain encodable!
        for (int b = 1; b < 128; b++) {
            sufFreq[b] = 1L;
        }
        for (int l = 0; l < numLeaves; l++) {
            int s = leafStarts[l];
            int e = leafStarts[l + 1];
            int lcp = leafLcps[l];
            for (int i = s; i < e; i++) {
                int start = rawOff[i] + lcp;
                int end = rawOff[i + 1];
                for (int p = start; p < end; p++) {
                    sufFreq[rawBuf[p] & 0xFF]++;
                }
            }
        }
        if (mode == SuffixMode.SUFFIX_HOPE_SC) {
            return HopeEncoder.trainSingleCharFromHistogram(sufFreq, fastAscii);
        }

        // Collect stratified post-LCP suffix sample (zero String allocations!)
        int maxSampleBytes = (mode == SuffixMode.SUFFIX_ONPAIR16_HOPE) ? (256 * 1024)
                : (mode == SuffixMode.SUFFIX_OPT_HOPE ? (128 * 1024) : (64 * 1024));
        int targetSamples = (mode == SuffixMode.SUFFIX_ONPAIR16_HOPE) ? 4096 : 2048;
        int step = Math.max(1, n / targetSamples);
        byte[][] samples = new byte[Math.min(n, 4096)][];
        int sc = 0;
        int sBytes = 0;
        int entryCursor = 0;
        for (int l = 0; l < numLeaves && sc < samples.length && sBytes < maxSampleBytes; l++) {
            int s = leafStarts[l];
            int e = leafStarts[l + 1];
            int lcp = leafLcps[l];
            for (int i = s; i < e && sc < samples.length && sBytes < maxSampleBytes; i++) {
                if ((entryCursor++ % step) == 0) {
                    int start = rawOff[i] + lcp;
                    int end = rawOff[i + 1];
                    int len = end - start;
                    samples[sc++] = Arrays.copyOfRange(rawBuf, start, end);
                    sBytes += len;
                }
            }
        }
        return switch (mode) {
            case SUFFIX_HOPE_ALM -> HopeEncoder.trainAlmFromArtSeeds(sufFreq, null, samples, sc, n, fastAscii);
            case SUFFIX_OPT_HOPE -> HopeEncoder.trainOptHopeFromSamples(samples, sc, sufFreq, fastAscii, HopeEncoder.Mode.OPT_HOPE_12);
            case SUFFIX_ONPAIR16_HOPE -> HopeEncoder.trainOnPair16HopeFromSamples(samples, sc, sufFreq, fastAscii);
            default -> throw new AssertionError();
        };
    }

    private static HopeEncoder.Mode toHopeMode(SuffixMode mode) {
        return switch (mode) {
            case SUFFIX_HOPE_SC -> HopeEncoder.Mode.SINGLE_CHAR;
            case SUFFIX_HOPE_ALM -> HopeEncoder.Mode.ALM;
            case SUFFIX_OPT_HOPE -> HopeEncoder.Mode.OPT_HOPE_12;
            case SUFFIX_ONPAIR16_HOPE -> HopeEncoder.Mode.ONPAIR16_HOPE;
            case RAW -> throw new IllegalArgumentException("RAW has no HopeEncoder.Mode");
        };
    }

    /* ===================== Hot-Path O(1)-Leaf SWAR Lookup (0 B/op) ===================== */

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
        if (size == 0 || !(key instanceof String s)) {
            return null;
        }
        if (allFastAscii && HopeEncoder.isFastAsciiString(s)) {
            int lid = floorLeafAscii(s);
            if (lid < 0) return null;
            Leaf leaf = leaves[lid];
            byte[] pref = leaf.prefix;
            int pLen = pref.length;
            if (s.length() < pLen || !matchRawSliceFastAscii(s, 0, pLen, pref, 0, pLen)) {
                return null;
            }
            byte tag = tagOfFastAscii(s);
            int slot = findSlotSwarFastAscii(leaf, s, pLen, tag);
            return slot >= 0 ? (V) leaf.vals[slot] : null;
        }
        byte[] raw = encodeKeyBytes(s);
        int lid = floorLeafBytes(raw);
        if (lid < 0) return null;
        Leaf leaf = leaves[lid];
        byte[] pref = leaf.prefix;
        int pLen = pref.length;
        if (raw.length < pLen || !Arrays.equals(raw, 0, pLen, pref, 0, pLen)) {
            return null;
        }
        byte tag = tagOfRawBytes(raw, 0, raw.length);
        int slot = findSlotSwarBytes(leaf, raw, pLen, tag);
        return slot >= 0 ? (V) leaf.vals[slot] : null;
    }

    @Override
    public boolean containsKey(Object key) {
        if (size == 0 || !(key instanceof String s)) {
            return false;
        }
        if (allFastAscii && HopeEncoder.isFastAsciiString(s)) {
            int lid = floorLeafAscii(s);
            if (lid < 0) return false;
            Leaf leaf = leaves[lid];
            byte[] pref = leaf.prefix;
            int pLen = pref.length;
            if (s.length() < pLen || !matchRawSliceFastAscii(s, 0, pLen, pref, 0, pLen)) {
                return false;
            }
            return findSlotSwarFastAscii(leaf, s, pLen, tagOfFastAscii(s)) >= 0;
        }
        byte[] raw = encodeKeyBytes(s);
        int lid = floorLeafBytes(raw);
        if (lid < 0) return false;
        Leaf leaf = leaves[lid];
        byte[] pref = leaf.prefix;
        int pLen = pref.length;
        if (raw.length < pLen || !Arrays.equals(raw, 0, pLen, pref, 0, pLen)) {
            return false;
        }
        return findSlotSwarBytes(leaf, raw, pLen, tagOfRawBytes(raw, 0, raw.length)) >= 0;
    }

    private int findSlotSwarFastAscii(Leaf leaf, String s, int pLen, byte tag) {
        int cnt = leaf.count;
        byte[] tags = leaf.tags;
        long broad = (tag & 0xFFL) * SWAR_ONES;
        HopeEncoder enc = this.hopeEncoder;
        byte[] arena = leaf.sufArena;
        int[] offLens = leaf.sufOffLen;

        for (int off = 0; off < cnt; off += 8) {
            long word = (long) LONG_LE.get(tags, off);
            long x = word ^ broad;
            long m = (x - SWAR_ONES) & ~x & SWAR_HIGH;
            while (m != 0L) {
                int idx = off + (Long.numberOfTrailingZeros(m) >>> 3);
                if (idx >= cnt) return -1;
                int ol = offLens[idx];
                int sOff = ol >>> LEN_BITS;
                int sLen = ol & LEN_MASK;
                boolean eq = (enc == null)
                        ? matchRawSliceFastAscii(s, pLen, s.length() - pLen, arena, sOff, sOff + sLen)
                        : enc.matchesEncodedFastAscii(s, pLen, arena, sOff, sOff + sLen);
                if (eq) return idx;
                m &= m - 1L;
            }
        }
        return -1;
    }

    private int findSlotSwarBytes(Leaf leaf, byte[] raw, int pLen, byte tag) {
        int cnt = leaf.count;
        byte[] tags = leaf.tags;
        long broad = (tag & 0xFFL) * SWAR_ONES;
        HopeEncoder enc = this.hopeEncoder;
        byte[] arena = leaf.sufArena;
        int[] offLens = leaf.sufOffLen;

        for (int off = 0; off < cnt; off += 8) {
            long word = (long) LONG_LE.get(tags, off);
            long x = word ^ broad;
            long m = (x - SWAR_ONES) & ~x & SWAR_HIGH;
            while (m != 0L) {
                int idx = off + (Long.numberOfTrailingZeros(m) >>> 3);
                if (idx >= cnt) return -1;
                int ol = offLens[idx];
                int sOff = ol >>> LEN_BITS;
                int sLen = ol & LEN_MASK;
                boolean eq = (enc == null)
                        ? ((raw.length - pLen) == sLen && Arrays.equals(raw, pLen, raw.length, arena, sOff, sOff + sLen))
                        : enc.matchesEncodedBytes(raw, pLen, raw.length, arena, sOff, sOff + sLen);
                if (eq) return idx;
                m &= m - 1L;
            }
        }
        return -1;
    }

    /* ===================== Mutable Put & Remove ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public V put(String key, V value) {
        Objects.requireNonNull(key, "StringArtWormholeMap does not support null keys");
        if (allFastAscii && !HopeEncoder.isFastAsciiString(key)) {
            upgradeToGeneralUtf8();
        }
        byte[] raw = encodeKeyBytes(key);
        byte tag = tagOfRawBytes(raw, 0, raw.length);

        if (size == 0) {
            Leaf leaf = allocLeaf(8, Math.max(32, raw.length + 16), EMPTY_BYTES);
            leaf.anchorOff = 0;
            leaf.anchorLen = 0;
            insertAnchor(leaf.id, 0, 0);
            headLeafId = leaf.id;
            tailLeafId = leaf.id;
            leafCount = 1;
            insertIntoLeaf(leaf, 0, raw, 0, raw.length, value, tag);
            size = 1;
            return null;
        }

        int lid = floorLeafBytes(raw);
        Leaf leaf = leaves[lid];

        // Fast update path if key shares current leaf prefix
        byte[] pref = leaf.prefix;
        int pLen = pref.length;
        if (raw.length >= pLen && Arrays.equals(raw, 0, pLen, pref, 0, pLen)) {
            int existing = findSlotSwarBytes(leaf, raw, pLen, tag);
            if (existing >= 0) {
                V prev = (V) leaf.vals[existing];
                leaf.vals[existing] = value;
                return prev;
            }
        } else {
            // New key diverges inside leaf.prefix -> shrink prefix cleanly (verified in PrefixLeaf.lean)
            int newLcp = lcpRaw(raw, 0, raw.length, pref, 0, pLen);
            shrinkLeafPrefix(leaf, newLcp);
            pLen = newLcp;
        }

        // Split full leaf before inserting
        if (leaf.count == MAX_LEAF_SIZE) {
            splitLeaf(leaf);
            lid = floorLeafBytes(raw);
            leaf = leaves[lid];
            pref = leaf.prefix;
            pLen = pref.length;
            if (raw.length < pLen || !Arrays.equals(raw, 0, pLen, pref, 0, pLen)) {
                int newLcp = lcpRaw(raw, 0, raw.length, pref, 0, pLen);
                shrinkLeafPrefix(leaf, newLcp);
                pLen = newLcp;
            }
        }

        // Encode suffix & binary search sorted position (exact order via HOPE Theorem 1 / raw bytes)
        byte[] sufBytes;
        int sufLen;
        int rawSufLen = raw.length - pLen;
        if (hopeEncoder == null) {
            sufBytes = raw;
            sufLen = rawSufLen;
            int pos = findInsertPos(leaf, raw, pLen, rawSufLen);
            insertEncodedAt(leaf, pos, raw, pLen, rawSufLen, value, tag);
        } else {
            int need = rawSufLen * 4 + 32;
            if (need > encodeScratch.length) encodeScratch = new byte[Math.max(need, encodeScratch.length << 1)];
            int eLen = hopeEncoder.encodeBytes(raw, pLen, rawSufLen, encodeScratch);
            if (eLen < 0) {
                // Unseen non-ASCII byte -> seamlessly downgrade to RAW across existing leaves so put() never fails
                downgradeToRaw();
                return put(key, value);
            }
            int pos = findInsertPos(leaf, encodeScratch, 0, eLen);
            insertEncodedAt(leaf, pos, encodeScratch, 0, eLen, value, tag);
        }
        size++;
        return null;
    }

    private void insertIntoLeaf(Leaf leaf, int pos, byte[] raw, int pLen, int rawLen, V value, byte tag) {
        int rawSufLen = rawLen - pLen;
        if (hopeEncoder == null) {
            insertEncodedAt(leaf, pos, raw, pLen, rawSufLen, value, tag);
        } else {
            int need = rawSufLen * 4 + 32;
            if (need > encodeScratch.length) encodeScratch = new byte[Math.max(need, encodeScratch.length << 1)];
            int eLen = hopeEncoder.encodeBytes(raw, pLen, rawSufLen, encodeScratch);
            if (eLen < 0) {
                downgradeToRaw();
                insertEncodedAt(leaf, pos, raw, pLen, rawSufLen, value, tag);
                return;
            }
            insertEncodedAt(leaf, pos, encodeScratch, 0, eLen, value, tag);
        }
    }

    private void insertEncodedAt(Leaf leaf, int pos, byte[] encSrc, int encOff, int encLen, V value, byte tag) {
        int cnt = leaf.count;
        leaf.ensureSlotCapacity(cnt + 1);
        int ol = leaf.appendSuffix(encSrc, encOff, encLen);
        int tail = cnt - pos;
        if (tail > 0) {
            System.arraycopy(leaf.sufOffLen, pos, leaf.sufOffLen, pos + 1, tail);
            System.arraycopy(leaf.vals, pos, leaf.vals, pos + 1, tail);
            System.arraycopy(leaf.tags, pos, leaf.tags, pos + 1, tail);
        }
        leaf.sufOffLen[pos] = ol;
        leaf.vals[pos] = value;
        leaf.tags[pos] = tag;
        leaf.count = cnt + 1;
    }

    private int findInsertPos(Leaf leaf, byte[] targetEncSuf, int off, int len) {
        int lo = 0;
        int hi = leaf.count;
        byte[] arena = leaf.sufArena;
        int[] offLens = leaf.sufOffLen;
        while (lo < hi) {
            int mid = (lo + hi) >>> 1;
            int ol = offLens[mid];
            int mOff = ol >>> LEN_BITS;
            int mLen = ol & LEN_MASK;
            int cmp = Arrays.compareUnsigned(arena, mOff, mOff + mLen, targetEncSuf, off, off + len);
            if (cmp < 0) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        return lo;
    }

    private void shrinkLeafPrefix(Leaf leaf, int newLcp) {
        byte[] oldPref = leaf.prefix;
        int oldLcp = oldPref.length;
        if (newLcp >= oldLcp) return;
        int delta = oldLcp - newLcp;
        int cnt = leaf.count;

        byte[] newPref = (newLcp == 0) ? EMPTY_BYTES : Arrays.copyOf(oldPref, newLcp);
        byte[] nextArena = new byte[Math.max(32, leaf.sufPos + cnt * (delta + 4) + 32)];
        int nextPos = 0;
        byte[] tmpRaw = new byte[256];

        for (int i = 0; i < cnt; i++) {
            int ol = leaf.sufOffLen[i];
            int sOff = ol >>> LEN_BITS;
            int sLen = ol & LEN_MASK;
            if (hopeEncoder == null) {
                int newLen = delta + sLen;
                if (nextPos + newLen > nextArena.length) {
                    nextArena = Arrays.copyOf(nextArena, Math.max(nextArena.length << 1, nextPos + newLen + 32));
                }
                System.arraycopy(oldPref, newLcp, nextArena, nextPos, delta);
                if (sLen > 0) System.arraycopy(leaf.sufArena, sOff, nextArena, nextPos + delta, sLen);
                leaf.sufOffLen[i] = (nextPos << LEN_BITS) | newLen;
                nextPos += newLen;
            } else {
                int decLen = decodeSuffixToRaw(leaf.sufArena, sOff, sLen, tmpRaw, delta);
                if (decLen < 0) {
                    tmpRaw = new byte[-decLen + delta + 32];
                    decLen = decodeSuffixToRaw(leaf.sufArena, sOff, sLen, tmpRaw, delta);
                }
                System.arraycopy(oldPref, newLcp, tmpRaw, 0, delta);
                int fullSufLen = delta + decLen;
                int need = fullSufLen * 4 + 32;
                if (need > encodeScratch.length) encodeScratch = new byte[Math.max(need, encodeScratch.length << 1)];
                int eLen = hopeEncoder.encodeBytes(tmpRaw, 0, fullSufLen, encodeScratch);
                if (eLen < 0) {
                    downgradeToRaw();
                    shrinkLeafPrefix(leaf, newLcp);
                    return;
                }
                if (nextPos + eLen > nextArena.length) {
                    nextArena = Arrays.copyOf(nextArena, Math.max(nextArena.length << 1, nextPos + eLen + 32));
                }
                System.arraycopy(encodeScratch, 0, nextArena, nextPos, eLen);
                leaf.sufOffLen[i] = (nextPos << LEN_BITS) | eLen;
                nextPos += eLen;
            }
        }
        leaf.prefix = newPref;
        leaf.sufArena = nextArena;
        leaf.sufPos = nextPos;
        leaf.deadBytes = 0;
    }

    private void splitLeaf(Leaf left) {
        int cnt = left.count;
        int mid = cnt >>> 1; // 32 left, 32 right
        byte[][] rawKeys = new byte[cnt][];
        for (int i = 0; i < cnt; i++) {
            rawKeys[i] = decodeFullKeyBytes(left, i);
        }
        Object[] allVals = Arrays.copyOf(left.vals, cnt);
        byte[] allTags = Arrays.copyOf(left.tags, cnt);

        int leftLcp = (mid <= 1) ? 0 : lcpRaw(rawKeys[0], 0, rawKeys[0].length, rawKeys[mid - 1], 0, rawKeys[mid - 1].length);
        int rightCnt = cnt - mid;
        int rightLcp = (rightCnt <= 1) ? 0 : lcpRaw(rawKeys[mid], 0, rawKeys[mid].length, rawKeys[cnt - 1], 0, rawKeys[cnt - 1].length);

        byte[] leftPref = (leftLcp == 0) ? EMPTY_BYTES : Arrays.copyOf(rawKeys[0], leftLcp);
        byte[] rightPref = (rightLcp == 0) ? EMPTY_BYTES : Arrays.copyOf(rawKeys[mid], rightLcp);

        Leaf right = allocLeaf(MAX_LEAF_SIZE, Math.max(64, left.sufPos >>> 1), rightPref);
        int oldNext = left.next;
        right.prev = left.id;
        right.next = oldNext;
        left.next = right.id;
        if (oldNext >= 0) {
            leaves[oldNext].prev = right.id;
        } else {
            tailLeafId = right.id;
        }
        leafCount++;

        // Repack left [0..mid) with tight leftPref
        repackLeafFromRaw(left, leftPref, rawKeys, allVals, allTags, 0, mid);
        // Pack right [mid..cnt) with tight rightPref
        repackLeafFromRaw(right, rightPref, rawKeys, allVals, allTags, mid, cnt);

        // Shortest distinguishing anchor between left.last and right.first
        byte[] anchor = shortestAnchor(rawKeys[mid - 1], 0, rawKeys[mid - 1].length,
                rawKeys[mid], 0, rawKeys[mid].length);
        int aOff = appendAnchorBytes(anchor, 0, anchor.length);
        right.anchorOff = aOff;
        right.anchorLen = anchor.length;
        insertAnchor(right.id, aOff, anchor.length);
    }

    private void repackLeafFromRaw(Leaf leaf, byte[] newPref, byte[][] rawKeys,
                                   Object[] vals, byte[] tags, int from, int to) {
        int cnt = to - from;
        int pLen = newPref.length;
        leaf.prefix = newPref;
        leaf.count = cnt;
        leaf.sufPos = 0;
        leaf.deadBytes = 0;
        leaf.ensureSlotCapacity(cnt);
        Arrays.fill(leaf.tags, cnt, MAX_LEAF_SIZE, (byte) 0);
        if (cnt < leaf.vals.length) {
            Arrays.fill(leaf.vals, cnt, leaf.vals.length, null);
        }
        for (int j = 0; j < cnt; j++) {
            byte[] rk = rawKeys[from + j];
            leaf.vals[j] = vals[from + j];
            leaf.tags[j] = tags[from + j];
            int sLen = rk.length - pLen;
            if (hopeEncoder == null) {
                leaf.sufOffLen[j] = leaf.appendSuffix(rk, pLen, sLen);
            } else {
                int need = sLen * 4 + 32;
                if (need > encodeScratch.length) encodeScratch = new byte[Math.max(need, encodeScratch.length << 1)];
                int eLen = hopeEncoder.encodeBytes(rk, pLen, sLen, encodeScratch);
                if (eLen < 0) {
                    downgradeToRaw();
                    repackLeafFromRaw(leaf, newPref, rawKeys, vals, tags, from, to);
                    return;
                }
                leaf.sufOffLen[j] = leaf.appendSuffix(encodeScratch, 0, eLen);
            }
        }
    }

    @Override
    @SuppressWarnings("unchecked")
    public V remove(Object key) {
        if (size == 0 || !(key instanceof String s)) {
            return null;
        }
        int lid;
        int slot;
        Leaf leaf;
        if (allFastAscii && HopeEncoder.isFastAsciiString(s)) {
            lid = floorLeafAscii(s);
            if (lid < 0) return null;
            leaf = leaves[lid];
            byte[] pref = leaf.prefix;
            int pLen = pref.length;
            if (s.length() < pLen || !matchRawSliceFastAscii(s, 0, pLen, pref, 0, pLen)) {
                return null;
            }
            slot = findSlotSwarFastAscii(leaf, s, pLen, tagOfFastAscii(s));
        } else {
            byte[] raw = encodeKeyBytes(s);
            lid = floorLeafBytes(raw);
            if (lid < 0) return null;
            leaf = leaves[lid];
            byte[] pref = leaf.prefix;
            int pLen = pref.length;
            if (raw.length < pLen || !Arrays.equals(raw, 0, pLen, pref, 0, pLen)) {
                return null;
            }
            slot = findSlotSwarBytes(leaf, raw, pLen, tagOfRawBytes(raw, 0, raw.length));
        }
        if (slot < 0) return null;

        V oldVal = (V) leaf.vals[slot];
        int removedLen = leaf.sufOffLen[slot] & LEN_MASK;
        leaf.deadBytes += removedLen;
        int cnt = leaf.count;
        int tail = cnt - slot - 1;
        if (tail > 0) {
            System.arraycopy(leaf.sufOffLen, slot + 1, leaf.sufOffLen, slot, tail);
            System.arraycopy(leaf.vals, slot + 1, leaf.vals, slot, tail);
            System.arraycopy(leaf.tags, slot + 1, leaf.tags, slot, tail);
        }
        leaf.vals[cnt - 1] = null;
        leaf.tags[cnt - 1] = 0;
        leaf.count = cnt - 1;
        size--;

        if (size == 0) {
            clear();
            return oldVal;
        }
        if (leaf.count == 0) {
            unlinkEmptyLeaf(leaf);
        } else if (leaf.count <= MERGE_THRESHOLD) {
            int nextId = leaf.next;
            if (nextId >= 0 && leaf.count + leaves[nextId].count <= MAX_LEAF_SIZE - 8) {
                mergeRightIntoLeft(leaf, leaves[nextId]);
            } else {
                int prevId = leaf.prev;
                if (prevId >= 0 && leaves[prevId].count + leaf.count <= MAX_LEAF_SIZE - 8) {
                    mergeRightIntoLeft(leaves[prevId], leaf);
                }
            }
        }
        return oldVal;
    }

    private void unlinkEmptyLeaf(Leaf leaf) {
        if (leaf.id == headLeafId) {
            int nextId = leaf.next;
            Leaf nextLeaf = leaves[nextId];
            deleteAnchor(nextLeaf.anchorOff, nextLeaf.anchorLen);
            deleteAnchor(leaf.anchorOff, leaf.anchorLen);
            nextLeaf.prev = -1;
            nextLeaf.anchorOff = 0;
            nextLeaf.anchorLen = 0;
            headLeafId = nextId;
            insertAnchor(nextId, 0, 0);
            freeLeaf(leaf.id);
        } else {
            deleteAnchor(leaf.anchorOff, leaf.anchorLen);
            int p = leaf.prev;
            int n = leaf.next;
            if (p >= 0) leaves[p].next = n;
            if (n >= 0) leaves[n].prev = p;
            else tailLeafId = p;
            freeLeaf(leaf.id);
        }
        leafCount--;
    }

    private void mergeRightIntoLeft(Leaf left, Leaf right) {
        int total = left.count + right.count;
        byte[][] rawKeys = new byte[total][];
        Object[] allVals = new Object[total];
        byte[] allTags = new byte[total];
        for (int i = 0; i < left.count; i++) {
            rawKeys[i] = decodeFullKeyBytes(left, i);
            allVals[i] = left.vals[i];
            allTags[i] = left.tags[i];
        }
        for (int i = 0; i < right.count; i++) {
            rawKeys[left.count + i] = decodeFullKeyBytes(right, i);
            allVals[left.count + i] = right.vals[i];
            allTags[left.count + i] = right.tags[i];
        }
        int newLcp = (total <= 1) ? 0
                : lcpRaw(rawKeys[0], 0, rawKeys[0].length, rawKeys[total - 1], 0, rawKeys[total - 1].length);
        byte[] newPref = (newLcp == 0) ? EMPTY_BYTES : Arrays.copyOf(rawKeys[0], newLcp);

        deleteAnchor(right.anchorOff, right.anchorLen);
        int rn = right.next;
        left.next = rn;
        if (rn >= 0) leaves[rn].prev = left.id;
        else tailLeafId = left.id;
        freeLeaf(right.id);
        leafCount--;

        repackLeafFromRaw(left, newPref, rawKeys, allVals, allTags, 0, total);
    }

    @Override
    public void clear() {
        size = 0;
        leafCount = 0;
        headLeafId = -1;
        tailLeafId = -1;
        leaves = null;
        leafNext = 0;
        leafFreeHead = -1;
        anchorArena = null;
        anchorPos = 0;
        artRoot = null;
    }

    private void downgradeToRaw() {
        if (hopeEncoder == null) return;
        HopeEncoder oldEnc = this.hopeEncoder;
        this.hopeEncoder = null;
        this.suffixMode = SuffixMode.RAW;
        if (headLeafId < 0) return;
        for (int lid = headLeafId; lid >= 0; lid = leaves[lid].next) {
            Leaf leaf = leaves[lid];
            int cnt = leaf.count;
            byte[][] rawSufs = new byte[cnt][];
            int tot = 0;
            for (int i = 0; i < cnt; i++) {
                int ol = leaf.sufOffLen[i];
                int sOff = ol >>> LEN_BITS;
                int sLen = ol & LEN_MASK;
                int dLen = decodeSuffixWithEncoder(oldEnc, leaf.sufArena, sOff, sLen, decodeScratch, 0);
                if (dLen < 0) {
                    decodeScratch = new byte[-dLen + 32];
                    dLen = decodeSuffixWithEncoder(oldEnc, leaf.sufArena, sOff, sLen, decodeScratch, 0);
                }
                rawSufs[i] = Arrays.copyOf(decodeScratch, dLen);
                tot += dLen;
            }
            leaf.sufArena = new byte[Math.max(16, tot)];
            leaf.sufPos = 0;
            leaf.deadBytes = 0;
            for (int i = 0; i < cnt; i++) {
                leaf.sufOffLen[i] = leaf.appendSuffix(rawSufs[i], 0, rawSufs[i].length);
            }
        }
    }

    private void upgradeToGeneralUtf8() {
        if (!allFastAscii) return;
        if (hopeEncoder != null && hopeEncoder.isAllFastAscii()) {
            downgradeToRaw();
        }
        allFastAscii = false;
    }

    /* ===================== Ordered Operations & Sorted Iteration ===================== */

    public String firstKey() {
        if (size == 0) throw new NoSuchElementException();
        return decodeEntry(leaves[headLeafId], 0, decodeScratch);
    }

    public String lastKey() {
        if (size == 0) throw new NoSuchElementException();
        Leaf tail = leaves[tailLeafId];
        return decodeEntry(tail, tail.count - 1, decodeScratch);
    }

    public String floorKey(String target) {
        Objects.requireNonNull(target, "target");
        if (size == 0) return null;
        byte[] raw = encodeKeyBytes(target);
        int lid = floorLeafBytes(raw);
        if (lid < 0) return null;
        Leaf leaf = leaves[lid];
        int pos = lowerBoundInLeaf(leaf, raw);
        if (pos < leaf.count && compareEntryToRaw(leaf, pos, raw) == 0) {
            return decodeEntry(leaf, pos, decodeScratch);
        }
        if (pos > 0) {
            return decodeEntry(leaf, pos - 1, decodeScratch);
        }
        if (leaf.prev >= 0) {
            Leaf pl = leaves[leaf.prev];
            return decodeEntry(pl, pl.count - 1, decodeScratch);
        }
        return null;
    }

    public String ceilingKey(String target) {
        Objects.requireNonNull(target, "target");
        if (size == 0) return null;
        byte[] raw = encodeKeyBytes(target);
        int lid = floorLeafBytes(raw);
        if (lid < 0) return firstKey();
        Leaf leaf = leaves[lid];
        int pos = lowerBoundInLeaf(leaf, raw);
        if (pos < leaf.count) {
            return decodeEntry(leaf, pos, decodeScratch);
        }
        if (leaf.next >= 0) {
            return decodeEntry(leaves[leaf.next], 0, decodeScratch);
        }
        return null;
    }

    private int lowerBoundInLeaf(Leaf leaf, byte[] targetRaw) {
        int lo = 0;
        int hi = leaf.count;
        while (lo < hi) {
            int mid = (lo + hi) >>> 1;
            if (compareEntryToRaw(leaf, mid, targetRaw) < 0) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        return lo;
    }

    private int compareEntryToRaw(Leaf leaf, int slot, byte[] targetRaw) {
        byte[] pref = leaf.prefix;
        int pLen = pref.length;
        int lim = Math.min(pLen, targetRaw.length);
        for (int i = 0; i < lim; i++) {
            int cmp = (pref[i] & 0xFF) - (targetRaw[i] & 0xFF);
            if (cmp != 0) return cmp;
        }
        if (targetRaw.length < pLen) return 1;
        int ol = leaf.sufOffLen[slot];
        int sOff = ol >>> LEN_BITS;
        int sLen = ol & LEN_MASK;
        if (hopeEncoder == null) {
            return Arrays.compareUnsigned(leaf.sufArena, sOff, sOff + sLen, targetRaw, pLen, targetRaw.length);
        }
        byte[] full = decodeFullKeyBytes(leaf, slot);
        return Arrays.compareUnsigned(full, 0, full.length, targetRaw, 0, targetRaw.length);
    }

    @Override
    @SuppressWarnings("unchecked")
    public void forEach(BiConsumer<? super String, ? super V> action) {
        Objects.requireNonNull(action);
        if (size == 0) return;
        byte[] scratch = new byte[256];
        HopeEncoder enc = this.hopeEncoder;
        boolean fast = this.allFastAscii;
        for (int lid = headLeafId; lid >= 0; lid = leaves[lid].next) {
            Leaf leaf = leaves[lid];
            int cnt = leaf.count;
            byte[] pref = leaf.prefix;
            int pLen = pref.length;
            byte[] arena = leaf.sufArena;
            int[] offLens = leaf.sufOffLen;
            Object[] vals = leaf.vals;
            if (pLen > 0) {
                if (scratch.length < pLen + 128) scratch = new byte[Math.max(256, pLen + 128)];
                System.arraycopy(pref, 0, scratch, 0, pLen);
            }
            if (enc == null) {
                for (int i = 0; i < cnt; i++) {
                    int ol = offLens[i];
                    int sOff = ol >>> LEN_BITS;
                    int sLen = ol & LEN_MASK;
                    int total = pLen + sLen;
                    if (total > scratch.length) {
                        scratch = Arrays.copyOf(scratch, Math.max(total, scratch.length << 1));
                    }
                    if (sLen > 0) System.arraycopy(arena, sOff, scratch, pLen, sLen);
                    String k = HopeEncoder.decodeRawBytesToString(scratch, 0, total, fast);
                    action.accept(k, (V) vals[i]);
                }
            } else {
                for (int i = 0; i < cnt; i++) {
                    int ol = offLens[i];
                    int sOff = ol >>> LEN_BITS;
                    int sLen = ol & LEN_MASK;
                    String k = enc.decodeWithPrefix(pref, 0, pLen, arena, sOff, sLen, scratch);
                    action.accept(k, (V) vals[i]);
                }
            }
        }
    }

    @Override
    public Set<Entry<String, V>> entrySet() {
        return new AbstractSet<>() {
            @Override
            public int size() {
                return size;
            }

            @Override
            public boolean contains(Object o) {
                if (!(o instanceof Entry<?, ?> e) || !(e.getKey() instanceof String k)) return false;
                if (!containsKey(k)) return false;
                return Objects.equals(get(k), e.getValue());
            }

            @Override
            public Iterator<Entry<String, V>> iterator() {
                return new Iterator<>() {
                    private int curLeaf = headLeafId;
                    private int curSlot = 0;
                    private final byte[] scratch = new byte[256];

                    @Override
                    public boolean hasNext() {
                        return curLeaf >= 0 && curSlot < leaves[curLeaf].count;
                    }

                    @Override
                    @SuppressWarnings("unchecked")
                    public Entry<String, V> next() {
                        if (!hasNext()) throw new NoSuchElementException();
                        Leaf lf = leaves[curLeaf];
                        String k = decodeEntry(lf, curSlot, scratch);
                        V v = (V) lf.vals[curSlot];
                        if (++curSlot >= lf.count) {
                            curLeaf = lf.next;
                            curSlot = 0;
                        }
                        return new SimpleImmutableEntry<>(k, v);
                    }
                };
            }
        };
    }

    private String decodeEntry(Leaf leaf, int slot, byte[] scratch) {
        byte[] pref = leaf.prefix;
        int pLen = pref.length;
        int ol = leaf.sufOffLen[slot];
        int sOff = ol >>> LEN_BITS;
        int sLen = ol & LEN_MASK;
        if (hopeEncoder == null) {
            int total = pLen + sLen;
            if (total == 0) return "";
            byte[] buf = (scratch != null && scratch.length >= total) ? scratch : new byte[total];
            if (pLen > 0) System.arraycopy(pref, 0, buf, 0, pLen);
            if (sLen > 0) System.arraycopy(leaf.sufArena, sOff, buf, pLen, sLen);
            return HopeEncoder.decodeRawBytesToString(buf, 0, total, allFastAscii);
        }
        return hopeEncoder.decodeWithPrefix(pref, 0, pLen, leaf.sufArena, sOff, sLen, scratch);
    }

    private byte[] decodeFullKeyBytes(Leaf leaf, int slot) {
        byte[] pref = leaf.prefix;
        int pLen = pref.length;
        int ol = leaf.sufOffLen[slot];
        int sOff = ol >>> LEN_BITS;
        int sLen = ol & LEN_MASK;
        if (hopeEncoder == null) {
            byte[] out = new byte[pLen + sLen];
            if (pLen > 0) System.arraycopy(pref, 0, out, 0, pLen);
            if (sLen > 0) System.arraycopy(leaf.sufArena, sOff, out, pLen, sLen);
            return out;
        }
        String decoded = hopeEncoder.decodeWithPrefix(pref, 0, pLen, leaf.sufArena, sOff, sLen, decodeScratch);
        return encodeKeyBytes(decoded);
    }

    private int decodeSuffixToRaw(byte[] encArena, int off, int len, byte[] dst, int dstOff) {
        return decodeSuffixWithEncoder(hopeEncoder, encArena, off, len, dst, dstOff);
    }

    private int decodeSuffixWithEncoder(HopeEncoder enc, byte[] encArena, int off, int len, byte[] dst, int dstOff) {
        String s = enc.decode(encArena, off, len, decodeScratch);
        byte[] b = encodeKeyBytes(s);
        if (dstOff + b.length > dst.length) {
            return -b.length;
        }
        System.arraycopy(b, 0, dst, dstOff, b.length);
        return b.length;
    }

    /* ===================== Leaf Allocator & Helpers ===================== */

    private Leaf allocLeaf(int initCap, int initArenaCap, byte[] prefix) {
        int id;
        if (leafFreeHead >= 0) {
            id = leafFreeHead;
            leafFreeHead = leaves[id].prev;
        } else {
            id = leafNext++;
            if (leaves == null) {
                leaves = new Leaf[8];
            } else if (id >= leaves.length) {
                leaves = Arrays.copyOf(leaves, leaves.length << 1);
            }
        }
        Leaf lf = new Leaf(id, initCap, initArenaCap, prefix);
        leaves[id] = lf;
        return lf;
    }

    private void freeLeaf(int id) {
        Leaf lf = leaves[id];
        lf.prev = leafFreeHead;
        lf.next = -1;
        lf.count = 0;
        lf.vals = null;
        lf.sufArena = null;
        lf.sufOffLen = null;
        lf.prefix = null;
        leafFreeHead = id;
    }

    private byte[] encodeKeyBytes(String s) {
        if (allFastAscii && HopeEncoder.isFastAsciiString(s)) {
            int len = s.length();
            byte[] b = new byte[len];
            for (int i = 0; i < len; i++) b[i] = (byte) s.charAt(i);
            return b;
        }
        return HopeEncoder.encodeCanonicalUtf8(s);
    }

    private static byte tagOfFastAscii(String s) {
        int t = mix32(s.hashCode()) & 0x7F;
        return (byte) (t == 0 ? 1 : t);
    }

    private static byte tagOfRawBytes(byte[] raw, int off, int len) {
        int h = 0;
        for (int i = off, end = off + len; i < end; i++) {
            h = 31 * h + (raw[i] & 0xFF);
        }
        int t = mix32(h) & 0x7F;
        return (byte) (t == 0 ? 1 : t);
    }

    private static int mix32(int z) {
        z = (z ^ (z >>> 16)) * 0x85EBCA6B;
        z = (z ^ (z >>> 13)) * 0xC2B2AE35;
        return z ^ (z >>> 16);
    }

    private static boolean matchRawSliceFastAscii(String s, int sStart, int len,
                                                  byte[] arena, int aOff, int aEnd) {
        if (len != aEnd - aOff) return false;
        for (int i = 0; i < len; i++) {
            if (s.charAt(sStart + i) != (arena[aOff + i] & 0xFF)) return false;
        }
        return true;
    }

    private static int lcpRaw(byte[] a, int aOff, int aLen, byte[] b, int bOff, int bLen) {
        int lim = Math.min(aLen, bLen);
        int i = 0;
        while (i < lim && a[aOff + i] == b[bOff + i]) i++;
        return i;
    }

    /** Shortest anchor prefix `p` such that `leftLast < p <= rightFirst`. */
    private static byte[] shortestAnchor(byte[] leftLast, int lOff, int lLen,
                                         byte[] rightFirst, int rOff, int rLen) {
        int lcp = lcpRaw(leftLast, lOff, lLen, rightFirst, rOff, rLen);
        int aLen = Math.min(rLen, lcp + 1);
        return Arrays.copyOfRange(rightFirst, rOff, rOff + aLen);
    }

    /* ===================== Compact Path-Compressed Anchor ART ===================== */

    private int appendAnchorBytes(byte[] src, int off, int len) {
        if (len == 0) return 0;
        if (anchorArena == null) {
            anchorArena = new byte[Math.max(256, len + 16)];
        } else if (anchorPos + len + 8 > anchorArena.length) {
            anchorArena = Arrays.copyOf(anchorArena, Math.max(anchorArena.length << 1, anchorPos + len + 16));
        }
        int dst = anchorPos;
        System.arraycopy(src, off, anchorArena, dst, len);
        anchorPos += len;
        return dst;
    }

    private static final class AnchorLeaf {
        final int leafId;
        final int anchorOff;
        final int anchorLen;

        AnchorLeaf(int leafId, int anchorOff, int anchorLen) {
            this.leafId = leafId;
            this.anchorOff = anchorOff;
            this.anchorLen = anchorLen;
        }
    }

    private abstract static class InnerNode {
        int prefOff;
        int prefLen;
        int endLeafId = -1;
        int size;

        abstract Object findExact(int b);
        abstract Object findPrevChild(int b);
        abstract Object firstChild();
        abstract Object lastChild();
        abstract InnerNode putChild(int b, Object child);
        abstract void replaceChild(int b, Object child);
        abstract InnerNode removeChild(int b);
    }

    private static final class Node4 extends InnerNode {
        final byte[] keys = new byte[4];
        final Object[] children = new Object[4];

        @Override Object findExact(int b) {
            byte kb = (byte) b;
            for (int i = 0; i < size; i++) if (keys[i] == kb) return children[i];
            return null;
        }
        @Override Object findPrevChild(int b) {
            Object prev = null;
            for (int i = 0; i < size; i++) {
                if ((keys[i] & 0xFF) < b) prev = children[i];
                else break;
            }
            return prev;
        }
        @Override Object firstChild() { return size > 0 ? children[0] : null; }
        @Override Object lastChild() { return size > 0 ? children[size - 1] : null; }
        @Override InnerNode putChild(int b, Object child) {
            if (size < 4) {
                int pos = 0;
                while (pos < size && (keys[pos] & 0xFF) < b) pos++;
                for (int i = size; i > pos; i--) {
                    keys[i] = keys[i - 1];
                    children[i] = children[i - 1];
                }
                keys[pos] = (byte) b;
                children[pos] = child;
                size++;
                return this;
            }
            Node16 n16 = new Node16();
            n16.prefOff = prefOff; n16.prefLen = prefLen; n16.endLeafId = endLeafId;
            System.arraycopy(keys, 0, n16.keys, 0, 4);
            System.arraycopy(children, 0, n16.children, 0, 4);
            n16.size = 4;
            return n16.putChild(b, child);
        }
        @Override void replaceChild(int b, Object child) {
            byte kb = (byte) b;
            for (int i = 0; i < size; i++) if (keys[i] == kb) { children[i] = child; return; }
        }
        @Override InnerNode removeChild(int b) {
            byte kb = (byte) b;
            for (int i = 0; i < size; i++) {
                if (keys[i] == kb) {
                    for (int j = i + 1; j < size; j++) { keys[j - 1] = keys[j]; children[j - 1] = children[j]; }
                    children[--size] = null;
                    return this;
                }
            }
            return this;
        }
    }

    private static final class Node16 extends InnerNode {
        final byte[] keys = new byte[16];
        final Object[] children = new Object[16];

        @Override Object findExact(int b) {
            int lo = 0, hi = size - 1;
            while (lo <= hi) {
                int mid = (lo + hi) >>> 1;
                int mk = keys[mid] & 0xFF;
                if (mk == b) return children[mid];
                if (mk < b) lo = mid + 1; else hi = mid - 1;
            }
            return null;
        }
        @Override Object findPrevChild(int b) {
            int lo = 0, hi = size;
            while (lo < hi) {
                int mid = (lo + hi) >>> 1;
                if ((keys[mid] & 0xFF) < b) lo = mid + 1; else hi = mid;
            }
            return lo > 0 ? children[lo - 1] : null;
        }
        @Override Object firstChild() { return size > 0 ? children[0] : null; }
        @Override Object lastChild() { return size > 0 ? children[size - 1] : null; }
        @Override InnerNode putChild(int b, Object child) {
            if (size < 16) {
                int pos = 0;
                while (pos < size && (keys[pos] & 0xFF) < b) pos++;
                for (int i = size; i > pos; i--) {
                    keys[i] = keys[i - 1];
                    children[i] = children[i - 1];
                }
                keys[pos] = (byte) b;
                children[pos] = child;
                size++;
                return this;
            }
            Node48 n48 = new Node48();
            n48.prefOff = prefOff; n48.prefLen = prefLen; n48.endLeafId = endLeafId;
            for (int i = 0; i < 16; i++) n48.putChild(keys[i] & 0xFF, children[i]);
            return n48.putChild(b, child);
        }
        @Override void replaceChild(int b, Object child) {
            int lo = 0, hi = size - 1;
            while (lo <= hi) {
                int mid = (lo + hi) >>> 1;
                int mk = keys[mid] & 0xFF;
                if (mk == b) { children[mid] = child; return; }
                if (mk < b) lo = mid + 1; else hi = mid - 1;
            }
        }
        @Override InnerNode removeChild(int b) {
            for (int i = 0; i < size; i++) {
                if ((keys[i] & 0xFF) == b) {
                    for (int j = i + 1; j < size; j++) { keys[j - 1] = keys[j]; children[j - 1] = children[j]; }
                    children[--size] = null;
                    if (size <= 3) {
                        Node4 n4 = new Node4();
                        n4.prefOff = prefOff; n4.prefLen = prefLen; n4.endLeafId = endLeafId; n4.size = size;
                        System.arraycopy(keys, 0, n4.keys, 0, size);
                        System.arraycopy(children, 0, n4.children, 0, size);
                        return n4;
                    }
                    return this;
                }
            }
            return this;
        }
    }

    private abstract static class BitmapNode extends InnerNode {
        long bm0, bm1, bm2, bm3;

        void setBit(int b) {
            long bit = 1L << (b & 63);
            switch (b >>> 6) {
                case 0 -> bm0 |= bit;
                case 1 -> bm1 |= bit;
                case 2 -> bm2 |= bit;
                default -> bm3 |= bit;
            }
        }
        void clearBit(int b) {
            long bit = ~(1L << (b & 63));
            switch (b >>> 6) {
                case 0 -> bm0 &= bit;
                case 1 -> bm1 &= bit;
                case 2 -> bm2 &= bit;
                default -> bm3 &= bit;
            }
        }
        int firstSetBit() {
            if (bm0 != 0L) return Long.numberOfTrailingZeros(bm0);
            if (bm1 != 0L) return 64 + Long.numberOfTrailingZeros(bm1);
            if (bm2 != 0L) return 128 + Long.numberOfTrailingZeros(bm2);
            if (bm3 != 0L) return 192 + Long.numberOfTrailingZeros(bm3);
            return -1;
        }
        int lastSetBit() {
            if (bm3 != 0L) return 255 - Long.numberOfLeadingZeros(bm3);
            if (bm2 != 0L) return 191 - Long.numberOfLeadingZeros(bm2);
            if (bm1 != 0L) return 127 - Long.numberOfLeadingZeros(bm1);
            if (bm0 != 0L) return 63 - Long.numberOfLeadingZeros(bm0);
            return -1;
        }
        int prevSetBit(int b) {
            if (b == 0) return -1;
            int word = b >>> 6;
            int bit = b & 63;
            long mask = (bit == 0) ? 0L : ((1L << bit) - 1L);
            if (word == 3) {
                long m = bm3 & mask;
                if (m != 0L) return 255 - Long.numberOfLeadingZeros(m);
                if (bm2 != 0L) return 191 - Long.numberOfLeadingZeros(bm2);
                if (bm1 != 0L) return 127 - Long.numberOfLeadingZeros(bm1);
                return bm0 != 0L ? (63 - Long.numberOfLeadingZeros(bm0)) : -1;
            } else if (word == 2) {
                long m = bm2 & mask;
                if (m != 0L) return 191 - Long.numberOfLeadingZeros(m);
                if (bm1 != 0L) return 127 - Long.numberOfLeadingZeros(bm1);
                return bm0 != 0L ? (63 - Long.numberOfLeadingZeros(bm0)) : -1;
            } else if (word == 1) {
                long m = bm1 & mask;
                if (m != 0L) return 127 - Long.numberOfLeadingZeros(m);
                return bm0 != 0L ? (63 - Long.numberOfLeadingZeros(bm0)) : -1;
            } else {
                long m = bm0 & mask;
                return m != 0L ? (63 - Long.numberOfLeadingZeros(m)) : -1;
            }
        }
    }

    private static final class Node48 extends BitmapNode {
        final byte[] index = new byte[256];
        final Object[] children = new Object[48];
        long freeSlots = (1L << 48) - 1L;

        @Override Object findExact(int b) {
            int s = index[b] & 0xFF;
            return s == 0 ? null : children[s - 1];
        }
        @Override Object findPrevChild(int b) {
            int p = prevSetBit(b);
            return p < 0 ? null : children[(index[p] & 0xFF) - 1];
        }
        @Override Object firstChild() {
            int f = firstSetBit();
            return f < 0 ? null : children[(index[f] & 0xFF) - 1];
        }
        @Override Object lastChild() {
            int l = lastSetBit();
            return l < 0 ? null : children[(index[l] & 0xFF) - 1];
        }
        @Override InnerNode putChild(int b, Object child) {
            if (size < 48) {
                int slot = Long.numberOfTrailingZeros(freeSlots);
                freeSlots &= ~(1L << slot);
                index[b] = (byte) (slot + 1);
                children[slot] = child;
                setBit(b);
                size++;
                return this;
            }
            Node256 n256 = new Node256();
            n256.prefOff = prefOff; n256.prefLen = prefLen; n256.endLeafId = endLeafId;
            n256.bm0 = bm0; n256.bm1 = bm1; n256.bm2 = bm2; n256.bm3 = bm3; n256.size = size;
            for (int i = 0; i < 256; i++) {
                int s = index[i] & 0xFF;
                if (s != 0) n256.children[i] = children[s - 1];
            }
            return n256.putChild(b, child);
        }
        @Override void replaceChild(int b, Object child) {
            int s = index[b] & 0xFF;
            if (s != 0) children[s - 1] = child;
        }
        @Override InnerNode removeChild(int b) {
            int s = index[b] & 0xFF;
            if (s == 0) return this;
            int slot = s - 1;
            index[b] = 0;
            children[slot] = null;
            freeSlots |= (1L << slot);
            clearBit(b);
            size--;
            return this;
        }
    }

    private static final class Node256 extends BitmapNode {
        final Object[] children = new Object[256];

        @Override Object findExact(int b) { return children[b]; }
        @Override Object findPrevChild(int b) { int p = prevSetBit(b); return p < 0 ? null : children[p]; }
        @Override Object firstChild() { int f = firstSetBit(); return f < 0 ? null : children[f]; }
        @Override Object lastChild() { int l = lastSetBit(); return l < 0 ? null : children[l]; }
        @Override InnerNode putChild(int b, Object child) {
            if (children[b] == null) { setBit(b); size++; }
            children[b] = child;
            return this;
        }
        @Override void replaceChild(int b, Object child) { children[b] = child; }
        @Override InnerNode removeChild(int b) {
            if (children[b] != null) { children[b] = null; clearBit(b); size--; }
            return this;
        }
    }

    private static int leftmostLeafId(Object node) {
        Object cur = node;
        while (cur instanceof InnerNode in) {
            if (in.endLeafId >= 0) return in.endLeafId;
            cur = in.firstChild();
        }
        return ((AnchorLeaf) cur).leafId;
    }

    private static int rightmostLeafId(Object node) {
        Object cur = node;
        while (cur instanceof InnerNode in) {
            Object lc = in.lastChild();
            if (lc == null) return in.endLeafId;
            cur = lc;
        }
        return ((AnchorLeaf) cur).leafId;
    }

    private void insertAnchor(int leafId, int anchorOff, int anchorLen) {
        AnchorLeaf newLeaf = new AnchorLeaf(leafId, anchorOff, anchorLen);
        if (artRoot == null) {
            artRoot = newLeaf;
            return;
        }
        artRoot = insertAnchorRec(artRoot, 0, newLeaf);
    }

    private Object insertAnchorRec(Object node, int depth, AnchorLeaf newLeaf) {
        byte[] arena = this.anchorArena;
        if (node instanceof AnchorLeaf old) {
            int lcp = 0;
            int lim = Math.min(old.anchorLen, newLeaf.anchorLen) - depth;
            while (lcp < lim && arena[old.anchorOff + depth + lcp] == arena[newLeaf.anchorOff + depth + lcp]) {
                lcp++;
            }
            Node4 n4 = new Node4();
            n4.prefOff = old.anchorOff + depth;
            n4.prefLen = lcp;
            int splitDepth = depth + lcp;
            if (old.anchorLen == splitDepth) {
                n4.endLeafId = old.leafId;
            } else {
                n4.putChild(arena[old.anchorOff + splitDepth] & 0xFF, old);
            }
            if (newLeaf.anchorLen == splitDepth) {
                n4.endLeafId = newLeaf.leafId;
            } else {
                n4.putChild(arena[newLeaf.anchorOff + splitDepth] & 0xFF, newLeaf);
            }
            return n4;
        }
        InnerNode in = (InnerNode) node;
        int pLen = in.prefLen;
        int match = 0;
        int lim = Math.min(pLen, newLeaf.anchorLen - depth);
        while (match < lim && arena[in.prefOff + match] == arena[newLeaf.anchorOff + depth + match]) {
            match++;
        }
        if (match < pLen) {
            Node4 split = new Node4();
            split.prefOff = in.prefOff;
            split.prefLen = match;
            int oldByte = arena[in.prefOff + match] & 0xFF;
            in.prefOff += match + 1;
            in.prefLen = pLen - match - 1;
            split.putChild(oldByte, in);
            int splitDepth = depth + match;
            if (newLeaf.anchorLen == splitDepth) {
                split.endLeafId = newLeaf.leafId;
            } else {
                split.putChild(arena[newLeaf.anchorOff + splitDepth] & 0xFF, newLeaf);
            }
            return split;
        }
        int nextDepth = depth + pLen;
        if (newLeaf.anchorLen == nextDepth) {
            in.endLeafId = newLeaf.leafId;
            return in;
        }
        int b = arena[newLeaf.anchorOff + nextDepth] & 0xFF;
        Object existing = in.findExact(b);
        if (existing == null) {
            return in.putChild(b, newLeaf);
        }
        Object updated = insertAnchorRec(existing, nextDepth + 1, newLeaf);
        if (updated != existing) {
            in.replaceChild(b, updated);
        }
        return in;
    }

    private void deleteAnchor(int anchorOff, int anchorLen) {
        if (artRoot == null) return;
        artRoot = deleteAnchorRec(artRoot, 0, anchorOff, anchorLen);
    }

    private Object deleteAnchorRec(Object node, int depth, int anchorOff, int anchorLen) {
        if (node instanceof AnchorLeaf lf) {
            return (lf.anchorLen == anchorLen && (anchorLen == 0
                    || Arrays.equals(anchorArena, lf.anchorOff, lf.anchorOff + anchorLen,
                    anchorArena, anchorOff, anchorOff + anchorLen))) ? null : lf;
        }
        InnerNode in = (InnerNode) node;
        int nextDepth = depth + in.prefLen;
        if (anchorLen == nextDepth) {
            in.endLeafId = -1;
        } else if (anchorLen > nextDepth) {
            int b = anchorArena[anchorOff + nextDepth] & 0xFF;
            Object child = in.findExact(b);
            if (child == null) return in;
            Object updated = deleteAnchorRec(child, nextDepth + 1, anchorOff, anchorLen);
            if (updated == null) {
                in = in.removeChild(b);
            } else if (updated != child) {
                in.replaceChild(b, updated);
            }
        }
        if (in.size == 0 && in.endLeafId < 0) return null;
        if (in.size == 0 && in.endLeafId >= 0) {
            Leaf lf = leaves[in.endLeafId];
            return new AnchorLeaf(lf.id, lf.anchorOff, lf.anchorLen);
        }
        if (in.size == 1 && in.endLeafId < 0) {
            Object only = in.firstChild();
            if (only instanceof InnerNode cin) {
                // Reconstruct combined prefix off directly from any descendant AnchorLeaf!
                int descId = leftmostLeafId(cin);
                Leaf dlf = leaves[descId];
                cin.prefOff = dlf.anchorOff + depth;
                cin.prefLen = in.prefLen + 1 + cin.prefLen;
            }
            return only;
        }
        return in;
    }

    private int floorLeafAscii(String s) {
        int slen = s.length();
        Object cur = artRoot;
        int depth = 0;
        byte[] arena = this.anchorArena;
        while (cur instanceof InnerNode in) {
            int pLen = in.prefLen;
            if (pLen > 0) {
                int lim = Math.min(slen - depth, pLen);
                for (int i = 0; i < lim; i++) {
                    int qb = s.charAt(depth + i);
                    int pb = arena[in.prefOff + i] & 0xFF;
                    if (qb != pb) {
                        return qb < pb ? leaves[leftmostLeafId(in)].prev : rightmostLeafId(in);
                    }
                }
                if (slen - depth < pLen) return leaves[leftmostLeafId(in)].prev;
                depth += pLen;
            }
            if (depth == slen) {
                return (in.endLeafId >= 0) ? in.endLeafId : leaves[leftmostLeafId(in)].prev;
            }
            int b = s.charAt(depth);
            if (b > 0x7F) return rightmostLeafId(in);
            Object next = in.findExact(b);
            if (next != null) {
                cur = next;
                depth++;
                continue;
            }
            Object prev = in.findPrevChild(b);
            if (prev != null) return rightmostLeafId(prev);
            if (in.endLeafId >= 0) return in.endLeafId;
            return leaves[leftmostLeafId(in)].prev;
        }
        AnchorLeaf leaf = (AnchorLeaf) cur;
        int lim = Math.min(slen, leaf.anchorLen);
        for (int i = depth; i < lim; i++) {
            int qb = s.charAt(i);
            int ab = arena[leaf.anchorOff + i] & 0xFF;
            if (qb != ab) return qb > ab ? leaf.leafId : leaves[leaf.leafId].prev;
        }
        return (slen >= leaf.anchorLen) ? leaf.leafId : leaves[leaf.leafId].prev;
    }

    private int floorLeafBytes(byte[] key) {
        int klen = key.length;
        Object cur = artRoot;
        int depth = 0;
        byte[] arena = this.anchorArena;
        while (cur instanceof InnerNode in) {
            int pLen = in.prefLen;
            if (pLen > 0) {
                int lim = Math.min(klen - depth, pLen);
                for (int i = 0; i < lim; i++) {
                    int qb = key[depth + i] & 0xFF;
                    int pb = arena[in.prefOff + i] & 0xFF;
                    if (qb != pb) {
                        return qb < pb ? leaves[leftmostLeafId(in)].prev : rightmostLeafId(in);
                    }
                }
                if (klen - depth < pLen) return leaves[leftmostLeafId(in)].prev;
                depth += pLen;
            }
            if (depth == klen) {
                return (in.endLeafId >= 0) ? in.endLeafId : leaves[leftmostLeafId(in)].prev;
            }
            int b = key[depth] & 0xFF;
            Object next = in.findExact(b);
            if (next != null) {
                cur = next;
                depth++;
                continue;
            }
            Object prev = in.findPrevChild(b);
            if (prev != null) return rightmostLeafId(prev);
            if (in.endLeafId >= 0) return in.endLeafId;
            return leaves[leftmostLeafId(in)].prev;
        }
        AnchorLeaf leaf = (AnchorLeaf) cur;
        int lim = Math.min(klen, leaf.anchorLen);
        for (int i = depth; i < lim; i++) {
            int qb = key[i] & 0xFF;
            int ab = arena[leaf.anchorOff + i] & 0xFF;
            if (qb != ab) return qb > ab ? leaf.leafId : leaves[leaf.leafId].prev;
        }
        return (klen >= leaf.anchorLen) ? leaf.leafId : leaves[leaf.leafId].prev;
    }

    private static void mergeSort(int[] order, int[] scratch, int lo, int hi, byte[][] canon) {
        int len = hi - lo;
        if (len <= 16) {
            for (int i = lo + 1; i < hi; i++) {
                int keyIdx = order[i];
                byte[] kb = canon[keyIdx];
                int j = i - 1;
                while (j >= lo && Arrays.compareUnsigned(canon[order[j]], kb) > 0) {
                    order[j + 1] = order[j];
                    j--;
                }
                order[j + 1] = keyIdx;
            }
            return;
        }
        int mid = (lo + hi) >>> 1;
        mergeSort(order, scratch, lo, mid, canon);
        mergeSort(order, scratch, mid, hi, canon);
        if (Arrays.compareUnsigned(canon[order[mid - 1]], canon[order[mid]]) <= 0) return;
        int i = lo, j = mid, k = lo;
        while (i < mid && j < hi) {
            if (Arrays.compareUnsigned(canon[order[i]], canon[order[j]]) <= 0) scratch[k++] = order[i++];
            else scratch[k++] = order[j++];
        }
        while (i < mid) scratch[k++] = order[i++];
        while (j < hi) scratch[k++] = order[j++];
        System.arraycopy(scratch, lo, order, lo, len);
    }

    private static final class ByteArenaBuilder {
        byte[] buf;
        int pos;

        ByteArenaBuilder(int initCap) {
            this.buf = new byte[Math.max(16, initCap)];
        }

        void append(byte[] src, int off, int len) {
            if (len == 0) return;
            int need = pos + len;
            if (need > buf.length) {
                buf = Arrays.copyOf(buf, Math.max(need, buf.length << 1));
            }
            System.arraycopy(src, off, buf, pos, len);
            pos = need;
        }
    }
}

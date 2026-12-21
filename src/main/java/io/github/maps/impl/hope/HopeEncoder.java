package io.github.maps.impl.hope;

import io.github.maps.impl.onpair.OnPair16Encoder;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.IOException;
import java.io.UncheckedIOException;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.PriorityQueue;

/**
 * High-speed Order-Preserving Encoder (HOPE, Zhang et al. SIGMOD 2020) supporting both:
 * <ul>
 *   <li>{@link Mode#SINGLE_CHAR}: Hu-Tucker optimal order-preserving codebook over active bytes +
 *       {@code END_OF_KEY (0)}. L1-resident {@code int[256]} table ({@code 1 KiB}), fastest encode.</li>
 *   <li>{@link Mode#ALM}: Interval-completed multi-char prefix dictionary trained via greedy
 *       highest-frequency leaf splitting + Hu-Tucker order-preserving bit codes. Provably
 *       order-preserving on ALL strings (HOPE Theorem 1, formally verified in {@code formal/hope/}).</li>
 * </ul>
 *
 * <p>All encoded bitstreams include an explicit prefix-free {@code END_OF_KEY} codeword and are
 * packed MSB-first with trailing zero-bit padding to a byte boundary. Distinct keys always diverge
 * strictly before the end of the shorter padded {@code byte[]}, so unsigned byte-array comparison
 * preserves exact UTF-8/ASCII lexicographic order with zero extra terminator byte.
 */
public final class HopeEncoder {

    public enum Mode {
        SINGLE_CHAR,
        ALM,
        OPT_HOPE,
        OPT_HOPE_12,
        ONPAIR16_HOPE
    }

    /**
     * Exact multi-byte prefix seed harvested from an existing ART {@code Node1} chain, paired with
     * the exact subtree leaf count ({@code weight}) sharing that prefix.
     */
    public static final class SeedPrefix {
        public final byte[] bytes;
        public final int weight;

        public SeedPrefix(byte[] bytes, int weight) {
            this.bytes = bytes;
            this.weight = weight;
        }
    }

    private static final int MAX_CODE_LEN = 20;
    private static final int END_SYM = 0;

    private final Mode mode;
    private final boolean allFastAscii;

    // Single-Char fast encode table: (len << 24) | code, or 0 if byte never occurred in training
    private final int[] singleCodes;

    // ALM flat encoder trie (null in SINGLE_CHAR mode)
    // Node types:
    //   almNodeChildOff[u] < 0 : LEAF with rank = ~almNodeChildOff[u] (and code = rankCodes[rank])
    //   almNodeChildOff[u] >= 0: INTERNAL node with `cnt = almNodeChildCnt[u]` exact child bytes at
    //                            `almEdgeByte[off .. off + cnt - 1]` (strictly ascending),
    //                            exact child node IDs at `almEdgeChild[off .. off + cnt - 1]`,
    //                            and `cnt + 1` escape leaf ranks at `almEscRank[escOff .. escOff + cnt]`.
    private final int[] almRootNode;     // 256-entry direct dispatch from root for byte 0..255 (-1 if absent)
    private final int[] almNodeChildOff; // >= 0: edge offset, < 0: leaf rank = ~val
    private final int[] almNodeChildCnt;
    private final int[] almNodeEscOff;
    private final byte[] almEdgeByte;
    private final int[] almEdgeChild;
    private final int[] almEscRank;
    private final int[] rankCodes;       // rank -> (len << 24) | code

    // Compact flat binary decode trie for lossless reconstruction in forEach / entrySet
    // Negative entry = ~(tokenIndex), non-negative = child node index (each node is 2 ints: left, right)
    private final int[] decNodes;
    private final byte[] decTokenArena;  // concatenated decoded token bytes
    private final int[] decTokenOff;     // tokenIndex -> start offset in decTokenArena
    private final short[] decTokenLen;   // tokenIndex -> length (-1 for END_OF_KEY token)

    private HopeEncoder(Mode mode, boolean allFastAscii, int[] singleCodes,
                        int[] almRootNode, int[] almNodeChildOff, int[] almNodeChildCnt, int[] almNodeEscOff,
                        byte[] almEdgeByte, int[] almEdgeChild, int[] almEscRank, int[] rankCodes,
                        int[] decNodes, byte[] decTokenArena, int[] decTokenOff, short[] decTokenLen) {
        this.mode = mode;
        this.allFastAscii = allFastAscii;
        this.singleCodes = singleCodes;
        this.almRootNode = almRootNode;
        this.almNodeChildOff = almNodeChildOff;
        this.almNodeChildCnt = almNodeChildCnt;
        this.almNodeEscOff = almNodeEscOff;
        this.almEdgeByte = almEdgeByte;
        this.almEdgeChild = almEdgeChild;
        this.almEscRank = almEscRank;
        this.rankCodes = rankCodes;
        this.decNodes = decNodes;
        this.decTokenArena = decTokenArena;
        this.decTokenOff = decTokenOff;
        this.decTokenLen = decTokenLen;
    }

    public Mode mode() {
        return mode;
    }

    public boolean isAllFastAscii() {
        return allFastAscii;
    }

    /* ===================== Training (Single-Char & ALM) ===================== */

    public static HopeEncoder train(String[] keys, int count, Mode mode) {
        return train(keys, count, mode, false);
    }

    /**
     * Trains a HOPE encoder from {@code keys[0..count-1]}.
     *
     * @param universalAscii if {@code true}, seeds every ASCII byte {@code 2..127} with minimum
     *                       weight 1 so future mutable insertions containing ASCII characters
     *                       unseen in the training sample remain encodable.
     */
    public static HopeEncoder train(String[] keys, int count, Mode mode, boolean universalAscii) {
        boolean fastAscii = true;
        for (int i = 0; i < count; i++) {
            if (!isFastAscii(keys[i])) {
                fastAscii = false;
                break;
            }
        }
        if (mode == Mode.SINGLE_CHAR || count == 0) {
            return trainSingleChar(keys, count, fastAscii, universalAscii);
        }
        if (mode == Mode.OPT_HOPE || mode == Mode.OPT_HOPE_12 || mode == Mode.ONPAIR16_HOPE) {
            return trainOptHopeFromStrings(keys, count, fastAscii, universalAscii, mode);
        }
        return trainAlm(keys, count, fastAscii, universalAscii);
    }

    /**
     * Trains a HOPE encoder specifically on post-LCP leaf suffixes (sampling up to 4,096 keys,
     * sorting them, and stripping per-block 32-key LCPs) so Hu-Tucker assigns its shortest bit
     * codes to the suffix alphabet actually stored inside prefix-compressed leaves.
     */
    public static HopeEncoder trainSuffixes(String[] keys, int count, Mode mode, boolean universalAscii) {
        if (count <= 2) {
            return train(keys, count, mode, universalAscii);
        }
        int sampleLimit = Math.min(count, 4096);
        int step = Math.max(1, count / sampleLimit);
        String[] sample = new String[sampleLimit];
        int sCount = 0;
        for (int i = 0; i < count && sCount < sampleLimit; i += step) {
            sample[sCount++] = keys[i];
        }
        Arrays.sort(sample, 0, sCount);

        final int blockSize = 32;
        String[] suffixes = new String[sCount];
        for (int bStart = 0; bStart < sCount; bStart += blockSize) {
            int bEnd = Math.min(sCount, bStart + blockSize);
            String first = sample[bStart];
            String last = sample[bEnd - 1];
            int lim = Math.min(first.length(), last.length());
            int lcp = 0;
            while (lcp < lim && first.charAt(lcp) == last.charAt(lcp)) {
                lcp++;
            }
            for (int i = bStart; i < bEnd; i++) {
                suffixes[i] = sample[i].substring(lcp);
            }
        }
        return train(suffixes, sCount, mode, universalAscii);
    }

    /**
     * Trains an exact, zero-sampling {@link Mode#SINGLE_CHAR} Hu-Tucker encoder directly from a
     * 256-entry byte frequency histogram (e.g., accumulated during an ART DFS).
     */
    public static HopeEncoder trainSingleCharFromHistogram(long[] byteFreqs, boolean fastAscii) {
        int[] activeBytes = new int[256];
        long[] activeWeights = new long[256];
        int numSyms = 0;
        for (int b = 0; b < 256; b++) {
            long w = (b == END_SYM) ? Math.max(1L, byteFreqs[b]) : byteFreqs[b];
            if (w > 0) {
                activeBytes[numSyms] = b;
                activeWeights[numSyms] = w;
                numSyms++;
            }
        }
        activeBytes = Arrays.copyOf(activeBytes, numSyms);
        activeWeights = Arrays.copyOf(activeWeights, numSyms);

        int[] codes = buildHuTuckerCodes(activeWeights);
        int[] singleCodes = new int[256];
        byte[] tokArena = new byte[numSyms];
        int[] tokOff = new int[numSyms];
        short[] tokLen = new short[numSyms];
        int arenaPos = 0;
        for (int r = 0; r < numSyms; r++) {
            int b = activeBytes[r];
            singleCodes[b] = codes[r];
            tokOff[r] = arenaPos;
            if (b == END_SYM) {
                tokLen[r] = -1;
            } else {
                tokArena[arenaPos++] = (byte) b;
                tokLen[r] = 1;
            }
        }
        tokArena = Arrays.copyOf(tokArena, arenaPos);
        int[] decNodes = buildDecodeTrie(codes);

        return new HopeEncoder(Mode.SINGLE_CHAR, fastAscii, singleCodes,
                null, null, null, null, null, null, null, codes,
                decNodes, tokArena, tokOff, tokLen);
    }

    /**
     * Trains an interval-completed {@link Mode#ALM} encoder directly from exact ART statistics:
     * <ol>
     *   <li>100%-coverage active alphabet from exact {@code byteFreqs[0..255]}.</li>
     *   <li>Direct trie seeding from merged {@code Node1} chains ({@code seeds}) ordered by
     *       {@code weight * (len - 1)} saved-byte potential (zero multi-round prefix discovery).</li>
     *   <li>Optional lightweight suffix-sample expansion (up to 6 rounds on short post-divergence
     *       tails) to also capture frequent unshared suffix patterns (e.g., UUID hex pairs).</li>
     *   <li>Exact interval-completed rank assignment + Hu-Tucker bit codes (HOPE Theorem 1).</li>
     * </ol>
     */
    public static HopeEncoder trainAlmFromArtSeeds(long[] byteFreqs,
                                                   List<SeedPrefix> seeds,
                                                   byte[][] suffixSamples,
                                                   int suffixSampleCount,
                                                   long totalEntries,
                                                   boolean fastAscii) {
        final int MAX_TOKEN_LEN = 16;
        final int MAX_SYMBOLS = 512;
        final int SEED_BUDGET = (suffixSampleCount > 0) ? 384 : (MAX_SYMBOLS - 4);

        // Step 1: Initial 1-level trie covering 100% of active bytes + END_SYM
        BuilderNode root = new BuilderNode(new byte[0], 0);
        root.isLeaf = false;
        int symbolCount = 0;
        for (int b = 0; b < 256; b++) {
            if (b == END_SYM || byteFreqs[b] > 0) {
                byte[] tok = (b == END_SYM) ? new byte[0] : new byte[]{(byte) b};
                BuilderNode leaf = new BuilderNode(tok, 1);
                leaf.isEnd = (b == END_SYM);
                root.children[b] = leaf;
                symbolCount++;
            }
        }

        // Step 2: Seed ALM trie directly from highest-leverage Node1 chains
        if (seeds != null && !seeds.isEmpty()) {
            List<SeedPrefix> ordered = new ArrayList<>(seeds);
            ordered.sort((a, b) -> Long.compare(
                    (long) b.weight * Math.max(1, b.bytes.length - 1),
                    (long) a.weight * Math.max(1, a.bytes.length - 1)));
            for (SeedPrefix sp : ordered) {
                if (symbolCount >= SEED_BUDGET - 2) break;
                byte[] sb = sp.bytes;
                if (sb.length < 2) continue;
                int off = 0;
                while (off + 1 < sb.length && symbolCount < SEED_BUDGET - 2) {
                    int chunkLen = Math.min(MAX_TOKEN_LEN, sb.length - off);
                    // Insert sb[off .. off + chunkLen) along root -> ...
                    int b0 = sb[off] & 0xFF;
                    BuilderNode cur = root.children[b0];
                    if (cur == null || cur.isEnd) {
                        off += chunkLen;
                        continue;
                    }
                    for (int j = 1; j < chunkLen; j++) {
                        int cb = sb[off + j] & 0xFF;
                        if (cb == END_SYM) break;
                        BuilderNode next = cur.children[cb];
                        if (next == null) {
                            // Adding 1 new child edge adds +2 symbols (1 new child + 1 or 2 escape leaves - 0 or 1 old leaf)
                            if (symbolCount + 2 > SEED_BUDGET) break;
                            byte[] ctok = Arrays.copyOf(cur.token, cur.token.length + 1);
                            ctok[cur.token.length] = (byte) cb;
                            next = new BuilderNode(ctok, cur.depth + 1);
                            cur.children[cb] = next;
                            cur.isLeaf = false;
                            symbolCount += 2;
                        }
                        cur = next;
                    }
                    off += chunkLen;
                }
            }
            rebuildEdgeBytes(root);
        }

        // Step 3: Optional lightweight expansion on unshared suffix tails (helps UUID / post-divergence tokens)
        if (suffixSamples != null && suffixSampleCount > 0 && symbolCount < MAX_SYMBOLS - 4) {
            int maxRounds = (seeds == null || seeds.isEmpty()) ? 14 : 6;
            for (int round = 0; round < maxRounds && symbolCount < MAX_SYMBOLS - 4; round++) {
                resetBuilderCounts(root);
                for (int si = 0; si < suffixSampleCount; si++) {
                    byte[] s = suffixSamples[si];
                    int pos = 0;
                    int len = s.length;
                    while (pos < len) {
                        BuilderNode cur = root.children[s[pos] & 0xFF];
                        if (cur == null) {
                            pos++;
                            continue;
                        }
                        pos++;
                        while (!cur.isLeaf) {
                            int nb = (pos < len) ? (s[pos] & 0xFF) : END_SYM;
                            BuilderNode next = cur.children[nb];
                            if (next != null) {
                                cur = next;
                                if (pos < len) pos++;
                            } else {
                                break;
                            }
                        }
                        cur.freq++;
                        if (cur.isLeaf && !cur.isEnd && cur.depth < MAX_TOKEN_LEN && pos < len) {
                            int nb = s[pos] & 0xFF;
                            if (cur.nextFreq == null) cur.nextFreq = new int[256];
                            cur.nextFreq[nb]++;
                        }
                    }
                }
                List<BuilderNode> leaves = new ArrayList<>();
                collectExpandableLeaves(root, MAX_TOKEN_LEN, leaves);
                if (leaves.isEmpty()) break;
                leaves.sort((a, b) -> Integer.compare(b.bestNextFreq(), a.bestNextFreq()));

                int expandedThisRound = 0;
                for (BuilderNode cand : leaves) {
                    if (symbolCount >= MAX_SYMBOLS - 4 || expandedThisRound >= 8) break;
                    int bestF = cand.bestNextFreq();
                    if (bestF < Math.max(8, suffixSampleCount / 128)) break;

                    int minChildF = Math.max(Math.max(8, suffixSampleCount / 128), cand.freq / 6);
                    int[] chosen = new int[4];
                    int chosenCnt = 0;
                    for (int b = 1; b < 256; b++) {
                        if (cand.nextFreq[b] >= minChildF) {
                            if (chosenCnt < 4) {
                                chosen[chosenCnt++] = b;
                            } else {
                                int minIdx = 0;
                                for (int k = 1; k < 4; k++) {
                                    if (cand.nextFreq[chosen[k]] < cand.nextFreq[chosen[minIdx]]) minIdx = k;
                                }
                                if (cand.nextFreq[b] > cand.nextFreq[chosen[minIdx]]) {
                                    chosen[minIdx] = b;
                                }
                            }
                        }
                    }
                    if (chosenCnt == 0) continue;
                    Arrays.sort(chosen, 0, chosenCnt);

                    int delta = 2 * chosenCnt;
                    if (symbolCount + delta > MAX_SYMBOLS) continue;

                    cand.isLeaf = false;
                    cand.edgeBytes = Arrays.copyOf(chosen, chosenCnt);
                    cand.escFreqs = new long[chosenCnt + 1];
                    for (int k = 0; k < chosenCnt; k++) {
                        int cb = chosen[k];
                        byte[] ctok = Arrays.copyOf(cand.token, cand.token.length + 1);
                        ctok[cand.token.length] = (byte) cb;
                        cand.children[cb] = new BuilderNode(ctok, cand.depth + 1);
                    }
                    symbolCount += delta;
                    expandedThisRound++;
                }
                if (expandedThisRound == 0) break;
            }
        }

        // Step 4: Assign strictly ascending ranks + compile flat ALM arrays
        List<byte[]> rankTokens = new ArrayList<>(symbolCount);
        List<Boolean> rankIsEnd = new ArrayList<>(symbolCount);
        List<BuilderNode> flatNodes = new ArrayList<>();
        assignRanksAndFlatten(root, rankTokens, rankIsEnd, flatNodes);
        int numRanks = rankTokens.size();

        int[] almRootNode = new int[256];
        Arrays.fill(almRootNode, -1);
        for (int b = 0; b < 256; b++) {
            if (root.children[b] != null) {
                almRootNode[b] = root.children[b].nodeId;
            }
        }
        int numNodes = flatNodes.size();
        int[] nodeChildOff = new int[numNodes];
        int[] nodeChildCnt = new int[numNodes];
        int[] nodeEscOff = new int[numNodes];
        int totalEdges = 0;
        int totalEsc = 0;
        for (BuilderNode bn : flatNodes) {
            if (!bn.isLeaf) {
                totalEdges += bn.edgeBytes.length;
                totalEsc += bn.edgeBytes.length + 1;
            }
        }
        byte[] edgeByte = new byte[totalEdges];
        int[] edgeChild = new int[totalEdges];
        int[] escRank = new int[totalEsc];
        int ePos = 0;
        int escPos = 0;
        for (int nid = 0; nid < numNodes; nid++) {
            BuilderNode bn = flatNodes.get(nid);
            if (bn.isLeaf) {
                nodeChildOff[nid] = ~bn.rank;
            } else {
                nodeChildOff[nid] = ePos;
                nodeChildCnt[nid] = bn.edgeBytes.length;
                nodeEscOff[nid] = escPos;
                for (int k = 0; k < bn.edgeBytes.length; k++) {
                    int cb = bn.edgeBytes[k];
                    edgeByte[ePos] = (byte) cb;
                    edgeChild[ePos] = bn.children[cb].nodeId;
                    ePos++;
                }
                for (int k = 0; k <= bn.edgeBytes.length; k++) {
                    escRank[escPos++] = bn.escRanks[k];
                }
            }
        }

        // Step 5: Exact-scale rank frequency counting from Node1 seeds + scaled suffix samples
        long[] rankFreq = new long[numRanks];
        Arrays.fill(rankFreq, 1L);
        if (seeds != null) {
            for (SeedPrefix sp : seeds) {
                accumulateAlmRankFreqs(sp.bytes, sp.bytes.length, (long) sp.weight * 16L,
                        almRootNode, nodeChildOff, nodeChildCnt, nodeEscOff, edgeByte, edgeChild, escRank, rankFreq);
            }
        }
        if (suffixSamples != null && suffixSampleCount > 0) {
            long sufScale = Math.max(1L, totalEntries / suffixSampleCount) * 16L;
            for (int si = 0; si < suffixSampleCount; si++) {
                byte[] s = suffixSamples[si];
                accumulateAlmRankFreqs(s, s.length, sufScale,
                        almRootNode, nodeChildOff, nodeChildCnt, nodeEscOff, edgeByte, edgeChild, escRank, rankFreq);
            }
        }
        rankFreq[~nodeChildOff[almRootNode[END_SYM]]] += Math.max(1L, totalEntries) * 16L;

        // Step 6: Build Hu-Tucker optimal order-preserving codebook + decode trie
        int[] rankCodes = buildHuTuckerCodes(rankFreq);
        int[] decNodes = buildDecodeTrie(rankCodes);

        int totalTokBytes = 0;
        for (byte[] tb : rankTokens) totalTokBytes += tb.length;
        byte[] tokArena = new byte[totalTokBytes];
        int[] tokOff = new int[numRanks];
        short[] tokLen = new short[numRanks];
        int aPos = 0;
        for (int r = 0; r < numRanks; r++) {
            tokOff[r] = aPos;
            if (rankIsEnd.get(r)) {
                tokLen[r] = -1;
            } else {
                byte[] tb = rankTokens.get(r);
                System.arraycopy(tb, 0, tokArena, aPos, tb.length);
                aPos += tb.length;
                tokLen[r] = (short) tb.length;
            }
        }

        return new HopeEncoder(Mode.ALM, fastAscii, null,
                almRootNode, nodeChildOff, nodeChildCnt, nodeEscOff,
                edgeByte, edgeChild, escRank, rankCodes,
                decNodes, tokArena, tokOff, tokLen);
    }

    /* ===================== Training: OptHOPE & OptHOPE-12 (2D/3D + Bit-Gain Pruning) ===================== */

    private static HopeEncoder trainOptHopeFromStrings(String[] keys, int count, boolean fastAscii,
                                                       boolean universalAscii, Mode mode) {
        long[] byteFreqs = new long[256];
        byteFreqs[END_SYM] = Math.max(1L, count);
        if (universalAscii) {
            for (int b = 2; b <= 127; b++) byteFreqs[b] = 1L;
        }
        int maxSampleBytes = (mode == Mode.ONPAIR16_HOPE) ? (256 * 1024)
                : (mode == Mode.OPT_HOPE_12 ? (128 * 1024) : (64 * 1024));
        int step = Math.max(1, count / (mode == Mode.ONPAIR16_HOPE ? 4096 : 2048));
        byte[][] samples = new byte[Math.min(count, 4096)][];
        int sc = 0;
        int sBytes = 0;
        for (int i = 0; i < count; i++) {
            byte[] raw = fastAscii ? encodeRawUtf8(keys[i]) : encodeCanonicalUtf8(keys[i]);
            for (byte rb : raw) byteFreqs[rb & 0xFF]++;
            if (i % step == 0 && sc < samples.length && sBytes < maxSampleBytes) {
                samples[sc++] = raw;
                sBytes += raw.length;
            }
        }
        if (mode == Mode.ONPAIR16_HOPE) {
            return trainOnPair16HopeFromSamples(samples, sc, byteFreqs, fastAscii);
        }
        return trainOptHopeFromSamples(samples, sc, byteFreqs, fastAscii, mode);
    }

    /**
     * Trains an **OnPair16-backed HOPE** strictly order-preserving encoder ({@code <= 2048}
     * Hu-Tucker symbols):
     * <ol>
     *   <li>Runs single-pass randomized {@link OnPair16Encoder} pair-merging over the sample to
     *       discover high-leverage multi-byte tokens (2..16 bytes) without 5-generation trie rebuilds.</li>
     *   <li>Ranks discovered tokens by empirical byte-saving leverage {@code freq * (len - 1)} and
     *       inserts them into an interval-completed {@code AlmShape} trie (strictly order-preserving
     *       by HOPE Theorem 1 + {@code Hope.numberShape_ordered}).</li>
     *   <li>Prunes dead subtrees via exact sample counting and runs Hu-Tucker entropy coding,
     *       falling back to the 1-level {@code SINGLE_CHAR} codebook if it achieves fewer bits.</li>
     * </ol>
     */
    public static HopeEncoder trainOnPair16HopeFromSamples(byte[][] samples, int sampleCount,
                                                           long[] exactByteFreqs, boolean fastAscii) {
        final int MAX_SYMBOLS = 2048;

        BuilderNode root = new BuilderNode(new byte[0], 0);
        root.isLeaf = false;
        int baseSyms = 0;
        for (int b = 0; b < 256; b++) {
            if (b == END_SYM || exactByteFreqs[b] > 0L) {
                byte[] tok = (b == END_SYM) ? new byte[0] : new byte[]{(byte) b};
                BuilderNode leaf = new BuilderNode(tok, 1);
                leaf.isEnd = (b == END_SYM);
                root.children[b] = leaf;
                baseSyms++;
            }
        }
        if (sampleCount == 0 || baseSyms <= 1) {
            return compileBuilderToEncoder(root, samples, sampleCount, fastAscii, Mode.ONPAIR16_HOPE);
        }

        // Baseline 1-level SINGLE_CHAR bit cost on sample for monotonic safety
        CompiledBuilder baseCb = compileBuilderWithMeta(root, samples, sampleCount, fastAscii, Mode.ONPAIR16_HOPE);
        long baseBits = measureSampleEncodedBits(baseCb.encoder, samples, sampleCount);

        // Step 1: Discover multi-byte tokens (<= 16 B) via single-pass OnPair16
        long sampleBytes = 0L;
        for (int i = 0; i < sampleCount; i++) sampleBytes += samples[i].length;
        int threshold = Math.max(3, OnPair16Encoder.computePaperThreshold(sampleBytes));
        OnPair16Encoder onPair = OnPair16Encoder.trainFromSamples(
                samples, sampleCount, 8192, threshold, OnPair16Encoder.MAX_TOKEN_LEN);
        int[] tokFreq = onPair.measureTokenFrequencies(samples, sampleCount);
        int nTok = onPair.tokenCount();

        // Step 2: Collect valid multi-byte tokens (no END_SYM=0 byte) ranked by freq * (len - 1)
        List<SeedPrefix> cands = new ArrayList<>(Math.max(16, nTok - 256));
        for (int id = 256; id < nTok; id++) {
            int f = tokFreq[id];
            if (f < 2) continue;
            byte[] tb = onPair.tokenBytes(id);
            if (tb.length < 2) continue;
            boolean hasEnd = false;
            for (byte b : tb) {
                if (b == END_SYM) {
                    hasEnd = true;
                    break;
                }
            }
            if (hasEnd) continue;
            cands.add(new SeedPrefix(tb, f));
        }
        cands.sort((a, b) -> Long.compare(
                (long) b.weight * (b.bytes.length - 1),
                (long) a.weight * (a.bytes.length - 1)));

        int curSyms = baseSyms;
        for (SeedPrefix sp : cands) {
            if (curSyms >= MAX_SYMBOLS - 2) break;
            int added = countNewSymbolsForPath(root, sp.bytes);
            if (added > 0 && curSyms + added <= MAX_SYMBOLS) {
                insertPathIntoBuilder(root, sp.bytes);
                curSyms += added;
            }
        }

        // Step 3: Compile once, prune dead subtrees (preserves AlmOrdered), recompile final Hu-Tucker
        rebuildEdgeBytes(root);
        CompiledBuilder cb1 = compileBuilderWithMeta(root, samples, sampleCount, fastAscii, Mode.ONPAIR16_HOPE);
        int[] rankCount = new int[cb1.numRanks];
        int[] tokBuf = new int[512];
        for (int si = 0; si < sampleCount; si++) {
            byte[] s = samples[si];
            if (s.length + 2 > tokBuf.length) tokBuf = new int[Math.max(s.length + 2, tokBuf.length << 1)];
            int tc = tokenizeSample(s, s.length, cb1.encoder, tokBuf);
            for (int ti = 0; ti < tc; ti++) rankCount[tokBuf[ti]]++;
            int endRank = ~cb1.encoder.almNodeChildOff[cb1.encoder.almRootNode[END_SYM]];
            rankCount[endRank]++;
        }
        pruneDeadSubtrees(root, rankCount);
        rebuildEdgeBytes(root);

        CompiledBuilder finalCb = compileBuilderWithMeta(root, samples, sampleCount, fastAscii, Mode.ONPAIR16_HOPE);
        long finalBits = measureSampleEncodedBits(finalCb.encoder, samples, sampleCount);
        return (finalBits < baseBits) ? finalCb.encoder : baseCb.encoder;
    }

    private static long measureSampleEncodedBits(HopeEncoder enc, byte[][] samples, int sampleCount) {
        long bits = 0L;
        int[] tokBuf = new int[512];
        int[] rc = enc.rankCodes;
        int endRank = ~enc.almNodeChildOff[enc.almRootNode[END_SYM]];
        int endBits = rc[endRank] >>> 24;
        for (int si = 0; si < sampleCount; si++) {
            byte[] s = samples[si];
            if (s.length + 2 > tokBuf.length) tokBuf = new int[Math.max(s.length + 2, tokBuf.length << 1)];
            int tc = tokenizeSample(s, s.length, enc, tokBuf);
            for (int ti = 0; ti < tc; ti++) {
                bits += (rc[tokBuf[ti]] >>> 24);
            }
            bits += endBits;
        }
        return bits;
    }

    /**
     * Trains an **OptHOPE** ({@code <= 512} symbols) or **OptHOPE-12** ({@code <= 2048} symbols)
     * strictly order-preserving encoder (HOPE Theorem 1 + {@code formal/hope/Hope/OptHope.lean}):
     * <ol>
     *   <li>100%-coverage active alphabet seeded from {@code exactByteFreqs[0..255]}.</li>
     *   <li>Multi-generation 2D pair + **3D triple** multi-token merging scored by exact
     *       **Hu-Tucker bit savings** per added trie rank.</li>
     *   <li>Bottom-up dead-edge &amp; low-gain subtree pruning (preserving {@code AlmOrdered} via
     *       {@code Hope.numberShape_ordered}).</li>
     *   <li>Monotonic best-generation selection minimizing actual encoded sample bits.</li>
     * </ol>
     */
    public static HopeEncoder trainOptHopeFromSamples(byte[][] samples, int sampleCount,
                                                      long[] exactByteFreqs, boolean fastAscii,
                                                      Mode mode) {
        final int MAX_TOKEN_LEN = 16;
        final int MAX_SYMBOLS = (mode == Mode.OPT_HOPE_12) ? 2048 : 512;

        // Step 1: Build complete 1-level trie over all active bytes + END_SYM
        BuilderNode root = new BuilderNode(new byte[0], 0);
        root.isLeaf = false;
        int baseSyms = 0;
        for (int b = 0; b < 256; b++) {
            if (b == END_SYM || exactByteFreqs[b] > 0L) {
                byte[] tok = (b == END_SYM) ? new byte[0] : new byte[]{(byte) b};
                BuilderNode leaf = new BuilderNode(tok, 1);
                leaf.isEnd = (b == END_SYM);
                root.children[b] = leaf;
                baseSyms++;
            }
        }
        if (sampleCount == 0 || baseSyms <= 1) {
            return compileBuilderToEncoder(root, samples, sampleCount, fastAscii, mode);
        }

        HopeEncoder bestEnc = null;
        long bestBits = Long.MAX_VALUE;
        int[] tokBuf = new int[512];

        final int GENERATIONS = 5;
        for (int gen = 0; gen < GENERATIONS; gen++) {
            rebuildEdgeBytes(root);
            // Compile current trie + Hu-Tucker codebook to obtain exact bit lengths & rank IDs
            CompiledBuilder cb = compileBuilderWithMeta(root, samples, sampleCount, fastAscii, mode);
            HopeEncoder curEnc = cb.encoder;
            int numRanks = cb.numRanks;
            int[] rankCodes = curEnc.rankCodes;

            // Measure exact encoded bits on full sample + collect 1D, 2D pair, and 3D triple stats
            long totalBits = 0L;
            long totalTokens = 0L;
            int[] rankCount = new int[numRanks];
            OptLongIntMap pairCounts = new OptLongIntMap(8192);
            OptLongIntMap tripleCounts = new OptLongIntMap(16384);

            for (int si = 0; si < sampleCount; si++) {
                byte[] s = samples[si];
                int slen = s.length;
                if (slen + 2 > tokBuf.length) {
                    tokBuf = new int[Math.max(slen + 2, tokBuf.length << 1)];
                }
                int tCnt = tokenizeSample(s, slen, curEnc, tokBuf);
                int prev2 = -1;
                int prev1 = -1;
                for (int ti = 0; ti < tCnt; ti++) {
                    int r = tokBuf[ti];
                    totalBits += (rankCodes[r] >>> 24);
                    totalTokens++;
                    rankCount[r]++;
                    if (prev1 >= 0 && !cb.rankIsEnd[r] && !cb.rankIsEnd[prev1]) {
                        int l1 = cb.rankTokens[prev1].length;
                        int l0 = cb.rankTokens[r].length;
                        if (l1 > 0 && l0 > 0 && l1 + l0 <= MAX_TOKEN_LEN) {
                            pairCounts.increment(((long) prev1 << 16) | r);
                        }
                        if (prev2 >= 0 && !cb.rankIsEnd[prev2]) {
                            int l2 = cb.rankTokens[prev2].length;
                            if (l2 > 0 && l2 + l1 + l0 <= MAX_TOKEN_LEN) {
                                tripleCounts.increment(((long) prev2 << 32) | ((long) prev1 << 16) | r);
                            }
                        }
                    }
                    prev2 = prev1;
                    prev1 = r;
                }
                // Add END_OF_KEY bits for string terminator
                int endRank = ~curEnc.almNodeChildOff[curEnc.almRootNode[END_SYM]];
                totalBits += (rankCodes[endRank] >>> 24);
                rankCount[endRank]++;
            }

            if (totalBits < bestBits) {
                bestBits = totalBits;
                bestEnc = curEnc;
            }
            if (gen == GENERATIONS - 1) {
                break;
            }

            // Step 2a: Prune dead child edges (subtree total count == 0) to reclaim Hu-Tucker code space!
            if (gen >= 1) {
                pruneDeadSubtrees(root, rankCount);
                rebuildEdgeBytes(root);
            }
            int currentSymbols = countTrieSymbols(root);

            // Step 2b: Score 2D pairs and 3D triples by exact Hu-Tucker bit savings
            final long totTokFinal = Math.max(1L, totalTokens);
            List<MergeCand> merges = new ArrayList<>(512);
            final int minFreq = Math.max(3, sampleCount / 256);

            pairCounts.forEach((pKey, freq) -> {
                if (freq < minFreq) return;
                int r0 = (int) ((pKey >>> 16) & 0xFFFFL);
                int r1 = (int) (pKey & 0xFFFFL);
                byte[] b0 = cb.rankTokens[r0];
                byte[] b1 = cb.rankTokens[r1];
                int catLen = b0.length + b1.length;
                if (catLen < 2 || catLen > MAX_TOKEN_LEN) return;
                int oldBits = (rankCodes[r0] >>> 24) + (rankCodes[r1] >>> 24);
                int estNewBits = estimateCodeBits(freq, totTokFinal);
                int savedPerOcc = oldBits - estNewBits;
                if (savedPerOcc <= 0) return;
                byte[] cat = new byte[catLen];
                System.arraycopy(b0, 0, cat, 0, b0.length);
                System.arraycopy(b1, 0, cat, b0.length, b1.length);
                merges.add(new MergeCand(cat, (long) freq * savedPerOcc, freq));
            });

            tripleCounts.forEach((tKey, freq) -> {
                if (freq < minFreq) return;
                int r0 = (int) ((tKey >>> 32) & 0xFFFFL);
                int r1 = (int) ((tKey >>> 16) & 0xFFFFL);
                int r2 = (int) (tKey & 0xFFFFL);
                byte[] b0 = cb.rankTokens[r0];
                byte[] b1 = cb.rankTokens[r1];
                byte[] b2 = cb.rankTokens[r2];
                int catLen = b0.length + b1.length + b2.length;
                if (catLen < 3 || catLen > MAX_TOKEN_LEN) return;
                int oldBits = (rankCodes[r0] >>> 24) + (rankCodes[r1] >>> 24) + (rankCodes[r2] >>> 24);
                int estNewBits = estimateCodeBits(freq, totTokFinal);
                int savedPerOcc = oldBits - estNewBits;
                if (savedPerOcc <= 0) return;
                byte[] cat = new byte[catLen];
                System.arraycopy(b0, 0, cat, 0, b0.length);
                System.arraycopy(b1, 0, cat, b0.length, b1.length);
                System.arraycopy(b2, 0, cat, b0.length + b1.length, b2.length);
                merges.add(new MergeCand(cat, (long) freq * savedPerOcc, freq));
            });

            if (merges.isEmpty()) {
                break;
            }

            // Rank candidates by bit-savings per newly added trie symbol slot!
            merges.sort((a, b) -> Long.compare(b.bitGain, a.bitGain));

            int budgetThisGen = Math.min(MAX_SYMBOLS,
                    (gen == 0) ? (baseSyms + (MAX_SYMBOLS - baseSyms) / 2)
                               : (gen == 1 ? (baseSyms + ((MAX_SYMBOLS - baseSyms) * 3) / 4) : MAX_SYMBOLS));
            int addedAny = 0;
            for (MergeCand mc : merges) {
                if (currentSymbols >= budgetThisGen - 2) break;
                int needed = countNewSymbolsForPath(root, mc.bytes);
                if (needed <= 0) continue; // already in trie
                if (currentSymbols + needed > budgetThisGen) continue;
                // Require meaningful bit-saving per added rank (avoid bloating trie with noisy paths)
                if (mc.bitGain < (long) needed * Math.max(12L, sampleCount / 64L)) continue;
                insertPathIntoBuilder(root, mc.bytes);
                currentSymbols += needed;
                addedAny++;
                if (addedAny >= (MAX_SYMBOLS >>> 2)) break;
            }
            if (addedAny == 0) {
                break;
            }
        }
        return bestEnc;
    }

    private record MergeCand(byte[] bytes, long bitGain, int freq) {}

    private record CompiledBuilder(HopeEncoder encoder, int numRanks, byte[][] rankTokens, boolean[] rankIsEnd) {}

    private static int estimateCodeBits(int freq, long totalTokens) {
        long ratio = Math.max(1L, totalTokens / Math.max(1, freq));
        int log2 = 63 - Long.numberOfLeadingZeros(ratio);
        return Math.max(3, Math.min(MAX_CODE_LEN - 2, log2 + 1));
    }

    private static int tokenizeSample(byte[] s, int len, HopeEncoder enc, int[] outRanks) {
        int[] rootNode = enc.almRootNode;
        int[] childOff = enc.almNodeChildOff;
        int[] childCnt = enc.almNodeChildCnt;
        int[] escOff = enc.almNodeEscOff;
        byte[] edgeByte = enc.almEdgeByte;
        int[] edgeChild = enc.almEdgeChild;
        int[] escRank = enc.almEscRank;

        int pos = 0;
        int out = 0;
        while (pos < len) {
            int nid = rootNode[s[pos] & 0xFF];
            if (nid < 0) {
                pos++;
                continue;
            }
            pos++;
            int r;
            while (true) {
                int off = childOff[nid];
                if (off < 0) {
                    r = ~off;
                    break;
                }
                int nb = (pos < len) ? (s[pos] & 0xFF) : END_SYM;
                int cnt = childCnt[nid];
                int k = 0;
                while (k < cnt && (edgeByte[off + k] & 0xFF) < nb) k++;
                if (k < cnt && (edgeByte[off + k] & 0xFF) == nb) {
                    nid = edgeChild[off + k];
                    if (pos < len) pos++;
                } else {
                    r = escRank[escOff[nid] + k];
                    break;
                }
            }
            outRanks[out++] = r;
        }
        return out;
    }

    /** Bottom-up pruning of dead subtrees (0 occurrences in sample) beneath root's 1-byte children. */
    private static long pruneDeadSubtrees(BuilderNode node, int[] rankCount) {
        if (node.isLeaf) {
            return (node.rank >= 0 && node.rank < rankCount.length) ? rankCount[node.rank] : 0L;
        }
        long total = 0L;
        if (node.escRanks != null) {
            for (int er : node.escRanks) {
                if (er >= 0 && er < rankCount.length) total += rankCount[er];
            }
        }
        for (int b = 0; b < 256; b++) {
            BuilderNode ch = node.children[b];
            if (ch == null) continue;
            long chTotal = pruneDeadSubtrees(ch, rankCount);
            if (node.depth >= 1 && chTotal == 0L) {
                // Dead edge beneath a 1-byte root symbol: safe to prune (never remove root's base alphabet!)
                node.children[b] = null;
            } else {
                total += chTotal;
            }
        }
        return total;
    }

    private static int countTrieSymbols(BuilderNode root) {
        int total = 0;
        for (int b = 0; b < 256; b++) {
            if (root.children[b] != null) {
                total += countSubtreeSymbols(root.children[b]);
            }
        }
        return total;
    }

    private static int countSubtreeSymbols(BuilderNode node) {
        if (node.isLeaf) return 1;
        int cnt = 0;
        int sum = 0;
        for (int b = 0; b < 256; b++) {
            if (node.children[b] != null) {
                cnt++;
                sum += countSubtreeSymbols(node.children[b]);
            }
        }
        return (cnt == 0) ? 1 : (sum + cnt + 1);
    }

    private static int countNewSymbolsForPath(BuilderNode root, byte[] path) {
        if (path.length < 2) return 0;
        BuilderNode cur = root.children[path[0] & 0xFF];
        if (cur == null || cur.isEnd) return 0;
        int added = 0;
        for (int i = 1; i < path.length; i++) {
            int b = path[i] & 0xFF;
            if (b == END_SYM) return 0;
            BuilderNode next = cur.children[b];
            if (next == null) {
                // Adding an edge to a leaf turns 1 leaf into (1 child + 2 escapes = +2 net symbols);
                // adding an edge to an internal node adds (1 child + 1 escape = +2 net symbols).
                added += 2;
                // All remaining suffix bytes will each create a new leaf -> +2 per remaining byte
                added += 2 * (path.length - 1 - i);
                return added;
            }
            cur = next;
        }
        return added;
    }

    private static void insertPathIntoBuilder(BuilderNode root, byte[] path) {
        if (path.length < 2) return;
        BuilderNode cur = root.children[path[0] & 0xFF];
        if (cur == null || cur.isEnd) return;
        for (int i = 1; i < path.length; i++) {
            int b = path[i] & 0xFF;
            if (b == END_SYM) return;
            BuilderNode next = cur.children[b];
            if (next == null) {
                byte[] ctok = Arrays.copyOf(cur.token, cur.token.length + 1);
                ctok[cur.token.length] = (byte) b;
                next = new BuilderNode(ctok, cur.depth + 1);
                cur.children[b] = next;
                cur.isLeaf = false;
            }
            cur = next;
        }
    }

    private static HopeEncoder compileBuilderToEncoder(BuilderNode root, byte[][] samples, int sampleCount,
                                                       boolean fastAscii, Mode mode) {
        return compileBuilderWithMeta(root, samples, sampleCount, fastAscii, mode).encoder;
    }

    private static CompiledBuilder compileBuilderWithMeta(BuilderNode root, byte[][] samples, int sampleCount,
                                                          boolean fastAscii, Mode mode) {
        rebuildEdgeBytes(root);
        List<byte[]> rankTokensList = new ArrayList<>(512);
        List<Boolean> rankIsEndList = new ArrayList<>(512);
        List<BuilderNode> flatNodes = new ArrayList<>();
        assignRanksAndFlatten(root, rankTokensList, rankIsEndList, flatNodes);
        int numRanks = rankTokensList.size();

        int[] almRootNode = new int[256];
        Arrays.fill(almRootNode, -1);
        for (int b = 0; b < 256; b++) {
            if (root.children[b] != null) {
                almRootNode[b] = root.children[b].nodeId;
            }
        }
        int numNodes = flatNodes.size();
        int[] nodeChildOff = new int[numNodes];
        int[] nodeChildCnt = new int[numNodes];
        int[] nodeEscOff = new int[numNodes];
        int totalEdges = 0;
        int totalEsc = 0;
        for (BuilderNode bn : flatNodes) {
            if (!bn.isLeaf) {
                totalEdges += bn.edgeBytes.length;
                totalEsc += bn.edgeBytes.length + 1;
            }
        }
        byte[] edgeByte = new byte[totalEdges];
        int[] edgeChild = new int[totalEdges];
        int[] escRank = new int[totalEsc];
        int ePos = 0;
        int escPos = 0;
        for (int nid = 0; nid < numNodes; nid++) {
            BuilderNode bn = flatNodes.get(nid);
            if (bn.isLeaf) {
                nodeChildOff[nid] = ~bn.rank;
            } else {
                nodeChildOff[nid] = ePos;
                nodeChildCnt[nid] = bn.edgeBytes.length;
                nodeEscOff[nid] = escPos;
                for (int k = 0; k < bn.edgeBytes.length; k++) {
                    int cb = bn.edgeBytes[k];
                    edgeByte[ePos] = (byte) cb;
                    edgeChild[ePos] = bn.children[cb].nodeId;
                    ePos++;
                }
                for (int k = 0; k <= bn.edgeBytes.length; k++) {
                    escRank[escPos++] = bn.escRanks[k];
                }
            }
        }

        // Exact sample rank frequency counting (weight 1L floor for zero-freq escapes)
        long[] rankFreq = new long[numRanks];
        Arrays.fill(rankFreq, 1L);
        for (int si = 0; si < sampleCount; si++) {
            byte[] s = samples[si];
            accumulateAlmRankFreqs(s, s.length, 32L,
                    almRootNode, nodeChildOff, nodeChildCnt, nodeEscOff, edgeByte, edgeChild, escRank, rankFreq);
        }
        int endRank = ~nodeChildOff[almRootNode[END_SYM]];
        rankFreq[endRank] += Math.max(1L, sampleCount) * 32L;

        int[] rankCodes = buildHuTuckerCodes(rankFreq);
        int[] decNodes = buildDecodeTrie(rankCodes);

        byte[][] rankTokens = new byte[numRanks][];
        boolean[] rankIsEnd = new boolean[numRanks];
        int totalTokBytes = 0;
        for (int r = 0; r < numRanks; r++) {
            rankTokens[r] = rankTokensList.get(r);
            rankIsEnd[r] = rankIsEndList.get(r);
            totalTokBytes += rankTokens[r].length;
        }
        byte[] tokArena = new byte[totalTokBytes];
        int[] tokOff = new int[numRanks];
        short[] tokLen = new short[numRanks];
        int aPos = 0;
        for (int r = 0; r < numRanks; r++) {
            tokOff[r] = aPos;
            if (rankIsEnd[r]) {
                tokLen[r] = -1;
            } else {
                byte[] tb = rankTokens[r];
                System.arraycopy(tb, 0, tokArena, aPos, tb.length);
                aPos += tb.length;
                tokLen[r] = (short) tb.length;
            }
        }

        HopeEncoder enc = new HopeEncoder(mode, fastAscii, null,
                almRootNode, nodeChildOff, nodeChildCnt, nodeEscOff,
                edgeByte, edgeChild, escRank, rankCodes,
                decNodes, tokArena, tokOff, tokLen);
        return new CompiledBuilder(enc, numRanks, rankTokens, rankIsEnd);
    }

    /** Fast open-addressing long->int frequency map for OptHOPE 2D/3D token merges. */
    private static final class OptLongIntMap {
        private long[] keys;
        private int[] counts;
        private int mask;
        private int size;

        OptLongIntMap(int initialCap) {
            int cap = Integer.highestOneBit(Math.max(16, initialCap) - 1) << 1;
            this.keys = new long[cap];
            this.counts = new int[cap];
            this.mask = cap - 1;
        }

        void increment(long key) {
            if ((size + 1) * 3 >= keys.length * 2) {
                rehash();
            }
            int idx = mix(key) & mask;
            for (;;) {
                int c = counts[idx];
                if (c == 0) {
                    keys[idx] = key;
                    counts[idx] = 1;
                    size++;
                    return;
                }
                if (keys[idx] == key) {
                    counts[idx] = c + 1;
                    return;
                }
                idx = (idx + 1) & mask;
            }
        }

        private static int mix(long k) {
            long h = (k ^ (k >>> 30)) * 0xBF58476D1CE4E5B9L;
            return (int) (h ^ (h >>> 31));
        }

        private void rehash() {
            int newCap = keys.length << 1;
            long[] nk = new long[newCap];
            int[] nc = new int[newCap];
            int nm = newCap - 1;
            for (int i = 0; i < keys.length; i++) {
                int c = counts[i];
                if (c != 0) {
                    int idx = mix(keys[i]) & nm;
                    while (nc[idx] != 0) idx = (idx + 1) & nm;
                    nk[idx] = keys[i];
                    nc[idx] = c;
                }
            }
            keys = nk;
            counts = nc;
            mask = nm;
        }

        @FunctionalInterface
        interface Visitor {
            void accept(long key, int freq);
        }

        void forEach(Visitor v) {
            for (int i = 0; i < keys.length; i++) {
                int c = counts[i];
                if (c != 0) v.accept(keys[i], c);
            }
        }
    }

    private static void rebuildEdgeBytes(BuilderNode node) {
        int cnt = 0;
        for (int b = 0; b < 256; b++) {
            if (node.children[b] != null) cnt++;
        }
        if (cnt == 0) {
            node.isLeaf = true;
            node.edgeBytes = null;
            return;
        }
        node.isLeaf = false;
        int[] edges = new int[cnt];
        int p = 0;
        for (int b = 0; b < 256; b++) {
            BuilderNode ch = node.children[b];
            if (ch != null) {
                edges[p++] = b;
                rebuildEdgeBytes(ch);
            }
        }
        node.edgeBytes = edges;
        node.escFreqs = new long[cnt + 1];
    }

    private static void accumulateAlmRankFreqs(byte[] s, int len, long weight,
                                               int[] almRootNode, int[] nodeChildOff, int[] nodeChildCnt,
                                               int[] nodeEscOff, byte[] edgeByte, int[] edgeChild,
                                               int[] escRank, long[] rankFreq) {
        int pos = 0;
        while (pos < len) {
            int nid = almRootNode[s[pos] & 0xFF];
            if (nid < 0) {
                pos++;
                continue;
            }
            pos++;
            int r;
            while (true) {
                int off = nodeChildOff[nid];
                if (off < 0) {
                    r = ~off;
                    break;
                }
                int nb = (pos < len) ? (s[pos] & 0xFF) : END_SYM;
                int cnt = nodeChildCnt[nid];
                int k = 0;
                while (k < cnt && (edgeByte[off + k] & 0xFF) < nb) {
                    k++;
                }
                if (k < cnt && (edgeByte[off + k] & 0xFF) == nb) {
                    nid = edgeChild[off + k];
                    if (pos < len) pos++;
                } else {
                    r = escRank[nodeEscOff[nid] + k];
                    break;
                }
            }
            rankFreq[r] += weight;
        }
    }

    private static HopeEncoder trainSingleChar(String[] keys, int count, boolean fastAscii, boolean universalAscii) {
        long[] freq = new long[256];
        freq[END_SYM] = Math.max(1L, count);
        if (universalAscii) {
            for (int b = 2; b <= 0x7F; b++) {
                freq[b] = 1L;
            }
        }
        int step = Math.max(1, count / 8192);
        for (int i = 0; i < count; i++) {
            String s = keys[i];
            if (fastAscii) {
                int n = s.length();
                if (i % step == 0 || count <= 8192) {
                    for (int j = 0; j < n; j++) {
                        freq[s.charAt(j)]++;
                    }
                } else {
                    // Always record presence of every byte across all keys so encoding never rejects a present key!
                    for (int j = 0; j < n; j++) {
                        int c = s.charAt(j);
                        if (freq[c] == 0) freq[c] = 1;
                    }
                }
            } else {
                byte[] enc = encodeRawUtf8(s);
                for (byte b : enc) {
                    freq[b & 0xFF]++;
                }
            }
        }
        // Collect active bytes in strictly ascending order (END_SYM = 0 is always rank 0)
        int[] activeBytes = new int[256];
        long[] activeWeights = new long[256];
        int numSyms = 0;
        for (int b = 0; b < 256; b++) {
            if (freq[b] > 0) {
                activeBytes[numSyms] = b;
                activeWeights[numSyms] = freq[b];
                numSyms++;
            }
        }
        activeBytes = Arrays.copyOf(activeBytes, numSyms);
        activeWeights = Arrays.copyOf(activeWeights, numSyms);

        int[] codes = buildHuTuckerCodes(activeWeights);
        int[] singleCodes = new int[256];
        byte[] tokArena = new byte[numSyms];
        int[] tokOff = new int[numSyms];
        short[] tokLen = new short[numSyms];
        int arenaPos = 0;
        for (int r = 0; r < numSyms; r++) {
            int b = activeBytes[r];
            singleCodes[b] = codes[r];
            tokOff[r] = arenaPos;
            if (b == END_SYM) {
                tokLen[r] = -1;
            } else {
                tokArena[arenaPos++] = (byte) b;
                tokLen[r] = 1;
            }
        }
        tokArena = Arrays.copyOf(tokArena, arenaPos);
        int[] decNodes = buildDecodeTrie(codes);

        return new HopeEncoder(Mode.SINGLE_CHAR, fastAscii, singleCodes,
                null, null, null, null, null, null, null, codes,
                decNodes, tokArena, tokOff, tokLen);
    }

    /**
     * Trains an interval-completed multi-char HOPE ALM dictionary:
     * 1. Starts with 1-char leaves for every active byte (including {@code END_SYM = 0}).
     * 2. Greedily expands highest-frequency leaves up to a compact L1-friendly budget (max 384
     *    total Hu-Tucker symbols, max token length 16) using interval-completed child partitions
     *    (at most 2 guard escape leaves per split).
     * 3. Re-counts exact token frequencies via greedy tokenization on sampled keys, then runs
     *    Hu-Tucker to assign optimal order-preserving prefix-free bit codes.
     */
    private static HopeEncoder trainAlm(String[] keys, int count, boolean fastAscii, boolean universalAscii) {
        final int MAX_TOKEN_LEN = 16;
        final int MAX_SYMBOLS = 512;
        final int SAMPLE_LIMIT = Math.min(count, 4096);
        final int step = Math.max(1, count / SAMPLE_LIMIT);

        // Step 1: Collect active bytes across ALL keys (100% coverage guaranteed) + build byte samples
        boolean[] present = new boolean[256];
        present[END_SYM] = true;
        if (universalAscii) {
            for (int b = 2; b <= 0x7F; b++) {
                present[b] = true;
            }
        }
        byte[][] samples = new byte[SAMPLE_LIMIT][];
        int sampleCount = 0;
        for (int i = 0; i < count; i++) {
            String s = keys[i];
            if (fastAscii) {
                int n = s.length();
                boolean takeSample = (i % step == 0) && (sampleCount < SAMPLE_LIMIT);
                byte[] sb = takeSample ? new byte[n] : null;
                for (int j = 0; j < n; j++) {
                    int c = s.charAt(j);
                    present[c] = true;
                    if (takeSample) sb[j] = (byte) c;
                }
                if (takeSample) samples[sampleCount++] = sb;
            } else {
                byte[] enc = encodeRawUtf8(s);
                for (byte b : enc) {
                    present[b & 0xFF] = true;
                }
                if ((i % step == 0) && (sampleCount < SAMPLE_LIMIT)) {
                    samples[sampleCount++] = enc;
                }
            }
        }
        samples = Arrays.copyOf(samples, sampleCount);

        // Build initial 1-level builder trie (root -> 1 leaf per active byte)
        BuilderNode root = new BuilderNode(new byte[0], 0);
        root.isLeaf = false;
        int symbolCount = 0;
        for (int b = 0; b < 256; b++) {
            if (present[b]) {
                byte[] tok = (b == END_SYM) ? new byte[0] : new byte[]{(byte) b};
                BuilderNode leaf = new BuilderNode(tok, 1);
                leaf.isEnd = (b == END_SYM);
                root.children[b] = leaf;
                symbolCount++;
            }
        }

        // Step 2: Iteratively greedily split highest-benefit leaves (up to MAX_SYMBOLS)
        // Each round counts token & next-byte frequencies via current greedy tokenization, then
        // expands the top candidate leaves (preferring high-frequency deterministic or few-child splits).
        int maxRounds = 18;
        for (int round = 0; round < maxRounds && symbolCount < MAX_SYMBOLS - 4; round++) {
            resetBuilderCounts(root);
            for (int si = 0; si < sampleCount; si++) {
                byte[] s = samples[si];
                int pos = 0;
                int len = s.length;
                while (pos < len) {
                    BuilderNode cur = root.children[s[pos] & 0xFF];
                    pos++;
                    while (!cur.isLeaf) {
                        int nb = (pos < len) ? (s[pos] & 0xFF) : END_SYM;
                        BuilderNode next = cur.children[nb];
                        if (next != null) {
                            cur = next;
                            if (pos < len) pos++;
                        } else {
                            break;
                        }
                    }
                    cur.freq++;
                    if (cur.isLeaf && !cur.isEnd && cur.depth < MAX_TOKEN_LEN && pos < len) {
                        int nb = s[pos] & 0xFF;
                        if (cur.nextFreq == null) cur.nextFreq = new int[256];
                        cur.nextFreq[nb]++;
                    }
                }
                root.children[END_SYM].freq++;
            }

            // Pick best leaf to expand (highest saved bits heuristic: top next-byte frequency!)
            List<BuilderNode> leaves = new ArrayList<>();
            collectExpandableLeaves(root, MAX_TOKEN_LEN, leaves);
            if (leaves.isEmpty()) break;

            // Sort candidates by best child frequency descending
            leaves.sort((a, b) -> Integer.compare(b.bestNextFreq(), a.bestNextFreq()));

            int expandedThisRound = 0;
            for (BuilderNode cand : leaves) {
                if (symbolCount >= MAX_SYMBOLS - 4 || expandedThisRound >= 8) break;
                int bestF = cand.bestNextFreq();
                if (bestF < Math.max(8, sampleCount / 128)) break;

                // Select up to 4 frequent next bytes (each >= 20% of cand.freq and >= threshold)
                int minChildF = Math.max(Math.max(8, sampleCount / 128), cand.freq / 6);
                int[] chosen = new int[4];
                int chosenCnt = 0;
                for (int b = 1; b < 256; b++) {
                    if (cand.nextFreq[b] >= minChildF) {
                        if (chosenCnt < 4) {
                            chosen[chosenCnt++] = b;
                        } else {
                            // Replace smallest among chosen
                            int minIdx = 0;
                            for (int k = 1; k < 4; k++) {
                                if (cand.nextFreq[chosen[k]] < cand.nextFreq[chosen[minIdx]]) minIdx = k;
                            }
                            if (cand.nextFreq[b] > cand.nextFreq[chosen[minIdx]]) {
                                chosen[minIdx] = b;
                            }
                        }
                    }
                }
                if (chosenCnt == 0) continue;
                Arrays.sort(chosen, 0, chosenCnt);

                // Expanding `cand` replaces 1 leaf with `chosenCnt` child leaves + `chosenCnt + 1` escape leaves
                int delta = chosenCnt + (chosenCnt + 1) - 1; // = 2 * chosenCnt
                if (symbolCount + delta > MAX_SYMBOLS) continue;

                cand.isLeaf = false;
                cand.edgeBytes = Arrays.copyOf(chosen, chosenCnt);
                cand.escFreqs = new long[chosenCnt + 1];
                for (int k = 0; k < chosenCnt; k++) {
                    int cb = chosen[k];
                    byte[] ctok = Arrays.copyOf(cand.token, cand.token.length + 1);
                    ctok[cand.token.length] = (byte) cb;
                    cand.children[cb] = new BuilderNode(ctok, cand.depth + 1);
                }
                symbolCount += delta;
                expandedThisRound++;
            }
            if (expandedThisRound == 0) break;
        }

        // Step 3: Assign strictly ascending left-to-right leaf ranks (HOPE Theorem 1!)
        List<byte[]> rankTokens = new ArrayList<>(symbolCount);
        List<Boolean> rankIsEnd = new ArrayList<>(symbolCount);
        List<BuilderNode> flatNodes = new ArrayList<>();
        assignRanksAndFlatten(root, rankTokens, rankIsEnd, flatNodes);
        int numRanks = rankTokens.size();

        // Step 4: Compile flat ALM encoder arrays so we can count exact rank frequencies
        int[] almRootNode = new int[256];
        Arrays.fill(almRootNode, -1);
        for (int b = 0; b < 256; b++) {
            if (root.children[b] != null) {
                almRootNode[b] = root.children[b].nodeId;
            }
        }
        int numNodes = flatNodes.size();
        int[] nodeChildOff = new int[numNodes];
        int[] nodeChildCnt = new int[numNodes];
        int[] nodeEscOff = new int[numNodes];
        int totalEdges = 0;
        int totalEsc = 0;
        for (BuilderNode bn : flatNodes) {
            if (!bn.isLeaf) {
                totalEdges += bn.edgeBytes.length;
                totalEsc += bn.edgeBytes.length + 1;
            }
        }
        byte[] edgeByte = new byte[totalEdges];
        int[] edgeChild = new int[totalEdges];
        int[] escRank = new int[totalEsc];
        int ePos = 0;
        int escPos = 0;
        for (int nid = 0; nid < numNodes; nid++) {
            BuilderNode bn = flatNodes.get(nid);
            if (bn.isLeaf) {
                nodeChildOff[nid] = ~bn.rank;
            } else {
                nodeChildOff[nid] = ePos;
                nodeChildCnt[nid] = bn.edgeBytes.length;
                nodeEscOff[nid] = escPos;
                for (int k = 0; k < bn.edgeBytes.length; k++) {
                    int cb = bn.edgeBytes[k];
                    edgeByte[ePos] = (byte) cb;
                    edgeChild[ePos] = bn.children[cb].nodeId;
                    ePos++;
                }
                for (int k = 0; k <= bn.edgeBytes.length; k++) {
                    escRank[escPos++] = bn.escRanks[k];
                }
            }
        }

        // Step 5: Count exact rank frequencies on sampled keys (floor = 1 for Hu-Tucker)
        long[] rankFreq = new long[numRanks];
        Arrays.fill(rankFreq, 1L);
        for (int si = 0; si < sampleCount; si++) {
            byte[] s = samples[si];
            int pos = 0;
            int len = s.length;
            while (pos < len) {
                int nid = almRootNode[s[pos] & 0xFF];
                pos++;
                int r;
                while (true) {
                    int off = nodeChildOff[nid];
                    if (off < 0) {
                        r = ~off;
                        break;
                    }
                    int nb = (pos < len) ? (s[pos] & 0xFF) : END_SYM;
                    int cnt = nodeChildCnt[nid];
                    int k = 0;
                    while (k < cnt && (edgeByte[off + k] & 0xFF) < nb) {
                        k++;
                    }
                    if (k < cnt && (edgeByte[off + k] & 0xFF) == nb) {
                        nid = edgeChild[off + k];
                        if (pos < len) pos++;
                    } else {
                        r = escRank[nodeEscOff[nid] + k];
                        break;
                    }
                }
                rankFreq[r] += 16L; // weight real occurrences 16x over unseen guard leaves
            }
            rankFreq[~nodeChildOff[almRootNode[END_SYM]]] += 16L;
        }

        // Step 6: Build Hu-Tucker optimal order-preserving codebook + decode trie
        int[] rankCodes = buildHuTuckerCodes(rankFreq);
        int[] decNodes = buildDecodeTrie(rankCodes);

        int totalTokBytes = 0;
        for (byte[] tb : rankTokens) totalTokBytes += tb.length;
        byte[] tokArena = new byte[totalTokBytes];
        int[] tokOff = new int[numRanks];
        short[] tokLen = new short[numRanks];
        int aPos = 0;
        for (int r = 0; r < numRanks; r++) {
            tokOff[r] = aPos;
            if (rankIsEnd.get(r)) {
                tokLen[r] = -1;
            } else {
                byte[] tb = rankTokens.get(r);
                System.arraycopy(tb, 0, tokArena, aPos, tb.length);
                aPos += tb.length;
                tokLen[r] = (short) tb.length;
            }
        }

        return new HopeEncoder(Mode.ALM, fastAscii, null,
                almRootNode, nodeChildOff, nodeChildCnt, nodeEscOff,
                edgeByte, edgeChild, escRank, rankCodes,
                decNodes, tokArena, tokOff, tokLen);
    }

    private static final class BuilderNode {
        final byte[] token;
        final int depth;
        boolean isLeaf = true;
        boolean isEnd;
        int freq;
        int[] nextFreq;
        final BuilderNode[] children = new BuilderNode[256];
        int[] edgeBytes;
        int[] escRanks;
        long[] escFreqs;
        int rank;
        int nodeId;

        BuilderNode(byte[] token, int depth) {
            this.token = token;
            this.depth = depth;
        }

        int bestNextFreq() {
            if (nextFreq == null) return 0;
            int best = 0;
            for (int b = 1; b < 256; b++) {
                if (nextFreq[b] > best) best = nextFreq[b];
            }
            return best;
        }
    }

    private static void resetBuilderCounts(BuilderNode node) {
        node.freq = 0;
        if (node.nextFreq != null) Arrays.fill(node.nextFreq, 0);
        for (int b = 0; b < 256; b++) {
            if (node.children[b] != null) resetBuilderCounts(node.children[b]);
        }
    }

    private static void collectExpandableLeaves(BuilderNode node, int maxLen, List<BuilderNode> out) {
        if (node.isLeaf) {
            if (!node.isEnd && node.depth > 0 && node.depth < maxLen && node.nextFreq != null) {
                out.add(node);
            }
            return;
        }
        for (int b = 0; b < 256; b++) {
            if (node.children[b] != null) collectExpandableLeaves(node.children[b], maxLen, out);
        }
    }

    private static void assignRanksAndFlatten(BuilderNode root, List<byte[]> rankTokens,
                                              List<Boolean> rankIsEnd, List<BuilderNode> flatNodes) {
        for (int b = 0; b < 256; b++) {
            if (root.children[b] != null) {
                assignRanksNode(root.children[b], rankTokens, rankIsEnd, flatNodes);
            }
        }
    }

    private static void assignRanksNode(BuilderNode node, List<byte[]> rankTokens,
                                        List<Boolean> rankIsEnd, List<BuilderNode> flatNodes) {
        node.nodeId = flatNodes.size();
        flatNodes.add(node);
        if (node.isLeaf) {
            node.rank = rankTokens.size();
            rankTokens.add(node.token);
            rankIsEnd.add(node.isEnd);
            return;
        }
        // Strictly ordered left-to-right:
        // esc[0] (< edge[0]), subtree(edge[0]), esc[1] (between edge[0] and edge[1]), ..., esc[k] (> edge[k-1])!
        int cnt = node.edgeBytes.length;
        node.escRanks = new int[cnt + 1];
        for (int k = 0; k < cnt; k++) {
            node.escRanks[k] = rankTokens.size();
            rankTokens.add(node.token);
            rankIsEnd.add(false);
            assignRanksNode(node.children[node.edgeBytes[k]], rankTokens, rankIsEnd, flatNodes);
        }
        node.escRanks[cnt] = rankTokens.size();
        rankTokens.add(node.token);
        rankIsEnd.add(false);
    }

    /* ===================== Hu-Tucker Optimal Order-Preserving Codebook ===================== */

    /**
     * Exact Hu-Tucker algorithm (Knuth TAOCP Vol. 3 §6.2.2) assigning optimal order-preserving
     * prefix-free bit codes packed as {@code (len << 24) | code}.
     */
    static int[] buildHuTuckerCodes(long[] rawWeights) {
        int n = rawWeights.length;
        if (n == 1) {
            return new int[]{(1 << 24)};
        }
        // Floor weights smoothly so max Hu-Tucker depth stays <= MAX_CODE_LEN (20 bits)
        long maxW = 1L;
        for (long w : rawWeights) {
            if (w > maxW) maxW = w;
        }
        long divisor = 2048L;
        int[] depths = new int[n];
        while (true) {
            long floor = Math.max(1L, maxW / divisor);
            long[] weights = new long[n];
            for (int i = 0; i < n; i++) {
                weights[i] = Math.max(floor, rawWeights[i]);
            }
            int maxD = computeHuTuckerDepths(weights, depths);
            if (maxD <= MAX_CODE_LEN || divisor <= 1L) {
                break;
            }
            divisor >>>= 2;
        }

        // Phase 3: Linear-time canonical order-preserving codeword assignment from Hu-Tucker depths!
        int[] packed = new int[n];
        int code = 0;
        int prevLen = depths[0];
        packed[0] = (prevLen << 24) | code;
        for (int i = 1; i < n; i++) {
            int len = depths[i];
            int c = code + 1;
            code = (len >= prevLen) ? (c << (len - prevLen)) : (c >>> (prevLen - len));
            packed[i] = (len << 24) | code;
            prevLen = len;
        }
        return packed;
    }

    private static int computeHuTuckerDepths(long[] weights, int[] depths) {
        int n = weights.length;
        int maxNodes = 2 * n;
        long[] w = new long[maxNodes];
        int[] left = new int[maxNodes];
        int[] right = new int[maxNodes];
        boolean[] isExternal = new boolean[maxNodes];
        int[] seq = new int[n];
        for (int i = 0; i < n; i++) {
            w[i] = weights[i];
            left[i] = -1;
            right[i] = -1;
            isExternal[i] = true;
            seq[i] = i;
        }
        int seqLen = n;
        int nextId = n;
        while (seqLen > 1) {
            long bestSum = Long.MAX_VALUE;
            int bestI = 0;
            int bestJ = 1;
            for (int i = 0; i < seqLen - 1; i++) {
                long wi = w[seq[i]];
                for (int j = i + 1; j < seqLen; j++) {
                    long sum = wi + w[seq[j]];
                    if (sum < bestSum) {
                        bestSum = sum;
                        bestI = i;
                        bestJ = j;
                    }
                    if (isExternal[seq[j]]) {
                        break;
                    }
                }
            }
            int merged = nextId++;
            w[merged] = bestSum;
            left[merged] = seq[bestI];
            right[merged] = seq[bestJ];
            isExternal[merged] = false;
            seq[bestI] = merged;
            System.arraycopy(seq, bestJ + 1, seq, bestJ, seqLen - bestJ - 1);
            seqLen--;
        }

        int[] stackNode = new int[maxNodes];
        int[] stackDepth = new int[maxNodes];
        int sp = 0;
        stackNode[sp] = seq[0];
        stackDepth[sp] = 0;
        sp++;
        int maxD = 0;
        while (sp > 0) {
            sp--;
            int u = stackNode[sp];
            int d = stackDepth[sp];
            if (u < n) {
                depths[u] = d;
                if (d > maxD) maxD = d;
            } else {
                stackNode[sp] = right[u];
                stackDepth[sp] = d + 1;
                sp++;
                stackNode[sp] = left[u];
                stackDepth[sp] = d + 1;
                sp++;
            }
        }
        return maxD;
    }

    private static int[] buildDecodeTrie(int[] packedCodes) {
        int cap = Math.max(16, packedCodes.length * 4);
        int[] nodes = new int[cap];
        int nextNode = 1; // node 0 is root (slots 0, 1)
        for (int r = 0; r < packedCodes.length; r++) {
            int p = packedCodes[r];
            int len = p >>> 24;
            int code = p & 0x00FF_FFFF;
            int cur = 0;
            for (int bitIdx = len - 1; bitIdx >= 0; bitIdx--) {
                int bit = (code >>> bitIdx) & 1;
                int slot = (cur << 1) + bit;
                if (bitIdx == 0) {
                    nodes[slot] = ~r;
                } else {
                    int next = nodes[slot];
                    if (next == 0) {
                        next = nextNode++;
                        if ((next << 1) + 2 > nodes.length) {
                            nodes = Arrays.copyOf(nodes, nodes.length << 1);
                        }
                        nodes[slot] = next;
                    }
                    cur = next;
                }
            }
        }
        return Arrays.copyOf(nodes, nextNode << 1);
    }

    /* ===================== Hot-Path Zero-Allocation Encoding ===================== */

    /**
     * Encodes {@code key} into {@code out} (must be large enough; returns compressed byte length,
     * or {@code -1} if {@code key} contains a byte absent from the dictionary, guaranteeing a miss).
     */
    public int encode(String key, byte[] out) {
        if (allFastAscii) {
            return (mode == Mode.SINGLE_CHAR)
                    ? encodeSingleFastAscii(key, out)
                    : encodeAlmFastAscii(key, out);
        }
        return encodeGeneral(key, out);
    }

    /** Encodes {@code key} to a freshly sized {@code byte[]} (used during bulk construction). */
    public byte[] encodeToNewArray(String key) {
        int maxBytes = Math.max(64, key.length() * 4 + 16);
        byte[] tmp = new byte[maxBytes];
        int len = encode(key, tmp);
        if (len < 0) {
            throw new IllegalStateException("Training key rejected by encoder: " + key);
        }
        return Arrays.copyOf(tmp, len);
    }

    private int encodeSingleFastAscii(String s, byte[] out) {
        int[] codes = this.singleCodes;
        int slen = s.length();
        long acc = 0L;
        int bits = 0;
        int outPos = 0;
        for (int i = 0; i < slen; i++) {
            char ch = s.charAt(i);
            if (ch < 2 || ch > 0x7F) {
                return -1;
            }
            int p = codes[ch];
            if (p == 0) {
                return -1;
            }
            int clen = p >>> 24;
            acc = (acc << clen) | (p & 0x00FF_FFFFL);
            bits += clen;
            while (bits >= 8) {
                bits -= 8;
                out[outPos++] = (byte) (acc >>> bits);
            }
        }
        int endP = codes[END_SYM];
        int endLen = endP >>> 24;
        acc = (acc << endLen) | (endP & 0x00FF_FFFFL);
        bits += endLen;
        while (bits >= 8) {
            bits -= 8;
            out[outPos++] = (byte) (acc >>> bits);
        }
        if (bits > 0) {
            out[outPos++] = (byte) (acc << (8 - bits));
        }
        return outPos;
    }

    private int encodeAlmFastAscii(String s, byte[] out) {
        int[] rootMap = this.almRootNode;
        int[] childOff = this.almNodeChildOff;
        int[] childCnt = this.almNodeChildCnt;
        int[] escOff = this.almNodeEscOff;
        byte[] eByte = this.almEdgeByte;
        int[] eChild = this.almEdgeChild;
        int[] eRank = this.almEscRank;
        int[] rCodes = this.rankCodes;

        int slen = s.length();
        long acc = 0L;
        int bits = 0;
        int outPos = 0;
        int pos = 0;
        while (pos < slen) {
            char c0 = s.charAt(pos);
            if (c0 < 2 || c0 > 0x7F) {
                return -1;
            }
            int nid = rootMap[c0];
            if (nid < 0) {
                return -1;
            }
            pos++;
            int rank;
            while (true) {
                int off = childOff[nid];
                if (off < 0) {
                    rank = ~off;
                    break;
                }
                int nb;
                if (pos < slen) {
                    char cn = s.charAt(pos);
                    if (cn < 2 || cn > 0x7F) {
                        return -1;
                    }
                    nb = cn;
                } else {
                    nb = END_SYM;
                }
                int cnt = childCnt[nid];
                int k = 0;
                while (k < cnt && (eByte[off + k] & 0xFF) < nb) {
                    k++;
                }
                if (k < cnt && (eByte[off + k] & 0xFF) == nb) {
                    nid = eChild[off + k];
                    if (pos < slen) pos++;
                } else {
                    rank = eRank[escOff[nid] + k];
                    break;
                }
            }
            int p = rCodes[rank];
            int clen = p >>> 24;
            acc = (acc << clen) | (p & 0x00FF_FFFFL);
            bits += clen;
            while (bits >= 8) {
                bits -= 8;
                out[outPos++] = (byte) (acc >>> bits);
            }
        }
        // Emit END_SYM
        int endP = rCodes[~childOff[rootMap[END_SYM]]];
        int endLen = endP >>> 24;
        acc = (acc << endLen) | (endP & 0x00FF_FFFFL);
        bits += endLen;
        while (bits >= 8) {
            bits -= 8;
            out[outPos++] = (byte) (acc >>> bits);
        }
        if (bits > 0) {
            out[outPos++] = (byte) (acc << (8 - bits));
        }
        return outPos;
    }

    private int encodeGeneral(String s, byte[] out) {
        byte[] raw = encodeRawUtf8(s);
        int rlen = raw.length;
        long acc = 0L;
        int bits = 0;
        int outPos = 0;
        if (mode == Mode.SINGLE_CHAR) {
            int[] codes = this.singleCodes;
            for (int i = 0; i < rlen; i++) {
                int p = codes[raw[i] & 0xFF];
                if (p == 0) return -1;
                int clen = p >>> 24;
                acc = (acc << clen) | (p & 0x00FF_FFFFL);
                bits += clen;
                while (bits >= 8) {
                    bits -= 8;
                    out[outPos++] = (byte) (acc >>> bits);
                }
            }
            int endP = codes[END_SYM];
            int endLen = endP >>> 24;
            acc = (acc << endLen) | (endP & 0x00FF_FFFFL);
            bits += endLen;
        } else {
            int pos = 0;
            while (pos < rlen) {
                int nid = almRootNode[raw[pos] & 0xFF];
                if (nid < 0) return -1;
                pos++;
                int rank;
                while (true) {
                    int off = almNodeChildOff[nid];
                    if (off < 0) {
                        rank = ~off;
                        break;
                    }
                    int nb = (pos < rlen) ? (raw[pos] & 0xFF) : END_SYM;
                    int cnt = almNodeChildCnt[nid];
                    int k = 0;
                    while (k < cnt && (almEdgeByte[off + k] & 0xFF) < nb) k++;
                    if (k < cnt && (almEdgeByte[off + k] & 0xFF) == nb) {
                        nid = almEdgeChild[off + k];
                        if (pos < rlen) pos++;
                    } else {
                        rank = almEscRank[almNodeEscOff[nid] + k];
                        break;
                    }
                }
                int p = rankCodes[rank];
                int clen = p >>> 24;
                acc = (acc << clen) | (p & 0x00FF_FFFFL);
                bits += clen;
                while (bits >= 8) {
                    bits -= 8;
                    out[outPos++] = (byte) (acc >>> bits);
                }
            }
            int endP = rankCodes[~almNodeChildOff[almRootNode[END_SYM]]];
            int endLen = endP >>> 24;
            acc = (acc << endLen) | (endP & 0x00FF_FFFFL);
            bits += endLen;
        }
        while (bits >= 8) {
            bits -= 8;
            out[outPos++] = (byte) (acc >>> bits);
        }
        if (bits > 0) {
            out[outPos++] = (byte) (acc << (8 - bits));
        }
        return outPos;
    }

    /**
     * Encodes a canonical raw byte slice {@code raw[off .. off + len)} (already fast-ASCII or
     * escaped UTF-8 matching {@code StringArenaArtMap}'s wire format) directly into {@code out}.
     * Zero {@code String} allocations.
     */
    public int encodeBytes(byte[] raw, int off, int len, byte[] out) {
        long acc = 0L;
        int bits = 0;
        int outPos = 0;
        int end = off + len;
        if (mode == Mode.SINGLE_CHAR) {
            int[] codes = this.singleCodes;
            for (int i = off; i < end; i++) {
                int p = codes[raw[i] & 0xFF];
                if (p == 0) return -1;
                int clen = p >>> 24;
                acc = (acc << clen) | (p & 0x00FF_FFFFL);
                bits += clen;
                while (bits >= 8) {
                    bits -= 8;
                    out[outPos++] = (byte) (acc >>> bits);
                }
            }
            int endP = codes[END_SYM];
            int endLen = endP >>> 24;
            acc = (acc << endLen) | (endP & 0x00FF_FFFFL);
            bits += endLen;
        } else {
            int[] rootMap = this.almRootNode;
            int[] childOff = this.almNodeChildOff;
            int[] childCnt = this.almNodeChildCnt;
            int[] escOff = this.almNodeEscOff;
            byte[] eByte = this.almEdgeByte;
            int[] eChild = this.almEdgeChild;
            int[] eRank = this.almEscRank;
            int[] rCodes = this.rankCodes;
            int pos = off;
            while (pos < end) {
                int nid = rootMap[raw[pos] & 0xFF];
                if (nid < 0) return -1;
                pos++;
                int rank;
                while (true) {
                    int nOff = childOff[nid];
                    if (nOff < 0) {
                        rank = ~nOff;
                        break;
                    }
                    int nb = (pos < end) ? (raw[pos] & 0xFF) : END_SYM;
                    int cnt = childCnt[nid];
                    int k = 0;
                    while (k < cnt && (eByte[nOff + k] & 0xFF) < nb) k++;
                    if (k < cnt && (eByte[nOff + k] & 0xFF) == nb) {
                        nid = eChild[nOff + k];
                        if (pos < end) pos++;
                    } else {
                        rank = eRank[escOff[nid] + k];
                        break;
                    }
                }
                int p = rCodes[rank];
                int clen = p >>> 24;
                acc = (acc << clen) | (p & 0x00FF_FFFFL);
                bits += clen;
                while (bits >= 8) {
                    bits -= 8;
                    out[outPos++] = (byte) (acc >>> bits);
                }
            }
            int endP = rCodes[~childOff[rootMap[END_SYM]]];
            int endLen = endP >>> 24;
            acc = (acc << endLen) | (endP & 0x00FF_FFFFL);
            bits += endLen;
        }
        while (bits >= 8) {
            bits -= 8;
            out[outPos++] = (byte) (acc >>> bits);
        }
        if (bits > 0) {
            out[outPos++] = (byte) (acc << (8 - bits));
        }
        return outPos;
    }

    /**
     * Zero-allocation streaming verification: encodes {@code key[fromIdx .. key.length())} on the
     * fly in registers and checks exact equality against {@code arena[off .. end)}, exiting on the
     * very first mismatching byte. Works for fast-ASCII strings without any scratch buffer.
     */
    public boolean matchesEncodedFastAscii(String key, int fromIdx, byte[] arena, int off, int end) {
        return (mode == Mode.SINGLE_CHAR)
                ? matchesSingleFastAscii(key, fromIdx, arena, off, end)
                : matchesAlmFastAscii(key, fromIdx, arena, off, end);
    }

    private boolean matchesSingleFastAscii(String s, int fromIdx, byte[] arena, int off, int end) {
        int[] codes = this.singleCodes;
        int slen = s.length();
        long acc = 0L;
        int bits = 0;
        int pos = off;
        for (int i = fromIdx; i < slen; i++) {
            char ch = s.charAt(i);
            if (ch < 2 || ch > 0x7F) return false;
            int p = codes[ch];
            if (p == 0) return false;
            int clen = p >>> 24;
            acc = (acc << clen) | (p & 0x00FF_FFFFL);
            bits += clen;
            while (bits >= 8) {
                bits -= 8;
                if (pos >= end || arena[pos++] != (byte) (acc >>> bits)) return false;
            }
        }
        int endP = codes[END_SYM];
        int endLen = endP >>> 24;
        acc = (acc << endLen) | (endP & 0x00FF_FFFFL);
        bits += endLen;
        while (bits >= 8) {
            bits -= 8;
            if (pos >= end || arena[pos++] != (byte) (acc >>> bits)) return false;
        }
        if (bits > 0) {
            if (pos >= end || arena[pos++] != (byte) (acc << (8 - bits))) return false;
        }
        return pos == end;
    }

    private boolean matchesAlmFastAscii(String s, int fromIdx, byte[] arena, int off, int end) {
        int[] rootMap = this.almRootNode;
        int[] childOff = this.almNodeChildOff;
        int[] childCnt = this.almNodeChildCnt;
        int[] escOff = this.almNodeEscOff;
        byte[] eByte = this.almEdgeByte;
        int[] eChild = this.almEdgeChild;
        int[] eRank = this.almEscRank;
        int[] rCodes = this.rankCodes;

        int slen = s.length();
        long acc = 0L;
        int bits = 0;
        int outPos = off;
        int pos = fromIdx;
        while (pos < slen) {
            char c0 = s.charAt(pos);
            if (c0 < 2 || c0 > 0x7F) return false;
            int nid = rootMap[c0];
            if (nid < 0) return false;
            pos++;
            int rank;
            while (true) {
                int nOff = childOff[nid];
                if (nOff < 0) {
                    rank = ~nOff;
                    break;
                }
                int nb;
                if (pos < slen) {
                    char cn = s.charAt(pos);
                    if (cn < 2 || cn > 0x7F) return false;
                    nb = cn;
                } else {
                    nb = END_SYM;
                }
                int cnt = childCnt[nid];
                int k = 0;
                while (k < cnt && (eByte[nOff + k] & 0xFF) < nb) k++;
                if (k < cnt && (eByte[nOff + k] & 0xFF) == nb) {
                    nid = eChild[nOff + k];
                    if (pos < slen) pos++;
                } else {
                    rank = eRank[escOff[nid] + k];
                    break;
                }
            }
            int p = rCodes[rank];
            int clen = p >>> 24;
            acc = (acc << clen) | (p & 0x00FF_FFFFL);
            bits += clen;
            while (bits >= 8) {
                bits -= 8;
                if (outPos >= end || arena[outPos++] != (byte) (acc >>> bits)) return false;
            }
        }
        int endP = rCodes[~childOff[rootMap[END_SYM]]];
        int endLen = endP >>> 24;
        acc = (acc << endLen) | (endP & 0x00FF_FFFFL);
        bits += endLen;
        while (bits >= 8) {
            bits -= 8;
            if (outPos >= end || arena[outPos++] != (byte) (acc >>> bits)) return false;
        }
        if (bits > 0) {
            if (outPos >= end || arena[outPos++] != (byte) (acc << (8 - bits))) return false;
        }
        return outPos == end;
    }

    /**
     * Zero-allocation streaming verification for canonical raw byte slices {@code raw[from .. to)}.
     */
    public boolean matchesEncodedBytes(byte[] raw, int from, int to, byte[] arena, int off, int end) {
        long acc = 0L;
        int bits = 0;
        int outPos = off;
        if (mode == Mode.SINGLE_CHAR) {
            int[] codes = this.singleCodes;
            for (int i = from; i < to; i++) {
                int p = codes[raw[i] & 0xFF];
                if (p == 0) return false;
                int clen = p >>> 24;
                acc = (acc << clen) | (p & 0x00FF_FFFFL);
                bits += clen;
                while (bits >= 8) {
                    bits -= 8;
                    if (outPos >= end || arena[outPos++] != (byte) (acc >>> bits)) return false;
                }
            }
            int endP = codes[END_SYM];
            int endLen = endP >>> 24;
            acc = (acc << endLen) | (endP & 0x00FF_FFFFL);
            bits += endLen;
        } else {
            int[] rootMap = this.almRootNode;
            int[] childOff = this.almNodeChildOff;
            int[] childCnt = this.almNodeChildCnt;
            int[] escOff = this.almNodeEscOff;
            byte[] eByte = this.almEdgeByte;
            int[] eChild = this.almEdgeChild;
            int[] eRank = this.almEscRank;
            int[] rCodes = this.rankCodes;
            int pos = from;
            while (pos < to) {
                int nid = rootMap[raw[pos] & 0xFF];
                if (nid < 0) return false;
                pos++;
                int rank;
                while (true) {
                    int nOff = childOff[nid];
                    if (nOff < 0) {
                        rank = ~nOff;
                        break;
                    }
                    int nb = (pos < to) ? (raw[pos] & 0xFF) : END_SYM;
                    int cnt = childCnt[nid];
                    int k = 0;
                    while (k < cnt && (eByte[nOff + k] & 0xFF) < nb) k++;
                    if (k < cnt && (eByte[nOff + k] & 0xFF) == nb) {
                        nid = eChild[nOff + k];
                        if (pos < to) pos++;
                    } else {
                        rank = eRank[escOff[nid] + k];
                        break;
                    }
                }
                int p = rCodes[rank];
                int clen = p >>> 24;
                acc = (acc << clen) | (p & 0x00FF_FFFFL);
                bits += clen;
                while (bits >= 8) {
                    bits -= 8;
                    if (outPos >= end || arena[outPos++] != (byte) (acc >>> bits)) return false;
                }
            }
            int endP = rCodes[~childOff[rootMap[END_SYM]]];
            int endLen = endP >>> 24;
            acc = (acc << endLen) | (endP & 0x00FF_FFFFL);
            bits += endLen;
        }
        while (bits >= 8) {
            bits -= 8;
            if (outPos >= end || arena[outPos++] != (byte) (acc >>> bits)) return false;
        }
        if (bits > 0) {
            if (outPos >= end || arena[outPos++] != (byte) (acc << (8 - bits))) return false;
        }
        return outPos == end;
    }

    /* ===================== Lossless Decoding ===================== */

    public String decode(byte[] encoded, int encLen) {
        return decode(encoded, 0, encLen, null);
    }

    public String decode(byte[] encoded, int off, int encLen) {
        return decode(encoded, off, encLen, null);
    }

    public String decode(byte[] encoded, int off, int encLen, byte[] scratch) {
        int[] nodes = this.decNodes;
        byte[] arena = this.decTokenArena;
        int[] tOff = this.decTokenOff;
        short[] tLen = this.decTokenLen;

        int initCap = Math.max(32, encLen * 3);
        byte[] out = (scratch != null && scratch.length >= initCap) ? scratch : new byte[initCap];
        int outPos = 0;
        int cur = 0;
        outer:
        for (int i = off, end = off + encLen; i < end; i++) {
            int b = encoded[i] & 0xFF;
            for (int bit = 7; bit >= 0; bit--) {
                int next = nodes[(cur << 1) + ((b >>> bit) & 1)];
                if (next < 0) {
                    int tokIdx = ~next;
                    int tl = tLen[tokIdx];
                    if (tl < 0) {
                        break outer; // Hit END_OF_KEY!
                    }
                    if (outPos + tl > out.length) {
                        out = Arrays.copyOf(out, Math.max(out.length << 1, outPos + tl));
                    }
                    System.arraycopy(arena, tOff[tokIdx], out, outPos, tl);
                    outPos += tl;
                    cur = 0;
                } else {
                    cur = next;
                }
            }
        }
        return decodeRawBytesToString(out, 0, outPos, allFastAscii);
    }

    /**
     * Zero-allocation lossless decode of a HOPE-encoded byte slice directly into {@code dst[dstOff ..]},
     * returning the number of decoded raw bytes written.
     */
    public int decodeBytesInto(byte[] encoded, int encOff, int encLen, byte[] dst, int dstOff) {
        int[] nodes = this.decNodes;
        byte[] arena = this.decTokenArena;
        int[] tOff = this.decTokenOff;
        short[] tLen = this.decTokenLen;

        int outPos = dstOff;
        int cur = 0;
        for (int i = encOff, end = encOff + encLen; i < end; i++) {
            int b = encoded[i] & 0xFF;
            for (int bit = 7; bit >= 0; bit--) {
                int next = nodes[(cur << 1) + ((b >>> bit) & 1)];
                if (next < 0) {
                    int tokIdx = ~next;
                    int tl = tLen[tokIdx];
                    if (tl < 0) {
                        return outPos - dstOff;
                    }
                    System.arraycopy(arena, tOff[tokIdx], dst, outPos, tl);
                    outPos += tl;
                    cur = 0;
                } else {
                    cur = next;
                }
            }
        }
        return outPos - dstOff;
    }

    /**
     * Decodes a raw canonical prefix {@code prefArena[prefOff .. prefOff + prefLen)} concatenated
     * with a HOPE-encoded suffix {@code encoded[encOff .. encOff + encLen)} into a {@code String}.
     */
    public String decodeWithPrefix(byte[] prefArena, int prefOff, int prefLen,
                                   byte[] encoded, int encOff, int encLen, byte[] scratch) {
        int[] nodes = this.decNodes;
        byte[] arena = this.decTokenArena;
        int[] tOff = this.decTokenOff;
        short[] tLen = this.decTokenLen;

        int initCap = Math.max(32, prefLen + encLen * 3);
        byte[] out = (scratch != null && scratch.length >= initCap) ? scratch : new byte[initCap];
        if (prefLen > 0) {
            System.arraycopy(prefArena, prefOff, out, 0, prefLen);
        }
        int outPos = prefLen;
        int cur = 0;
        outer:
        for (int i = encOff, end = encOff + encLen; i < end; i++) {
            int b = encoded[i] & 0xFF;
            for (int bit = 7; bit >= 0; bit--) {
                int next = nodes[(cur << 1) + ((b >>> bit) & 1)];
                if (next < 0) {
                    int tokIdx = ~next;
                    int tl = tLen[tokIdx];
                    if (tl < 0) {
                        break outer;
                    }
                    if (outPos + tl > out.length) {
                        out = Arrays.copyOf(out, Math.max(out.length << 1, outPos + tl));
                    }
                    System.arraycopy(arena, tOff[tokIdx], out, outPos, tl);
                    outPos += tl;
                    cur = 0;
                } else {
                    cur = next;
                }
            }
        }
        return decodeRawBytesToString(out, 0, outPos, allFastAscii);
    }

    public static String decodeRawBytesToString(byte[] out, int off, int outLen, boolean allFastAscii) {
        if (outLen == 0) {
            return "";
        }
        if (allFastAscii) {
            return new String(out, off, outLen, StandardCharsets.ISO_8859_1);
        }
        byte[] raw = new byte[outLen];
        int p = 0;
        for (int i = off, end = off + outLen; i < end; i++) {
            int bv = out[i] & 0xFF;
            if (bv == 1 && i + 1 < end) {
                int nx = out[++i] & 0xFF;
                raw[p++] = (byte) (nx == 1 ? 0 : 1);
            } else {
                raw[p++] = (byte) bv;
            }
        }
        return new String(raw, 0, p, StandardCharsets.UTF_8);
    }

    public static boolean isFastAsciiString(String s) {
        return isFastAscii(s);
    }

    public static byte[] encodeCanonicalUtf8(String s) {
        return encodeRawUtf8(s);
    }

    private static boolean isFastAscii(String s) {
        int n = s.length();
        for (int i = 0; i < n; i++) {
            char c = s.charAt(i);
            if (c < 2 || c > 0x7F) return false;
        }
        return true;
    }

    private static byte[] encodeRawUtf8(String s) {
        byte[] utf8 = s.getBytes(StandardCharsets.UTF_8);
        int extra = 0;
        for (byte b : utf8) {
            if (b == 0 || b == 1) extra++;
        }
        if (extra == 0) return utf8;
        byte[] out = new byte[utf8.length + extra];
        int p = 0;
        for (byte b : utf8) {
            if (b == 0) {
                out[p++] = 1;
                out[p++] = 1;
            } else if (b == 1) {
                out[p++] = 1;
                out[p++] = 2;
            } else {
                out[p++] = b;
            }
        }
        return out;
    }

    /** Diagnostic summary of symbol count and dictionary size. */
    public int symbolCount() {
        return rankCodes.length;
    }

    /* ===================== Binary Serialization for On-Disk Persistence ===================== */

    private static final int SERIAL_MAGIC = 0x484F5031; // "HOP1"
    private static final int SERIAL_VERSION = 1;

    /** Serializes this trained HOPE dictionary into a compact binary representation. */
    public byte[] toBytes() {
        ByteArrayOutputStream baos = new ByteArrayOutputStream(4096);
        try (DataOutputStream out = new DataOutputStream(baos)) {
            out.writeInt(SERIAL_MAGIC);
            out.writeInt(SERIAL_VERSION);
            out.writeByte(mode.ordinal());
            out.writeBoolean(allFastAscii);
            writeIntArray(out, singleCodes);
            writeIntArray(out, almRootNode);
            writeIntArray(out, almNodeChildOff);
            writeIntArray(out, almNodeChildCnt);
            writeIntArray(out, almNodeEscOff);
            writeByteArray(out, almEdgeByte);
            writeIntArray(out, almEdgeChild);
            writeIntArray(out, almEscRank);
            writeIntArray(out, rankCodes);
            writeIntArray(out, decNodes);
            writeByteArray(out, decTokenArena);
            writeIntArray(out, decTokenOff);
            writeShortArray(out, decTokenLen);
        } catch (IOException e) {
            throw new UncheckedIOException("Failed to serialize HopeEncoder", e);
        }
        return baos.toByteArray();
    }

    /** Deserializes a {@link HopeEncoder} previously produced by {@link #toBytes()}. */
    public static HopeEncoder fromBytes(byte[] bytes) {
        try (DataInputStream in = new DataInputStream(new ByteArrayInputStream(bytes))) {
            int magic = in.readInt();
            if (magic != SERIAL_MAGIC) {
                throw new IllegalStateException(
                        String.format("Invalid HopeEncoder magic: 0x%08x", magic));
            }
            int version = in.readInt();
            if (version != SERIAL_VERSION) {
                throw new IllegalStateException("Unsupported HopeEncoder version: " + version);
            }
            int modeOrd = in.readUnsignedByte();
            Mode mode = Mode.values()[modeOrd];
            boolean fastAscii = in.readBoolean();
            int[] singleCodes = readIntArray(in);
            int[] almRootNode = readIntArray(in);
            int[] almNodeChildOff = readIntArray(in);
            int[] almNodeChildCnt = readIntArray(in);
            int[] almNodeEscOff = readIntArray(in);
            byte[] almEdgeByte = readByteArray(in);
            int[] almEdgeChild = readIntArray(in);
            int[] almEscRank = readIntArray(in);
            int[] rankCodes = readIntArray(in);
            int[] decNodes = readIntArray(in);
            byte[] decTokenArena = readByteArray(in);
            int[] decTokenOff = readIntArray(in);
            short[] decTokenLen = readShortArray(in);
            return new HopeEncoder(mode, fastAscii, singleCodes,
                    almRootNode, almNodeChildOff, almNodeChildCnt, almNodeEscOff,
                    almEdgeByte, almEdgeChild, almEscRank, rankCodes,
                    decNodes, decTokenArena, decTokenOff, decTokenLen);
        } catch (IOException e) {
            throw new UncheckedIOException("Failed to deserialize HopeEncoder", e);
        }
    }

    private static void writeIntArray(DataOutputStream out, int[] a) throws IOException {
        if (a == null) {
            out.writeInt(-1);
            return;
        }
        out.writeInt(a.length);
        for (int v : a) {
            out.writeInt(v);
        }
    }

    private static int[] readIntArray(DataInputStream in) throws IOException {
        int len = in.readInt();
        if (len < 0) return null;
        int[] a = new int[len];
        for (int i = 0; i < len; i++) {
            a[i] = in.readInt();
        }
        return a;
    }

    private static void writeShortArray(DataOutputStream out, short[] a) throws IOException {
        if (a == null) {
            out.writeInt(-1);
            return;
        }
        out.writeInt(a.length);
        for (short v : a) {
            out.writeShort(v);
        }
    }

    private static short[] readShortArray(DataInputStream in) throws IOException {
        int len = in.readInt();
        if (len < 0) return null;
        short[] a = new short[len];
        for (int i = 0; i < len; i++) {
            a[i] = in.readShort();
        }
        return a;
    }

    private static void writeByteArray(DataOutputStream out, byte[] a) throws IOException {
        if (a == null) {
            out.writeInt(-1);
            return;
        }
        out.writeInt(a.length);
        out.write(a);
    }

    private static byte[] readByteArray(DataInputStream in) throws IOException {
        int len = in.readInt();
        if (len < 0) return null;
        byte[] a = new byte[len];
        in.readFully(a);
        return a;
    }
}

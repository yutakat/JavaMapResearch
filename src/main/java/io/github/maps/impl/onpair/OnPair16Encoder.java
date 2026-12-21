package io.github.maps.impl.onpair;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.util.Arrays;

/**
 * **OnPair16** — 16-bit dictionary short-string compression codec with a strict 16-byte
 * maximum token length (Gargiulo &amp; Venturini, *OnPair: Short Strings Compression for Fast
 * Random Access*, 2025), backed by the machine-checked Lean 4 proofs in
 * {@code formal/onpair/OnPair/OnPair16.lean}.
 *
 * <p>Key properties:
 * <ul>
 *   <li>Tokens {@code 0..255} are the 256 literal single-byte values (zero escape codes).</li>
 *   <li>Up to {@code 65,536} tokens indexed by fixed 16-bit little-endian IDs ({@code 2} bytes
 *       per token), each bounded to {@code 1..16} bytes.</li>
 *   <li><b>Cache-friendly single-pass online pair-merging training</b> over a deterministically
 *       shuffled sample: parses strings via an exact O(matchLen) Longest Prefix Matcher (LPM)
 *       trie and merges adjacent token pairs once their frequency reaches {@code threshold}
 *       (provided {@code len(prev) + len(cur) <= 16}).</li>
 *   <li><b>Branchless 16-byte decode</b>: {@link Decoder} packs all token bytes into a flat
 *       {@code byte[] dictBytes} (+16 B zero tail padding) + {@code int[] dictOffsets} (only
 *       <b>3 heap objects</b>) and expands every token with two unconditional 64-bit little-endian
 *       copies ({@code 16 B} per token, zero branches).</li>
 *   <li><b>Dead-token compaction</b> ({@link Decoder#compactForEncodedData}): immutable structures
 *       can strip unused intermediate merge tokens and remap 16-bit IDs in-place (formally proved
 *       in {@code OnPair.decodeStream_compact}).</li>
 * </ul>
 */
public final class OnPair16Encoder {

    public static final int MAX_TOKENS = 65_536;
    public static final int MAX_TOKEN_LEN = 16;
    public static final int UNBOUNDED_TOKEN_LEN = 128;

    private static final VarHandle SHORT_LE =
            MethodHandles.byteArrayViewVarHandle(short[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    /** Lightweight immutable OnPair / OnPair16 decoder (only 3 heap objects). */
    public static final class Decoder {
        final int tokenCount;
        final int maxTokenLen;
        final byte[] dictBytes;   // padded with +16 trailing zero bytes for branchless 16B loads
        final int[] dictOffsets;  // length == tokenCount + 1

        Decoder(int tokenCount, int maxTokenLen, byte[] dictBytes, int[] dictOffsets) {
            this.tokenCount = tokenCount;
            this.maxTokenLen = maxTokenLen;
            this.dictBytes = dictBytes;
            this.dictOffsets = dictOffsets;
        }

        public int tokenCount() {
            return tokenCount;
        }

        public int maxTokenLen() {
            return maxTokenLen;
        }

        public int dictDataBytes() {
            return dictOffsets[tokenCount];
        }

        /** Decodes a 16-bit LE OnPair/OnPair16 byte slice into a newly allocated byte[]. */
        public byte[] decodeBytes(byte[] enc, int startOff, int endOff) {
            int tokens = (endOff - startOff) >>> 1;
            if (tokens == 0) {
                return new byte[0];
            }
            byte[] buf = new byte[Math.max(32, tokens * 6 + 16)];
            int out = 0;
            byte[] db = this.dictBytes;
            int[] dOff = this.dictOffsets;
            if (maxTokenLen <= MAX_TOKEN_LEN) {
                for (int p = startOff; p < endOff; p += 2) {
                    if (out + 16 > buf.length) {
                        buf = Arrays.copyOf(buf, buf.length << 1);
                    }
                    int id = ((short) SHORT_LE.get(enc, p)) & 0xFFFF;
                    int off = dOff[id];
                    int len = dOff[id + 1] - off;
                    LONG_LE.set(buf, out, (long) LONG_LE.get(db, off));
                    LONG_LE.set(buf, out + 8, (long) LONG_LE.get(db, off + 8));
                    out += len;
                }
            } else {
                for (int p = startOff; p < endOff; p += 2) {
                    int id = ((short) SHORT_LE.get(enc, p)) & 0xFFFF;
                    int off = dOff[id];
                    int len = dOff[id + 1] - off;
                    if (out + Math.max(16, len) > buf.length) {
                        buf = Arrays.copyOf(buf, Math.max(buf.length << 1, out + Math.max(16, len)));
                    }
                    if (len <= 16) {
                        LONG_LE.set(buf, out, (long) LONG_LE.get(db, off));
                        LONG_LE.set(buf, out + 8, (long) LONG_LE.get(db, off + 8));
                    } else {
                        System.arraycopy(db, off, buf, out, len);
                    }
                    out += len;
                }
            }
            return Arrays.copyOf(buf, out);
        }

        /** Decodes a 16-bit LE OnPair16 byte slice into a String. */
        @SuppressWarnings("deprecation")
        public String decodeString(byte[] enc, int startOff, int endOff, boolean fastAscii) {
            byte[] raw = decodeBytes(enc, startOff, endOff);
            if (raw.length == 0) return "";
            return fastAscii ? new String(raw, 0) : new String(raw, StandardCharsets.UTF_8);
        }

        /**
         * Decodes optional raw prefix + OnPair16 suffix into {@code scratch} (growing if needed),
         * writing total decoded length into {@code outLen[0]}. Uses branchless 16-byte copies.
         */
        public byte[] decodeWithPrefixBytes(byte[] prefArena, int prefOff, int prefLen,
                                            byte[] enc, int startOff, int endOff,
                                            byte[] scratch, int[] outLen) {
            int tokens = (endOff - startOff) >>> 1;
            int est = prefLen + tokens * 8 + 32;
            byte[] buf = (scratch != null && scratch.length >= est) ? scratch : new byte[Math.max(64, est)];
            if (prefLen > 0) {
                System.arraycopy(prefArena, prefOff, buf, 0, prefLen);
            }
            int out = prefLen;
            byte[] db = this.dictBytes;
            int[] dOff = this.dictOffsets;
            if (maxTokenLen <= MAX_TOKEN_LEN) {
                for (int p = startOff; p < endOff; p += 2) {
                    if (out + 16 > buf.length) {
                        buf = Arrays.copyOf(buf, buf.length << 1);
                    }
                    int id = ((short) SHORT_LE.get(enc, p)) & 0xFFFF;
                    int off = dOff[id];
                    int len = dOff[id + 1] - off;
                    LONG_LE.set(buf, out, (long) LONG_LE.get(db, off));
                    LONG_LE.set(buf, out + 8, (long) LONG_LE.get(db, off + 8));
                    out += len;
                }
            } else {
                for (int p = startOff; p < endOff; p += 2) {
                    int id = ((short) SHORT_LE.get(enc, p)) & 0xFFFF;
                    int off = dOff[id];
                    int len = dOff[id + 1] - off;
                    if (out + Math.max(16, len) > buf.length) {
                        buf = Arrays.copyOf(buf, Math.max(buf.length << 1, out + Math.max(16, len)));
                    }
                    if (len <= 16) {
                        LONG_LE.set(buf, out, (long) LONG_LE.get(db, off));
                        LONG_LE.set(buf, out + 8, (long) LONG_LE.get(db, off + 8));
                    } else {
                        System.arraycopy(db, off, buf, out, len);
                    }
                    out += len;
                }
            }
            outLen[0] = out;
            return buf;
        }

        /** Decodes optional prefix + OnPair/OnPair16 suffix into a String using a reusable scratch buffer. */
        @SuppressWarnings("deprecation")
        public String decodeWithPrefix(byte[] prefArena, int prefOff, int prefLen,
                                       byte[] enc, int startOff, int endOff,
                                       byte[] scratch, boolean fastAscii) {
            int tokens = (endOff - startOff) >>> 1;
            int est = prefLen + tokens * 8 + 32;
            byte[] buf = (scratch != null && scratch.length >= est) ? scratch : new byte[Math.max(64, est)];
            if (prefLen > 0) {
                System.arraycopy(prefArena, prefOff, buf, 0, prefLen);
            }
            int out = prefLen;
            byte[] db = this.dictBytes;
            int[] dOff = this.dictOffsets;
            if (maxTokenLen <= MAX_TOKEN_LEN) {
                for (int p = startOff; p < endOff; p += 2) {
                    if (out + 16 > buf.length) {
                        buf = Arrays.copyOf(buf, buf.length << 1);
                    }
                    int id = ((short) SHORT_LE.get(enc, p)) & 0xFFFF;
                    int off = dOff[id];
                    int len = dOff[id + 1] - off;
                    LONG_LE.set(buf, out, (long) LONG_LE.get(db, off));
                    LONG_LE.set(buf, out + 8, (long) LONG_LE.get(db, off + 8));
                    out += len;
                }
            } else {
                for (int p = startOff; p < endOff; p += 2) {
                    int id = ((short) SHORT_LE.get(enc, p)) & 0xFFFF;
                    int off = dOff[id];
                    int len = dOff[id + 1] - off;
                    if (out + Math.max(16, len) > buf.length) {
                        buf = Arrays.copyOf(buf, Math.max(buf.length << 1, out + Math.max(16, len)));
                    }
                    if (len <= 16) {
                        LONG_LE.set(buf, out, (long) LONG_LE.get(db, off));
                        LONG_LE.set(buf, out + 8, (long) LONG_LE.get(db, off + 8));
                    } else {
                        System.arraycopy(db, off, buf, out, len);
                    }
                    out += len;
                }
            }
            if (out == 0) return "";
            return fastAscii
                    ? new String(buf, 0, 0, out)
                    : new String(buf, 0, out, StandardCharsets.UTF_8);
        }

        /**
         * Zero-allocation ({@code 0 B/op}) direct verification of a fast-ASCII {@link String}
         * starting at {@code kStart} against OnPair16-encoded bytes in {@code enc[startOff .. endOff)}.
         */
        public boolean matchesEncodedFastAscii(String key, int kStart, byte[] enc, int startOff, int endOff) {
            int kLen = key.length();
            int kPos = kStart;
            byte[] db = this.dictBytes;
            int[] dOff = this.dictOffsets;
            for (int p = startOff; p < endOff; p += 2) {
                int id = ((short) SHORT_LE.get(enc, p)) & 0xFFFF;
                int off = dOff[id];
                int len = dOff[id + 1] - off;
                if (kPos + len > kLen) {
                    return false;
                }
                for (int i = 0; i < len; i++) {
                    if (key.charAt(kPos + i) != (db[off + i] & 0xFF)) {
                        return false;
                    }
                }
                kPos += len;
            }
            return kPos == kLen;
        }

        public boolean matchesEncodedFastAscii(String key, byte[] enc, int startOff, int endOff) {
            return matchesEncodedFastAscii(key, 0, enc, startOff, endOff);
        }

        /** Zero-allocation direct verification of raw UTF-8 bytes against OnPair16-encoded bytes. */
        public boolean matchesEncodedBytes(byte[] keyBytes, int kStart, int kEnd,
                                           byte[] enc, int startOff, int endOff) {
            int kPos = kStart;
            byte[] db = this.dictBytes;
            int[] dOff = this.dictOffsets;
            for (int p = startOff; p < endOff; p += 2) {
                int id = ((short) SHORT_LE.get(enc, p)) & 0xFFFF;
                int off = dOff[id];
                int len = dOff[id + 1] - off;
                if (kPos + len > kEnd) {
                    return false;
                }
                for (int i = 0; i < len; i++) {
                    if (keyBytes[kPos + i] != db[off + i]) {
                        return false;
                    }
                }
                kPos += len;
            }
            return kPos == kEnd;
        }

        public boolean matchesEncodedBytes(byte[] keyBytes, byte[] enc, int startOff, int endOff) {
            return matchesEncodedBytes(keyBytes, 0, keyBytes.length, enc, startOff, endOff);
        }

        /**
         * Compacts this decoder for an immutable encoded arena {@code encArena[0..encLen)} by
         * removing dead/unused intermediate merge tokens and remapping all 16-bit IDs in-place.
         * Formally verified by {@code OnPair.decodeStream_compact}.
         */
        public Decoder compactForEncodedData(byte[] encArena, int encLen) {
            boolean[] used = new boolean[tokenCount];
            for (int p = 0; p < encLen; p += 2) {
                int id = ((short) SHORT_LE.get(encArena, p)) & 0xFFFF;
                used[id] = true;
            }
            int newCount = 0;
            int totalBytes = 0;
            int[] remap = new int[tokenCount];
            for (int id = 0; id < tokenCount; id++) {
                if (used[id]) {
                    remap[id] = newCount++;
                    totalBytes += dictOffsets[id + 1] - dictOffsets[id];
                } else {
                    remap[id] = -1;
                }
            }
            if (newCount == tokenCount) {
                return this;
            }
            byte[] newDict = new byte[totalBytes + MAX_TOKEN_LEN];
            int[] newOff = new int[newCount + 1];
            int pos = 0;
            int idx = 0;
            for (int id = 0; id < tokenCount; id++) {
                if (used[id]) {
                    int off = dictOffsets[id];
                    int len = dictOffsets[id + 1] - off;
                    newOff[idx++] = pos;
                    System.arraycopy(dictBytes, off, newDict, pos, len);
                    pos += len;
                }
            }
            newOff[newCount] = pos;
            for (int p = 0; p < encLen; p += 2) {
                int oldId = ((short) SHORT_LE.get(encArena, p)) & 0xFFFF;
                SHORT_LE.set(encArena, p, (short) remap[oldId]);
            }
            return new Decoder(newCount, maxTokenLen, newDict, newOff);
        }
    }

    /**
     * Exact O(matchLen) Longest Prefix Matcher trie for OnPair16:
     * - Nodes {@code 1..256} represent single bytes {@code 0..255}.
     * - 2-byte transitions use direct {@code int[65536] pair2Node} lookup (zero hashing).
     * - Deeper transitions (len 3..16) use a flat power-of-2 open-addressing edge table
     *   keyed by {@code ((long) node << 8) | nextByte} with {@code boolean[] hasChild} fast exit.
     */
    private static final class LpmTrie {
        final int[] pair2Node = new int[65_536];
        int[] nodeTokenId;
        boolean[] hasChild;
        int nodeCount;

        // Open-addressing hash table for depth >= 2 edges: key = ((long) node << 8) | b (always >= 256)
        long[] edgeKey;
        int[] edgeChild;
        int edgeMask;
        int edgeSize;
        int edgeGrowAt;

        LpmTrie(int initialNodes) {
            int cap = Math.max(1024, initialNodes);
            this.nodeTokenId = new int[cap];
            Arrays.fill(this.nodeTokenId, -1);
            this.hasChild = new boolean[cap];
            this.nodeCount = 257; // 0 = root, 1..256 = single bytes 0..255
            for (int b = 0; b < 256; b++) {
                this.nodeTokenId[b + 1] = b;
            }
            int eCap = 1024;
            this.edgeKey = new long[eCap];
            this.edgeChild = new int[eCap];
            this.edgeMask = eCap - 1;
            this.edgeSize = 0;
            this.edgeGrowAt = eCap >>> 1; // <= 50% load factor
        }

        private int allocNode() {
            int id = nodeCount++;
            if (id >= nodeTokenId.length) {
                int oldLen = nodeTokenId.length;
                int newLen = oldLen << 1;
                nodeTokenId = Arrays.copyOf(nodeTokenId, newLen);
                Arrays.fill(nodeTokenId, oldLen, newLen, -1);
                hasChild = Arrays.copyOf(hasChild, newLen);
            }
            return id;
        }

        private int getEdge(int node, int b) {
            long k = (((long) node) << 8) | (b & 0xFFL);
            int mask = edgeMask;
            int slot = mix64to32(k) & mask;
            long[] ek = edgeKey;
            while (true) {
                long cur = ek[slot];
                if (cur == k) return edgeChild[slot];
                if (cur == 0L) return 0;
                slot = (slot + 1) & mask;
            }
        }

        private int getOrCreateEdge(int node, int b) {
            if (edgeSize >= edgeGrowAt) {
                rehashEdges();
            }
            long k = (((long) node) << 8) | (b & 0xFFL);
            int mask = edgeMask;
            int slot = mix64to32(k) & mask;
            long[] ek = edgeKey;
            while (true) {
                long cur = ek[slot];
                if (cur == k) return edgeChild[slot];
                if (cur == 0L) {
                    int child = allocNode();
                    ek[slot] = k;
                    edgeChild[slot] = child;
                    edgeSize++;
                    hasChild[node] = true;
                    return child;
                }
                slot = (slot + 1) & mask;
            }
        }

        private void rehashEdges() {
            int newCap = edgeKey.length << 1;
            int newMask = newCap - 1;
            long[] nk = new long[newCap];
            int[] nc = new int[newCap];
            long[] ok = edgeKey;
            int[] oc = edgeChild;
            for (int i = 0; i < ok.length; i++) {
                long k = ok[i];
                if (k != 0L) {
                    int slot = mix64to32(k) & newMask;
                    while (nk[slot] != 0L) {
                        slot = (slot + 1) & newMask;
                    }
                    nk[slot] = k;
                    nc[slot] = oc[i];
                }
            }
            this.edgeKey = nk;
            this.edgeChild = nc;
            this.edgeMask = newMask;
            this.edgeGrowAt = newCap >>> 1;
        }

        /**
         * Inserts {@code buf[0..len)} with {@code newTokenId} if not already present.
         * Returns the existing token ID if already registered, or {@code -1} if newly inserted.
         */
        int insertIfAbsent(byte[] buf, int len, int newTokenId) {
            int b0 = buf[0] & 0xFF;
            if (len == 1) {
                return b0;
            }
            int b1 = buf[1] & 0xFF;
            int p2Idx = (b0 << 8) | b1;
            int cur = pair2Node[p2Idx];
            if (cur == 0) {
                cur = allocNode();
                pair2Node[p2Idx] = cur;
            }
            for (int i = 2; i < len; i++) {
                cur = getOrCreateEdge(cur, buf[i] & 0xFF);
            }
            int existing = nodeTokenId[cur];
            if (existing >= 0) {
                return existing;
            }
            nodeTokenId[cur] = newTokenId;
            return -1;
        }

        /**
         * Finds the longest matching dictionary token at {@code src[pos..end)} up to {@code maxLen}.
         * Returns {@code (matchedLen << 16) | matchedTokenId}.
         */
        int matchLongest(byte[] src, int pos, int end, int maxLen) {
            int rem = end - pos;
            int b0 = src[pos] & 0xFF;
            int bestId = b0;
            int bestLen = 1;
            if (rem < 2) {
                return (1 << 16) | bestId;
            }
            int b1 = src[pos + 1] & 0xFF;
            int cur = pair2Node[(b0 << 8) | b1];
            if (cur == 0) {
                return (1 << 16) | bestId;
            }
            int tid = nodeTokenId[cur];
            if (tid >= 0) {
                bestId = tid;
                bestLen = 2;
            }
            int limit = Math.min(rem, maxLen);
            for (int i = 2; i < limit; i++) {
                if (!hasChild[cur]) {
                    break;
                }
                int next = getEdge(cur, src[pos + i] & 0xFF);
                if (next == 0) {
                    break;
                }
                cur = next;
                int t = nodeTokenId[cur];
                if (t >= 0) {
                    bestId = t;
                    bestLen = i + 1;
                }
            }
            return (bestLen << 16) | bestId;
        }

        /**
         * Runs one backward Bellman DP step at {@code src[pos .. end)}: walks the trie from
         * {@code src[pos]} up to {@code maxLen} and updates {@code dp[i], choiceId[i], choiceLen[i]}
         * over EVERY matching dictionary token starting at {@code pos}.
         */
        void relaxDpAt(byte[] src, int srcOff, int i, int srcLen, int maxLen,
                       int[] dp, int[] choiceId, int[] choiceLen) {
            int pos = srcOff + i;
            int rem = srcLen - i;
            int b0 = src[pos] & 0xFF;
            int bestCost = 1 + dp[i + 1];
            int bestId = b0;
            int bestLen = 1;
            if (rem >= 2) {
                int b1 = src[pos + 1] & 0xFF;
                int cur = pair2Node[(b0 << 8) | b1];
                if (cur != 0) {
                    int tid = nodeTokenId[cur];
                    if (tid >= 0) {
                        int c = 1 + dp[i + 2];
                        if (c < bestCost || (c == bestCost && 2 > bestLen)) {
                            bestCost = c;
                            bestId = tid;
                            bestLen = 2;
                        }
                    }
                    int limit = Math.min(rem, maxLen);
                    for (int step = 2; step < limit; step++) {
                        if (!hasChild[cur]) {
                            break;
                        }
                        int next = getEdge(cur, src[pos + step] & 0xFF);
                        if (next == 0) {
                            break;
                        }
                        cur = next;
                        int t = nodeTokenId[cur];
                        if (t >= 0) {
                            int mLen = step + 1;
                            int c = 1 + dp[i + mLen];
                            if (c < bestCost || (c == bestCost && mLen > bestLen)) {
                                bestCost = c;
                                bestId = t;
                                bestLen = mLen;
                            }
                        }
                    }
                }
            }
            dp[i] = bestCost;
            choiceId[i] = bestId;
            choiceLen[i] = bestLen;
        }
    }

    /** Zero-boxing open-addressing counter for adjacent 16-bit token pairs {@code (prevId, curId)}. */
    private static final class PairCounter {
        long[] keys;   // stored as (((long) prev << 16) | cur) + 1L (0L = empty)
        int[] counts;
        int mask;
        int size;
        int growAt;

        PairCounter(int initialCap) {
            int cap = 1;
            while (cap < initialCap) cap <<= 1;
            this.keys = new long[cap];
            this.counts = new int[cap];
            this.mask = cap - 1;
            this.growAt = cap >>> 1;
        }

        int increment(int prevId, int curId) {
            if (size >= growAt) {
                rehash();
            }
            long k = ((((long) prevId) << 16) | (curId & 0xFFFFL)) + 1L;
            int m = mask;
            int slot = mix64to32(k) & m;
            long[] ks = keys;
            while (true) {
                long cur = ks[slot];
                if (cur == k) {
                    return ++counts[slot];
                }
                if (cur == 0L) {
                    ks[slot] = k;
                    counts[slot] = 1;
                    size++;
                    return 1;
                }
                slot = (slot + 1) & m;
            }
        }

        private void rehash() {
            int newCap = keys.length << 1;
            int newMask = newCap - 1;
            long[] nk = new long[newCap];
            int[] nc = new int[newCap];
            long[] ok = keys;
            int[] oc = counts;
            for (int i = 0; i < ok.length; i++) {
                long k = ok[i];
                if (k != 0L) {
                    int slot = mix64to32(k) & newMask;
                    while (nk[slot] != 0L) {
                        slot = (slot + 1) & newMask;
                    }
                    nk[slot] = k;
                    nc[slot] = oc[i];
                }
            }
            this.keys = nk;
            this.counts = nc;
            this.mask = newMask;
            this.growAt = newCap >>> 1;
        }
    }

    private final Decoder decoder;
    private final LpmTrie trie;
    private final int maxTokenLen;

    private OnPair16Encoder(Decoder decoder, LpmTrie trie, int maxTokenLen) {
        this.decoder = decoder;
        this.trie = trie;
        this.maxTokenLen = maxTokenLen;
    }

    public Decoder decoder() {
        return decoder;
    }

    public int tokenCount() {
        return decoder.tokenCount;
    }

    /** Computes the OnPair paper threshold {@code max(2, floor(log2(S_MiB)))}. */
    public static int computePaperThreshold(long totalBytes) {
        double mib = totalBytes / 1_048_576.0;
        if (mib <= 4.0) {
            return 2;
        }
        return Math.max(2, (int) Math.floor(Math.log(mib) / Math.log(2.0)));
    }

    /** Trains OnPair16 from an array of raw byte strings using default threshold and up to 65,536 tokens. */
    public static OnPair16Encoder trainFromSamples(byte[][] samples, int count) {
        long totalBytes = 0L;
        for (int i = 0; i < count; i++) {
            totalBytes += samples[i].length;
        }
        return trainFromSamples(samples, count, MAX_TOKENS, computePaperThreshold(totalBytes));
    }

    /** Trains OnPair16 from an array of raw byte strings with explicit {@code maxTokens} and {@code threshold}. */
    public static OnPair16Encoder trainFromSamples(byte[][] samples, int count, int maxTokens, int threshold) {
        return trainFromSamples(samples, count, maxTokens, threshold, MAX_TOKEN_LEN);
    }

    /** Trains OnPair / OnPair16 from an array of raw byte strings with explicit {@code maxTokens}, {@code threshold}, and {@code maxTokenLen}. */
    public static OnPair16Encoder trainFromSamples(byte[][] samples, int count, int maxTokens, int threshold, int maxTokenLen) {
        int capTokens = Math.min(MAX_TOKENS, Math.max(256, maxTokens));
        int effThreshold = Math.max(2, threshold);
        int effMaxLen = Math.max(2, maxTokenLen);
        byte[] dictBuf = new byte[Math.max(4096, Math.min(capTokens, 16_384) * 8)];
        int[] dictOff = new int[capTokens + 1];
        int dictPos = 0;
        for (int b = 0; b < 256; b++) {
            dictOff[b] = dictPos;
            dictBuf[dictPos++] = (byte) b;
        }
        dictOff[256] = dictPos;
        int numTokens = 256;
        LpmTrie trie = new LpmTrie(4096);
        PairCounter pairCounter = new PairCounter(4096);
        byte[] mergeScratch = new byte[effMaxLen];

        // Deterministic Fisher-Yates order so sorted inputs get uniform corpus coverage
        int[] order = shuffledOrder(count);

        for (int oi = 0; oi < count && numTokens < capTokens; oi++) {
            byte[] s = samples[order[oi]];
            int len = s.length;
            if (len == 0) continue;
            int pos = 0;
            int first = trie.matchLongest(s, pos, len, effMaxLen);
            int prevId = first & 0xFFFF;
            pos += (first >>> 16);

            while (pos < len && numTokens < capTokens) {
                int next = trie.matchLongest(s, pos, len, effMaxLen);
                int curId = next & 0xFFFF;
                pos += (next >>> 16);

                int prevLen = dictOff[prevId + 1] - dictOff[prevId];
                int curLen = dictOff[curId + 1] - dictOff[curId];
                if (prevLen + curLen <= effMaxLen) {
                    int freq = pairCounter.increment(prevId, curId);
                    if (freq >= effThreshold) {
                        int mergedLen = prevLen + curLen;
                        System.arraycopy(dictBuf, dictOff[prevId], mergeScratch, 0, prevLen);
                        System.arraycopy(dictBuf, dictOff[curId], mergeScratch, prevLen, curLen);
                        int existing = trie.insertIfAbsent(mergeScratch, mergedLen, numTokens);
                        if (existing < 0) {
                            if (dictPos + mergedLen + MAX_TOKEN_LEN > dictBuf.length) {
                                dictBuf = Arrays.copyOf(dictBuf, Math.max(dictBuf.length << 1, dictPos + mergedLen + MAX_TOKEN_LEN));
                            }
                            dictOff[numTokens] = dictPos;
                            System.arraycopy(mergeScratch, 0, dictBuf, dictPos, mergedLen);
                            dictPos += mergedLen;
                            dictOff[numTokens + 1] = dictPos;
                            prevId = numTokens++;
                            continue;
                        } else {
                            prevId = existing;
                            continue;
                        }
                    }
                }
                prevId = curId;
            }
        }
        dictOff[numTokens] = dictPos;
        byte[] exactDict = Arrays.copyOf(dictBuf, dictPos + MAX_TOKEN_LEN);
        int[] exactOff = Arrays.copyOf(dictOff, numTokens + 1);
        return new OnPair16Encoder(new Decoder(numTokens, effMaxLen, exactDict, exactOff), trie, effMaxLen);
    }

    /** Zero-copy OnPair16 training directly over a flat raw-byte arena (max token length 16 bytes). */
    public static OnPair16Encoder trainFromRawArena(byte[] rawBuf, int[] rawOff, int count,
                                                    int maxTokens, int threshold, int maxSampleBytes) {
        return trainFromRawArena(rawBuf, rawOff, count, maxTokens, threshold, maxSampleBytes, MAX_TOKEN_LEN);
    }

    /**
     * Zero-copy OnPair / OnPair16 training directly over a flat raw-byte arena {@code rawBuf}
     * indexed by {@code rawOff[0..count]} over a deterministically shuffled subset up to {@code maxSampleBytes}.
     */
    public static OnPair16Encoder trainFromRawArena(byte[] rawBuf, int[] rawOff, int count,
                                                    int maxTokens, int threshold, int maxSampleBytes,
                                                    int maxTokenLen) {
        int capTokens = Math.min(MAX_TOKENS, Math.max(256, maxTokens));
        int effThreshold = Math.max(2, threshold);
        int effMaxLen = Math.max(2, maxTokenLen);
        byte[] dictBuf = new byte[Math.max(4096, Math.min(capTokens, 16_384) * 8)];
        int[] dictOff = new int[capTokens + 1];
        int dictPos = 0;
        for (int b = 0; b < 256; b++) {
            dictOff[b] = dictPos;
            dictBuf[dictPos++] = (byte) b;
        }
        dictOff[256] = dictPos;
        int numTokens = 256;

        LpmTrie trie = new LpmTrie(4096);
        PairCounter pairCounter = new PairCounter(4096);
        byte[] mergeScratch = new byte[effMaxLen];

        int[] order = shuffledOrder(count);
        long seenBytes = 0L;

        for (int oi = 0; oi < count && numTokens < capTokens; oi++) {
            int idx = order[oi];
            int start = rawOff[idx];
            int end = rawOff[idx + 1];
            int len = end - start;
            if (len <= 0) continue;

            int pos = start;
            int first = trie.matchLongest(rawBuf, pos, end, effMaxLen);
            int prevId = first & 0xFFFF;
            pos += (first >>> 16);

            while (pos < end && numTokens < capTokens) {
                int next = trie.matchLongest(rawBuf, pos, end, effMaxLen);
                int curId = next & 0xFFFF;
                pos += (next >>> 16);

                int prevLen = dictOff[prevId + 1] - dictOff[prevId];
                int curLen = dictOff[curId + 1] - dictOff[curId];
                if (prevLen + curLen <= effMaxLen) {
                    int freq = pairCounter.increment(prevId, curId);
                    if (freq >= effThreshold) {
                        int mergedLen = prevLen + curLen;
                        System.arraycopy(dictBuf, dictOff[prevId], mergeScratch, 0, prevLen);
                        System.arraycopy(dictBuf, dictOff[curId], mergeScratch, prevLen, curLen);
                        int existing = trie.insertIfAbsent(mergeScratch, mergedLen, numTokens);
                        if (existing < 0) {
                            if (dictPos + mergedLen + MAX_TOKEN_LEN > dictBuf.length) {
                                dictBuf = Arrays.copyOf(dictBuf, Math.max(dictBuf.length << 1, dictPos + mergedLen + MAX_TOKEN_LEN));
                            }
                            dictOff[numTokens] = dictPos;
                            System.arraycopy(mergeScratch, 0, dictBuf, dictPos, mergedLen);
                            dictPos += mergedLen;
                            dictOff[numTokens + 1] = dictPos;
                            prevId = numTokens++;
                            continue;
                        } else {
                            prevId = existing;
                            continue;
                        }
                    }
                }
                prevId = curId;
            }
            seenBytes += len;
            if (maxSampleBytes > 0 && seenBytes >= maxSampleBytes) {
                break;
            }
        }
        dictOff[numTokens] = dictPos;
        byte[] exactDict = Arrays.copyOf(dictBuf, dictPos + MAX_TOKEN_LEN);
        int[] exactOff = Arrays.copyOf(dictOff, numTokens + 1);
        return new OnPair16Encoder(new Decoder(numTokens, effMaxLen, exactDict, exactOff), trie, effMaxLen);
    }

    /** Reusable Bellman DP scratch buffer so encoding 65k+ strings allocates zero per-key arrays. */
    public static final class DpScratch {
        int[] dp = new int[256];
        int[] choiceId = new int[256];
        int[] choiceLen = new int[256];

        void ensure(int n) {
            if (dp.length < n + 1) {
                int cap = Math.max(n + 1, dp.length << 1);
                dp = new int[cap];
                choiceId = new int[cap];
                choiceLen = new int[cap];
            }
        }
    }

    /** Exact Bellman DP optimal encoding (min tokens, formally proved in {@code OnPair.dpBytes_le_greedyBytes}). */
    public byte[] encodeOptimalBytes(byte[] src) {
        if (src.length == 0) return new byte[0];
        byte[] dst = new byte[src.length * 2];
        int n = encodeOptimalInto(src, 0, src.length, dst, 0, new DpScratch());
        return Arrays.copyOf(dst, n);
    }

    /**
     * Exact backward Bellman DP optimal encoding into {@code dst[dstOff..]}, returning bytes written.
     * Guaranteed {@code encodeOptimalInto(...) <= encodeInto(...)} for every input.
     */
    public int encodeOptimalInto(byte[] src, int srcOff, int srcLen, byte[] dst, int dstOff, DpScratch scratch) {
        if (srcLen == 0) {
            return 0;
        }
        scratch.ensure(srcLen);
        int[] dp = scratch.dp;
        int[] choiceId = scratch.choiceId;
        int[] choiceLen = scratch.choiceLen;
        dp[srcLen] = 0;

        LpmTrie t = this.trie;
        int maxLen = this.maxTokenLen;
        for (int i = srcLen - 1; i >= 0; i--) {
            t.relaxDpAt(src, srcOff, i, srcLen, maxLen, dp, choiceId, choiceLen);
        }

        int out = dstOff;
        int pos = 0;
        while (pos < srcLen) {
            SHORT_LE.set(dst, out, (short) choiceId[pos]);
            out += 2;
            pos += choiceLen[pos];
        }
        return out - dstOff;
    }

    /**
     * Counts LPM match frequencies of every token across {@code samples[0..sampleCount)} and
     * copies each multi-byte token's bytes (for seeding OnPair16-backed HOPE tries).
     */
    public int[] measureTokenFrequencies(byte[][] samples, int sampleCount) {
        int[] freqs = new int[decoder.tokenCount];
        LpmTrie t = this.trie;
        int maxLen = this.maxTokenLen;
        for (int i = 0; i < sampleCount; i++) {
            byte[] s = samples[i];
            int pos = 0;
            int end = s.length;
            while (pos < end) {
                int match = t.matchLongest(s, pos, end, maxLen);
                freqs[match & 0xFFFF]++;
                pos += (match >>> 16);
            }
        }
        return freqs;
    }

    /** Returns a copy of token {@code id}'s raw byte sequence. */
    public byte[] tokenBytes(int id) {
        int off = decoder.dictOffsets[id];
        int end = decoder.dictOffsets[id + 1];
        return Arrays.copyOfRange(decoder.dictBytes, off, end);
    }

    /** Encodes raw bytes via greedy LPM into a freshly sized byte[] (2 bytes LE per token). */
    public byte[] encodeBytes(byte[] src) {
        if (src.length == 0) return new byte[0];
        byte[] dst = new byte[src.length * 2];
        int n = encodeInto(src, 0, src.length, dst, 0);
        return Arrays.copyOf(dst, n);
    }

    /** Encodes {@code src[srcOff .. srcOff+srcLen)} into {@code dst[dstOff..]}, returning bytes written. */
    public int encodeInto(byte[] src, int srcOff, int srcLen, byte[] dst, int dstOff) {
        int end = srcOff + srcLen;
        int pos = srcOff;
        int out = dstOff;
        LpmTrie t = this.trie;
        int maxLen = this.maxTokenLen;
        while (pos < end) {
            int match = t.matchLongest(src, pos, end, maxLen);
            SHORT_LE.set(dst, out, (short) (match & 0xFFFF));
            out += 2;
            pos += (match >>> 16);
        }
        return out - dstOff;
    }

    private static int[] shuffledOrder(int n) {
        int[] order = new int[n];
        for (int i = 0; i < n; i++) {
            order[i] = i;
        }
        long state = 0x9E3779B97F4A7C15L ^ n;
        for (int i = n - 1; i > 0; i--) {
            state += 0x9E3779B97F4A7C15L;
            long z = state;
            z = (z ^ (z >>> 30)) * 0xBF58476D1CE4E5B9L;
            z = (z ^ (z >>> 27)) * 0x94D049BB133111EBL;
            z ^= (z >>> 31);
            int j = (int) (Long.remainderUnsigned(z, i + 1));
            int tmp = order[i];
            order[i] = order[j];
            order[j] = tmp;
        }
        return order;
    }

    private static int mix64to32(long z) {
        z = (z ^ (z >>> 30)) * 0xBF58476D1CE4E5B9L;
        z = (z ^ (z >>> 27)) * 0x94D049BB133111EBL;
        return (int) (z ^ (z >>> 31));
    }
}

package io.github.maps.impl.fsst;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.util.Arrays;

/**
 * **FSST (Fast Static Symbol Table)** — 1-byte code variant (Boncz, Neumann, Leis, VLDB 2020),
 * backed by the machine-checked Lean 4 round-trip proofs in {@code formal/fsst/Fsst/Fsst8.lean}.
 *
 * <p>Encoding format:
 * <ul>
 *   <li>Codes {@code 0..254} expand to 1..8 raw bytes stored packed little-endian in
 *       {@code long[] symVal} with lengths in {@code byte[] symLen}.</li>
 *   <li>Code {@code 255} ({@code ESCAPE = 0xFF}) is followed by 1 literal raw byte.</li>
 * </ul>
 *
 * <p>Training runs classic 5-generation greedy FSST (1D single-symbol + 2D adjacent-pair
 * gain counters) over a deterministic sample. Lookup-only structures (e.g. immutable CSR maps)
 * can retain only the tiny 2.3 KiB {@link Decoder} ({@code symVal[]} + {@code symLen[]}) and
 * verify keys in {@code 0 B/op} via {@link Decoder#matchesEncodedFastAscii}.
 */
public final class FsstEncoder {

    public static final int ESCAPE = 255;
    public static final int MAX_SYMBOLS = 255;
    public static final int MAX_SYM_LEN = 8;

    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private static final long[] LEN_MASK = new long[9];
    static {
        LEN_MASK[0] = 0L;
        for (int l = 1; l <= 7; l++) {
            LEN_MASK[l] = (1L << (l << 3)) - 1L;
        }
        LEN_MASK[8] = -1L;
    }

    /** Lightweight immutable decoder (only 3 heap objects, ~2.3 KiB). */
    public static final class Decoder {
        final int symbolCount;
        final long[] symVal;
        final byte[] symLen;

        Decoder(int symbolCount, long[] symVal, byte[] symLen) {
            this.symbolCount = symbolCount;
            this.symVal = symVal;
            this.symLen = symLen;
        }

        public int symbolCount() {
            return symbolCount;
        }

        /** Decodes FSST8 bytes into a newly allocated byte[]. */
        public byte[] decodeBytes(byte[] enc, int startOff, int endOff) {
            byte[] buf = new byte[Math.max(16, (endOff - startOff) * 4 + 8)];
            int out = 0;
            int p = startOff;
            long[] sv = this.symVal;
            byte[] sl = this.symLen;
            while (p < endOff) {
                if (out + 16 > buf.length) {
                    buf = Arrays.copyOf(buf, buf.length << 1);
                }
                int code = enc[p++] & 0xFF;
                if (code == ESCAPE) {
                    buf[out++] = enc[p++];
                } else {
                    LONG_LE.set(buf, out, sv[code]);
                    out += sl[code];
                }
            }
            return Arrays.copyOf(buf, out);
        }

        /** Decodes FSST8 bytes into a UTF-8 String (fast ASCII path avoids charset lookup). */
        @SuppressWarnings("deprecation")
        public String decodeString(byte[] enc, int startOff, int endOff, boolean fastAscii) {
            byte[] raw = decodeBytes(enc, startOff, endOff);
            return fastAscii ? new String(raw, 0) : new String(raw, StandardCharsets.UTF_8);
        }

        /** Decodes optional prefix + FSST8 suffix into {@code dst}, returning decoded byte length (or growing if needed). */
        public byte[] decodeWithPrefixBytes(byte[] prefArena, int prefOff, int prefLen,
                                            byte[] enc, int startOff, int endOff,
                                            byte[] scratch, int[] outLen) {
            int est = prefLen + (endOff - startOff) * 4 + 16;
            byte[] buf = (scratch != null && scratch.length >= est) ? scratch : new byte[Math.max(64, est)];
            if (prefLen > 0) {
                System.arraycopy(prefArena, prefOff, buf, 0, prefLen);
            }
            int out = prefLen;
            int p = startOff;
            long[] sv = this.symVal;
            byte[] sl = this.symLen;
            while (p < endOff) {
                if (out + 16 > buf.length) {
                    buf = Arrays.copyOf(buf, buf.length << 1);
                }
                int code = enc[p++] & 0xFF;
                if (code == ESCAPE) {
                    buf[out++] = enc[p++];
                } else {
                    LONG_LE.set(buf, out, sv[code]);
                    out += sl[code];
                }
            }
            outLen[0] = out;
            return buf;
        }

        /** Decodes optional prefix + FSST8 suffix into a String using a reusable scratch buffer. */
        @SuppressWarnings("deprecation")
        public String decodeWithPrefix(byte[] prefArena, int prefOff, int prefLen,
                                       byte[] enc, int startOff, int endOff,
                                       byte[] scratch, boolean fastAscii) {
            int[] outLen = new int[1];
            byte[] buf = decodeWithPrefixBytes(prefArena, prefOff, prefLen, enc, startOff, endOff, scratch, outLen);
            int out = outLen[0];
            if (out == 0) return "";
            return fastAscii
                    ? new String(buf, 0, 0, out)
                    : new String(buf, 0, out, StandardCharsets.UTF_8);
        }

        /**
         * Zero-allocation ({@code 0 B/op}) direct verification of a fast-ASCII {@link String}
         * starting at {@code kStart} against FSST8-encoded bytes in {@code enc[startOff .. endOff)}.
         */
        public boolean matchesEncodedFastAscii(String key, int kStart, byte[] enc, int startOff, int endOff) {
            int kLen = key.length();
            int kPos = kStart;
            int p = startOff;
            long[] sv = this.symVal;
            byte[] sl = this.symLen;
            while (p < endOff) {
                int code = enc[p++] & 0xFF;
                if (code == ESCAPE) {
                    if (kPos >= kLen || key.charAt(kPos) != (enc[p++] & 0xFF)) {
                        return false;
                    }
                    kPos++;
                } else {
                    int len = sl[code];
                    if (kPos + len > kLen) {
                        return false;
                    }
                    long w = sv[code];
                    for (int i = 0; i < len; i++) {
                        if (key.charAt(kPos + i) != (int) ((w >>> (i << 3)) & 0xFFL)) {
                            return false;
                        }
                    }
                    kPos += len;
                }
            }
            return kPos == kLen;
        }

        public boolean matchesEncodedFastAscii(String key, byte[] enc, int startOff, int endOff) {
            return matchesEncodedFastAscii(key, 0, enc, startOff, endOff);
        }

        /** Zero-allocation direct verification of raw UTF-8 byte slice against FSST8-encoded bytes. */
        public boolean matchesEncodedBytes(byte[] keyBytes, int kStart, int kEnd,
                                           byte[] enc, int startOff, int endOff) {
            int kPos = kStart;
            int p = startOff;
            long[] sv = this.symVal;
            byte[] sl = this.symLen;
            while (p < endOff) {
                int code = enc[p++] & 0xFF;
                if (code == ESCAPE) {
                    if (kPos >= kEnd || keyBytes[kPos] != enc[p++]) {
                        return false;
                    }
                    kPos++;
                } else {
                    int len = sl[code];
                    if (kPos + len > kEnd) {
                        return false;
                    }
                    long w = sv[code];
                    for (int i = 0; i < len; i++) {
                        if ((keyBytes[kPos + i] & 0xFF) != (int) ((w >>> (i << 3)) & 0xFFL)) {
                            return false;
                        }
                    }
                    kPos += len;
                }
            }
            return kPos == kEnd;
        }

        public boolean matchesEncodedBytes(byte[] keyBytes, byte[] enc, int startOff, int endOff) {
            return matchesEncodedBytes(keyBytes, 0, keyBytes.length, enc, startOff, endOff);
        }
    }

    private final Decoder decoder;
    // Fast greedy encoder dispatch:
    // - singleByteCode[b] = code (0..254) for 1-byte symbol {b}, or -1 if absent
    // - multiOff[b]..multiOff[b+1] lists multi-byte symbol codes (len 2..8) starting with byte b,
    //   sorted strictly longest-first so first match == greedy longest match!
    private final short[] singleByteCode;
    private final short[] multiOff;
    private final short[] multiCodes;

    FsstEncoder(int symbolCount, long[] symVal, byte[] symLen) {
        this.decoder = new Decoder(symbolCount, symVal, symLen);
        short[] sbc = new short[256];
        Arrays.fill(sbc, (short) -1);
        int[] bucketCnt = new int[256];
        int totalMulti = 0;
        for (int c = 0; c < symbolCount; c++) {
            int len = symLen[c];
            int b0 = (int) (symVal[c] & 0xFFL);
            if (len == 1) {
                sbc[b0] = (short) c;
            } else if (len >= 2) {
                bucketCnt[b0]++;
                totalMulti++;
            }
        }
        short[] mOff = new short[257];
        for (int b = 0; b < 256; b++) {
            mOff[b + 1] = (short) (mOff[b] + bucketCnt[b]);
        }
        short[] mCodes = new short[totalMulti];
        int[] cursor = new int[256];
        for (int b = 0; b < 256; b++) {
            cursor[b] = mOff[b];
        }
        // Insert symbols in descending length order (8 down to 2) so each bucket is longest-first
        for (int targetLen = MAX_SYM_LEN; targetLen >= 2; targetLen--) {
            for (int c = 0; c < symbolCount; c++) {
                if (symLen[c] == targetLen) {
                    int b0 = (int) (symVal[c] & 0xFFL);
                    mCodes[cursor[b0]++] = (short) c;
                }
            }
        }
        this.singleByteCode = sbc;
        this.multiOff = mOff;
        this.multiCodes = mCodes;
    }

    public Decoder decoder() {
        return decoder;
    }

    public int symbolCount() {
        return decoder.symbolCount;
    }

    /** Greedy longest-match FSST8 encoding into a freshly sized byte[]. */
    public byte[] encodeBytes(byte[] src) {
        byte[] dst = new byte[src.length * 2 + 1];
        int n = encodeInto(src, 0, src.length, dst, 0);
        return Arrays.copyOf(dst, n);
    }

    /** Greedy longest-match FSST8 encoding into {@code dst[dstOff..]}, returning bytes written. */
    public int encodeInto(byte[] src, int srcOff, int srcLen, byte[] dst, int dstOff) {
        long[] sv = decoder.symVal;
        byte[] sl = decoder.symLen;
        short[] sbc = this.singleByteCode;
        short[] mOff = this.multiOff;
        short[] mCodes = this.multiCodes;

        int end = srcOff + srcLen;
        int pos = srcOff;
        int out = dstOff;

        while (pos < end) {
            int rem = end - pos;
            int b0 = src[pos] & 0xFF;
            int lo = mOff[b0];
            int hi = mOff[b0 + 1];
            int matchedCode = -1;
            int matchedLen = 1;

            if (lo < hi && rem >= 2) {
                long w = loadPartialLE(src, pos, rem);
                for (int idx = lo; idx < hi; idx++) {
                    int c = mCodes[idx];
                    int len = sl[c];
                    if (len <= rem && ((w ^ sv[c]) & LEN_MASK[len]) == 0L) {
                        matchedCode = c;
                        matchedLen = len;
                        break;
                    }
                }
            }
            if (matchedCode >= 0) {
                dst[out++] = (byte) matchedCode;
                pos += matchedLen;
            } else {
                int sc = sbc[b0];
                if (sc >= 0) {
                    dst[out++] = (byte) sc;
                } else {
                    dst[out++] = (byte) ESCAPE;
                    dst[out++] = (byte) b0;
                }
                pos++;
            }
        }
        return out - dstOff;
    }

    /** Reusable DP scratch buffer so encoding 65k+ strings allocates zero per-key arrays. */
    public static final class DpScratch {
        int[] dp = new int[256];
        short[] choiceCode = new short[256];
        byte[] choiceLen = new byte[256];

        void ensure(int n) {
            if (dp.length < n + 1) {
                int cap = Math.max(n + 1, dp.length << 1);
                dp = new int[cap];
                choiceCode = new short[cap];
                choiceLen = new byte[cap];
            }
        }
    }

    /** Optimal DP shortest-path FSST8 encoding into a freshly sized byte[]. */
    public byte[] encodeOptimalBytes(byte[] src) {
        return encodeOptimalBytes(src, new DpScratch());
    }

    public byte[] encodeOptimalBytes(byte[] src, DpScratch scratch) {
        byte[] dst = new byte[src.length * 2 + 1];
        int n = encodeOptimalInto(src, 0, src.length, dst, 0, scratch);
        return Arrays.copyOf(dst, n);
    }

    public byte[] encodeOptimalString(String s, boolean fastAscii, DpScratch scratch) {
        byte[] raw = fastAscii ? toAsciiBytes(s) : s.getBytes(StandardCharsets.UTF_8);
        return encodeOptimalBytes(raw, scratch);
    }

    /**
     * Optimal Dynamic Programming (DP) shortest-path FSST8 encoding (OptFSST, arXiv:2607.11271),
     * guaranteed {@code <= greedy} byte length by {@code Fsst.dp_lower_bound}.
     */
    public int encodeOptimalInto(byte[] src, int srcOff, int srcLen, byte[] dst, int dstOff, DpScratch scratch) {
        if (srcLen == 0) return 0;
        scratch.ensure(srcLen);
        int[] dp = scratch.dp;
        short[] choiceCode = scratch.choiceCode;
        byte[] choiceLen = scratch.choiceLen;

        long[] sv = decoder.symVal;
        byte[] sl = decoder.symLen;
        short[] sbc = this.singleByteCode;
        short[] mOff = this.multiOff;
        short[] mCodes = this.multiCodes;

        dp[srcLen] = 0;
        for (int i = srcLen - 1; i >= 0; i--) {
            int rem = srcLen - i;
            int b0 = src[srcOff + i] & 0xFF;
            int sc = sbc[b0];
            int bestCost = (sc >= 0 ? 1 : 2) + dp[i + 1];
            short bestCode = (short) sc; // -1 means ESCAPE
            byte bestLen = 1;

            int lo = mOff[b0];
            int hi = mOff[b0 + 1];
            if (lo < hi && rem >= 2) {
                long w = loadPartialLE(src, srcOff + i, rem);
                for (int idx = lo; idx < hi; idx++) {
                    int c = mCodes[idx];
                    int len = sl[c];
                    if (len <= rem && ((w ^ sv[c]) & LEN_MASK[len]) == 0L) {
                        int candCost = 1 + dp[i + len];
                        if (candCost < bestCost || (candCost == bestCost && len > bestLen)) {
                            bestCost = candCost;
                            bestCode = (short) c;
                            bestLen = (byte) len;
                        }
                    }
                }
            }
            dp[i] = bestCost;
            choiceCode[i] = bestCode;
            choiceLen[i] = bestLen;
        }

        int out = dstOff;
        int i = 0;
        while (i < srcLen) {
            int code = choiceCode[i];
            if (code >= 0) {
                dst[out++] = (byte) code;
                i += choiceLen[i];
            } else {
                dst[out++] = (byte) ESCAPE;
                dst[out++] = src[srcOff + i];
                i++;
            }
        }
        return out - dstOff;
    }

    public byte[] encodeString(String s, boolean fastAscii) {
        byte[] raw = fastAscii ? toAsciiBytes(s) : s.getBytes(StandardCharsets.UTF_8);
        return encodeBytes(raw);
    }

    public String decodeString(byte[] enc, boolean fastAscii) {
        return decoder.decodeString(enc, 0, enc.length, fastAscii);
    }

    public byte[] decodeBytes(byte[] enc) {
        return decoder.decodeBytes(enc, 0, enc.length);
    }

    /* ===================== Training: 5-Generation Classic FSST ===================== */

    public static FsstEncoder trainFromStrings(String[] keys, int count, boolean fastAscii) {
        byte[][] sample = buildSampleFromStrings(keys, count, fastAscii, 64 * 1024);
        return trainFromSamples(sample, sample.length);
    }

    public static FsstEncoder trainFromByteArrays(byte[][] keys, int count) {
        byte[][] sample = buildSampleFromBytes(keys, count, 64 * 1024);
        return trainFromSamples(sample, sample.length);
    }

    /**
     * Trains a 1-byte FSST symbol table (<= 255 symbols) via 5-generation iterative
     * 1D + 2D frequency gain maximization (Boncz et al., VLDB 2020).
     */
    public static FsstEncoder trainFromSamples(byte[][] samples, int sampleCount) {
        if (sampleCount == 0) {
            return new FsstEncoder(0, new long[0], new byte[0]);
        }

        // Start with an empty table (all literal bytes escaped) so gen 0 discovers single bytes + pairs
        FsstEncoder cur = new FsstEncoder(0, new long[0], new byte[0]);

        // 512 unified training symbol IDs:
        //   0..255   = escaped literal bytes (len 1)
        //   256..510 = current table codes 0..254
        final int LIT_BASE = 0;
        final int SYM_BASE = 256;
        final int TOTAL_IDS = 512;

        int[] count1 = new int[TOTAL_IDS];
        int[] count2 = new int[TOTAL_IDS * TOTAL_IDS];
        int[] touchedPrev = new int[TOTAL_IDS];

        final int GENERATIONS = 5;
        for (int gen = 0; gen < GENERATIONS; gen++) {
            Arrays.fill(count1, 0);
            int touchedPrevCnt = 0;
            boolean[] prevSeen = new boolean[TOTAL_IDS];

            int sampleFraction = (gen < 4) ? (gen + 1) : 5;
            long[] sv = cur.decoder.symVal;
            byte[] sl = cur.decoder.symLen;
            short[] sbc = cur.singleByteCode;
            short[] mOff = cur.multiOff;
            short[] mCodes = cur.multiCodes;

            for (int si = 0; si < sampleCount; si++) {
                // Early generations use progressive subsample (classic FSST speedup)
                if (sampleFraction < 5 && (si % 5) >= sampleFraction) {
                    continue;
                }
                byte[] src = samples[si];
                int len = src.length;
                int pos = 0;
                int prevId = -1;
                while (pos < len) {
                    int rem = len - pos;
                    int b0 = src[pos] & 0xFF;
                    int lo = mOff[b0];
                    int hi = mOff[b0 + 1];
                    int matchedCode = -1;
                    int matchedLen = 1;
                    if (lo < hi && rem >= 2) {
                        long w = loadPartialLE(src, pos, rem);
                        for (int idx = lo; idx < hi; idx++) {
                            int c = mCodes[idx];
                            int clen = sl[c];
                            if (clen <= rem && ((w ^ sv[c]) & LEN_MASK[clen]) == 0L) {
                                matchedCode = c;
                                matchedLen = clen;
                                break;
                            }
                        }
                    }
                    int curId;
                    if (matchedCode >= 0) {
                        curId = SYM_BASE + matchedCode;
                        pos += matchedLen;
                    } else {
                        int sc = sbc[b0];
                        curId = (sc >= 0) ? (SYM_BASE + sc) : (LIT_BASE + b0);
                        pos++;
                    }
                    count1[curId]++;
                    if (prevId >= 0) {
                        if (!prevSeen[prevId]) {
                            prevSeen[prevId] = true;
                            touchedPrev[touchedPrevCnt++] = prevId;
                        }
                        count2[prevId * TOTAL_IDS + curId]++;
                    }
                    prevId = curId;
                }
            }

            // Collect unique candidates (len 1..8) with gain = freq * symLen
            CandTable cands = new CandTable(4096);
            for (int id = 0; id < TOTAL_IDS; id++) {
                int f = count1[id];
                if (f == 0) continue;
                long val1;
                int len1;
                if (id < SYM_BASE) {
                    val1 = id & 0xFFL;
                    len1 = 1;
                } else {
                    int c = id - SYM_BASE;
                    val1 = sv[c];
                    len1 = sl[c];
                }
                // Classic FSST boosts single-byte symbols slightly so frequent bytes don't escape
                long gain = (len1 == 1) ? (long) f * 2L : (long) f * len1;
                cands.addMax(val1, len1, gain);
            }

            for (int ti = 0; ti < touchedPrevCnt; ti++) {
                int p = touchedPrev[ti];
                long val1;
                int len1;
                if (p < SYM_BASE) {
                    val1 = p & 0xFFL;
                    len1 = 1;
                } else {
                    int c = p - SYM_BASE;
                    val1 = sv[c];
                    len1 = sl[c];
                }
                int rowOff = p * TOTAL_IDS;
                if (len1 < MAX_SYM_LEN) {
                    for (int q = 0; q < TOTAL_IDS; q++) {
                        int f2 = count2[rowOff + q];
                        if (f2 == 0) continue;
                        count2[rowOff + q] = 0; // clear as we go!
                        long val2;
                        int len2;
                        if (q < SYM_BASE) {
                            val2 = q & 0xFFL;
                            len2 = 1;
                        } else {
                            int c = q - SYM_BASE;
                            val2 = sv[c];
                            len2 = sl[c];
                        }
                        int catLen = len1 + len2;
                        if (catLen <= MAX_SYM_LEN) {
                            long catVal = val1 | (val2 << (len1 << 3));
                            cands.addMax(catVal, catLen, (long) f2 * catLen);
                        }
                    }
                } else {
                    Arrays.fill(count2, rowOff, rowOff + TOTAL_IDS, 0);
                }
            }

            cur = cands.buildTopFsst8(MAX_SYMBOLS);
        }
        return cur;
    }

    /* ===================== Training: OptFSST (3D Triples + DP Feedback + Pruning) ===================== */

    public static FsstEncoder trainOptFromStrings(String[] keys, int count, boolean fastAscii) {
        byte[][] sample = buildSampleFromStrings(keys, count, fastAscii, 96 * 1024);
        return trainOptFromSamples(sample, sample.length);
    }

    /**
     * Trains an **OptFSST** 1-byte symbol table ({@code <= 255} symbols) using:
     * <ol>
     *   <li>1D single, 2D pair, and **3D triple** ({@code (t0, t1, t2)}) frequency counters.</li>
     *   <li>**Optimal DP parsing** in later generations ({@code gen >= 2}) so counts reflect true
     *       optimal-parse usage and unused symbols are automatically evicted.</li>
     *   <li>**Prefix/suffix conflict pruning** during top-255 candidate selection.</li>
     * </ol>
     */
    public static FsstEncoder trainOptFromSamples(byte[][] samples, int sampleCount) {
        if (sampleCount == 0) {
            return new FsstEncoder(0, new long[0], new byte[0]);
        }

        FsstEncoder cur = new FsstEncoder(0, new long[0], new byte[0]);
        final int LIT_BASE = 0;
        final int SYM_BASE = 256;
        final int TOTAL_IDS = 512;

        int[] count1 = new int[TOTAL_IDS];
        int[] count2 = new int[TOTAL_IDS * TOTAL_IDS];
        int[] touchedPrev = new int[TOTAL_IDS];
        LongIntCounter tripleCounter = new LongIntCounter(16384);
        DpScratch dpScratch = new DpScratch();

        FsstEncoder best = cur;
        long bestSampleBytes = Long.MAX_VALUE;
        byte[] evalTmp = new byte[512];

        final int GENERATIONS = 6;
        for (int gen = 0; gen < GENERATIONS; gen++) {
            Arrays.fill(count1, 0);
            tripleCounter.clear();
            int touchedPrevCnt = 0;
            boolean[] prevSeen = new boolean[TOTAL_IDS];

            int sampleFraction = (gen < 4) ? (gen + 2) : 6;
            boolean useDp = (gen >= 2);
            long[] sv = cur.decoder.symVal;
            byte[] sl = cur.decoder.symLen;
            short[] sbc = cur.singleByteCode;
            short[] mOff = cur.multiOff;
            short[] mCodes = cur.multiCodes;
            long genBytes = 0L;

            for (int si = 0; si < sampleCount; si++) {
                if (sampleFraction < 6 && (si % 6) >= sampleFraction) {
                    continue;
                }
                byte[] src = samples[si];
                int len = src.length;
                if (len == 0) continue;

                int prev2 = -1;
                int prev1 = -1;

                if (useDp) {
                    // Run DP optimal parse on sample string
                    dpScratch.ensure(len);
                    int[] dp = dpScratch.dp;
                    short[] cCode = dpScratch.choiceCode;
                    byte[] cLen = dpScratch.choiceLen;
                    dp[len] = 0;
                    for (int i = len - 1; i >= 0; i--) {
                        int rem = len - i;
                        int b0 = src[i] & 0xFF;
                        int sc = sbc[b0];
                        int bestCost = (sc >= 0 ? 1 : 2) + dp[i + 1];
                        short bestCode = (short) sc;
                        byte bestLen = 1;
                        int lo = mOff[b0];
                        int hi = mOff[b0 + 1];
                        if (lo < hi && rem >= 2) {
                            long w = loadPartialLE(src, i, rem);
                            for (int idx = lo; idx < hi; idx++) {
                                int c = mCodes[idx];
                                int clen = sl[c];
                                if (clen <= rem && ((w ^ sv[c]) & LEN_MASK[clen]) == 0L) {
                                    int candCost = 1 + dp[i + clen];
                                    if (candCost < bestCost || (candCost == bestCost && clen > bestLen)) {
                                        bestCost = candCost;
                                        bestCode = (short) c;
                                        bestLen = (byte) clen;
                                    }
                                }
                            }
                        }
                        dp[i] = bestCost;
                        cCode[i] = bestCode;
                        cLen[i] = bestLen;
                    }
                    genBytes += dp[0];
                    int pos = 0;
                    while (pos < len) {
                        int code = cCode[pos];
                        int curId;
                        if (code >= 0) {
                            curId = SYM_BASE + code;
                            pos += cLen[pos];
                        } else {
                            curId = LIT_BASE + (src[pos] & 0xFF);
                            pos++;
                        }
                        count1[curId]++;
                        if (prev1 >= 0) {
                            if (!prevSeen[prev1]) {
                                prevSeen[prev1] = true;
                                touchedPrev[touchedPrevCnt++] = prev1;
                            }
                            count2[prev1 * TOTAL_IDS + curId]++;
                            if (prev2 >= 0) {
                                int l2 = (prev2 < SYM_BASE) ? 1 : sl[prev2 - SYM_BASE];
                                int l1 = (prev1 < SYM_BASE) ? 1 : sl[prev1 - SYM_BASE];
                                int l0 = (curId < SYM_BASE) ? 1 : sl[curId - SYM_BASE];
                                if (l2 + l1 + l0 <= MAX_SYM_LEN) {
                                    long tKey = ((long) prev2 << 20) | ((long) prev1 << 10) | curId;
                                    tripleCounter.increment(tKey);
                                }
                            }
                        }
                        prev2 = prev1;
                        prev1 = curId;
                    }
                } else {
                    int pos = 0;
                    while (pos < len) {
                        int rem = len - pos;
                        int b0 = src[pos] & 0xFF;
                        int lo = mOff[b0];
                        int hi = mOff[b0 + 1];
                        int matchedCode = -1;
                        int matchedLen = 1;
                        if (lo < hi && rem >= 2) {
                            long w = loadPartialLE(src, pos, rem);
                            for (int idx = lo; idx < hi; idx++) {
                                int c = mCodes[idx];
                                int clen = sl[c];
                                if (clen <= rem && ((w ^ sv[c]) & LEN_MASK[clen]) == 0L) {
                                    matchedCode = c;
                                    matchedLen = clen;
                                    break;
                                }
                            }
                        }
                        int curId;
                        if (matchedCode >= 0) {
                            curId = SYM_BASE + matchedCode;
                            pos += matchedLen;
                        } else {
                            int sc = sbc[b0];
                            curId = (sc >= 0) ? (SYM_BASE + sc) : (LIT_BASE + b0);
                            pos++;
                        }
                        count1[curId]++;
                        if (prev1 >= 0) {
                            if (!prevSeen[prev1]) {
                                prevSeen[prev1] = true;
                                touchedPrev[touchedPrevCnt++] = prev1;
                            }
                            count2[prev1 * TOTAL_IDS + curId]++;
                            if (prev2 >= 0) {
                                int l2 = (prev2 < SYM_BASE) ? 1 : sl[prev2 - SYM_BASE];
                                int l1 = (prev1 < SYM_BASE) ? 1 : sl[prev1 - SYM_BASE];
                                int l0 = (curId < SYM_BASE) ? 1 : sl[curId - SYM_BASE];
                                if (l2 + l1 + l0 <= MAX_SYM_LEN) {
                                    long tKey = ((long) prev2 << 20) | ((long) prev1 << 10) | curId;
                                    tripleCounter.increment(tKey);
                                }
                            }
                        }
                        prev2 = prev1;
                        prev1 = curId;
                    }
                }
            }
            if (sampleFraction == 6 && useDp && genBytes < bestSampleBytes) {
                bestSampleBytes = genBytes;
                best = cur;
            }

            CandTable cands = new CandTable(8192);
            // 1D candidates (true net saved bytes: len=1 saves 1B vs escape; len>=2 saves (len-1)B vs 1B codes)
            for (int id = 0; id < TOTAL_IDS; id++) {
                int f = count1[id];
                if (f == 0) continue;
                long val1 = (id < SYM_BASE) ? (id & 0xFFL) : sv[id - SYM_BASE];
                int len1 = (id < SYM_BASE) ? 1 : sl[id - SYM_BASE];
                // Keep all active single-byte symbols when frequent enough to avoid 2B escapes
                long gain = (len1 == 1) ? ((long) f * 2L) : ((long) f * len1);
                cands.addMaxWithFreq(val1, len1, gain, f);
            }
            // 2D pair candidates
            for (int ti = 0; ti < touchedPrevCnt; ti++) {
                int p = touchedPrev[ti];
                long val1 = (p < SYM_BASE) ? (p & 0xFFL) : sv[p - SYM_BASE];
                int len1 = (p < SYM_BASE) ? 1 : sl[p - SYM_BASE];
                int rowOff = p * TOTAL_IDS;
                if (len1 < MAX_SYM_LEN) {
                    for (int q = 0; q < TOTAL_IDS; q++) {
                        int f2 = count2[rowOff + q];
                        if (f2 == 0) continue;
                        count2[rowOff + q] = 0;
                        long val2 = (q < SYM_BASE) ? (q & 0xFFL) : sv[q - SYM_BASE];
                        int len2 = (q < SYM_BASE) ? 1 : sl[q - SYM_BASE];
                        int catLen = len1 + len2;
                        if (catLen <= MAX_SYM_LEN) {
                            long catVal = val1 | (val2 << (len1 << 3));
                            cands.addMaxWithFreq(catVal, catLen, (long) f2 * catLen, f2);
                        }
                    }
                } else {
                    Arrays.fill(count2, rowOff, rowOff + TOTAL_IDS, 0);
                }
            }
            // 3D triple candidates!
            tripleCounter.forEach((tKey, f3) -> {
                if (f3 < 2) return;
                int id0 = (int) ((tKey >>> 20) & 0x3FFL);
                int id1 = (int) ((tKey >>> 10) & 0x3FFL);
                int id2 = (int) (tKey & 0x3FFL);
                long v0 = (id0 < SYM_BASE) ? (id0 & 0xFFL) : sv[id0 - SYM_BASE];
                int l0 = (id0 < SYM_BASE) ? 1 : sl[id0 - SYM_BASE];
                long v1 = (id1 < SYM_BASE) ? (id1 & 0xFFL) : sv[id1 - SYM_BASE];
                int l1 = (id1 < SYM_BASE) ? 1 : sl[id1 - SYM_BASE];
                long v2 = (id2 < SYM_BASE) ? (id2 & 0xFFL) : sv[id2 - SYM_BASE];
                int l2 = (id2 < SYM_BASE) ? 1 : sl[id2 - SYM_BASE];
                int catLen = l0 + l1 + l2;
                if (catLen <= MAX_SYM_LEN) {
                    long catVal = v0 | (v1 << (l0 << 3)) | (v2 << ((l0 + l1) << 3));
                    cands.addMaxWithFreq(catVal, catLen, (long) f3 * catLen, f3);
                }
            });

            cur = (gen < GENERATIONS - 1)
                    ? cands.buildTopOptFsst8(MAX_SYMBOLS)
                    : cands.buildTopFsst8(MAX_SYMBOLS);
        }
        // Final check: compare last generation against best previous generation on full sample
        long finalBytes = 0L;
        for (int si = 0; si < sampleCount; si++) {
            byte[] src = samples[si];
            if (src.length * 2 + 16 > evalTmp.length) evalTmp = new byte[src.length * 2 + 16];
            finalBytes += cur.encodeOptimalInto(src, 0, src.length, evalTmp, 0, dpScratch);
        }
        return (finalBytes <= bestSampleBytes) ? cur : best;
    }

    /* ===================== Shared Helpers ===================== */

    static long loadPartialLE(byte[] src, int pos, int rem) {
        if (rem >= 8) {
            return (long) LONG_LE.get(src, pos);
        }
        long w = 0L;
        for (int i = 0; i < rem; i++) {
            w |= (src[pos + i] & 0xFFL) << (i << 3);
        }
        return w;
    }

    static byte[] toAsciiBytes(String s) {
        int n = s.length();
        byte[] b = new byte[n];
        for (int i = 0; i < n; i++) {
            b[i] = (byte) s.charAt(i);
        }
        return b;
    }

    static byte[][] buildSampleFromStrings(String[] keys, int count, boolean fastAscii, int maxBytes) {
        if (count <= 0) return new byte[0][];
        int step = Math.max(1, count / 2048);
        byte[][] tmp = new byte[Math.min(count, 4096)][];
        int out = 0;
        int totalBytes = 0;
        for (int i = 0; i < count && out < tmp.length && totalBytes < maxBytes; i += step) {
            byte[] b = fastAscii ? toAsciiBytes(keys[i]) : keys[i].getBytes(StandardCharsets.UTF_8);
            tmp[out++] = b;
            totalBytes += b.length;
        }
        return Arrays.copyOf(tmp, out);
    }

    static byte[][] buildSampleFromBytes(byte[][] keys, int count, int maxBytes) {
        if (count <= 0) return new byte[0][];
        int step = Math.max(1, count / 2048);
        byte[][] tmp = new byte[Math.min(count, 4096)][];
        int out = 0;
        int totalBytes = 0;
        for (int i = 0; i < count && out < tmp.length && totalBytes < maxBytes; i += step) {
            tmp[out++] = keys[i];
            totalBytes += keys[i].length;
        }
        return Arrays.copyOf(tmp, out);
    }

    /** Sparse open-addressing long->int counter for 3D symbol triples. */
    static final class LongIntCounter {
        private long[] keys;
        private int[] counts;
        private int mask;
        private int size;

        LongIntCounter(int initialCap) {
            int cap = Integer.highestOneBit(Math.max(16, initialCap) - 1) << 1;
            this.keys = new long[cap];
            this.counts = new int[cap];
            this.mask = cap - 1;
        }

        void clear() {
            if (size > 0) {
                Arrays.fill(counts, 0);
                size = 0;
            }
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
        interface EntryVisitor {
            void accept(long key, int freq);
        }

        void forEach(EntryVisitor v) {
            for (int i = 0; i < keys.length; i++) {
                int c = counts[i];
                if (c != 0) v.accept(keys[i], c);
            }
        }
    }

    /** Compact open-addressing candidate deduplication table keyed by (symVal, symLen). */
    static final class CandTable {
        private long[] vals;
        private byte[] lens;
        private long[] gains;
        private int[] freqs;
        private int mask;
        private int size;

        CandTable(int initialCap) {
            int cap = Integer.highestOneBit(Math.max(16, initialCap) - 1) << 1;
            this.vals = new long[cap];
            this.lens = new byte[cap];
            this.gains = new long[cap];
            this.freqs = new int[cap];
            this.mask = cap - 1;
        }

        void addMax(long val, int len, long gain) {
            addMaxWithFreq(val, len, gain, 1);
        }

        void addMaxWithFreq(long val, int len, long gain, int freq) {
            if (gain <= 0L) return;
            if ((size + 1) * 3 >= vals.length * 2) {
                rehash();
            }
            int idx = hash(val, len) & mask;
            for (;;) {
                int l = lens[idx];
                if (l == 0) {
                    vals[idx] = val;
                    lens[idx] = (byte) len;
                    gains[idx] = gain;
                    freqs[idx] = freq;
                    size++;
                    return;
                }
                if (l == len && vals[idx] == val) {
                    if (gain > gains[idx]) {
                        gains[idx] = gain;
                        freqs[idx] = freq;
                    }
                    return;
                }
                idx = (idx + 1) & mask;
            }
        }

        private static int hash(long val, int len) {
            long h = (val ^ (len * 0x9E3779B97F4A7C15L)) * 0xBF58476D1CE4E5B9L;
            return (int) (h ^ (h >>> 32));
        }

        private void rehash() {
            int newCap = vals.length << 1;
            long[] nv = new long[newCap];
            byte[] nl = new byte[newCap];
            long[] ng = new long[newCap];
            int[] nf = new int[newCap];
            int nm = newCap - 1;
            for (int i = 0; i < vals.length; i++) {
                int l = lens[i];
                if (l != 0) {
                    int idx = hash(vals[i], l) & nm;
                    while (nl[idx] != 0) idx = (idx + 1) & nm;
                    nv[idx] = vals[i];
                    nl[idx] = (byte) l;
                    ng[idx] = gains[i];
                    nf[idx] = freqs[i];
                }
            }
            vals = nv;
            lens = nl;
            gains = ng;
            freqs = nf;
            mask = nm;
        }

        FsstEncoder buildTopFsst8(int maxSymbols) {
            Integer[] order = extractSortedIndices();
            int n = Math.min(maxSymbols, order.length);
            long[] sv = new long[n];
            byte[] sl = new byte[n];
            for (int i = 0; i < n; i++) {
                int idx = order[i];
                sv[i] = vals[idx];
                sl[i] = lens[idx];
            }
            return new FsstEncoder(n, sv, sl);
        }

        /**
         * OptFSST residual-frequency pruning: when a longer symbol S is selected with frequency f(S),
         * any shorter proper prefix/suffix s has its frequency discounted by f(S) and is only
         * skipped if its residual frequency drops to <= 0 (100% explained by S).
         */
        FsstEncoder buildTopOptFsst8(int maxSymbols) {
            Integer[] order = extractSortedIndices();
            long[] sv = new long[maxSymbols];
            byte[] sl = new byte[maxSymbols];
            int[] sf = new int[maxSymbols];
            int n = 0;
            for (int k = 0; k < order.length && n < maxSymbols; k++) {
                int idx = order[k];
                long v = vals[idx];
                int len = lens[idx];
                int f = freqs[idx];
                if (len >= 2 && isFullyExplainedBySelected(v, len, f, sv, sl, sf, n)) {
                    continue;
                }
                sv[n] = v;
                sl[n] = (byte) len;
                sf[n] = f;
                n++;
            }
            return new FsstEncoder(n, Arrays.copyOf(sv, n), Arrays.copyOf(sl, n));
        }

        Fsst12Encoder buildTopFsst12(int maxMultiSymbols) {
            Integer[] order = extractSortedIndices();
            int n = Math.min(maxMultiSymbols, order.length);
            long[] sv = new long[256 + n];
            byte[] sl = new byte[256 + n];
            for (int b = 0; b < 256; b++) {
                sv[b] = b & 0xFFL;
                sl[b] = 1;
            }
            for (int i = 0; i < n; i++) {
                int idx = order[i];
                sv[256 + i] = vals[idx];
                sl[256 + i] = lens[idx];
            }
            return new Fsst12Encoder(256 + n, sv, sl);
        }

        /** OptFSST12 residual-frequency pruning using first-byte buckets. */
        Fsst12Encoder buildTopOptFsst12(int maxMultiSymbols) {
            Integer[] order = extractSortedIndices();
            long[] sv = new long[256 + maxMultiSymbols];
            byte[] sl = new byte[256 + maxMultiSymbols];
            for (int b = 0; b < 256; b++) {
                sv[b] = b & 0xFFL;
                sl[b] = 1;
            }
            int[] head = new int[256];
            Arrays.fill(head, -1);
            int[] next = new int[maxMultiSymbols];
            int[] selFreq = new int[maxMultiSymbols];
            int n = 0;
            for (int k = 0; k < order.length && n < maxMultiSymbols; k++) {
                int idx = order[k];
                long v = vals[idx];
                int len = lens[idx];
                int f = freqs[idx];
                if (len < 2) continue;
                int b0 = (int) (v & 0xFFL);
                long remFreq = f;
                long maskL = LEN_MASK[len];
                for (int cur = head[b0]; cur != -1; cur = next[cur]) {
                    int sLen = sl[256 + cur];
                    if (sLen > len && (sv[256 + cur] & maskL) == v) {
                        remFreq -= selFreq[cur];
                        if (remFreq <= 0) break;
                    }
                }
                if (remFreq <= 0) continue;
                sv[256 + n] = v;
                sl[256 + n] = (byte) len;
                selFreq[n] = (int) remFreq;
                next[n] = head[b0];
                head[b0] = n;
                n++;
            }
            return new Fsst12Encoder(256 + n, Arrays.copyOf(sv, 256 + n), Arrays.copyOf(sl, 256 + n));
        }

        private static boolean isFullyExplainedBySelected(long v, int len, int f,
                                                          long[] sv, byte[] sl, int[] sf, int n) {
            long rem = f;
            long maskL = LEN_MASK[len];
            for (int i = 0; i < n; i++) {
                int sLen = sl[i];
                if (sLen <= len) continue;
                long svI = sv[i];
                if ((svI & maskL) == v || ((svI >>> ((sLen - len) << 3)) & maskL) == v) {
                    rem -= sf[i];
                    if (rem <= 0) return true;
                }
            }
            return false;
        }

        private Integer[] extractSortedIndices() {
            Integer[] order = new Integer[size];
            int p = 0;
            for (int i = 0; i < vals.length; i++) {
                if (lens[i] != 0) {
                    order[p++] = i;
                }
            }
            Arrays.sort(order, (a, b) -> {
                int cmp = Long.compare(gains[b], gains[a]);
                if (cmp != 0) return cmp;
                return Integer.compare(lens[b], lens[a]);
            });
            return order;
        }
    }
}

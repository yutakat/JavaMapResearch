package io.github.maps.impl.fsst;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.util.Arrays;

/**
 * **FSST12** — 12-bit code variant (4,096 symbols = 256 literal bytes + up to 3,840 multi-byte
 * symbols of length 2..8, zero escape codes), backed by the machine-checked Lean 4 bit-packing
 * and lossless round-trip proofs in {@code formal/fsst/Fsst/Fsst12.lean}.
 *
 * <p>12-bit packing format (zero per-string length header needed — {@code codeCount = (byteLen * 2) / 3}):
 * <ul>
 *   <li>Pair {@code (c0, c1)} → 3 bytes: {@code [c0 & 0xFF, (c0 >>> 8) | ((c1 & 0x0F) << 4), c1 >>> 4]}.</li>
 *   <li>Trailing odd code {@code c0} → 2 bytes: {@code [c0 & 0xFF, c0 >>> 8]}.</li>
 * </ul>
 */
public final class Fsst12Encoder {

    public static final int MAX_SYMBOLS = 4096;
    public static final int MAX_MULTI_SYMBOLS = 3840;
    public static final int MAX_SYM_LEN = 8;

    private static final int BUCKET_BITS = 12;
    private static final int BUCKET_COUNT = 1 << BUCKET_BITS;
    private static final int BUCKET_MASK = BUCKET_COUNT - 1;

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

    /** Lightweight immutable FSST12 decoder (~36 KiB for full 4,096 symbols). */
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

        public byte[] decodeBytes(byte[] enc, int startOff, int endOff) {
            int byteLen = endOff - startOff;
            if (byteLen == 0) return new byte[0];
            byte[] buf = new byte[Math.max(16, byteLen * 4 + 16)];
            int out = 0;
            int p = startOff;
            long[] sv = this.symVal;
            byte[] sl = this.symLen;

            while (p + 3 <= endOff) {
                if (out + 24 > buf.length) {
                    buf = Arrays.copyOf(buf, buf.length << 1);
                }
                int b0 = enc[p] & 0xFF;
                int b1 = enc[p + 1] & 0xFF;
                int b2 = enc[p + 2] & 0xFF;
                p += 3;
                int c0 = b0 | ((b1 & 0x0F) << 8);
                int c1 = (b1 >>> 4) | (b2 << 4);
                LONG_LE.set(buf, out, sv[c0]);
                out += sl[c0];
                LONG_LE.set(buf, out, sv[c1]);
                out += sl[c1];
            }
            if (p + 2 <= endOff) {
                if (out + 16 > buf.length) {
                    buf = Arrays.copyOf(buf, buf.length << 1);
                }
                int b0 = enc[p] & 0xFF;
                int b1 = enc[p + 1] & 0xFF;
                int c0 = b0 | ((b1 & 0x0F) << 8);
                LONG_LE.set(buf, out, sv[c0]);
                out += sl[c0];
            }
            return Arrays.copyOf(buf, out);
        }

        @SuppressWarnings("deprecation")
        public String decodeString(byte[] enc, int startOff, int endOff, boolean fastAscii) {
            byte[] raw = decodeBytes(enc, startOff, endOff);
            return fastAscii ? new String(raw, 0) : new String(raw, StandardCharsets.UTF_8);
        }

        /** Decodes optional prefix + FSST12 suffix into bytes using a reusable scratch buffer. */
        public byte[] decodeWithPrefixBytes(byte[] prefArena, int prefOff, int prefLen,
                                            byte[] enc, int startOff, int endOff,
                                            byte[] scratch, int[] outLen) {
            int est = prefLen + (endOff - startOff) * 4 + 24;
            byte[] buf = (scratch != null && scratch.length >= est) ? scratch : new byte[Math.max(64, est)];
            if (prefLen > 0) {
                System.arraycopy(prefArena, prefOff, buf, 0, prefLen);
            }
            int out = prefLen;
            int p = startOff;
            long[] sv = this.symVal;
            byte[] sl = this.symLen;
            while (p + 3 <= endOff) {
                if (out + 24 > buf.length) {
                    buf = Arrays.copyOf(buf, buf.length << 1);
                }
                int b0 = enc[p] & 0xFF;
                int b1 = enc[p + 1] & 0xFF;
                int b2 = enc[p + 2] & 0xFF;
                p += 3;
                int c0 = b0 | ((b1 & 0x0F) << 8);
                int c1 = (b1 >>> 4) | (b2 << 4);
                LONG_LE.set(buf, out, sv[c0]);
                out += sl[c0];
                LONG_LE.set(buf, out, sv[c1]);
                out += sl[c1];
            }
            if (p + 2 <= endOff) {
                if (out + 16 > buf.length) {
                    buf = Arrays.copyOf(buf, buf.length << 1);
                }
                int b0 = enc[p] & 0xFF;
                int b1 = enc[p + 1] & 0xFF;
                int c0 = b0 | ((b1 & 0x0F) << 8);
                LONG_LE.set(buf, out, sv[c0]);
                out += sl[c0];
            }
            outLen[0] = out;
            return buf;
        }

        /** Decodes optional prefix + FSST12 suffix into a String using a reusable scratch buffer. */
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

        /** Zero-allocation ({@code 0 B/op}) direct verification of a fast-ASCII String starting at {@code kStart}. */
        public boolean matchesEncodedFastAscii(String key, int kStart, byte[] enc, int startOff, int endOff) {
            int kLen = key.length();
            int kPos = kStart;
            int p = startOff;
            long[] sv = this.symVal;
            byte[] sl = this.symLen;

            while (p + 3 <= endOff) {
                int b0 = enc[p] & 0xFF;
                int b1 = enc[p + 1] & 0xFF;
                int b2 = enc[p + 2] & 0xFF;
                p += 3;
                int c0 = b0 | ((b1 & 0x0F) << 8);
                int l0 = sl[c0];
                if (kPos + l0 > kLen) return false;
                long w0 = sv[c0];
                for (int i = 0; i < l0; i++) {
                    if (key.charAt(kPos + i) != (int) ((w0 >>> (i << 3)) & 0xFFL)) return false;
                }
                kPos += l0;

                int c1 = (b1 >>> 4) | (b2 << 4);
                int l1 = sl[c1];
                if (kPos + l1 > kLen) return false;
                long w1 = sv[c1];
                for (int i = 0; i < l1; i++) {
                    if (key.charAt(kPos + i) != (int) ((w1 >>> (i << 3)) & 0xFFL)) return false;
                }
                kPos += l1;
            }
            if (p + 2 <= endOff) {
                int b0 = enc[p] & 0xFF;
                int b1 = enc[p + 1] & 0xFF;
                int c0 = b0 | ((b1 & 0x0F) << 8);
                int l0 = sl[c0];
                if (kPos + l0 > kLen) return false;
                long w0 = sv[c0];
                for (int i = 0; i < l0; i++) {
                    if (key.charAt(kPos + i) != (int) ((w0 >>> (i << 3)) & 0xFFL)) return false;
                }
                kPos += l0;
            }
            return kPos == kLen;
        }

        public boolean matchesEncodedFastAscii(String key, byte[] enc, int startOff, int endOff) {
            return matchesEncodedFastAscii(key, 0, enc, startOff, endOff);
        }

        public boolean matchesEncodedBytes(byte[] keyBytes, int kStart, int kEnd,
                                           byte[] enc, int startOff, int endOff) {
            int kPos = kStart;
            int p = startOff;
            long[] sv = this.symVal;
            byte[] sl = this.symLen;

            while (p + 3 <= endOff) {
                int b0 = enc[p] & 0xFF;
                int b1 = enc[p + 1] & 0xFF;
                int b2 = enc[p + 2] & 0xFF;
                p += 3;
                int c0 = b0 | ((b1 & 0x0F) << 8);
                int l0 = sl[c0];
                if (kPos + l0 > kEnd) return false;
                long w0 = sv[c0];
                for (int i = 0; i < l0; i++) {
                    if ((keyBytes[kPos + i] & 0xFF) != (int) ((w0 >>> (i << 3)) & 0xFFL)) return false;
                }
                kPos += l0;

                int c1 = (b1 >>> 4) | (b2 << 4);
                int l1 = sl[c1];
                if (kPos + l1 > kEnd) return false;
                long w1 = sv[c1];
                for (int i = 0; i < l1; i++) {
                    if ((keyBytes[kPos + i] & 0xFF) != (int) ((w1 >>> (i << 3)) & 0xFFL)) return false;
                }
                kPos += l1;
            }
            if (p + 2 <= endOff) {
                int b0 = enc[p] & 0xFF;
                int b1 = enc[p + 1] & 0xFF;
                int c0 = b0 | ((b1 & 0x0F) << 8);
                int l0 = sl[c0];
                if (kPos + l0 > kEnd) return false;
                long w0 = sv[c0];
                for (int i = 0; i < l0; i++) {
                    if ((keyBytes[kPos + i] & 0xFF) != (int) ((w0 >>> (i << 3)) & 0xFFL)) return false;
                }
                kPos += l0;
            }
            return kPos == kEnd;
        }

        public boolean matchesEncodedBytes(byte[] keyBytes, byte[] enc, int startOff, int endOff) {
            return matchesEncodedBytes(keyBytes, 0, keyBytes.length, enc, startOff, endOff);
        }
    }

    private final Decoder decoder;
    // 2-byte prefix hash table indexing multi-byte codes (256..symbolCount-1), longest-first per bucket
    private final short[] bucketOff;
    private final short[] bucketCodes;

    Fsst12Encoder(int symbolCount, long[] symVal, byte[] symLen) {
        this.decoder = new Decoder(symbolCount, symVal, symLen);
        int multiCount = Math.max(0, symbolCount - 256);
        int[] cnt = new int[BUCKET_COUNT];
        for (int c = 256; c < symbolCount; c++) {
            cnt[hash2((int) (symVal[c] & 0xFFFFL))]++;
        }
        short[] bOff = new short[BUCKET_COUNT + 1];
        for (int i = 0; i < BUCKET_COUNT; i++) {
            bOff[i + 1] = (short) (bOff[i] + cnt[i]);
        }
        short[] bCodes = new short[multiCount];
        int[] cursor = new int[BUCKET_COUNT];
        for (int i = 0; i < BUCKET_COUNT; i++) {
            cursor[i] = bOff[i];
        }
        for (int targetLen = MAX_SYM_LEN; targetLen >= 2; targetLen--) {
            for (int c = 256; c < symbolCount; c++) {
                if (symLen[c] == targetLen) {
                    int bkt = hash2((int) (symVal[c] & 0xFFFFL));
                    bCodes[cursor[bkt]++] = (short) c;
                }
            }
        }
        this.bucketOff = bOff;
        this.bucketCodes = bCodes;
    }

    private static int hash2(int twoBytes) {
        return ((twoBytes * 0x9E3779B1) >>> (32 - BUCKET_BITS)) & BUCKET_MASK;
    }

    public Decoder decoder() {
        return decoder;
    }

    public int symbolCount() {
        return decoder.symbolCount;
    }

    /** Greedy longest-match FSST12 encoding into a freshly sized packed byte[]. */
    public byte[] encodeBytes(byte[] src) {
        byte[] dst = new byte[(src.length * 3) / 2 + 4];
        int n = encodeInto(src, 0, src.length, dst, 0);
        return Arrays.copyOf(dst, n);
    }

    /** Greedy longest-match FSST12 encoding into {@code dst[dstOff..]}, returning packed bytes written. */
    public int encodeInto(byte[] src, int srcOff, int srcLen, byte[] dst, int dstOff) {
        long[] sv = decoder.symVal;
        byte[] sl = decoder.symLen;
        short[] bOff = this.bucketOff;
        short[] bCodes = this.bucketCodes;

        int end = srcOff + srcLen;
        int pos = srcOff;
        int out = dstOff;
        int pendingCode = -1;

        while (pos < end) {
            int rem = end - pos;
            int code;
            if (rem >= 2) {
                int twoBytes = (src[pos] & 0xFF) | ((src[pos + 1] & 0xFF) << 8);
                int bkt = hash2(twoBytes);
                int lo = bOff[bkt];
                int hi = bOff[bkt + 1];
                int matchedCode = -1;
                int matchedLen = 1;
                if (lo < hi) {
                    long w = FsstEncoder.loadPartialLE(src, pos, rem);
                    for (int idx = lo; idx < hi; idx++) {
                        int c = bCodes[idx];
                        int len = sl[c];
                        if (len <= rem && ((w ^ sv[c]) & LEN_MASK[len]) == 0L) {
                            matchedCode = c;
                            matchedLen = len;
                            break;
                        }
                    }
                }
                if (matchedCode >= 0) {
                    code = matchedCode;
                    pos += matchedLen;
                } else {
                    code = src[pos++] & 0xFF;
                }
            } else {
                code = src[pos++] & 0xFF;
            }

            if (pendingCode < 0) {
                pendingCode = code;
            } else {
                dst[out++] = (byte) pendingCode;
                dst[out++] = (byte) ((pendingCode >>> 8) | ((code & 0x0F) << 4));
                dst[out++] = (byte) (code >>> 4);
                pendingCode = -1;
            }
        }
        if (pendingCode >= 0) {
            dst[out++] = (byte) pendingCode;
            dst[out++] = (byte) (pendingCode >>> 8);
        }
        return out - dstOff;
    }

    /** Optimal DP shortest-path FSST12 encoding into a freshly sized packed byte[]. */
    public byte[] encodeOptimalBytes(byte[] src) {
        return encodeOptimalBytes(src, new FsstEncoder.DpScratch());
    }

    public byte[] encodeOptimalBytes(byte[] src, FsstEncoder.DpScratch scratch) {
        byte[] dst = new byte[(src.length * 3) / 2 + 4];
        int n = encodeOptimalInto(src, 0, src.length, dst, 0, scratch);
        return Arrays.copyOf(dst, n);
    }

    public byte[] encodeOptimalString(String s, boolean fastAscii, FsstEncoder.DpScratch scratch) {
        byte[] raw = fastAscii ? FsstEncoder.toAsciiBytes(s) : s.getBytes(StandardCharsets.UTF_8);
        return encodeOptimalBytes(raw, scratch);
    }

    /**
     * Optimal Dynamic Programming (DP) shortest-path FSST12 encoding (OptFSST12, arXiv:2607.11271),
     * minimizing total 12-bit code count (and hence packed byte length, guaranteed {@code <= greedy}).
     */
    public int encodeOptimalInto(byte[] src, int srcOff, int srcLen, byte[] dst, int dstOff,
                                 FsstEncoder.DpScratch scratch) {
        if (srcLen == 0) return 0;
        scratch.ensure(srcLen);
        int[] dp = scratch.dp;
        short[] choiceCode = scratch.choiceCode;
        byte[] choiceLen = scratch.choiceLen;

        long[] sv = decoder.symVal;
        byte[] sl = decoder.symLen;
        short[] bOff = this.bucketOff;
        short[] bCodes = this.bucketCodes;

        dp[srcLen] = 0;
        for (int i = srcLen - 1; i >= 0; i--) {
            int rem = srcLen - i;
            int b0 = src[srcOff + i] & 0xFF;
            int bestCost = 1 + dp[i + 1];
            short bestCode = (short) b0;
            byte bestLen = 1;

            if (rem >= 2) {
                int twoBytes = b0 | ((src[srcOff + i + 1] & 0xFF) << 8);
                int bkt = hash2(twoBytes);
                int lo = bOff[bkt];
                int hi = bOff[bkt + 1];
                if (lo < hi) {
                    long w = FsstEncoder.loadPartialLE(src, srcOff + i, rem);
                    for (int idx = lo; idx < hi; idx++) {
                        int c = bCodes[idx];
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
            }
            dp[i] = bestCost;
            choiceCode[i] = bestCode;
            choiceLen[i] = bestLen;
        }

        int out = dstOff;
        int pendingCode = -1;
        int i = 0;
        while (i < srcLen) {
            int code = choiceCode[i] & 0xFFF;
            i += choiceLen[i];
            if (pendingCode < 0) {
                pendingCode = code;
            } else {
                dst[out++] = (byte) pendingCode;
                dst[out++] = (byte) ((pendingCode >>> 8) | ((code & 0x0F) << 4));
                dst[out++] = (byte) (code >>> 4);
                pendingCode = -1;
            }
        }
        if (pendingCode >= 0) {
            dst[out++] = (byte) pendingCode;
            dst[out++] = (byte) (pendingCode >>> 8);
        }
        return out - dstOff;
    }

    public byte[] encodeString(String s, boolean fastAscii) {
        byte[] raw = fastAscii ? FsstEncoder.toAsciiBytes(s) : s.getBytes(StandardCharsets.UTF_8);
        return encodeBytes(raw);
    }

    public String decodeString(byte[] enc, boolean fastAscii) {
        return decoder.decodeString(enc, 0, enc.length, fastAscii);
    }

    public byte[] decodeBytes(byte[] enc) {
        return decoder.decodeBytes(enc, 0, enc.length);
    }

    /* ===================== Training: 5-Generation Classic FSST12 ===================== */

    public static Fsst12Encoder trainFromStrings(String[] keys, int count, boolean fastAscii) {
        byte[][] sample = FsstEncoder.buildSampleFromStrings(keys, count, fastAscii, 96 * 1024);
        return trainFromSamples(sample, sample.length);
    }

    public static Fsst12Encoder trainFromByteArrays(byte[][] keys, int count) {
        byte[][] sample = FsstEncoder.buildSampleFromBytes(keys, count, 96 * 1024);
        return trainFromSamples(sample, sample.length);
    }

    /**
     * Trains an FSST12 symbol table (256 literal bytes + up to 3,840 multi-byte symbols) via
     * 5-generation greedy 1D + sparse 2D pair gain maximization.
     */
    public static Fsst12Encoder trainFromSamples(byte[][] samples, int sampleCount) {
        long[] initVal = new long[256];
        byte[] initLen = new byte[256];
        for (int b = 0; b < 256; b++) {
            initVal[b] = b & 0xFFL;
            initLen[b] = 1;
        }
        Fsst12Encoder cur = new Fsst12Encoder(256, initVal, initLen);
        if (sampleCount == 0) {
            return cur;
        }

        int[] count1 = new int[MAX_SYMBOLS];
        PairCounter pairCounter = new PairCounter(16384);

        final int GENERATIONS = 5;
        for (int gen = 0; gen < GENERATIONS; gen++) {
            Arrays.fill(count1, 0);
            pairCounter.clear();

            int sampleFraction = (gen < 4) ? (gen + 1) : 5;
            long[] sv = cur.decoder.symVal;
            byte[] sl = cur.decoder.symLen;
            short[] bOff = cur.bucketOff;
            short[] bCodes = cur.bucketCodes;

            for (int si = 0; si < sampleCount; si++) {
                if (sampleFraction < 5 && (si % 5) >= sampleFraction) {
                    continue;
                }
                byte[] src = samples[si];
                int len = src.length;
                int pos = 0;
                int prevCode = -1;
                while (pos < len) {
                    int rem = len - pos;
                    int code;
                    if (rem >= 2) {
                        int twoBytes = (src[pos] & 0xFF) | ((src[pos + 1] & 0xFF) << 8);
                        int bkt = hash2(twoBytes);
                        int lo = bOff[bkt];
                        int hi = bOff[bkt + 1];
                        int matchedCode = -1;
                        int matchedLen = 1;
                        if (lo < hi) {
                            long w = FsstEncoder.loadPartialLE(src, pos, rem);
                            for (int idx = lo; idx < hi; idx++) {
                                int c = bCodes[idx];
                                int clen = sl[c];
                                if (clen <= rem && ((w ^ sv[c]) & LEN_MASK[clen]) == 0L) {
                                    matchedCode = c;
                                    matchedLen = clen;
                                    break;
                                }
                            }
                        }
                        if (matchedCode >= 0) {
                            code = matchedCode;
                            pos += matchedLen;
                        } else {
                            code = src[pos++] & 0xFF;
                        }
                    } else {
                        code = src[pos++] & 0xFF;
                    }
                    count1[code]++;
                    if (prevCode >= 0) {
                        pairCounter.increment((prevCode << 12) | code);
                    }
                    prevCode = code;
                }
            }

            FsstEncoder.CandTable cands = new FsstEncoder.CandTable(16384);
            // Existing multi-byte symbols (single-byte 0..255 are always built-in!)
            int curSyms = cur.decoder.symbolCount;
            for (int c = 256; c < curSyms; c++) {
                int f = count1[c];
                if (f > 0) {
                    int clen = sl[c];
                    cands.addMax(sv[c], clen, (long) f * (clen - 1));
                }
            }
            // Adjacent pairs (p, q) -> concatenated multi-byte symbols (len 2..8)
            pairCounter.forEach((packedPair, freq) -> {
                int p = packedPair >>> 12;
                int q = packedPair & 0xFFF;
                int len1 = sl[p];
                int len2 = sl[q];
                int catLen = len1 + len2;
                if (catLen <= MAX_SYM_LEN) {
                    long catVal = sv[p] | (sv[q] << (len1 << 3));
                    cands.addMax(catVal, catLen, (long) freq * (catLen - 1));
                }
            });

            cur = cands.buildTopFsst12(MAX_MULTI_SYMBOLS);
        }
        return cur;
    }

    /* ===================== Training: OptFSST12 (3D Triples + DP Feedback + Pruning) ===================== */

    public static Fsst12Encoder trainOptFromStrings(String[] keys, int count, boolean fastAscii) {
        byte[][] sample = FsstEncoder.buildSampleFromStrings(keys, count, fastAscii, 192 * 1024);
        return trainOptFromSamples(sample, sample.length);
    }

    /**
     * Trains an **OptFSST12** symbol table (256 literal bytes + up to 3,840 multi-byte symbols)
     * via 6-generation 1D+2D+3D triple counters, DP-optimal feedback passes, and prefix-conflict pruning.
     */
    public static Fsst12Encoder trainOptFromSamples(byte[][] samples, int sampleCount) {
        long[] initVal = new long[256];
        byte[] initLen = new byte[256];
        for (int b = 0; b < 256; b++) {
            initVal[b] = b & 0xFFL;
            initLen[b] = 1;
        }
        Fsst12Encoder cur = new Fsst12Encoder(256, initVal, initLen);
        if (sampleCount == 0) {
            return cur;
        }

        int[] count1 = new int[MAX_SYMBOLS];
        PairCounter pairCounter = new PairCounter(32768);
        FsstEncoder.LongIntCounter tripleCounter = new FsstEncoder.LongIntCounter(32768);
        FsstEncoder.DpScratch dpScratch = new FsstEncoder.DpScratch();

        Fsst12Encoder best = cur;
        long bestSampleBytes = Long.MAX_VALUE;
        byte[] evalTmp = new byte[512];

        final int GENERATIONS = 6;
        for (int gen = 0; gen < GENERATIONS; gen++) {
            Arrays.fill(count1, 0);
            pairCounter.clear();
            tripleCounter.clear();

            int sampleFraction = (gen < 4) ? (gen + 2) : 6;
            boolean useDp = (gen >= 2);
            long[] sv = cur.decoder.symVal;
            byte[] sl = cur.decoder.symLen;
            short[] bOff = cur.bucketOff;
            short[] bCodes = cur.bucketCodes;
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
                    dpScratch.ensure(len);
                    int[] dp = dpScratch.dp;
                    short[] cCode = dpScratch.choiceCode;
                    byte[] cLen = dpScratch.choiceLen;
                    dp[len] = 0;
                    for (int i = len - 1; i >= 0; i--) {
                        int rem = len - i;
                        int b0 = src[i] & 0xFF;
                        int bestCost = 1 + dp[i + 1];
                        short bestCode = (short) b0;
                        byte bestLen = 1;
                        if (rem >= 2) {
                            int twoBytes = b0 | ((src[i + 1] & 0xFF) << 8);
                            int bkt = hash2(twoBytes);
                            int lo = bOff[bkt];
                            int hi = bOff[bkt + 1];
                            if (lo < hi) {
                                long w = FsstEncoder.loadPartialLE(src, i, rem);
                                for (int idx = lo; idx < hi; idx++) {
                                    int c = bCodes[idx];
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
                        }
                        dp[i] = bestCost;
                        cCode[i] = bestCode;
                        cLen[i] = bestLen;
                    }
                    int kCodes = dp[0];
                    genBytes += 3L * (kCodes >>> 1) + 2L * (kCodes & 1);
                    int pos = 0;
                    while (pos < len) {
                        int code = cCode[pos] & 0xFFF;
                        pos += cLen[pos];
                        count1[code]++;
                        if (prev1 >= 0) {
                            pairCounter.increment((prev1 << 12) | code);
                            if (prev2 >= 0 && sl[prev2] + sl[prev1] + sl[code] <= MAX_SYM_LEN) {
                                long tKey = ((long) prev2 << 24) | ((long) prev1 << 12) | code;
                                tripleCounter.increment(tKey);
                            }
                        }
                        prev2 = prev1;
                        prev1 = code;
                    }
                } else {
                    int pos = 0;
                    while (pos < len) {
                        int rem = len - pos;
                        int code;
                        if (rem >= 2) {
                            int twoBytes = (src[pos] & 0xFF) | ((src[pos + 1] & 0xFF) << 8);
                            int bkt = hash2(twoBytes);
                            int lo = bOff[bkt];
                            int hi = bOff[bkt + 1];
                            int matchedCode = -1;
                            int matchedLen = 1;
                            if (lo < hi) {
                                long w = FsstEncoder.loadPartialLE(src, pos, rem);
                                for (int idx = lo; idx < hi; idx++) {
                                    int c = bCodes[idx];
                                    int clen = sl[c];
                                    if (clen <= rem && ((w ^ sv[c]) & LEN_MASK[clen]) == 0L) {
                                        matchedCode = c;
                                        matchedLen = clen;
                                        break;
                                    }
                                }
                            }
                            if (matchedCode >= 0) {
                                code = matchedCode;
                                pos += matchedLen;
                            } else {
                                code = src[pos++] & 0xFF;
                            }
                        } else {
                            code = src[pos++] & 0xFF;
                        }
                        count1[code]++;
                        if (prev1 >= 0) {
                            pairCounter.increment((prev1 << 12) | code);
                            if (prev2 >= 0 && sl[prev2] + sl[prev1] + sl[code] <= MAX_SYM_LEN) {
                                long tKey = ((long) prev2 << 24) | ((long) prev1 << 12) | code;
                                tripleCounter.increment(tKey);
                            }
                        }
                        prev2 = prev1;
                        prev1 = code;
                    }
                }
            }
            if (sampleFraction == 6 && useDp && genBytes < bestSampleBytes) {
                bestSampleBytes = genBytes;
                best = cur;
            }

            FsstEncoder.CandTable cands = new FsstEncoder.CandTable(32768);
            int curSyms = cur.decoder.symbolCount;
            for (int c = 256; c < curSyms; c++) {
                int f = count1[c];
                if (f > 0) {
                    int clen = sl[c];
                    cands.addMaxWithFreq(sv[c], clen, (long) f * (clen - 1), f);
                }
            }
            pairCounter.forEach((packedPair, freq) -> {
                int p = packedPair >>> 12;
                int q = packedPair & 0xFFF;
                int len1 = sl[p];
                int len2 = sl[q];
                int catLen = len1 + len2;
                if (catLen <= MAX_SYM_LEN) {
                    long catVal = sv[p] | (sv[q] << (len1 << 3));
                    cands.addMaxWithFreq(catVal, catLen, (long) freq * (catLen - 1), freq);
                }
            });
            tripleCounter.forEach((tKey, f3) -> {
                if (f3 < 2) return;
                int c0 = (int) ((tKey >>> 24) & 0xFFFL);
                int c1 = (int) ((tKey >>> 12) & 0xFFFL);
                int c2 = (int) (tKey & 0xFFFL);
                int l0 = sl[c0];
                int l1 = sl[c1];
                int l2 = sl[c2];
                int catLen = l0 + l1 + l2;
                if (catLen <= MAX_SYM_LEN) {
                    long catVal = sv[c0] | (sv[c1] << (l0 << 3)) | (sv[c2] << ((l0 + l1) << 3));
                    cands.addMaxWithFreq(catVal, catLen, (long) f3 * (catLen - 1), f3);
                }
            });

            cur = (gen < GENERATIONS - 1)
                    ? cands.buildTopOptFsst12(MAX_MULTI_SYMBOLS)
                    : cands.buildTopFsst12(MAX_MULTI_SYMBOLS);
        }
        long finalBytes = 0L;
        for (int si = 0; si < sampleCount; si++) {
            byte[] src = samples[si];
            if ((src.length * 3) / 2 + 16 > evalTmp.length) evalTmp = new byte[(src.length * 3) / 2 + 16];
            finalBytes += cur.encodeOptimalInto(src, 0, src.length, evalTmp, 0, dpScratch);
        }
        return (finalBytes <= bestSampleBytes) ? cur : best;
    }

    /** Sparse open-addressing int->int frequency counter for (prevCode << 12) | curCode pairs. */
    private static final class PairCounter {
        private int[] keys;
        private int[] counts;
        private int mask;
        private int size;

        PairCounter(int initialCap) {
            int cap = Integer.highestOneBit(Math.max(16, initialCap) - 1) << 1;
            this.keys = new int[cap];
            this.counts = new int[cap];
            this.mask = cap - 1;
        }

        void clear() {
            if (size > 0) {
                Arrays.fill(counts, 0);
                size = 0;
            }
        }

        void increment(int key) {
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

        private static int mix(int k) {
            k ^= (k >>> 16);
            k *= 0x7FEB352D;
            k ^= (k >>> 15);
            return k;
        }

        private void rehash() {
            int newCap = keys.length << 1;
            int[] nk = new int[newCap];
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
        interface PairVisitor {
            void accept(int packedPair, int freq);
        }

        void forEach(PairVisitor visitor) {
            for (int i = 0; i < keys.length; i++) {
                int c = counts[i];
                if (c != 0) {
                    visitor.accept(keys[i], c);
                }
            }
        }
    }
}

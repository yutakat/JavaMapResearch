package io.github.maps.impl.csr;

import io.github.maps.impl.art.StringArenaArtMap;
import io.github.maps.impl.fsst.Fsst12Encoder;
import io.github.maps.impl.fsst.FsstEncoder;
import io.github.maps.impl.hope.HopeEncoder;
import io.github.maps.impl.onpair.OnPair16Encoder;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.util.AbstractMap;
import java.util.AbstractSet;
import java.util.Arrays;
import java.util.Iterator;
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.Set;
import java.util.function.BiConsumer;

/**
 * 1-level immutable, key-absorbing {@code Map<String, V>} combining sorted flat CSR byte storage
 * with an exact-sized 87.5%-load 8-way SWAR Swiss index (zero power-of-2 sawtooth via Lemire
 * {@code fastRange32} + linear group probing).
 *
 * <p>Supports zero-sort, zero-{@code String}-allocation freezing directly from a mutable
 * {@link StringArenaArtMap} via {@link #fromStringArenaArt(StringArenaArtMap, Mode)} as well as
 * standalone construction via {@link #fromArrays(String[], Object[], Mode)}, across four storage
 * modes:
 * <ul>
 *   <li>{@link Mode#PACKED_RAW}: flat sorted raw {@code byte[] dataArena} + {@code int[] dataOff}
 *       + {@code Object[] values} + Swiss index (only <b>6 heap objects</b>).</li>
 *   <li>{@link Mode#HOPE_ALM}: HOPE ALM order-preserving compressed {@code byte[] dataArena}
 *       (seeded from ART {@code Node1} chains when frozen from {@code StringArenaArtMap}) + raw-hash
 *       Swiss index (misses exit without HOPE encoding; hits verify via streaming register matching).</li>
 *   <li>{@link Mode#BLOCK_PREFIX_RAW}: 16-entry sorted blocks storing each block's exact LCP once
 *       in {@code blockPrefArena} + raw entry suffixes in {@code dataArena} (only <b>8 heap
 *       objects</b>; zero encoding on hits or misses).</li>
 *   <li>{@link Mode#BLOCK_PREFIX_SC}: 16-entry sorted blocks storing each block's exact LCP once
 *       in {@code blockPrefArena} + exact suffix-histogram Hu-Tucker {@code SINGLE_CHAR} encoded
 *       suffixes in {@code dataArena} (combining block prefix deduplication with entropy-coded
 *       suffixes and O(1) Swiss misses).</li>
 * </ul>
 */
public final class SwissCsrStringMap<V> extends AbstractMap<String, V> {

    public enum Mode {
        PACKED_RAW,
        HOPE_ALM,
        BLOCK_PREFIX_RAW,
        BLOCK_PREFIX_SC,
        FSST,
        FSST12,
        BLOCK_PREFIX_FSST,
        BLOCK_PREFIX_FSST12,
        OPT_FSST,
        OPT_FSST12,
        BLOCK_PREFIX_OPT_FSST,
        BLOCK_PREFIX_OPT_FSST12,
        OPT_HOPE,
        OPT_HOPE_12,
        BLOCK_PREFIX_OPT_HOPE,
        ONPAIR16,
        ONPAIR,
        ONPAIR16_DP,
        ONPAIR_DP,
        BLOCK_PREFIX_ONPAIR16,
        ONPAIR16_HOPE,
        BLOCK_PREFIX_ONPAIR16_HOPE
    }

    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private static final byte CTRL_EMPTY = (byte) 0x80;
    private static final long REPEAT_01 = 0x0101_0101_0101_0101L;
    private static final long REPEAT_80 = 0x8080_8080_8080_8080L;

    private static final int BLOCK_SHIFT = 4; // 16 entries per prefix block
    private static final int BLOCK_SIZE = 1 << BLOCK_SHIFT;

    private final Mode mode;
    private final boolean allFastAscii;
    private final int size;
    private final int numGroups;

    // Exact-sized 87.5%-load 8-way SWAR Swiss index (no power-of-2 doubling sawtooth!)
    private final byte[] ctrl;
    private final int[] idx;

    // Sorted CSR storage
    private final Object[] values;
    private final byte[] dataArena;
    private final int[] dataOff;

    // Optional 16-entry block prefix storage (BLOCK_PREFIX_RAW & BLOCK_PREFIX_SC)
    private final byte[] blockPrefArena;
    private final int[] blockPrefOff;

    // Optional codecs (HOPE, FSST8/FSST12, or OnPair16 decoders — encoder tables dropped after build!)
    private final HopeEncoder encoder;
    private final FsstEncoder.Decoder fsst8Decoder;
    private final Fsst12Encoder.Decoder fsst12Decoder;
    private final OnPair16Encoder.Decoder onPair16Decoder;

    private SwissCsrStringMap(Mode mode, boolean allFastAscii, int size, int numGroups,
                              byte[] ctrl, int[] idx, Object[] values,
                              byte[] dataArena, int[] dataOff,
                              byte[] blockPrefArena, int[] blockPrefOff,
                              HopeEncoder encoder,
                              FsstEncoder.Decoder fsst8Decoder,
                              Fsst12Encoder.Decoder fsst12Decoder,
                              OnPair16Encoder.Decoder onPair16Decoder) {
        this.mode = mode;
        this.allFastAscii = allFastAscii;
        this.size = size;
        this.numGroups = numGroups;
        this.ctrl = ctrl;
        this.idx = idx;
        this.values = values;
        this.dataArena = dataArena;
        this.dataOff = dataOff;
        this.blockPrefArena = blockPrefArena;
        this.blockPrefOff = blockPrefOff;
        this.encoder = encoder;
        this.fsst8Decoder = fsst8Decoder;
        this.fsst12Decoder = fsst12Decoder;
        this.onPair16Decoder = onPair16Decoder;
    }

    public Mode mode() {
        return mode;
    }

    public HopeEncoder encoder() {
        return encoder;
    }

    /* ===================== Construction: Freeze from StringArenaArtMap ===================== */

    /**
     * Freezes an existing mutable {@link StringArenaArtMap} into an immutable 1-level
     * {@code SwissCsrStringMap} with <b>zero sorting</b> and <b>zero {@code String} allocations</b>.
     * In {@link Mode#HOPE_ALM}, uses {@code Node1}-seeded HOPE training directly from the ART.
     */
    public static <V> SwissCsrStringMap<V> fromStringArenaArt(StringArenaArtMap<V> art, Mode mode) {
        Objects.requireNonNull(art, "art");
        Objects.requireNonNull(mode, "mode");
        int n = art.size();
        if (n == 0) {
            return empty(mode);
        }
        boolean fastAscii = art.isAllFastAscii();
        return switch (mode) {
            case PACKED_RAW -> freezePackedRaw(art, n, fastAscii);
            case HOPE_ALM -> freezeHopeAlm(art, n, fastAscii);
            case BLOCK_PREFIX_RAW -> freezeBlockPrefix(art, n, fastAscii, Mode.BLOCK_PREFIX_RAW);
            case BLOCK_PREFIX_SC -> freezeBlockPrefix(art, n, fastAscii, Mode.BLOCK_PREFIX_SC);
            case FSST -> freezeFsst(art, n, fastAscii, Mode.FSST, false, false);
            case FSST12 -> freezeFsst(art, n, fastAscii, Mode.FSST12, true, false);
            case BLOCK_PREFIX_FSST -> freezeBlockPrefix(art, n, fastAscii, Mode.BLOCK_PREFIX_FSST);
            case BLOCK_PREFIX_FSST12 -> freezeBlockPrefix(art, n, fastAscii, Mode.BLOCK_PREFIX_FSST12);
            case OPT_FSST -> freezeFsst(art, n, fastAscii, Mode.OPT_FSST, false, true);
            case OPT_FSST12 -> freezeFsst(art, n, fastAscii, Mode.OPT_FSST12, true, true);
            case BLOCK_PREFIX_OPT_FSST -> freezeBlockPrefix(art, n, fastAscii, Mode.BLOCK_PREFIX_OPT_FSST);
            case BLOCK_PREFIX_OPT_FSST12 -> freezeBlockPrefix(art, n, fastAscii, Mode.BLOCK_PREFIX_OPT_FSST12);
            case OPT_HOPE -> freezeOptHope(art, n, fastAscii, Mode.OPT_HOPE, HopeEncoder.Mode.OPT_HOPE);
            case OPT_HOPE_12 -> freezeOptHope(art, n, fastAscii, Mode.OPT_HOPE_12, HopeEncoder.Mode.OPT_HOPE_12);
            case BLOCK_PREFIX_OPT_HOPE -> freezeBlockPrefix(art, n, fastAscii, Mode.BLOCK_PREFIX_OPT_HOPE);
            case ONPAIR16 -> freezeOnPair(art, n, fastAscii, Mode.ONPAIR16, OnPair16Encoder.MAX_TOKEN_LEN, false);
            case ONPAIR -> freezeOnPair(art, n, fastAscii, Mode.ONPAIR, OnPair16Encoder.UNBOUNDED_TOKEN_LEN, false);
            case ONPAIR16_DP -> freezeOnPair(art, n, fastAscii, Mode.ONPAIR16_DP, OnPair16Encoder.MAX_TOKEN_LEN, true);
            case ONPAIR_DP -> freezeOnPair(art, n, fastAscii, Mode.ONPAIR_DP, OnPair16Encoder.UNBOUNDED_TOKEN_LEN, true);
            case BLOCK_PREFIX_ONPAIR16 -> freezeBlockPrefix(art, n, fastAscii, Mode.BLOCK_PREFIX_ONPAIR16);
            case ONPAIR16_HOPE -> freezeOptHope(art, n, fastAscii, Mode.ONPAIR16_HOPE, HopeEncoder.Mode.ONPAIR16_HOPE);
            case BLOCK_PREFIX_ONPAIR16_HOPE -> freezeBlockPrefix(art, n, fastAscii, Mode.BLOCK_PREFIX_ONPAIR16_HOPE);
        };
    }

    private static <V> SwissCsrStringMap<V> empty(Mode mode) {
        return new SwissCsrStringMap<>(mode, true, 0, 0, null, null, null, null, null, null, null, null, null, null, null);
    }

    private static <V> SwissCsrStringMap<V> freezePackedRaw(StringArenaArtMap<V> art, int n, boolean fastAscii) {
        int numGroups = computeNumGroups(n);
        byte[] ctrl = allocCtrl(numGroups);
        int[] idx = new int[numGroups << 3];
        Object[] values = new Object[n];
        int[] dataOff = new int[n + 1];
        ByteArenaBuilder data = new ByteArenaBuilder(Math.max(256, n * 16));
        int[] cursor = {0};

        art.forEachRawBytes((raw, rawLen, val) -> {
            int entryIdx = cursor[0]++;
            values[entryIdx] = val;
            dataOff[entryIdx] = data.pos;
            data.append(raw, 0, rawLen);
            insertSwiss(ctrl, idx, numGroups, hashRawBytes(raw, 0, rawLen), entryIdx);
        });
        dataOff[n] = data.pos;
        return new SwissCsrStringMap<>(Mode.PACKED_RAW, fastAscii, n, numGroups,
                ctrl, idx, values, data.toExactArray(), dataOff, null, null, null, null, null, null);
    }

    private static <V> SwissCsrStringMap<V> freezeHopeAlm(StringArenaArtMap<V> art, int n, boolean fastAscii) {
        HopeEncoder enc = art.trainHopeEncoder(HopeEncoder.Mode.ALM);
        int numGroups = computeNumGroups(n);
        byte[] ctrl = allocCtrl(numGroups);
        int[] idx = new int[numGroups << 3];
        Object[] values = new Object[n];
        int[] dataOff = new int[n + 1];
        ByteArenaBuilder data = new ByteArenaBuilder(Math.max(256, n * 16));
        byte[][] tmpRef = {new byte[512]};
        int[] cursor = {0};

        art.forEachRawBytes((raw, rawLen, val) -> {
            int entryIdx = cursor[0]++;
            values[entryIdx] = val;
            dataOff[entryIdx] = data.pos;
            byte[] tmp = tmpRef[0];
            int needed = rawLen * 4 + 32;
            if (needed > tmp.length) {
                tmp = new byte[needed];
                tmpRef[0] = tmp;
            }
            int encLen = enc.encodeBytes(raw, 0, rawLen, tmp);
            if (encLen < 0) {
                throw new IllegalStateException("ART key rejected by Node1-trained ALM encoder");
            }
            data.append(tmp, 0, encLen);
            insertSwiss(ctrl, idx, numGroups, hashRawBytes(raw, 0, rawLen), entryIdx);
        });
        dataOff[n] = data.pos;
        return new SwissCsrStringMap<>(Mode.HOPE_ALM, fastAscii, n, numGroups,
                ctrl, idx, values, data.toExactArray(), dataOff, null, null, enc, null, null, null);
    }

    private static <V> SwissCsrStringMap<V> freezeOptHope(StringArenaArtMap<V> art, int n,
                                                          boolean fastAscii, Mode targetMode,
                                                          HopeEncoder.Mode hopeMode) {
        int numGroups = computeNumGroups(n);
        byte[] ctrl = allocCtrl(numGroups);
        int[] idx = new int[numGroups << 3];
        Object[] values = new Object[n];
        int[] rawOff = new int[n + 1];
        ByteArenaBuilder rawArena = new ByteArenaBuilder(Math.max(256, n * 16));
        int[] cursor = {0};

        art.forEachRawBytes((raw, rawLen, val) -> {
            int entryIdx = cursor[0]++;
            values[entryIdx] = val;
            rawOff[entryIdx] = rawArena.pos;
            rawArena.append(raw, 0, rawLen);
            insertSwiss(ctrl, idx, numGroups, hashRawBytes(raw, 0, rawLen), entryIdx);
        });
        rawOff[n] = rawArena.pos;

        return encodeArenaOptHope(targetMode, hopeMode, fastAscii, n, numGroups,
                ctrl, idx, values, null, null, rawArena.buf, rawArena.pos, rawOff);
    }

    private static <V> SwissCsrStringMap<V> encodeArenaOptHope(
            Mode targetMode, HopeEncoder.Mode hopeMode, boolean fastAscii, int n, int numGroups,
            byte[] ctrl, int[] idx, Object[] values,
            byte[] prefExact, int[] blockPrefOff,
            byte[] rawBuf, int rawTotalLen, int[] rawOff) {
        long[] exactFreqs = new long[256];
        exactFreqs[0] = Math.max(1L, n);
        for (int i = 0; i < rawTotalLen; i++) {
            exactFreqs[rawBuf[i] & 0xFF]++;
        }
        int maxSampleBytes = (hopeMode == HopeEncoder.Mode.ONPAIR16_HOPE) ? (256 * 1024)
                : (hopeMode == HopeEncoder.Mode.OPT_HOPE_12 ? (128 * 1024) : (64 * 1024));
        int step = Math.max(1, n / (hopeMode == HopeEncoder.Mode.ONPAIR16_HOPE ? 4096 : 2048));
        byte[][] sample = new byte[Math.min(n, 4096)][];
        int sc = 0;
        int sBytes = 0;
        for (int i = 0; i < n && sc < sample.length && sBytes < maxSampleBytes; i += step) {
            int off = rawOff[i];
            int len = rawOff[i + 1] - off;
            sample[sc++] = Arrays.copyOfRange(rawBuf, off, off + len);
            sBytes += len;
        }
        HopeEncoder enc = (hopeMode == HopeEncoder.Mode.ONPAIR16_HOPE)
                ? HopeEncoder.trainOnPair16HopeFromSamples(sample, sc, exactFreqs, fastAscii)
                : HopeEncoder.trainOptHopeFromSamples(sample, sc, exactFreqs, fastAscii, hopeMode);

        int[] encOff = new int[n + 1];
        ByteArenaBuilder encArena = new ByteArenaBuilder(Math.max(128, (rawTotalLen >>> 1) + 64));
        byte[] tmp = new byte[512];
        for (int i = 0; i < n; i++) {
            int sOff = rawOff[i];
            int sLen = rawOff[i + 1] - sOff;
            int needed = sLen * 4 + 32;
            if (needed > tmp.length) tmp = new byte[needed];
            int eLen = enc.encodeBytes(rawBuf, sOff, sLen, tmp);
            if (eLen < 0) {
                throw new IllegalStateException("Key rejected by OptHOPE encoder");
            }
            encOff[i] = encArena.pos;
            encArena.append(tmp, 0, eLen);
        }
        encOff[n] = encArena.pos;
        return new SwissCsrStringMap<>(targetMode, fastAscii, n, numGroups,
                ctrl, idx, values, encArena.toExactArray(), encOff,
                prefExact, blockPrefOff, enc, null, null, null);
    }

    private static <V> SwissCsrStringMap<V> freezeOnPair(StringArenaArtMap<V> art, int n,
                                                          boolean fastAscii, Mode targetMode,
                                                          int maxTokenLen, boolean optimal) {
        int numGroups = computeNumGroups(n);
        byte[] ctrl = allocCtrl(numGroups);
        int[] idx = new int[numGroups << 3];
        Object[] values = new Object[n];
        int[] rawOff = new int[n + 1];
        ByteArenaBuilder rawArena = new ByteArenaBuilder(Math.max(256, n * 16));
        int[] cursor = {0};

        art.forEachRawBytes((raw, rawLen, val) -> {
            int entryIdx = cursor[0]++;
            values[entryIdx] = val;
            rawOff[entryIdx] = rawArena.pos;
            rawArena.append(raw, 0, rawLen);
            insertSwiss(ctrl, idx, numGroups, hashRawBytes(raw, 0, rawLen), entryIdx);
        });
        rawOff[n] = rawArena.pos;

        return encodeArenaOnPair(targetMode, fastAscii, n, numGroups,
                ctrl, idx, values, null, null, rawArena.buf, rawOff, maxTokenLen, optimal);
    }

    private static <V> SwissCsrStringMap<V> encodeArenaOnPair(
            Mode targetMode, boolean fastAscii, int n, int numGroups,
            byte[] ctrl, int[] idx, Object[] values,
            byte[] prefExact, int[] blockPrefOff,
            byte[] rawBuf, int[] rawOff, int maxTokenLen, boolean optimal) {
        int rawTotal = rawOff[n];
        // Paper/reference default: threshold = max(5, floor(log2(S_MiB))) over full sample (capped at 16 MiB)
        int maxSampleBytes = Math.min(rawTotal, 16 * 1024 * 1024);
        int threshold = Math.max(5, OnPair16Encoder.computePaperThreshold(rawTotal));
        OnPair16Encoder onPair = OnPair16Encoder.trainFromRawArena(
                rawBuf, rawOff, n, OnPair16Encoder.MAX_TOKENS, threshold, maxSampleBytes, maxTokenLen);

        int[] encOff = new int[n + 1];
        ByteArenaBuilder encArena = new ByteArenaBuilder(Math.max(128, (rawTotal >>> 1) + 64));
        byte[] tmp = new byte[512];
        OnPair16Encoder.DpScratch dpScratch = optimal ? new OnPair16Encoder.DpScratch() : null;
        for (int i = 0; i < n; i++) {
            int sOff = rawOff[i];
            int sLen = rawOff[i + 1] - sOff;
            int needed = sLen * 2 + 16;
            if (needed > tmp.length) tmp = new byte[needed];
            int eLen = optimal
                    ? onPair.encodeOptimalInto(rawBuf, sOff, sLen, tmp, 0, dpScratch)
                    : onPair.encodeInto(rawBuf, sOff, sLen, tmp, 0);
            encOff[i] = encArena.pos;
            encArena.append(tmp, 0, eLen);
        }
        encOff[n] = encArena.pos;
        byte[] encExact = encArena.toExactArray();
        OnPair16Encoder.Decoder compactDec = onPair.decoder().compactForEncodedData(encExact, encExact.length);
        return new SwissCsrStringMap<>(targetMode, fastAscii, n, numGroups,
                ctrl, idx, values, encExact, encOff,
                prefExact, blockPrefOff, null, null, null, compactDec);
    }

    private static <V> SwissCsrStringMap<V> freezeFsst(StringArenaArtMap<V> art, int n,
                                                       boolean fastAscii, Mode targetMode,
                                                       boolean use12Bit, boolean optimal) {
        int numGroups = computeNumGroups(n);
        byte[] ctrl = allocCtrl(numGroups);
        int[] idx = new int[numGroups << 3];
        Object[] values = new Object[n];
        int[] rawOff = new int[n + 1];
        ByteArenaBuilder rawArena = new ByteArenaBuilder(Math.max(256, n * 16));
        int[] cursor = {0};

        art.forEachRawBytes((raw, rawLen, val) -> {
            int entryIdx = cursor[0]++;
            values[entryIdx] = val;
            rawOff[entryIdx] = rawArena.pos;
            rawArena.append(raw, 0, rawLen);
            insertSwiss(ctrl, idx, numGroups, hashRawBytes(raw, 0, rawLen), entryIdx);
        });
        rawOff[n] = rawArena.pos;

        return encodeArenaFsst(targetMode, fastAscii, n, numGroups,
                ctrl, idx, values, null, null, rawArena.buf, rawOff, use12Bit, optimal);
    }

    private static <V> SwissCsrStringMap<V> encodeArenaFsst(
            Mode targetMode, boolean fastAscii, int n, int numGroups,
            byte[] ctrl, int[] idx, Object[] values,
            byte[] prefExact, int[] blockPrefOff,
            byte[] rawBuf, int[] rawOff, boolean use12Bit, boolean optimal) {
        int maxSampleBytes = use12Bit ? (optimal ? 192 * 1024 : 96 * 1024) : (optimal ? 96 * 1024 : 64 * 1024);
        int step = Math.max(1, n / 2048);
        byte[][] sample = new byte[Math.min(n, 4096)][];
        int sc = 0;
        int sBytes = 0;
        for (int i = 0; i < n && sc < sample.length && sBytes < maxSampleBytes; i += step) {
            int off = rawOff[i];
            int len = rawOff[i + 1] - off;
            sample[sc++] = Arrays.copyOfRange(rawBuf, off, off + len);
            sBytes += len;
        }
        int[] encOff = new int[n + 1];
        ByteArenaBuilder encArena = new ByteArenaBuilder(Math.max(128, (rawOff[n] >>> 1) + 64));
        byte[] tmp = new byte[512];
        FsstEncoder.DpScratch dpScratch = optimal ? new FsstEncoder.DpScratch() : null;

        if (!use12Bit) {
            FsstEncoder fsst = optimal
                    ? FsstEncoder.trainOptFromSamples(sample, sc)
                    : FsstEncoder.trainFromSamples(sample, sc);
            for (int i = 0; i < n; i++) {
                int sOff = rawOff[i];
                int sLen = rawOff[i + 1] - sOff;
                int needed = sLen * 2 + 16;
                if (needed > tmp.length) tmp = new byte[needed];
                int eLen = optimal
                        ? fsst.encodeOptimalInto(rawBuf, sOff, sLen, tmp, 0, dpScratch)
                        : fsst.encodeInto(rawBuf, sOff, sLen, tmp, 0);
                encOff[i] = encArena.pos;
                encArena.append(tmp, 0, eLen);
            }
            encOff[n] = encArena.pos;
            return new SwissCsrStringMap<>(targetMode, fastAscii, n, numGroups,
                    ctrl, idx, values, encArena.toExactArray(), encOff,
                    prefExact, blockPrefOff, null, fsst.decoder(), null, null);
        } else {
            Fsst12Encoder fsst12 = optimal
                    ? Fsst12Encoder.trainOptFromSamples(sample, sc)
                    : Fsst12Encoder.trainFromSamples(sample, sc);
            for (int i = 0; i < n; i++) {
                int sOff = rawOff[i];
                int sLen = rawOff[i + 1] - sOff;
                int needed = (sLen * 3) / 2 + 16;
                if (needed > tmp.length) tmp = new byte[needed];
                int eLen = optimal
                        ? fsst12.encodeOptimalInto(rawBuf, sOff, sLen, tmp, 0, dpScratch)
                        : fsst12.encodeInto(rawBuf, sOff, sLen, tmp, 0);
                encOff[i] = encArena.pos;
                encArena.append(tmp, 0, eLen);
            }
            encOff[n] = encArena.pos;
            return new SwissCsrStringMap<>(targetMode, fastAscii, n, numGroups,
                    ctrl, idx, values, encArena.toExactArray(), encOff,
                    prefExact, blockPrefOff, null, null, fsst12.decoder(), null);
        }
    }

    private static <V> SwissCsrStringMap<V> freezeBlockPrefix(StringArenaArtMap<V> art, int n,
                                                              boolean fastAscii, Mode targetMode) {
        int numGroups = computeNumGroups(n);
        byte[] ctrl = allocCtrl(numGroups);
        int[] idx = new int[numGroups << 3];
        Object[] values = new Object[n];

        int numBlocks = (n + BLOCK_SIZE - 1) >>> BLOCK_SHIFT;
        int[] blockPrefOff = new int[numBlocks + 1];
        ByteArenaBuilder prefArena = new ByteArenaBuilder(Math.max(64, numBlocks * 16));
        int[] rawSufOff = new int[n + 1];
        ByteArenaBuilder rawSufArena = new ByteArenaBuilder(Math.max(256, n * 12));

        // 16-entry reusable block staging buffer
        byte[][] blkKeys = new byte[BLOCK_SIZE][];
        int[] blkLens = new int[BLOCK_SIZE];
        int[] blkState = {0, 0, 0}; // [entryCursor, blockCursor, inBlockCount]

        art.forEachRawBytes((raw, rawLen, val) -> {
            int entryIdx = blkState[0]++;
            values[entryIdx] = val;
            insertSwiss(ctrl, idx, numGroups, hashRawBytes(raw, 0, rawLen), entryIdx);

            int slot = blkState[2]++;
            byte[] buf = blkKeys[slot];
            if (buf == null || buf.length < rawLen) {
                buf = new byte[Math.max(64, rawLen)];
                blkKeys[slot] = buf;
            }
            if (rawLen > 0) {
                System.arraycopy(raw, 0, buf, 0, rawLen);
            }
            blkLens[slot] = rawLen;
            if (blkState[2] == BLOCK_SIZE) {
                flushBlock(blkKeys, blkLens, BLOCK_SIZE, blkState[1]++, entryIdx - BLOCK_SIZE + 1,
                        prefArena, blockPrefOff, rawSufArena, rawSufOff);
                blkState[2] = 0;
            }
        });
        if (blkState[2] > 0) {
            flushBlock(blkKeys, blkLens, blkState[2], blkState[1]++, n - blkState[2],
                    prefArena, blockPrefOff, rawSufArena, rawSufOff);
        }
        blockPrefOff[numBlocks] = prefArena.pos;
        rawSufOff[n] = rawSufArena.pos;

        byte[] prefExact = prefArena.toExactArray();
        if (targetMode == Mode.BLOCK_PREFIX_RAW) {
            return new SwissCsrStringMap<>(Mode.BLOCK_PREFIX_RAW, fastAscii, n, numGroups,
                    ctrl, idx, values, rawSufArena.toExactArray(), rawSufOff,
                    prefExact, blockPrefOff, null, null, null, null);
        }
        if (targetMode == Mode.BLOCK_PREFIX_SC) {
            return encodeBlockSuffixesSingleChar(n, fastAscii, numGroups, ctrl, idx, values,
                    prefExact, blockPrefOff, rawSufArena.buf, rawSufArena.pos, rawSufOff);
        }
        if (targetMode == Mode.BLOCK_PREFIX_OPT_HOPE) {
            return encodeArenaOptHope(Mode.BLOCK_PREFIX_OPT_HOPE, HopeEncoder.Mode.OPT_HOPE,
                    fastAscii, n, numGroups, ctrl, idx, values,
                    prefExact, blockPrefOff, rawSufArena.buf, rawSufArena.pos, rawSufOff);
        }
        if (targetMode == Mode.BLOCK_PREFIX_ONPAIR16_HOPE) {
            return encodeArenaOptHope(Mode.BLOCK_PREFIX_ONPAIR16_HOPE, HopeEncoder.Mode.ONPAIR16_HOPE,
                    fastAscii, n, numGroups, ctrl, idx, values,
                    prefExact, blockPrefOff, rawSufArena.buf, rawSufArena.pos, rawSufOff);
        }
        if (targetMode == Mode.BLOCK_PREFIX_ONPAIR16) {
            return encodeArenaOnPair(Mode.BLOCK_PREFIX_ONPAIR16, fastAscii, n, numGroups,
                    ctrl, idx, values, prefExact, blockPrefOff, rawSufArena.buf, rawSufOff,
                    OnPair16Encoder.MAX_TOKEN_LEN, false);
        }
        boolean use12 = (targetMode == Mode.BLOCK_PREFIX_FSST12 || targetMode == Mode.BLOCK_PREFIX_OPT_FSST12);
        boolean opt = (targetMode == Mode.BLOCK_PREFIX_OPT_FSST || targetMode == Mode.BLOCK_PREFIX_OPT_FSST12);
        return encodeArenaFsst(targetMode, fastAscii, n, numGroups, ctrl, idx, values,
                prefExact, blockPrefOff, rawSufArena.buf, rawSufOff, use12, opt);
    }

    private static void flushBlock(byte[][] blkKeys, int[] blkLens, int count, int blockIdx, int firstEntryIdx,
                                   ByteArenaBuilder prefArena, int[] blockPrefOff,
                                   ByteArenaBuilder sufArena, int[] sufOff) {
        byte[] first = blkKeys[0];
        int firstLen = blkLens[0];
        int lcp;
        if (count == 1) {
            lcp = 0;
        } else {
            byte[] last = blkKeys[count - 1];
            int minLen = Math.min(firstLen, blkLens[count - 1]);
            int k = 0;
            while (k < minLen && first[k] == last[k]) {
                k++;
            }
            lcp = k;
        }
        blockPrefOff[blockIdx] = prefArena.pos;
        if (lcp > 0) {
            prefArena.append(first, 0, lcp);
        }
        for (int i = 0; i < count; i++) {
            sufOff[firstEntryIdx + i] = sufArena.pos;
            int rem = blkLens[i] - lcp;
            if (rem > 0) {
                sufArena.append(blkKeys[i], lcp, rem);
            }
        }
    }

    private static <V> SwissCsrStringMap<V> encodeBlockSuffixesSingleChar(
            int n, boolean fastAscii, int numGroups, byte[] ctrl, int[] idx, Object[] values,
            byte[] prefExact, int[] blockPrefOff, byte[] rawSufBuf, int rawSufLen, int[] rawSufOff) {
        // Exact suffix byte frequency histogram (shared block prefix bytes excluded so suffix codes are optimal!)
        long[] sufFreq = new long[256];
        sufFreq[0] = Math.max(1L, n);
        for (int i = 0; i < rawSufLen; i++) {
            sufFreq[rawSufBuf[i] & 0xFF]++;
        }
        HopeEncoder scEnc = HopeEncoder.trainSingleCharFromHistogram(sufFreq, fastAscii);

        int[] encOff = new int[n + 1];
        ByteArenaBuilder encArena = new ByteArenaBuilder(Math.max(128, (rawSufLen * 3) >>> 2));
        byte[] tmp = new byte[256];
        for (int i = 0; i < n; i++) {
            int sOff = rawSufOff[i];
            int sLen = rawSufOff[i + 1] - sOff;
            int needed = sLen * 4 + 16;
            if (needed > tmp.length) {
                tmp = new byte[needed];
            }
            int eLen = scEnc.encodeBytes(rawSufBuf, sOff, sLen, tmp);
            if (eLen < 0) {
                throw new IllegalStateException("Suffix rejected by exact-histogram SINGLE_CHAR encoder");
            }
            encOff[i] = encArena.pos;
            encArena.append(tmp, 0, eLen);
        }
        encOff[n] = encArena.pos;
        return new SwissCsrStringMap<>(Mode.BLOCK_PREFIX_SC, fastAscii, n, numGroups,
                ctrl, idx, values, encArena.toExactArray(), encOff,
                prefExact, blockPrefOff, scEnc, null, null, null);
    }

    /* ===================== Construction: Standalone fromArrays ===================== */

    /**
     * Builds an immutable 1-level {@code SwissCsrStringMap} directly from unsorted key/value arrays
     * (handling duplicate keys with last-write-wins semantics).
     */
    public static <V> SwissCsrStringMap<V> fromArrays(String[] keys, V[] values, Mode mode) {
        Objects.requireNonNull(keys, "keys");
        Objects.requireNonNull(values, "values");
        Objects.requireNonNull(mode, "mode");
        if (keys.length != values.length) {
            throw new IllegalArgumentException("keys and values length mismatch");
        }
        int rawN = keys.length;
        if (rawN == 0) {
            return empty(mode);
        }
        boolean fastAscii = true;
        for (int i = 0; i < rawN; i++) {
            String k = Objects.requireNonNull(keys[i], "SwissCsrStringMap does not support null keys");
            if (fastAscii && !HopeEncoder.isFastAsciiString(k)) {
                fastAscii = false;
            }
        }

        // Canonicalize & sort indices by unsigned canonical byte order (stable for last-write-wins dedup)
        byte[][] canon = new byte[rawN][];
        int[] order = new int[rawN];
        for (int i = 0; i < rawN; i++) {
            order[i] = i;
            String s = keys[i];
            if (fastAscii) {
                int sl = s.length();
                byte[] b = new byte[sl];
                for (int j = 0; j < sl; j++) {
                    b[j] = (byte) s.charAt(j);
                }
                canon[i] = b;
            } else {
                canon[i] = HopeEncoder.encodeCanonicalUtf8(s);
            }
        }
        int[] scratch = new int[rawN];
        mergeSort(order, scratch, 0, rawN, canon);

        // Deduplicate (last-write-wins: since merge sort is stable, highest original index wins)
        int n = 0;
        for (int i = 0; i < rawN; i++) {
            int oi = order[i];
            if (n > 0 && Arrays.equals(canon[order[n - 1]], canon[oi])) {
                order[n - 1] = oi;
            } else {
                order[n++] = oi;
            }
        }

        int numGroups = computeNumGroups(n);
        byte[] ctrl = allocCtrl(numGroups);
        int[] idx = new int[numGroups << 3];
        Object[] outVals = new Object[n];

        if (mode == Mode.PACKED_RAW) {
            int[] dataOff = new int[n + 1];
            ByteArenaBuilder data = new ByteArenaBuilder(Math.max(256, n * 16));
            for (int i = 0; i < n; i++) {
                int oi = order[i];
                byte[] raw = canon[oi];
                outVals[i] = values[oi];
                dataOff[i] = data.pos;
                data.append(raw, 0, raw.length);
                insertSwiss(ctrl, idx, numGroups, hashRawBytes(raw, 0, raw.length), i);
            }
            dataOff[n] = data.pos;
            return new SwissCsrStringMap<>(Mode.PACKED_RAW, fastAscii, n, numGroups,
                    ctrl, idx, outVals, data.toExactArray(), dataOff, null, null, null, null, null, null);
        }

        if (mode == Mode.FSST || mode == Mode.FSST12 || mode == Mode.OPT_FSST || mode == Mode.OPT_FSST12) {
            int[] rawOff = new int[n + 1];
            ByteArenaBuilder rawArena = new ByteArenaBuilder(Math.max(256, n * 16));
            for (int i = 0; i < n; i++) {
                int oi = order[i];
                byte[] raw = canon[oi];
                outVals[i] = values[oi];
                rawOff[i] = rawArena.pos;
                rawArena.append(raw, 0, raw.length);
                insertSwiss(ctrl, idx, numGroups, hashRawBytes(raw, 0, raw.length), i);
            }
            rawOff[n] = rawArena.pos;
            boolean use12 = (mode == Mode.FSST12 || mode == Mode.OPT_FSST12);
            boolean opt = (mode == Mode.OPT_FSST || mode == Mode.OPT_FSST12);
            return encodeArenaFsst(mode, fastAscii, n, numGroups, ctrl, idx, outVals,
                    null, null, rawArena.buf, rawOff, use12, opt);
        }

        if (mode == Mode.ONPAIR16 || mode == Mode.ONPAIR || mode == Mode.ONPAIR16_DP || mode == Mode.ONPAIR_DP) {
            int[] rawOff = new int[n + 1];
            ByteArenaBuilder rawArena = new ByteArenaBuilder(Math.max(256, n * 16));
            for (int i = 0; i < n; i++) {
                int oi = order[i];
                byte[] raw = canon[oi];
                outVals[i] = values[oi];
                rawOff[i] = rawArena.pos;
                rawArena.append(raw, 0, raw.length);
                insertSwiss(ctrl, idx, numGroups, hashRawBytes(raw, 0, raw.length), i);
            }
            rawOff[n] = rawArena.pos;
            int maxLen = (mode == Mode.ONPAIR || mode == Mode.ONPAIR_DP)
                    ? OnPair16Encoder.UNBOUNDED_TOKEN_LEN : OnPair16Encoder.MAX_TOKEN_LEN;
            boolean opt = (mode == Mode.ONPAIR16_DP || mode == Mode.ONPAIR_DP);
            return encodeArenaOnPair(mode, fastAscii, n, numGroups, ctrl, idx, outVals,
                    null, null, rawArena.buf, rawOff, maxLen, opt);
        }

        if (mode == Mode.OPT_HOPE || mode == Mode.OPT_HOPE_12 || mode == Mode.ONPAIR16_HOPE) {
            int[] rawOff = new int[n + 1];
            ByteArenaBuilder rawArena = new ByteArenaBuilder(Math.max(256, n * 16));
            for (int i = 0; i < n; i++) {
                int oi = order[i];
                byte[] raw = canon[oi];
                outVals[i] = values[oi];
                rawOff[i] = rawArena.pos;
                rawArena.append(raw, 0, raw.length);
                insertSwiss(ctrl, idx, numGroups, hashRawBytes(raw, 0, raw.length), i);
            }
            rawOff[n] = rawArena.pos;
            HopeEncoder.Mode hm = (mode == Mode.ONPAIR16_HOPE) ? HopeEncoder.Mode.ONPAIR16_HOPE
                    : (mode == Mode.OPT_HOPE_12 ? HopeEncoder.Mode.OPT_HOPE_12 : HopeEncoder.Mode.OPT_HOPE);
            return encodeArenaOptHope(mode, hm, fastAscii, n, numGroups, ctrl, idx, outVals,
                    null, null, rawArena.buf, rawArena.pos, rawOff);
        }

        if (mode == Mode.HOPE_ALM) {
            String[] uniqueKeys = new String[n];
            for (int i = 0; i < n; i++) {
                uniqueKeys[i] = keys[order[i]];
            }
            HopeEncoder enc = HopeEncoder.train(uniqueKeys, n, HopeEncoder.Mode.ALM);
            int[] dataOff = new int[n + 1];
            ByteArenaBuilder data = new ByteArenaBuilder(Math.max(256, n * 16));
            byte[] tmp = new byte[512];
            for (int i = 0; i < n; i++) {
                int oi = order[i];
                byte[] raw = canon[oi];
                outVals[i] = values[oi];
                dataOff[i] = data.pos;
                int needed = raw.length * 4 + 32;
                if (needed > tmp.length) {
                    tmp = new byte[needed];
                }
                int encLen = enc.encodeBytes(raw, 0, raw.length, tmp);
                if (encLen < 0) {
                    throw new IllegalStateException("Key rejected by ALM encoder");
                }
                data.append(tmp, 0, encLen);
                insertSwiss(ctrl, idx, numGroups, hashRawBytes(raw, 0, raw.length), i);
            }
            dataOff[n] = data.pos;
            return new SwissCsrStringMap<>(Mode.HOPE_ALM, fastAscii, n, numGroups,
                    ctrl, idx, outVals, data.toExactArray(), dataOff, null, null, enc, null, null, null);
        }

        // BLOCK_PREFIX_RAW or BLOCK_PREFIX_SC
        int numBlocks = (n + BLOCK_SIZE - 1) >>> BLOCK_SHIFT;
        int[] blockPrefOff = new int[numBlocks + 1];
        ByteArenaBuilder prefArena = new ByteArenaBuilder(Math.max(64, numBlocks * 16));
        int[] rawSufOff = new int[n + 1];
        ByteArenaBuilder rawSufArena = new ByteArenaBuilder(Math.max(256, n * 12));

        for (int b = 0; b < numBlocks; b++) {
            int start = b << BLOCK_SHIFT;
            int end = Math.min(n, start + BLOCK_SIZE);
            byte[] first = canon[order[start]];
            int lcp;
            if (end - start == 1) {
                lcp = 0;
            } else {
                byte[] last = canon[order[end - 1]];
                int minLen = Math.min(first.length, last.length);
                int k = 0;
                while (k < minLen && first[k] == last[k]) {
                    k++;
                }
                lcp = k;
            }
            blockPrefOff[b] = prefArena.pos;
            if (lcp > 0) {
                prefArena.append(first, 0, lcp);
            }
            for (int i = start; i < end; i++) {
                int oi = order[i];
                byte[] raw = canon[oi];
                outVals[i] = values[oi];
                insertSwiss(ctrl, idx, numGroups, hashRawBytes(raw, 0, raw.length), i);
                rawSufOff[i] = rawSufArena.pos;
                int rem = raw.length - lcp;
                if (rem > 0) {
                    rawSufArena.append(raw, lcp, rem);
                }
            }
        }
        blockPrefOff[numBlocks] = prefArena.pos;
        rawSufOff[n] = rawSufArena.pos;

        byte[] prefExact = prefArena.toExactArray();
        if (mode == Mode.BLOCK_PREFIX_RAW) {
            return new SwissCsrStringMap<>(Mode.BLOCK_PREFIX_RAW, fastAscii, n, numGroups,
                    ctrl, idx, outVals, rawSufArena.toExactArray(), rawSufOff,
                    prefExact, blockPrefOff, null, null, null, null);
        }
        if (mode == Mode.BLOCK_PREFIX_SC) {
            return encodeBlockSuffixesSingleChar(n, fastAscii, numGroups, ctrl, idx, outVals,
                    prefExact, blockPrefOff, rawSufArena.buf, rawSufArena.pos, rawSufOff);
        }
        if (mode == Mode.BLOCK_PREFIX_OPT_HOPE) {
            return encodeArenaOptHope(Mode.BLOCK_PREFIX_OPT_HOPE, HopeEncoder.Mode.OPT_HOPE,
                    fastAscii, n, numGroups, ctrl, idx, outVals,
                    prefExact, blockPrefOff, rawSufArena.buf, rawSufArena.pos, rawSufOff);
        }
        if (mode == Mode.BLOCK_PREFIX_ONPAIR16_HOPE) {
            return encodeArenaOptHope(Mode.BLOCK_PREFIX_ONPAIR16_HOPE, HopeEncoder.Mode.ONPAIR16_HOPE,
                    fastAscii, n, numGroups, ctrl, idx, outVals,
                    prefExact, blockPrefOff, rawSufArena.buf, rawSufArena.pos, rawSufOff);
        }
        if (mode == Mode.BLOCK_PREFIX_ONPAIR16) {
            return encodeArenaOnPair(Mode.BLOCK_PREFIX_ONPAIR16, fastAscii, n, numGroups,
                    ctrl, idx, outVals, prefExact, blockPrefOff, rawSufArena.buf, rawSufOff,
                    OnPair16Encoder.MAX_TOKEN_LEN, false);
        }
        boolean use12 = (mode == Mode.BLOCK_PREFIX_FSST12 || mode == Mode.BLOCK_PREFIX_OPT_FSST12);
        boolean opt = (mode == Mode.BLOCK_PREFIX_OPT_FSST || mode == Mode.BLOCK_PREFIX_OPT_FSST12);
        return encodeArenaFsst(mode, fastAscii, n, numGroups, ctrl, idx, outVals,
                prefExact, blockPrefOff, rawSufArena.buf, rawSufOff, use12, opt);
    }

    /* ===================== Hot-Path O(1) Swiss Lookup (0 B/op) ===================== */

    @Override
    public int size() {
        return size;
    }

    @Override
    public boolean isEmpty() {
        return size == 0;
    }

    @Override
    public V put(String key, V value) {
        throw new UnsupportedOperationException("SwissCsrStringMap is immutable");
    }

    @Override
    public V remove(Object key) {
        throw new UnsupportedOperationException("SwissCsrStringMap is immutable");
    }

    @Override
    public void clear() {
        throw new UnsupportedOperationException("SwissCsrStringMap is immutable");
    }

    @Override
    @SuppressWarnings("unchecked")
    public V get(Object key) {
        int entryIdx = findIndex(key);
        return entryIdx >= 0 ? (V) values[entryIdx] : null;
    }

    @Override
    public boolean containsKey(Object key) {
        return findIndex(key) >= 0;
    }

    private int findIndex(Object key) {
        if (size == 0 || !(key instanceof String s)) {
            return -1;
        }
        if (allFastAscii) {
            return findIndexFastAscii(s);
        }
        return findIndexGeneral(s);
    }

    private int findIndexFastAscii(String s) {
        // Cached String.hashCode() matches poly31(rawAsciiBytes) bit-for-bit -> O(1) on misses!
        long h = mix64(s.hashCode());
        long h2Broad = ((h >>> 57) & 0x7FL) * REPEAT_01;
        int nGroups = this.numGroups;
        int g = fastRange32((int) h, nGroups);
        byte[] c = this.ctrl;
        int[] indices = this.idx;

        while (true) {
            int base = g << 3;
            long word = (long) LONG_LE.get(c, base);
            long x = word ^ h2Broad;
            long match = (x - REPEAT_01) & ~x & REPEAT_80;
            while (match != 0L) {
                int slot = base + (Long.numberOfTrailingZeros(match) >>> 3);
                int entryIdx = indices[slot];
                if (matchesEntryFastAscii(entryIdx, s)) {
                    return entryIdx;
                }
                match &= match - 1L;
            }
            if ((word & REPEAT_80) != 0L) {
                return -1;
            }
            if (++g == nGroups) {
                g = 0;
            }
        }
    }

    private int findIndexGeneral(String s) {
        byte[] raw = HopeEncoder.encodeCanonicalUtf8(s);
        long h = hashRawBytes(raw, 0, raw.length);
        long h2Broad = ((h >>> 57) & 0x7FL) * REPEAT_01;
        int nGroups = this.numGroups;
        int g = fastRange32((int) h, nGroups);
        byte[] c = this.ctrl;
        int[] indices = this.idx;

        while (true) {
            int base = g << 3;
            long word = (long) LONG_LE.get(c, base);
            long x = word ^ h2Broad;
            long match = (x - REPEAT_01) & ~x & REPEAT_80;
            while (match != 0L) {
                int slot = base + (Long.numberOfTrailingZeros(match) >>> 3);
                int entryIdx = indices[slot];
                if (matchesEntryBytes(entryIdx, raw)) {
                    return entryIdx;
                }
                match &= match - 1L;
            }
            if ((word & REPEAT_80) != 0L) {
                return -1;
            }
            if (++g == nGroups) {
                g = 0;
            }
        }
    }

    private boolean matchesEntryFastAscii(int i, String s) {
        int dOff = dataOff[i];
        int dEnd = dataOff[i + 1];
        return switch (mode) {
            case PACKED_RAW -> matchRawSliceFastAscii(s, 0, s.length(), dataArena, dOff, dEnd);
            case HOPE_ALM, OPT_HOPE, OPT_HOPE_12, ONPAIR16_HOPE -> encoder.matchesEncodedFastAscii(s, 0, dataArena, dOff, dEnd);
            case BLOCK_PREFIX_RAW -> {
                int b = i >>> BLOCK_SHIFT;
                int pOff = blockPrefOff[b];
                int pEnd = blockPrefOff[b + 1];
                int pLen = pEnd - pOff;
                int sLen = dEnd - dOff;
                if (s.length() != pLen + sLen) {
                    yield false;
                }
                yield matchRawSliceFastAscii(s, 0, pLen, blockPrefArena, pOff, pEnd)
                        && matchRawSliceFastAscii(s, pLen, sLen, dataArena, dOff, dEnd);
            }
            case BLOCK_PREFIX_SC, BLOCK_PREFIX_OPT_HOPE, BLOCK_PREFIX_ONPAIR16_HOPE -> {
                int b = i >>> BLOCK_SHIFT;
                int pOff = blockPrefOff[b];
                int pEnd = blockPrefOff[b + 1];
                int pLen = pEnd - pOff;
                if (s.length() < pLen || !matchRawSliceFastAscii(s, 0, pLen, blockPrefArena, pOff, pEnd)) {
                    yield false;
                }
                yield encoder.matchesEncodedFastAscii(s, pLen, dataArena, dOff, dEnd);
            }
            case FSST, OPT_FSST -> fsst8Decoder.matchesEncodedFastAscii(s, 0, dataArena, dOff, dEnd);
            case FSST12, OPT_FSST12 -> fsst12Decoder.matchesEncodedFastAscii(s, 0, dataArena, dOff, dEnd);
            case BLOCK_PREFIX_FSST, BLOCK_PREFIX_OPT_FSST -> {
                int b = i >>> BLOCK_SHIFT;
                int pOff = blockPrefOff[b];
                int pEnd = blockPrefOff[b + 1];
                int pLen = pEnd - pOff;
                if (s.length() < pLen || !matchRawSliceFastAscii(s, 0, pLen, blockPrefArena, pOff, pEnd)) {
                    yield false;
                }
                yield fsst8Decoder.matchesEncodedFastAscii(s, pLen, dataArena, dOff, dEnd);
            }
            case BLOCK_PREFIX_FSST12, BLOCK_PREFIX_OPT_FSST12 -> {
                int b = i >>> BLOCK_SHIFT;
                int pOff = blockPrefOff[b];
                int pEnd = blockPrefOff[b + 1];
                int pLen = pEnd - pOff;
                if (s.length() < pLen || !matchRawSliceFastAscii(s, 0, pLen, blockPrefArena, pOff, pEnd)) {
                    yield false;
                }
                yield fsst12Decoder.matchesEncodedFastAscii(s, pLen, dataArena, dOff, dEnd);
            }
            case ONPAIR16, ONPAIR, ONPAIR16_DP, ONPAIR_DP -> onPair16Decoder.matchesEncodedFastAscii(s, 0, dataArena, dOff, dEnd);
            case BLOCK_PREFIX_ONPAIR16 -> {
                int b = i >>> BLOCK_SHIFT;
                int pOff = blockPrefOff[b];
                int pEnd = blockPrefOff[b + 1];
                int pLen = pEnd - pOff;
                if (s.length() < pLen || !matchRawSliceFastAscii(s, 0, pLen, blockPrefArena, pOff, pEnd)) {
                    yield false;
                }
                yield onPair16Decoder.matchesEncodedFastAscii(s, pLen, dataArena, dOff, dEnd);
            }
        };
    }

    private boolean matchesEntryBytes(int i, byte[] raw) {
        int dOff = dataOff[i];
        int dEnd = dataOff[i + 1];
        return switch (mode) {
            case PACKED_RAW -> raw.length == (dEnd - dOff)
                    && Arrays.equals(raw, 0, raw.length, dataArena, dOff, dEnd);
            case HOPE_ALM, OPT_HOPE, OPT_HOPE_12, ONPAIR16_HOPE -> encoder.matchesEncodedBytes(raw, 0, raw.length, dataArena, dOff, dEnd);
            case BLOCK_PREFIX_RAW -> {
                int b = i >>> BLOCK_SHIFT;
                int pOff = blockPrefOff[b];
                int pEnd = blockPrefOff[b + 1];
                int pLen = pEnd - pOff;
                int sLen = dEnd - dOff;
                yield raw.length == pLen + sLen
                        && Arrays.equals(raw, 0, pLen, blockPrefArena, pOff, pEnd)
                        && Arrays.equals(raw, pLen, raw.length, dataArena, dOff, dEnd);
            }
            case BLOCK_PREFIX_SC, BLOCK_PREFIX_OPT_HOPE, BLOCK_PREFIX_ONPAIR16_HOPE -> {
                int b = i >>> BLOCK_SHIFT;
                int pOff = blockPrefOff[b];
                int pEnd = blockPrefOff[b + 1];
                int pLen = pEnd - pOff;
                yield raw.length >= pLen
                        && Arrays.equals(raw, 0, pLen, blockPrefArena, pOff, pEnd)
                        && encoder.matchesEncodedBytes(raw, pLen, raw.length, dataArena, dOff, dEnd);
            }
            case FSST, OPT_FSST -> fsst8Decoder.matchesEncodedBytes(raw, 0, raw.length, dataArena, dOff, dEnd);
            case FSST12, OPT_FSST12 -> fsst12Decoder.matchesEncodedBytes(raw, 0, raw.length, dataArena, dOff, dEnd);
            case BLOCK_PREFIX_FSST, BLOCK_PREFIX_OPT_FSST -> {
                int b = i >>> BLOCK_SHIFT;
                int pOff = blockPrefOff[b];
                int pEnd = blockPrefOff[b + 1];
                int pLen = pEnd - pOff;
                yield raw.length >= pLen
                        && Arrays.equals(raw, 0, pLen, blockPrefArena, pOff, pEnd)
                        && fsst8Decoder.matchesEncodedBytes(raw, pLen, raw.length, dataArena, dOff, dEnd);
            }
            case BLOCK_PREFIX_FSST12, BLOCK_PREFIX_OPT_FSST12 -> {
                int b = i >>> BLOCK_SHIFT;
                int pOff = blockPrefOff[b];
                int pEnd = blockPrefOff[b + 1];
                int pLen = pEnd - pOff;
                yield raw.length >= pLen
                        && Arrays.equals(raw, 0, pLen, blockPrefArena, pOff, pEnd)
                        && fsst12Decoder.matchesEncodedBytes(raw, pLen, raw.length, dataArena, dOff, dEnd);
            }
            case ONPAIR16, ONPAIR, ONPAIR16_DP, ONPAIR_DP -> onPair16Decoder.matchesEncodedBytes(raw, 0, raw.length, dataArena, dOff, dEnd);
            case BLOCK_PREFIX_ONPAIR16 -> {
                int b = i >>> BLOCK_SHIFT;
                int pOff = blockPrefOff[b];
                int pEnd = blockPrefOff[b + 1];
                int pLen = pEnd - pOff;
                yield raw.length >= pLen
                        && Arrays.equals(raw, 0, pLen, blockPrefArena, pOff, pEnd)
                        && onPair16Decoder.matchesEncodedBytes(raw, pLen, raw.length, dataArena, dOff, dEnd);
            }
        };
    }

    private static boolean matchRawSliceFastAscii(String s, int sStart, int len,
                                                  byte[] arena, int aOff, int aEnd) {
        if (len != aEnd - aOff) {
            return false;
        }
        for (int i = 0; i < len; i++) {
            if (s.charAt(sStart + i) != (arena[aOff + i] & 0xFF)) {
                return false;
            }
        }
        return true;
    }

    /* ===================== Ordered Operations (O(1) Ends, O(log N) Floor/Ceiling) ===================== */

    public String firstKey() {
        if (size == 0) {
            throw new NoSuchElementException();
        }
        return decodeEntry(0, null);
    }

    public String lastKey() {
        if (size == 0) {
            throw new NoSuchElementException();
        }
        return decodeEntry(size - 1, null);
    }

    /** Returns the greatest key {@code <= target}, or {@code null} if none exists. */
    public String floorKey(String target) {
        Objects.requireNonNull(target, "target");
        if (size == 0) {
            return null;
        }
        int pos = lowerBound(target);
        if (pos < size && compareEntryToTarget(pos, target) == 0) {
            return decodeEntry(pos, null);
        }
        return pos > 0 ? decodeEntry(pos - 1, null) : null;
    }

    /** Returns the least key {@code >= target}, or {@code null} if none exists. */
    public String ceilingKey(String target) {
        Objects.requireNonNull(target, "target");
        if (size == 0) {
            return null;
        }
        int pos = lowerBound(target);
        return pos < size ? decodeEntry(pos, null) : null;
    }

    private int lowerBound(String target) {
        int lo = 0;
        int hi = size;
        while (lo < hi) {
            int mid = (lo + hi) >>> 1;
            if (compareEntryToTarget(mid, target) < 0) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        return lo;
    }

    private int compareEntryToTarget(int i, String target) {
        if (mode == Mode.PACKED_RAW) {
            int off = dataOff[i];
            int end = dataOff[i + 1];
            if (allFastAscii && HopeEncoder.isFastAsciiString(target)) {
                return compareRawFastAscii(dataArena, off, end, target);
            }
            byte[] tRaw = HopeEncoder.encodeCanonicalUtf8(target);
            return Arrays.compareUnsigned(dataArena, off, end, tRaw, 0, tRaw.length);
        }
        if (mode == Mode.BLOCK_PREFIX_RAW) {
            int b = i >>> BLOCK_SHIFT;
            int pOff = blockPrefOff[b];
            int pEnd = blockPrefOff[b + 1];
            int dOff = dataOff[i];
            int dEnd = dataOff[i + 1];
            if (allFastAscii && HopeEncoder.isFastAsciiString(target)) {
                int pLen = pEnd - pOff;
                int tLen = target.length();
                int minP = Math.min(pLen, tLen);
                for (int k = 0; k < minP; k++) {
                    int cmp = (blockPrefArena[pOff + k] & 0xFF) - target.charAt(k);
                    if (cmp != 0) return cmp;
                }
                if (tLen < pLen) return 1;
                return compareRawFastAscii(dataArena, dOff, dEnd, target, pLen);
            }
        }
        // Order-preserving general fallback: decode entry (only ~log2(N) steps on rare floor/ceiling calls)
        String key = decodeEntry(i, null);
        if (allFastAscii && HopeEncoder.isFastAsciiString(target)) {
            return key.compareTo(target);
        }
        byte[] kRaw = HopeEncoder.encodeCanonicalUtf8(key);
        byte[] tRaw = HopeEncoder.encodeCanonicalUtf8(target);
        return Arrays.compareUnsigned(kRaw, 0, kRaw.length, tRaw, 0, tRaw.length);
    }

    private static int compareRawFastAscii(byte[] arena, int off, int end, String target) {
        return compareRawFastAscii(arena, off, end, target, 0);
    }

    private static int compareRawFastAscii(byte[] arena, int off, int end, String target, int tStart) {
        int aLen = end - off;
        int tLen = target.length() - tStart;
        int min = Math.min(aLen, tLen);
        for (int k = 0; k < min; k++) {
            int cmp = (arena[off + k] & 0xFF) - target.charAt(tStart + k);
            if (cmp != 0) return cmp;
        }
        return Integer.compare(aLen, tLen);
    }

    /* ===================== Sorted Iteration ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public void forEach(BiConsumer<? super String, ? super V> action) {
        Objects.requireNonNull(action);
        int n = this.size;
        if (n == 0) {
            return;
        }
        byte[] scratch = new byte[256];
        Object[] vals = this.values;
        for (int i = 0; i < n; i++) {
            action.accept(decodeEntry(i, scratch), (V) vals[i]);
        }
    }

    private String decodeEntry(int i, byte[] scratch) {
        int dOff = dataOff[i];
        int dLen = dataOff[i + 1] - dOff;
        return switch (mode) {
            case PACKED_RAW -> HopeEncoder.decodeRawBytesToString(dataArena, dOff, dLen, allFastAscii);
            case HOPE_ALM, OPT_HOPE, OPT_HOPE_12, ONPAIR16_HOPE -> encoder.decode(dataArena, dOff, dLen, scratch);
            case BLOCK_PREFIX_RAW -> {
                int b = i >>> BLOCK_SHIFT;
                int pOff = blockPrefOff[b];
                int pLen = blockPrefOff[b + 1] - pOff;
                int total = pLen + dLen;
                if (total == 0) {
                    yield "";
                }
                byte[] buf = (scratch != null && scratch.length >= total) ? scratch : new byte[total];
                if (pLen > 0) {
                    System.arraycopy(blockPrefArena, pOff, buf, 0, pLen);
                }
                if (dLen > 0) {
                    System.arraycopy(dataArena, dOff, buf, pLen, dLen);
                }
                yield HopeEncoder.decodeRawBytesToString(buf, 0, total, allFastAscii);
            }
            case BLOCK_PREFIX_SC, BLOCK_PREFIX_OPT_HOPE, BLOCK_PREFIX_ONPAIR16_HOPE -> {
                int b = i >>> BLOCK_SHIFT;
                int pOff = blockPrefOff[b];
                int pLen = blockPrefOff[b + 1] - pOff;
                yield encoder.decodeWithPrefix(blockPrefArena, pOff, pLen, dataArena, dOff, dLen, scratch);
            }
            case FSST, OPT_FSST -> {
                if (allFastAscii) {
                    yield fsst8Decoder.decodeWithPrefix(null, 0, 0, dataArena, dOff, dOff + dLen, scratch, true);
                }
                int[] lenOut = new int[1];
                byte[] raw = fsst8Decoder.decodeWithPrefixBytes(null, 0, 0, dataArena, dOff, dOff + dLen, scratch, lenOut);
                yield HopeEncoder.decodeRawBytesToString(raw, 0, lenOut[0], false);
            }
            case FSST12, OPT_FSST12 -> {
                if (allFastAscii) {
                    yield fsst12Decoder.decodeWithPrefix(null, 0, 0, dataArena, dOff, dOff + dLen, scratch, true);
                }
                int[] lenOut = new int[1];
                byte[] raw = fsst12Decoder.decodeWithPrefixBytes(null, 0, 0, dataArena, dOff, dOff + dLen, scratch, lenOut);
                yield HopeEncoder.decodeRawBytesToString(raw, 0, lenOut[0], false);
            }
            case BLOCK_PREFIX_FSST, BLOCK_PREFIX_OPT_FSST -> {
                int b = i >>> BLOCK_SHIFT;
                int pOff = blockPrefOff[b];
                int pLen = blockPrefOff[b + 1] - pOff;
                if (allFastAscii) {
                    yield fsst8Decoder.decodeWithPrefix(blockPrefArena, pOff, pLen, dataArena, dOff, dOff + dLen, scratch, true);
                }
                int[] lenOut = new int[1];
                byte[] raw = fsst8Decoder.decodeWithPrefixBytes(blockPrefArena, pOff, pLen, dataArena, dOff, dOff + dLen, scratch, lenOut);
                yield HopeEncoder.decodeRawBytesToString(raw, 0, lenOut[0], false);
            }
            case BLOCK_PREFIX_FSST12, BLOCK_PREFIX_OPT_FSST12 -> {
                int b = i >>> BLOCK_SHIFT;
                int pOff = blockPrefOff[b];
                int pLen = blockPrefOff[b + 1] - pOff;
                if (allFastAscii) {
                    yield fsst12Decoder.decodeWithPrefix(blockPrefArena, pOff, pLen, dataArena, dOff, dOff + dLen, scratch, true);
                }
                int[] lenOut = new int[1];
                byte[] raw = fsst12Decoder.decodeWithPrefixBytes(blockPrefArena, pOff, pLen, dataArena, dOff, dOff + dLen, scratch, lenOut);
                yield HopeEncoder.decodeRawBytesToString(raw, 0, lenOut[0], false);
            }
            case ONPAIR16, ONPAIR, ONPAIR16_DP, ONPAIR_DP -> {
                if (allFastAscii) {
                    yield onPair16Decoder.decodeWithPrefix(null, 0, 0, dataArena, dOff, dOff + dLen, scratch, true);
                }
                int[] lenOut = new int[1];
                byte[] raw = onPair16Decoder.decodeWithPrefixBytes(null, 0, 0, dataArena, dOff, dOff + dLen, scratch, lenOut);
                yield HopeEncoder.decodeRawBytesToString(raw, 0, lenOut[0], false);
            }
            case BLOCK_PREFIX_ONPAIR16 -> {
                int b = i >>> BLOCK_SHIFT;
                int pOff = blockPrefOff[b];
                int pLen = blockPrefOff[b + 1] - pOff;
                if (allFastAscii) {
                    yield onPair16Decoder.decodeWithPrefix(blockPrefArena, pOff, pLen, dataArena, dOff, dOff + dLen, scratch, true);
                }
                int[] lenOut = new int[1];
                byte[] raw = onPair16Decoder.decodeWithPrefixBytes(blockPrefArena, pOff, pLen, dataArena, dOff, dOff + dLen, scratch, lenOut);
                yield HopeEncoder.decodeRawBytesToString(raw, 0, lenOut[0], false);
            }
        };
    }

    @Override
    public Set<Map.Entry<String, V>> entrySet() {
        return new AbstractSet<>() {
            @Override
            public int size() {
                return size;
            }

            @Override
            public boolean contains(Object o) {
                if (!(o instanceof Map.Entry<?, ?> e) || !(e.getKey() instanceof String k)) {
                    return false;
                }
                int i = findIndex(k);
                return i >= 0 && Objects.equals(values[i], e.getValue());
            }

            @Override
            public Iterator<Map.Entry<String, V>> iterator() {
                return new Iterator<>() {
                    private int cursor;
                    private final byte[] scratch = new byte[256];

                    @Override
                    public boolean hasNext() {
                        return cursor < size;
                    }

                    @Override
                    @SuppressWarnings("unchecked")
                    public Map.Entry<String, V> next() {
                        if (cursor >= size) {
                            throw new NoSuchElementException();
                        }
                        int i = cursor++;
                        return new SimpleImmutableEntry<>(decodeEntry(i, scratch), (V) values[i]);
                    }
                };
            }
        };
    }

    /* ===================== Swiss Table & Utility Helpers ===================== */

    private static int computeNumGroups(int n) {
        // Exact 87.5% max load (7 occupied per 8-slot group) -> 5.71 B/ent at EVERY N!
        return Math.max(1, (n + 6) / 7);
    }

    private static byte[] allocCtrl(int numGroups) {
        byte[] ctrl = new byte[(numGroups << 3) + 8];
        Arrays.fill(ctrl, CTRL_EMPTY);
        return ctrl;
    }

    private static void insertSwiss(byte[] ctrl, int[] idx, int numGroups, long hash, int entryIdx) {
        byte h2 = (byte) ((hash >>> 57) & 0x7FL);
        int g = fastRange32((int) hash, numGroups);
        while (true) {
            int base = g << 3;
            long word = (long) LONG_LE.get(ctrl, base);
            long empty = word & REPEAT_80;
            if (empty != 0L) {
                int slot = base + (Long.numberOfTrailingZeros(empty) >>> 3);
                ctrl[slot] = h2;
                idx[slot] = entryIdx;
                return;
            }
            if (++g == numGroups) {
                g = 0;
            }
        }
    }

    private static int fastRange32(int hash32, int bound) {
        return (int) (((hash32 & 0xFFFF_FFFFL) * (bound & 0xFFFF_FFFFL)) >>> 32);
    }

    private static long hashRawBytes(byte[] raw, int off, int len) {
        int h = 0;
        for (int i = off, end = off + len; i < end; i++) {
            h = 31 * h + (raw[i] & 0xFF);
        }
        return mix64(h);
    }

    private static long mix64(int h32) {
        long z = (h32 & 0xFFFF_FFFFL) + 0x9E37_79B9_7F4A_7C15L;
        z = (z ^ (z >>> 30)) * 0xBF58_476D_1CE4_E5B9L;
        z = (z ^ (z >>> 27)) * 0x94D0_49BB_1331_11EBL;
        return z ^ (z >>> 31);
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
        if (Arrays.compareUnsigned(canon[order[mid - 1]], canon[order[mid]]) <= 0) {
            return;
        }
        int i = lo, j = mid, k = lo;
        while (i < mid && j < hi) {
            if (Arrays.compareUnsigned(canon[order[i]], canon[order[j]]) <= 0) {
                scratch[k++] = order[i++];
            } else {
                scratch[k++] = order[j++];
            }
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

        byte[] toExactArray() {
            return (pos == buf.length) ? buf : Arrays.copyOf(buf, pos);
        }
    }
}

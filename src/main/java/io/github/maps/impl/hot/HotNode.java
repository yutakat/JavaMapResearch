package io.github.maps.impl.hot;

import java.util.Arrays;

/**
 * Compact, SWAR-accelerated, inline-leaf HOT Compound Node (fanout {@code 2..32}).
 *
 * <p>Direct Java 25 translation of the Lean 4 formal model in {@code formal/hot/}:
 * <ul>
 *   <li>Inline leaves: {@code entries[2*i] != null} is a leaf {@code (key, value)};
 *       {@code entries[2*i] == null} is an internal child {@code HotNode} at {@code entries[2*i + 1]}.</li>
 *   <li>SWAR 8/16/32-bit SPK matching + {@link Long#compress} movemask
 *       (verified in {@code HOT/Swar.lean}).</li>
 *   <li>BiNode-free SPK-direct insert, split, delete, and sibling merge using
 *       {@link Integer#compress}, {@link Integer#expand}, and {@link Long#expand}
 *       (verified in {@code HOT/SpkDirect.lean} and {@code HOT/Tree.lean}).</li>
 *   <li>Bimorphic hierarchy: {@link SingleMaskNode} (32 B shallow size, 0 padding) and
 *       {@link MultiMaskNode} (Byte-Gather single-{@code Long.compress} for &le; 8 bytes,
 *       multi-byte fallback for 9..31 bytes).</li>
 * </ul>
 */
abstract sealed class HotNode permits HotNode.SingleMaskNode, HotNode.MultiMaskNode {

    static final int MAX_FANOUT = 32;
    static final int SPK_8 = 0;
    static final int SPK_16 = 1;
    static final int SPK_32 = 2;

    /** Flag in {@link SingleMaskNode#meta} indicating direct-shift extraction (zero {@code Long.compress}). */
    static final int DIRECT_SHIFT_BIT = 1 << 14;

    /**
     * Packed metadata:
     * <ul>
     *   <li>bits 0..5: {@code count} (2..32)</li>
     *   <li>bits 6..7: {@code spkWidth} (0 = 8-bit, 1 = 16-bit, 2 = 32-bit)</li>
     *   <li>For {@link SingleMaskNode}: bits 8..13 = {@code shift} (0..63), bit 14 = {@code isDirect},
     *       bits 15..31 = {@code baseByte} (0..131071)</li>
     *   <li>For {@link MultiMaskNode}: bits 8..31 = {@code discBitCount}</li>
     * </ul>
     */
    int meta;

    /**
     * For {@link SingleMaskNode}: 64-bit discriminative bit mask at {@code baseByte}.
     * For {@link MultiMaskNode}: 64-bit gather mask when {@code byteOffsets.length <= 8}, else 0.
     */
    long mask;

    /** SWAR-packed SPKs (8×8-bit, 4×16-bit, or 2×31-bit per {@code long}); may have slack capacity. */
    long[] spks;

    /** Flat alternating {@code Object[2 * capacity]}: leaf = {@code (key, val)}, child = {@code (null, HotNode)}. */
    Object[] entries;

    HotNode(int meta, long mask, long[] spks, Object[] entries) {
        this.meta = meta;
        this.mask = mask;
        this.spks = spks;
        this.entries = entries;
    }

    final int count() {
        return meta & 0x3F;
    }

    final int spkWidth() {
        return (meta >>> 6) & 3;
    }

    abstract <K> int extractDense(K key, KeyEncoder<K> encoder);

    abstract <K> int extractDenseFast(K key, KeyEncoder<K> encoder);

    abstract int discBitCount();

    abstract int minDiscBit();

    abstract int[] extractDiscBits();

    /**
     * Top-down early-exit SWAR SPK search using hardware {@link Long#numberOfLeadingZeros} ({@code LZCNT}).
     * Dispatches to small per-width helpers so C2 always inlines the hot path (&lt; 325 B FreqInlineSize),
     * avoids software-emulated {@code Long.compress}, and short-circuits on the highest matching word.
     */
    final int searchSpk(int dense) {
        int cnt = meta & 0x3F;
        return switch ((meta >>> 6) & 3) {
            case SPK_8 -> searchSpk8(spks, cnt, dense);
            case SPK_16 -> searchSpk16(spks, cnt, dense);
            default -> searchSpk32(spks, cnt, dense);
        };
    }

    private static int searchSpk8(long[] s, int cnt, int dense) {
        long notD = ((~dense) & 0xFFL) * 0x0101_0101_0101_0101L;
        long laneMask = 0x8080_8080_8080_8080L >>> (((-cnt) & 7) << 3);
        for (int w = (cnt - 1) >>> 3; w >= 0; w--) {
            long diff = s[w] & notD;
            long nonZero = ((diff & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | diff;
            long matched = (~nonZero) & laneMask;
            if (matched != 0L) {
                return (w << 3) + 7 - (Long.numberOfLeadingZeros(matched) >>> 3);
            }
            laneMask = 0x8080_8080_8080_8080L;
        }
        return 0;
    }

    private static int searchSpk16(long[] s, int cnt, int dense) {
        long notD = ((~dense) & 0xFFFFL) * 0x0001_0001_0001_0001L;
        long laneMask = 0x8000_8000_8000_8000L >>> (((-cnt) & 3) << 4);
        for (int w = (cnt - 1) >>> 2; w >= 0; w--) {
            long diff = s[w] & notD;
            long nonZero = ((diff & 0x7FFF_7FFF_7FFF_7FFFL) + 0x7FFF_7FFF_7FFF_7FFFL) | diff;
            long matched = (~nonZero) & laneMask;
            if (matched != 0L) {
                return (w << 2) + 3 - (Long.numberOfLeadingZeros(matched) >>> 4);
            }
            laneMask = 0x8000_8000_8000_8000L;
        }
        return 0;
    }

    private static int searchSpk32(long[] s, int cnt, int dense) {
        // SPK_32: bit 31 is guaranteed 0 (discBits <= 31 or directShift span <= 31), so 2-op fast path applies.
        long notD = ((~dense) & 0x7FFF_FFFFL) * 0x0000_0001_0000_0001L;
        long laneMask = 0x8000_0000_8000_0000L >>> ((cnt & 1) << 5);
        for (int w = (cnt - 1) >>> 1; w >= 0; w--) {
            long diff = s[w] & notD;
            long matched = (~(diff + 0x7FFF_FFFF_7FFF_FFFFL)) & laneMask;
            if (matched != 0L) {
                return (w << 1) + (matched < 0L ? 1 : 0);
            }
            laneMask = 0x8000_0000_8000_0000L;
        }
        return 0;
    }

    static int nextCapacity(int needed) {
        if (needed <= 2) {
            return 2;
        }
        if (needed <= 4) {
            return 4;
        }
        return Math.min(MAX_FANOUT, (needed + 3) & ~3);
    }

    static int spkWordsForCapacity(int cap, int spkWidth) {
        return switch (spkWidth) {
            case SPK_8 -> (cap + 7) >>> 3;
            case SPK_16 -> (cap + 3) >>> 2;
            default -> (cap + 1) >>> 1;
        };
    }

    static int readPackedSpk(long[] s, int spkW, int i) {
        return switch (spkW) {
            case SPK_8 -> (int) ((s[i >>> 3] >>> ((i & 7) << 3)) & 0xFFL);
            case SPK_16 -> (int) ((s[i >>> 2] >>> ((i & 3) << 4)) & 0xFFFFL);
            default -> (int) ((s[i >>> 1] >>> ((i & 1) << 5)) & 0x7FFF_FFFFL);
        };
    }

    static void writePackedSpk(long[] s, int spkW, int i, int val) {
        switch (spkW) {
            case SPK_8 -> {
                int w = i >>> 3;
                int sh = (i & 7) << 3;
                s[w] = (s[w] & ~(0xFFL << sh)) | ((val & 0xFFL) << sh);
            }
            case SPK_16 -> {
                int w = i >>> 2;
                int sh = (i & 3) << 4;
                s[w] = (s[w] & ~(0xFFFFL << sh)) | ((val & 0xFFFFL) << sh);
            }
            default -> {
                int w = i >>> 1;
                int sh = (i & 1) << 5;
                s[w] = (s[w] & ~(0xFFFF_FFFFL << sh)) | ((val & 0x7FFF_FFFFL) << sh);
            }
        }
    }

    static int orAllPackedSpks(long[] s, int spkW, int cnt) {
        return switch (spkW) {
            case SPK_8 -> {
                int words = (cnt + 7) >>> 3;
                long u = 0L;
                for (int w = 0; w < words; w++) {
                    u |= s[w];
                }
                u |= u >>> 32;
                u |= u >>> 16;
                u |= u >>> 8;
                yield (int) (u & 0xFFL);
            }
            case SPK_16 -> {
                int words = (cnt + 3) >>> 2;
                long u = 0L;
                for (int w = 0; w < words; w++) {
                    u |= s[w];
                }
                u |= u >>> 32;
                u |= u >>> 16;
                yield (int) (u & 0xFFFFL);
            }
            default -> {
                int words = (cnt + 1) >>> 1;
                long u = 0L;
                for (int w = 0; w < words; w++) {
                    u |= s[w];
                }
                yield (int) ((u | (u >>> 32)) & 0x7FFF_FFFFL);
            }
        };
    }

    int[] unpackAllSpks() {
        int cnt = count();
        int[] out = new int[cnt];
        switch (spkWidth()) {
            case SPK_8 -> {
                for (int i = 0; i < cnt; i++) {
                    out[i] = (int) ((spks[i >>> 3] >>> ((i & 7) << 3)) & 0xFFL);
                }
            }
            case SPK_16 -> {
                for (int i = 0; i < cnt; i++) {
                    out[i] = (int) ((spks[i >>> 2] >>> ((i & 3) << 4)) & 0xFFFFL);
                }
            }
            default -> {
                for (int i = 0; i < cnt; i++) {
                    out[i] = (int) ((spks[i >>> 1] >>> ((i & 1) << 5)) & 0x7FFF_FFFFL);
                }
            }
        }
        return out;
    }

    static long[] packSpks(int[] rawSpks, int count, int spkWidth) {
        return switch (spkWidth) {
            case SPK_8 -> {
                long[] packed = new long[(count + 7) >>> 3];
                for (int i = 0; i < count; i++) {
                    packed[i >>> 3] |= (rawSpks[i] & 0xFFL) << ((i & 7) << 3);
                }
                yield packed;
            }
            case SPK_16 -> {
                long[] packed = new long[(count + 3) >>> 2];
                for (int i = 0; i < count; i++) {
                    packed[i >>> 2] |= (rawSpks[i] & 0xFFFFL) << ((i & 3) << 4);
                }
                yield packed;
            }
            default -> {
                long[] packed = new long[(count + 1) >>> 1];
                for (int i = 0; i < count; i++) {
                    packed[i >>> 1] |= (rawSpks[i] & 0x7FFF_FFFFL) << ((i & 1) << 5);
                }
                yield packed;
            }
        };
    }

    static int spkWidthForBits(int discBitCount) {
        if (discBitCount <= 8) {
            return SPK_8;
        }
        if (discBitCount <= 16) {
            return SPK_16;
        }
        return SPK_32;
    }

    /**
     * Constructs the optimal node type ({@link SingleMaskNode} if discriminative bits span &le; 8 bytes,
     * else {@link MultiMaskNode}) with the narrowest SWAR SPK width.
     */
    static HotNode create(int[] discBits, int discCount, int[] rawSpks, Object[] entries, int count) {
        int minByte = discBits[0] >>> 3;
        int maxByte = discBits[discCount - 1] >>> 3;

        if (maxByte - minByte < 8 && minByte < (1 << 17)) {
            long wordMask = 0L;
            int baseBit = minByte << 3;
            for (int i = 0; i < discCount; i++) {
                wordMask |= 1L << (63 - (discBits[i] - baseBit));
            }
            int tz = Long.numberOfTrailingZeros(wordMask);
            int lz = Long.numberOfLeadingZeros(wordMask);
            int span = 64 - lz - tz;
            if (span <= 31) {
                // Direct-shift SingleMaskNode: avoids Long.compress entirely on lookup!
                int directMask32 = (int) (wordMask >>> tz);
                int spkW = spkWidthForBits(span);
                int[] directSpks = new int[count];
                for (int i = 0; i < count; i++) {
                    directSpks[i] = Integer.expand(rawSpks[i], directMask32);
                }
                long[] packed = packSpks(directSpks, count, spkW);
                int meta = count | (spkW << 6) | (tz << 8) | DIRECT_SHIFT_BIT | (minByte << 15);
                return new SingleMaskNode(meta, wordMask, packed, entries);
            }
            int spkW = spkWidthForBits(discCount);
            long[] packed = packSpks(rawSpks, count, spkW);
            int meta = count | (spkW << 6) | (minByte << 15);
            return new SingleMaskNode(meta, wordMask, packed, entries);
        }

        int spkW = spkWidthForBits(discCount);
        long[] packed = packSpks(rawSpks, count, spkW);

        // MultiMask: deduplicate byte offsets and build per-byte masks
        int[] tempOff = new int[discCount];
        byte[] tempMask = new byte[discCount];
        int numBytes = 0;
        for (int i = 0; i < discCount; i++) {
            int p = discBits[i];
            int bIdx = p >>> 3;
            int bitInByte = 1 << (7 - (p & 7));
            if (numBytes > 0 && tempOff[numBytes - 1] == bIdx) {
                tempMask[numBytes - 1] |= (byte) bitInByte;
            } else {
                tempOff[numBytes] = bIdx;
                tempMask[numBytes] = (byte) bitInByte;
                numBytes++;
            }
        }
        int[] offsets = Arrays.copyOf(tempOff, numBytes);
        byte[] byteMasks = Arrays.copyOf(tempMask, numBytes);
        long gatherMask = 0L;
        if (numBytes <= 8) {
            // Precompute single 64-bit gather mask (verified by pext_gatherBytes_eq_extractDense)
            for (int i = 0; i < numBytes; i++) {
                gatherMask = (gatherMask << 8) | (byteMasks[i] & 0xFFL);
            }
        }
        int meta = count | (spkW << 6) | (discCount << 8);
        return new MultiMaskNode(meta, gatherMask, packed, entries, offsets, byteMasks);
    }

    /** Creates a 2-slot compound node for a single discriminative bit (zero temp arrays on fast path). */
    static HotNode createTwoEntry(
            int bitPos,
            Object leftKey, Object leftVal,
            Object rightKey, Object rightVal) {
        int baseByte = bitPos >>> 3;
        Object[] entries = {leftKey, leftVal, rightKey, rightVal};
        if (baseByte < (1 << 17)) {
            int wordBit = 63 - (bitPos & 7);
            long wordMask = 1L << wordBit;
            long[] packed = {1L << 8}; // SPK_8: lane 0 = 0, lane 1 = 1
            int meta = 2 | (SPK_8 << 6) | (wordBit << 8) | DIRECT_SHIFT_BIT | (baseByte << 15);
            return new SingleMaskNode(meta, wordMask, packed, entries);
        }
        int[] discBits = {bitPos};
        int[] rawSpks = {0, 1};
        return create(discBits, 1, rawSpks, entries, 2);
    }

    /**
     * Single-mask compound node (all discriminative bits within an 8-byte window).
     * Shallow instance size on 64-bit HotSpot (CompressedOops): 32 bytes (0 padding).
     */
    static final class SingleMaskNode extends HotNode {
        SingleMaskNode(int meta, long mask, long[] spks, Object[] entries) {
            super(meta, mask, spks, entries);
        }

        @Override
        <K> int extractDense(K key, KeyEncoder<K> encoder) {
            long word = encoder.loadBE64(key, meta >>> 15);
            if ((meta & DIRECT_SHIFT_BIT) != 0) {
                return (int) ((word & mask) >>> ((meta >>> 8) & 0x3F));
            }
            return (int) Long.compress(word, mask);
        }

        @Override
        <K> int extractDenseFast(K key, KeyEncoder<K> encoder) {
            long word = encoder.loadBE64Fast(key, meta >>> 15);
            if ((meta & DIRECT_SHIFT_BIT) != 0) {
                return (int) ((word & mask) >>> ((meta >>> 8) & 0x3F));
            }
            return (int) Long.compress(word, mask);
        }

        @Override
        int[] unpackAllSpks() {
            int[] out = super.unpackAllSpks();
            if ((meta & DIRECT_SHIFT_BIT) != 0) {
                int directMask32 = (int) (mask >>> ((meta >>> 8) & 0x3F));
                for (int i = 0; i < out.length; i++) {
                    out[i] = Integer.compress(out[i], directMask32);
                }
            }
            return out;
        }

        @Override
        int discBitCount() {
            return Long.bitCount(mask);
        }

        @Override
        int minDiscBit() {
            return ((meta >>> 15) << 3) + Long.numberOfLeadingZeros(mask);
        }

        @Override
        int[] extractDiscBits() {
            int n = Long.bitCount(mask);
            int[] out = new int[n];
            int baseBit = (meta >>> 15) << 3;
            long m = mask;
            for (int i = 0; i < n; i++) {
                int lz = Long.numberOfLeadingZeros(m);
                out[i] = baseBit + lz;
                m &= ~(1L << (63 - lz));
            }
            return out;
        }

        /**
         * Direct-shift in-place insertion fast path (zero {@code Integer.compress}/{@code Integer.expand},
         * zero {@code int[]} / {@code HotNode} allocations when the node does not split).
         */
        @Override
        <K> Object insertAt(int mBit, K key, Object val, KeyEncoder<K> encoder, boolean fast) {
            if ((meta & DIRECT_SHIFT_BIT) == 0) {
                return super.insertAt(mBit, key, val, encoder, fast);
            }
            int baseByte = meta >>> 15;
            int baseBit = baseByte << 3;
            int minBit = baseBit + Long.numberOfLeadingZeros(mask);
            if (mBit < minBit) {
                boolean bit = fast ? encoder.bitAtFast(key, mBit) : encoder.bitAt(key, mBit);
                if (bit) {
                    return new SplitResult(mBit, null, this, key, val);
                } else {
                    return new SplitResult(mBit, key, val, null, this);
                }
            }

            int dense = fast ? extractDenseFast(key, encoder) : extractDense(key, encoder);
            int childIdx = searchSpk(dense);
            int cnt = meta & 0x3F;
            int spkW = (meta >>> 6) & 3;
            int tz = (meta >>> 8) & 0x3F;
            int relBit = mBit - baseBit;

            int lo, hi;
            if (relBit >= 64 || (63 - relBit) < tz) {
                lo = childIdx;
                hi = childIdx;
            } else {
                int bitPos = (63 - relBit) - tz;
                int prefixMask = (bitPos >= 30) ? 0 : (~((1 << (bitPos + 1)) - 1));
                int targetPrefix = readPackedSpk(spks, spkW, childIdx) & prefixMask;
                lo = childIdx;
                while (lo > 0 && (readPackedSpk(spks, spkW, lo - 1) & prefixMask) == targetPrefix) {
                    lo--;
                }
                hi = childIdx;
                while (hi + 1 < cnt && (readPackedSpk(spks, spkW, hi + 1) & prefixMask) == targetPrefix) {
                    hi++;
                }
            }

            // Case A: Descend into internal child HotNode with zero allocations in this node!
            if (lo == hi && entries[childIdx << 1] == null) {
                HotNode child = (HotNode) entries[(childIdx << 1) + 1];
                Object res = child.insertAt(mBit, key, val, encoder, fast);
                if (res instanceof HotNode updatedChild) {
                    entries[(childIdx << 1) + 1] = updatedChild;
                    return this;
                }
                SplitResult split = (SplitResult) res;
                return integrateSplitDirect(
                        childIdx, split.splitBit,
                        split.leftKey, split.leftVal, split.rightKey, split.rightVal);
            }

            // Case B: Integrate new leaf directly in direct-shift space
            boolean newBit = fast ? encoder.bitAtFast(key, mBit) : encoder.bitAt(key, mBit);
            return integrateNewLeafDirect(lo, hi, mBit, newBit, key, val);
        }

        private Object integrateNewLeafDirect(
                int lo, int hi, int mBit, boolean newBit, Object key, Object val) {
            int baseByte = meta >>> 15;
            int baseBit = baseByte << 3;
            int relBit = mBit - baseBit;
            if (relBit < 0 || relBit >= 64) {
                int[] discBits = extractDiscBits();
                return integrateNewLeaf(discBits, discBits.length, unpackAllSpks(), count(), lo, hi, mBit, newBit, key, val);
            }
            int newWordPos = 63 - relBit;
            long newMask = this.mask | (1L << newWordPos);
            int oldTz = (meta >>> 8) & 0x3F;
            int newTz = Math.min(oldTz, newWordPos);
            int newLz = Long.numberOfLeadingZeros(newMask);
            int newSpan = (63 - newLz) - newTz + 1;
            if (newSpan > 31) {
                int[] discBits = extractDiscBits();
                return integrateNewLeaf(discBits, discBits.length, unpackAllSpks(), count(), lo, hi, mBit, newBit, key, val);
            }

            int cnt = meta & 0x3F;
            int oldSpkW = (meta >>> 6) & 3;
            int shiftLeft = oldTz - newTz;
            int bitPos = newWordPos - newTz;
            int bitMask = 1 << bitPos;
            int prefixMask = (bitPos >= 30) ? 0 : (~((1 << (bitPos + 1)) - 1));
            int sharedPrefix = (readPackedSpk(spks, oldSpkW, lo) << shiftLeft) & prefixMask;
            int reqSpkW = spkWidthForBits(newSpan);

            if (cnt < MAX_FANOUT) {
                int newCnt = cnt + 1;
                Object[] ent = this.entries;
                if (ent.length < (newCnt << 1)) {
                    ent = Arrays.copyOf(ent, nextCapacity(newCnt) << 1);
                    this.entries = ent;
                }

                if (shiftLeft == 0 && reqSpkW <= oldSpkW) {
                    long[] s = this.spks;
                    int reqWords = spkWordsForCapacity(newCnt, oldSpkW);
                    if (s.length < reqWords) {
                        s = Arrays.copyOf(s, spkWordsForCapacity(nextCapacity(newCnt), oldSpkW));
                        this.spks = s;
                    }
                    if (newBit) {
                        int insertPos = hi + 1;
                        int tail = cnt - insertPos;
                        if (tail > 0) {
                            System.arraycopy(ent, insertPos << 1, ent, (insertPos + 1) << 1, tail << 1);
                            for (int i = cnt - 1; i >= insertPos; i--) {
                                writePackedSpk(s, oldSpkW, i + 1, readPackedSpk(s, oldSpkW, i));
                            }
                        }
                        ent[insertPos << 1] = key;
                        ent[(insertPos << 1) + 1] = val;
                        writePackedSpk(s, oldSpkW, insertPos, sharedPrefix | bitMask);
                    } else {
                        System.arraycopy(ent, lo << 1, ent, (lo + 1) << 1, (cnt - lo) << 1);
                        for (int i = cnt - 1; i > hi; i--) {
                            writePackedSpk(s, oldSpkW, i + 1, readPackedSpk(s, oldSpkW, i));
                        }
                        for (int i = hi; i >= lo; i--) {
                            writePackedSpk(s, oldSpkW, i + 1, readPackedSpk(s, oldSpkW, i) | bitMask);
                        }
                        ent[lo << 1] = key;
                        ent[(lo << 1) + 1] = val;
                        writePackedSpk(s, oldSpkW, lo, sharedPrefix);
                    }
                    this.mask = newMask;
                    this.meta = (meta & ~0x3F) | newCnt;
                    return this;
                }

                // Widen SPK width or shift left in place (zero Integer.compress / Integer.expand!)
                int newSpkW = reqSpkW;
                long[] oldS = this.spks;
                long[] ns = new long[spkWordsForCapacity(nextCapacity(newCnt), newSpkW)];
                if (newBit) {
                    int insertPos = hi + 1;
                    int tail = cnt - insertPos;
                    if (tail > 0) {
                        System.arraycopy(ent, insertPos << 1, ent, (insertPos + 1) << 1, tail << 1);
                    }
                    for (int i = 0; i < insertPos; i++) {
                        writePackedSpk(ns, newSpkW, i, readPackedSpk(oldS, oldSpkW, i) << shiftLeft);
                    }
                    writePackedSpk(ns, newSpkW, insertPos, sharedPrefix | bitMask);
                    for (int i = insertPos; i < cnt; i++) {
                        writePackedSpk(ns, newSpkW, i + 1, readPackedSpk(oldS, oldSpkW, i) << shiftLeft);
                    }
                    ent[insertPos << 1] = key;
                    ent[(insertPos << 1) + 1] = val;
                } else {
                    System.arraycopy(ent, lo << 1, ent, (lo + 1) << 1, (cnt - lo) << 1);
                    for (int i = 0; i < lo; i++) {
                        writePackedSpk(ns, newSpkW, i, readPackedSpk(oldS, oldSpkW, i) << shiftLeft);
                    }
                    writePackedSpk(ns, newSpkW, lo, sharedPrefix);
                    for (int i = lo; i <= hi; i++) {
                        writePackedSpk(ns, newSpkW, i + 1, (readPackedSpk(oldS, oldSpkW, i) << shiftLeft) | bitMask);
                    }
                    for (int i = hi + 1; i < cnt; i++) {
                        writePackedSpk(ns, newSpkW, i + 1, readPackedSpk(oldS, oldSpkW, i) << shiftLeft);
                    }
                    ent[lo << 1] = key;
                    ent[(lo << 1) + 1] = val;
                }
                this.mask = newMask;
                this.spks = ns;
                this.meta = newCnt | (newSpkW << 6) | (newTz << 8) | DIRECT_SHIFT_BIT | (baseByte << 15);
                return this;
            }

            // cnt == MAX_FANOUT -> Direct-shift split (zero Integer.compress / Integer.expand!)
            int newCnt = cnt + 1;
            int[] allSpks = new int[newCnt];
            Object[] allEntries = new Object[newCnt << 1];
            if (newBit) {
                int insertPos = hi + 1;
                for (int i = 0; i < insertPos; i++) {
                    allSpks[i] = readPackedSpk(spks, oldSpkW, i) << shiftLeft;
                }
                System.arraycopy(entries, 0, allEntries, 0, insertPos << 1);
                allSpks[insertPos] = sharedPrefix | bitMask;
                allEntries[insertPos << 1] = key;
                allEntries[(insertPos << 1) + 1] = val;
                int tail = cnt - insertPos;
                for (int i = insertPos; i < cnt; i++) {
                    allSpks[i + 1] = readPackedSpk(spks, oldSpkW, i) << shiftLeft;
                }
                if (tail > 0) {
                    System.arraycopy(entries, insertPos << 1, allEntries, (insertPos + 1) << 1, tail << 1);
                }
            } else {
                for (int i = 0; i < lo; i++) {
                    allSpks[i] = readPackedSpk(spks, oldSpkW, i) << shiftLeft;
                }
                System.arraycopy(entries, 0, allEntries, 0, lo << 1);
                allSpks[lo] = sharedPrefix;
                allEntries[lo << 1] = key;
                allEntries[(lo << 1) + 1] = val;
                for (int i = lo; i <= hi; i++) {
                    allSpks[i + 1] = (readPackedSpk(spks, oldSpkW, i) << shiftLeft) | bitMask;
                }
                System.arraycopy(entries, lo << 1, allEntries, (lo + 1) << 1, (hi - lo + 1) << 1);
                int tail = cnt - (hi + 1);
                for (int i = hi + 1; i < cnt; i++) {
                    allSpks[i + 1] = readPackedSpk(spks, oldSpkW, i) << shiftLeft;
                }
                if (tail > 0) {
                    System.arraycopy(entries, (hi + 1) << 1, allEntries, (hi + 2) << 1, tail << 1);
                }
            }
            return finishDirectSplit(baseByte, newMask, newTz, allSpks, allEntries, newCnt);
        }

        private Object integrateSplitDirect(
                int slotIdx, int splitBit,
                Object leftKey, Object leftVal, Object rightKey, Object rightVal) {
            int baseByte = meta >>> 15;
            int baseBit = baseByte << 3;
            int relBit = splitBit - baseBit;
            if (relBit < 0 || relBit >= 64) {
                int[] discBits = extractDiscBits();
                return integrateSplitAtSlot(
                        discBits, discBits.length, unpackAllSpks(), count(), slotIdx,
                        splitBit, leftKey, leftVal, rightKey, rightVal);
            }
            int newWordPos = 63 - relBit;
            long newMask = this.mask | (1L << newWordPos);
            int oldTz = (meta >>> 8) & 0x3F;
            int newTz = Math.min(oldTz, newWordPos);
            int newLz = Long.numberOfLeadingZeros(newMask);
            int newSpan = (63 - newLz) - newTz + 1;
            if (newSpan > 31) {
                int[] discBits = extractDiscBits();
                return integrateSplitAtSlot(
                        discBits, discBits.length, unpackAllSpks(), count(), slotIdx,
                        splitBit, leftKey, leftVal, rightKey, rightVal);
            }

            int cnt = meta & 0x3F;
            int oldSpkW = (meta >>> 6) & 3;
            int shiftLeft = oldTz - newTz;
            int bitPos = newWordPos - newTz;
            int bitMask = 1 << bitPos;
            int baseSpk = readPackedSpk(spks, oldSpkW, slotIdx) << shiftLeft;
            int reqSpkW = spkWidthForBits(newSpan);

            if (cnt < MAX_FANOUT) {
                int newCnt = cnt + 1;
                Object[] ent = this.entries;
                if (ent.length < (newCnt << 1)) {
                    ent = Arrays.copyOf(ent, nextCapacity(newCnt) << 1);
                    this.entries = ent;
                }
                int tail = cnt - slotIdx - 1;
                if (tail > 0) {
                    System.arraycopy(ent, (slotIdx + 1) << 1, ent, (slotIdx + 2) << 1, tail << 1);
                }
                ent[slotIdx << 1] = leftKey;
                ent[(slotIdx << 1) + 1] = leftVal;
                ent[(slotIdx + 1) << 1] = rightKey;
                ent[((slotIdx + 1) << 1) + 1] = rightVal;

                if (shiftLeft == 0 && reqSpkW <= oldSpkW) {
                    long[] s = this.spks;
                    int reqWords = spkWordsForCapacity(newCnt, oldSpkW);
                    if (s.length < reqWords) {
                        s = Arrays.copyOf(s, spkWordsForCapacity(nextCapacity(newCnt), oldSpkW));
                        this.spks = s;
                    }
                    for (int i = cnt - 1; i > slotIdx; i--) {
                        writePackedSpk(s, oldSpkW, i + 1, readPackedSpk(s, oldSpkW, i));
                    }
                    writePackedSpk(s, oldSpkW, slotIdx, baseSpk);
                    writePackedSpk(s, oldSpkW, slotIdx + 1, baseSpk | bitMask);
                    this.mask = newMask;
                    this.meta = (meta & ~0x3F) | newCnt;
                    return this;
                }

                int newSpkW = reqSpkW;
                long[] oldS = this.spks;
                long[] ns = new long[spkWordsForCapacity(nextCapacity(newCnt), newSpkW)];
                for (int i = 0; i < slotIdx; i++) {
                    writePackedSpk(ns, newSpkW, i, readPackedSpk(oldS, oldSpkW, i) << shiftLeft);
                }
                writePackedSpk(ns, newSpkW, slotIdx, baseSpk);
                writePackedSpk(ns, newSpkW, slotIdx + 1, baseSpk | bitMask);
                for (int i = slotIdx + 1; i < cnt; i++) {
                    writePackedSpk(ns, newSpkW, i + 1, readPackedSpk(oldS, oldSpkW, i) << shiftLeft);
                }
                this.mask = newMask;
                this.spks = ns;
                this.meta = newCnt | (newSpkW << 6) | (newTz << 8) | DIRECT_SHIFT_BIT | (baseByte << 15);
                return this;
            }

            int newCnt = cnt + 1;
            int[] allSpks = new int[newCnt];
            Object[] allEntries = new Object[newCnt << 1];
            for (int i = 0; i < slotIdx; i++) {
                allSpks[i] = readPackedSpk(spks, oldSpkW, i) << shiftLeft;
            }
            System.arraycopy(entries, 0, allEntries, 0, slotIdx << 1);
            allSpks[slotIdx] = baseSpk;
            allEntries[slotIdx << 1] = leftKey;
            allEntries[(slotIdx << 1) + 1] = leftVal;
            allSpks[slotIdx + 1] = baseSpk | bitMask;
            allEntries[(slotIdx + 1) << 1] = rightKey;
            allEntries[((slotIdx + 1) << 1) + 1] = rightVal;
            int tail = cnt - slotIdx - 1;
            for (int i = slotIdx + 1; i < cnt; i++) {
                allSpks[i + 1] = readPackedSpk(spks, oldSpkW, i) << shiftLeft;
            }
            if (tail > 0) {
                System.arraycopy(entries, (slotIdx + 1) << 1, allEntries, (slotIdx + 2) << 1, tail << 1);
            }
            return finishDirectSplit(baseByte, newMask, newTz, allSpks, allEntries, newCnt);
        }

        private static SplitResult finishDirectSplit(
                int baseByte, long fullMask, int tz,
                int[] allSpks, Object[] allEntries, int cnt) {
            int rootLz = Long.numberOfLeadingZeros(fullMask);
            int rootBit = (baseByte << 3) + rootLz;
            int msbPos = (63 - rootLz) - tz;
            int msb = 1 << msbPos;
            int lowMask = msb - 1;

            int leftCnt = 0;
            while (leftCnt < cnt && (allSpks[leftCnt] & msb) == 0) {
                leftCnt++;
            }
            int rightCnt = cnt - leftCnt;

            Object leftKey, leftVal;
            if (leftCnt == 1) {
                leftKey = allEntries[0];
                leftVal = allEntries[1];
            } else {
                HotNode leftNode = buildDirectHalf(baseByte, tz, allSpks, allEntries, 0, leftCnt, lowMask);
                leftKey = null;
                leftVal = leftNode;
            }

            Object rightKey, rightVal;
            if (rightCnt == 1) {
                rightKey = allEntries[leftCnt << 1];
                rightVal = allEntries[(leftCnt << 1) + 1];
            } else {
                HotNode rightNode = buildDirectHalf(baseByte, tz, allSpks, allEntries, leftCnt, rightCnt, lowMask);
                rightKey = null;
                rightVal = rightNode;
            }

            return new SplitResult(rootBit, leftKey, leftVal, rightKey, rightVal);
        }

        private static HotNode buildDirectHalf(
                int baseByte, int tz, int[] allSpks, Object[] allEntries,
                int offset, int halfCnt, int lowMask) {
            int usedMask = 0;
            for (int i = 0; i < halfCnt; i++) {
                usedMask |= (allSpks[offset + i] & lowMask);
            }
            long halfMask = Integer.toUnsignedLong(usedMask) << tz;
            int halfLz = Long.numberOfLeadingZeros(halfMask);
            int deltaBytes = halfLz >>> 3;
            int normBaseByte = baseByte + deltaBytes;
            long normMask = halfMask << (deltaBytes << 3);
            int shiftRight = Integer.numberOfTrailingZeros(usedMask);
            int normTz = Long.numberOfTrailingZeros(normMask);
            int normSpan = 64 - Long.numberOfLeadingZeros(normMask) - normTz;
            int halfSpkW = spkWidthForBits(normSpan);
            int cap = nextCapacity(halfCnt);

            long[] packed = new long[spkWordsForCapacity(cap, halfSpkW)];
            for (int i = 0; i < halfCnt; i++) {
                writePackedSpk(packed, halfSpkW, i, (allSpks[offset + i] & lowMask) >>> shiftRight);
            }
            Object[] halfEntries = new Object[cap << 1];
            System.arraycopy(allEntries, offset << 1, halfEntries, 0, halfCnt << 1);

            if (normBaseByte < (1 << 17)) {
                int halfMeta = halfCnt | (halfSpkW << 6) | (normTz << 8) | DIRECT_SHIFT_BIT | (normBaseByte << 15);
                return new SingleMaskNode(halfMeta, normMask, packed, halfEntries);
            }
            // Extreme byte offset >= 128 KB fallback
            int[] discBits = new int[Long.bitCount(normMask)];
            int baseBit = normBaseByte << 3;
            long m = normMask;
            for (int i = 0; i < discBits.length; i++) {
                int lz = Long.numberOfLeadingZeros(m);
                discBits[i] = baseBit + lz;
                m &= ~(1L << (63 - lz));
            }
            int directMask32 = usedMask >>> shiftRight;
            int[] denseSpks = new int[halfCnt];
            for (int i = 0; i < halfCnt; i++) {
                denseSpks[i] = Integer.compress((allSpks[offset + i] & lowMask) >>> shiftRight, directMask32);
            }
            return create(discBits, discBits.length, denseSpks, halfEntries, halfCnt);
        }

        /**
         * Direct-shift in-place slot removal (zero heap allocation when {@code cnt > 2} and no sibling merge!).
         */
        @Override
        Object removeSlot(int idx) {
            int cnt = meta & 0x3F;
            if (cnt == 2 || (meta & DIRECT_SHIFT_BIT) == 0) {
                return super.removeSlot(idx);
            }
            int spkW = (meta >>> 6) & 3;
            int tz = (meta >>> 8) & 0x3F;
            int spkIdx = readPackedSpk(spks, spkW, idx);
            int bL = (idx > 0)
                    ? (31 - Integer.numberOfLeadingZeros(readPackedSpk(spks, spkW, idx - 1) ^ spkIdx))
                    : 32;
            int bR = (idx + 1 < cnt)
                    ? (31 - Integer.numberOfLeadingZeros(spkIdx ^ readPackedSpk(spks, spkW, idx + 1)))
                    : 32;
            int parentBitPos = Math.min(bL, bR);

            if (bR < bL) {
                int prefixAboveMask = (parentBitPos >= 30) ? 0 : (~((1 << (parentBitPos + 1)) - 1));
                int siblingPrefix = spkIdx & prefixAboveMask;
                int clearBit = ~(1 << parentBitPos);
                for (int j = idx + 1; j < cnt; j++) {
                    int sj = readPackedSpk(spks, spkW, j);
                    if ((sj & prefixAboveMask) != siblingPrefix) {
                        break;
                    }
                    writePackedSpk(spks, spkW, j, sj & clearBit);
                }
            }

            int newCnt = cnt - 1;
            for (int j = idx + 1; j < cnt; j++) {
                writePackedSpk(spks, spkW, j - 1, readPackedSpk(spks, spkW, j));
            }
            writePackedSpk(spks, spkW, newCnt, 0);

            int tail = newCnt - idx;
            if (tail > 0) {
                System.arraycopy(entries, (idx + 1) << 1, entries, idx << 1, tail << 1);
            }
            entries[newCnt << 1] = null;
            entries[(newCnt << 1) + 1] = null;

            int usedDirectMask = orAllPackedSpks(spks, spkW, newCnt);
            this.mask = Integer.toUnsignedLong(usedDirectMask) << tz;
            this.meta = (meta & ~0x3F) | newCnt;

            if (newCnt <= (entries.length >>> 3) && entries.length > 16) {
                int newCap = nextCapacity(newCnt);
                this.entries = Arrays.copyOf(entries, newCap << 1);
                int newWords = spkWordsForCapacity(newCap, spkW);
                if (spks.length > newWords) {
                    this.spks = Arrays.copyOf(spks, newWords);
                }
            }
            return tryMergeChildCompounds();
        }
    }

    /**
     * Multi-mask compound node (discriminative bits span &gt; 8 bytes).
     * Uses single-{@code Long.compress} Byte-Gather when &le; 8 distinct bytes are touched,
     * falling back to per-byte {@code Integer.compress} for 9..31 bytes.
     */
    static final class MultiMaskNode extends HotNode {
        final int[] byteOffsets;
        final byte[] byteMasks;

        MultiMaskNode(
                int meta,
                long gatherMask,
                long[] spks,
                Object[] entries,
                int[] byteOffsets,
                byte[] byteMasks) {
            super(meta, gatherMask, spks, entries);
            this.byteOffsets = byteOffsets;
            this.byteMasks = byteMasks;
        }

        @Override
        <K> int extractDense(K key, KeyEncoder<K> encoder) {
            int nBytes = byteOffsets.length;
            if (nBytes <= 8) {
                long gathered = encoder.gatherBytes64(key, byteOffsets, nBytes);
                return (int) Long.compress(gathered, mask);
            }
            int dense = 0;
            for (int i = 0; i < nBytes; i++) {
                int bm = byteMasks[i] & 0xFF;
                int b = encoder.byteAt(key, byteOffsets[i]);
                dense = (dense << Integer.bitCount(bm)) | Integer.compress(b, bm);
            }
            return dense;
        }

        @Override
        <K> int extractDenseFast(K key, KeyEncoder<K> encoder) {
            int nBytes = byteOffsets.length;
            if (nBytes <= 8) {
                long gathered = encoder.gatherBytes64Fast(key, byteOffsets, nBytes);
                return (int) Long.compress(gathered, mask);
            }
            int dense = 0;
            for (int i = 0; i < nBytes; i++) {
                int bm = byteMasks[i] & 0xFF;
                int b = encoder.byteAtFast(key, byteOffsets[i]);
                dense = (dense << Integer.bitCount(bm)) | Integer.compress(b, bm);
            }
            return dense;
        }

        @Override
        int discBitCount() {
            return meta >>> 8;
        }

        @Override
        int minDiscBit() {
            int firstByte = byteOffsets[0];
            int bm = byteMasks[0] & 0xFF;
            return (firstByte << 3) + (Integer.numberOfLeadingZeros(bm) - 24);
        }

        @Override
        int[] extractDiscBits() {
            int n = meta >>> 8;
            int[] out = new int[n];
            int pos = 0;
            for (int i = 0; i < byteOffsets.length; i++) {
                int baseBit = byteOffsets[i] << 3;
                int bm = byteMasks[i] & 0xFF;
                for (int b = 7; b >= 0; b--) {
                    if (((bm >>> b) & 1) != 0) {
                        out[pos++] = baseBit + (7 - b);
                    }
                }
            }
            return out;
        }
    }

    /* ============================================================================
     * SPK-Direct Mutation Algorithms (verified in HOT/SpkDirect.lean & HOT/Tree.lean)
     * ============================================================================ */

    /** Split result returned upward when a node overflows {@link #MAX_FANOUT} or {@code mBit < minDiscBit}. */
    static final class SplitResult {
        final int splitBit;
        final Object leftKey;
        final Object leftVal;
        final Object rightKey;
        final Object rightVal;

        SplitResult(int splitBit, Object leftKey, Object leftVal, Object rightKey, Object rightVal) {
            this.splitBit = splitBit;
            this.leftKey = leftKey;
            this.leftVal = leftVal;
            this.rightKey = rightKey;
            this.rightVal = rightVal;
        }
    }

    /**
     * Inserts a new entry {@code (key, val)} at known mismatch bit {@code mBit}.
     * Returns either an updated {@link HotNode} (absorbed) or a {@link SplitResult} to integrate into parent.
     */
    <K> Object insertAt(int mBit, K key, Object val, KeyEncoder<K> encoder, boolean fast) {
        int minBit = minDiscBit();
        if (mBit < minBit) {
            // Mismatch bit is strictly above this entire compound node
            boolean bit = fast ? encoder.bitAtFast(key, mBit) : encoder.bitAt(key, mBit);
            if (bit) {
                return new SplitResult(mBit, null, this, key, val);
            } else {
                return new SplitResult(mBit, key, val, null, this);
            }
        }

        int dense = fast ? extractDenseFast(key, encoder) : extractDense(key, encoder);
        int childIdx = searchSpk(dense);

        int[] discBits = extractDiscBits();
        int m = discBits.length;
        int cnt = count();
        int[] rawSpks = unpackAllSpks();

        // Count how many discriminative bits in this node are strictly < mBit
        int prefixBits = 0;
        while (prefixBits < m && discBits[prefixBits] < mBit) {
            prefixBits++;
        }
        int prefixMask = (prefixBits == 0) ? 0 : (((1 << prefixBits) - 1) << (m - prefixBits));
        int targetPrefix = rawSpks[childIdx] & prefixMask;

        // Find contiguous affected subtrie range [lo, hi] sharing targetPrefix above mBit
        int lo = childIdx;
        while (lo > 0 && (rawSpks[lo - 1] & prefixMask) == targetPrefix) {
            lo--;
        }
        int hi = childIdx;
        while (hi + 1 < cnt && (rawSpks[hi + 1] & prefixMask) == targetPrefix) {
            hi++;
        }

        // Case A: Single internal child slot — descend into child HotNode
        if (lo == hi && entries[childIdx << 1] == null) {
            HotNode child = (HotNode) entries[(childIdx << 1) + 1];
            Object res = child.insertAt(mBit, key, val, encoder, fast);
            if (res instanceof HotNode updatedChild) {
                entries[(childIdx << 1) + 1] = updatedChild;
                return this;
            }
            SplitResult split = (SplitResult) res;
            return integrateSplitAtSlot(
                    discBits, m, rawSpks, cnt, childIdx,
                    split.splitBit, split.leftKey, split.leftVal, split.rightKey, split.rightVal);
        }

        // Case B: Split affected range [lo, hi] inside this compound node at mBit
        boolean newBit = fast ? encoder.bitAtFast(key, mBit) : encoder.bitAt(key, mBit);
        return integrateNewLeaf(discBits, m, rawSpks, cnt, lo, hi, mBit, newBit, key, val);
    }

    /**
     * Replaces a single slot {@code slotIdx} with two slots {@code (leftKey/Val, rightKey/Val)}
     * separated by {@code splitBit}, splitting this node via {@code spkDirectSplit} if {@code cnt + 1 > MAX_FANOUT}.
     */
    Object integrateSplitAtSlot(
            int[] discBits, int m, int[] rawSpks, int cnt, int slotIdx,
            int splitBit, Object leftKey, Object leftVal, Object rightKey, Object rightVal) {
        int bitIdx = findBitIndex(discBits, m, splitBit);
        int newM;
        int[] newDiscBits;
        int bitPos;
        int[] expandedSpks;

        if (bitIdx >= 0) {
            // splitBit already exists in a sibling branch — reuse bitPos without widening!
            newM = m;
            newDiscBits = discBits;
            bitPos = m - 1 - bitIdx;
            expandedSpks = rawSpks;
        } else {
            int insIdx = -(bitIdx + 1);
            newM = m + 1;
            newDiscBits = insertInt(discBits, m, insIdx, splitBit);
            bitPos = newM - 1 - insIdx;
            int allBits = (newM == 32) ? -1 : ((1 << newM) - 1);
            int keepMask = allBits ^ (1 << bitPos);
            expandedSpks = new int[cnt];
            for (int i = 0; i < cnt; i++) {
                expandedSpks[i] = Integer.expand(rawSpks[i], keepMask);
            }
        }

        int newCnt = cnt + 1;
        int[] newSpks = new int[newCnt];
        Object[] newEntries = new Object[newCnt << 1];

        // Entries before slotIdx
        System.arraycopy(expandedSpks, 0, newSpks, 0, slotIdx);
        System.arraycopy(entries, 0, newEntries, 0, slotIdx << 1);

        // Two replacement slots at slotIdx and slotIdx + 1
        int baseSpk = expandedSpks[slotIdx];
        newSpks[slotIdx] = baseSpk;
        newEntries[slotIdx << 1] = leftKey;
        newEntries[(slotIdx << 1) + 1] = leftVal;

        newSpks[slotIdx + 1] = baseSpk | (1 << bitPos);
        newEntries[(slotIdx + 1) << 1] = rightKey;
        newEntries[((slotIdx + 1) << 1) + 1] = rightVal;

        // Entries after slotIdx
        int tail = cnt - slotIdx - 1;
        if (tail > 0) {
            System.arraycopy(expandedSpks, slotIdx + 1, newSpks, slotIdx + 2, tail);
            System.arraycopy(entries, (slotIdx + 1) << 1, newEntries, (slotIdx + 2) << 1, tail << 1);
        }

        return finishOrSplit(newDiscBits, newM, newSpks, newEntries, newCnt);
    }

    /**
     * Integrates a new leaf {@code (key, val)} against affected subtrie range {@code [lo, hi]} at {@code mBit}.
     */
    Object integrateNewLeaf(
            int[] discBits, int m, int[] rawSpks, int cnt,
            int lo, int hi, int mBit, boolean newBit, Object key, Object val) {
        int bitIdx = findBitIndex(discBits, m, mBit);
        int newM;
        int[] newDiscBits;
        int insIdx;
        int bitPos;
        int[] expandedSpks;

        if (bitIdx >= 0) {
            newM = m;
            newDiscBits = discBits;
            insIdx = bitIdx;
            bitPos = m - 1 - bitIdx;
            expandedSpks = rawSpks;
        } else {
            insIdx = -(bitIdx + 1);
            newM = m + 1;
            newDiscBits = insertInt(discBits, m, insIdx, mBit);
            bitPos = newM - 1 - insIdx;
            int allBits = (newM == 32) ? -1 : ((1 << newM) - 1);
            int keepMask = allBits ^ (1 << bitPos);
            expandedSpks = new int[cnt];
            for (int i = 0; i < cnt; i++) {
                expandedSpks[i] = Integer.expand(rawSpks[i], keepMask);
            }
        }

        int newPrefixMask = (insIdx == 0)
                ? 0
                : (((insIdx == 32) ? -1 : ((1 << insIdx) - 1)) << (newM - insIdx));
        int sharedPrefix = expandedSpks[lo] & newPrefixMask;
        int newCnt = cnt + 1;
        int[] newSpks = new int[newCnt];
        Object[] newEntries = new Object[newCnt << 1];

        if (newBit) {
            // New leaf goes right AFTER hi with bitPos = 1; [lo..hi] keep bitPos = 0
            int insertPos = hi + 1;
            System.arraycopy(expandedSpks, 0, newSpks, 0, insertPos);
            System.arraycopy(entries, 0, newEntries, 0, insertPos << 1);

            newSpks[insertPos] = sharedPrefix | (1 << bitPos);
            newEntries[insertPos << 1] = key;
            newEntries[(insertPos << 1) + 1] = val;

            int tail = cnt - insertPos;
            if (tail > 0) {
                System.arraycopy(expandedSpks, insertPos, newSpks, insertPos + 1, tail);
                System.arraycopy(entries, insertPos << 1, newEntries, (insertPos + 1) << 1, tail << 1);
            }
        } else {
            // New leaf goes right BEFORE lo with bitPos = 0; [lo..hi] all get bitPos = 1
            System.arraycopy(expandedSpks, 0, newSpks, 0, lo);
            System.arraycopy(entries, 0, newEntries, 0, lo << 1);

            newSpks[lo] = sharedPrefix;
            newEntries[lo << 1] = key;
            newEntries[(lo << 1) + 1] = val;

            int bitMask = 1 << bitPos;
            for (int i = lo; i <= hi; i++) {
                newSpks[i + 1] = expandedSpks[i] | bitMask;
            }
            System.arraycopy(entries, lo << 1, newEntries, (lo + 1) << 1, (hi - lo + 1) << 1);

            int tail = cnt - (hi + 1);
            if (tail > 0) {
                System.arraycopy(expandedSpks, hi + 1, newSpks, hi + 2, tail);
                System.arraycopy(entries, (hi + 1) << 1, newEntries, (hi + 2) << 1, tail << 1);
            }
        }

        return finishOrSplit(newDiscBits, newM, newSpks, newEntries, newCnt);
    }

    /**
     * Either builds a single {@link HotNode} (if {@code newCnt <= MAX_FANOUT}) or executes
     * the formally verified {@code spkDirectSplit} (MSB partition + {@code orSpks} + {@code Integer.compress}).
     */
    private static Object finishOrSplit(int[] discBits, int m, int[] spks, Object[] entries, int cnt) {
        if (cnt <= MAX_FANOUT) {
            return create(discBits, m, spks, entries, cnt);
        }

        // Verified SPK-Direct Split (HOT/SpkDirect.lean: spkDirectSplit_correct)
        int msb = 1 << (m - 1);
        int lowMask = msb - 1;
        int rootBit = discBits[0];

        int leftCnt = 0;
        while (leftCnt < cnt && (spks[leftCnt] & msb) == 0) {
            leftCnt++;
        }
        int rightCnt = cnt - leftCnt;

        Object leftKey, leftVal;
        if (leftCnt == 1) {
            leftKey = entries[0];
            leftVal = entries[1];
        } else {
            HotNode leftNode = buildHalfFromPartition(discBits, m, spks, entries, 0, leftCnt, lowMask);
            leftKey = null;
            leftVal = leftNode;
        }

        Object rightKey, rightVal;
        if (rightCnt == 1) {
            rightKey = entries[leftCnt << 1];
            rightVal = entries[(leftCnt << 1) + 1];
        } else {
            HotNode rightNode = buildHalfFromPartition(discBits, m, spks, entries, leftCnt, rightCnt, lowMask);
            rightKey = null;
            rightVal = rightNode;
        }

        return new SplitResult(rootBit, leftKey, leftVal, rightKey, rightVal);
    }

    private static HotNode buildHalfFromPartition(
            int[] discBits, int m, int[] spks, Object[] entries,
            int offset, int halfCnt, int lowMask) {
        int usedMask = 0;
        for (int i = 0; i < halfCnt; i++) {
            usedMask |= (spks[offset + i] & lowMask);
        }
        int newM = Integer.bitCount(usedMask);
        int[] newDisc = filterDiscBits(discBits, m, usedMask, newM);
        int[] newSpks = new int[halfCnt];
        for (int i = 0; i < halfCnt; i++) {
            newSpks[i] = Integer.compress(spks[offset + i] & lowMask, usedMask);
        }
        Object[] newEntries = new Object[halfCnt << 1];
        System.arraycopy(entries, offset << 1, newEntries, 0, halfCnt << 1);
        return create(newDisc, newM, newSpks, newEntries, halfCnt);
    }

    /**
     * Height-optimal root absorption (verified as {@code combineRootSplit} in {@code HOT/Tree.lean}):
     * absorbs a root {@link SplitResult} directly into a child compound node if it has {@code < MAX_FANOUT}
     * entries and {@code splitBit < child.minDiscBit()}.
     */
    static HotNode combineRootSplit(SplitResult split) {
        if (split.leftKey != null && split.rightKey == null) {
            HotNode rb = (HotNode) split.rightVal;
            if (rb.count() < MAX_FANOUT && split.splitBit < rb.minDiscBit()) {
                return absorbAtRoot(split.splitBit, true, split.leftKey, split.leftVal, rb);
            }
        } else if (split.leftKey == null && split.rightKey != null) {
            HotNode lb = (HotNode) split.leftVal;
            if (lb.count() < MAX_FANOUT && split.splitBit < lb.minDiscBit()) {
                return absorbAtRoot(split.splitBit, false, split.rightKey, split.rightVal, lb);
            }
        }
        return createTwoEntry(split.splitBit, split.leftKey, split.leftVal, split.rightKey, split.rightVal);
    }

    private static HotNode absorbAtRoot(
            int newRootBit, boolean leafOnLeft, Object leafKey, Object leafVal, HotNode existing) {
        int[] oldDisc = existing.extractDiscBits();
        int m = oldDisc.length;
        int cnt = existing.count();
        int[] oldSpks = existing.unpackAllSpks();

        int newM = m + 1;
        int[] newDisc = new int[newM];
        newDisc[0] = newRootBit;
        System.arraycopy(oldDisc, 0, newDisc, 1, m);

        int msb = 1 << m;
        int newCnt = cnt + 1;
        int[] newSpks = new int[newCnt];
        Object[] newEntries = new Object[newCnt << 1];

        if (leafOnLeft) {
            newSpks[0] = 0;
            newEntries[0] = leafKey;
            newEntries[1] = leafVal;
            for (int i = 0; i < cnt; i++) {
                newSpks[i + 1] = oldSpks[i] | msb;
            }
            System.arraycopy(existing.entries, 0, newEntries, 2, cnt << 1);
        } else {
            System.arraycopy(oldSpks, 0, newSpks, 0, cnt);
            System.arraycopy(existing.entries, 0, newEntries, 0, cnt << 1);
            newSpks[cnt] = msb;
            newEntries[cnt << 1] = leafKey;
            newEntries[(cnt << 1) + 1] = leafVal;
        }
        return create(newDisc, newM, newSpks, newEntries, newCnt);
    }

    /**
     * Deletes {@code key} from this node, recording the removed value in {@code map.removedTmp} if found.
     */
    <K> Object delete(K key, KeyEncoder<K> encoder, HotMap<?, ?> map, boolean fast) {
        int dense = fast ? extractDenseFast(key, encoder) : extractDense(key, encoder);
        int idx = searchSpk(dense);
        Object slotKey = entries[idx << 1];
        if (slotKey != null) {
            if (!slotKey.equals(key)) {
                return this;
            }
            map.removedTmp = entries[(idx << 1) + 1];
            return removeSlot(idx);
        }
        HotNode child = (HotNode) entries[(idx << 1) + 1];
        Object res = child.delete(key, encoder, map, fast);
        if (map.removedTmp == HotMap.NOT_FOUND) {
            return this;
        }
        if (res instanceof CollapsedLeaf leaf) {
            entries[idx << 1] = leaf.key;
            entries[(idx << 1) + 1] = leaf.val;
            return tryMergeChildCompounds();
        }
        HotNode updatedChild = (HotNode) res;
        entries[(idx << 1) + 1] = updatedChild;
        return tryMergeChildCompounds();
    }

    static final class CollapsedLeaf {
        final Object key;
        final Object val;

        CollapsedLeaf(Object key, Object val) {
            this.key = key;
            this.val = val;
        }
    }

    /**
     * Removes slot {@code idx} directly from SPKs (collapsing its parent BiNode branch),
     * shrinks unused discriminative bits via {@code Integer.compress}, and triggers sibling merge.
     */
    Object removeSlot(int idx) {
        int cnt = count();
        if (cnt == 2) {
            int other = 1 - idx;
            Object otherKey = entries[other << 1];
            Object otherVal = entries[(other << 1) + 1];
            return (otherKey == null) ? otherVal : new CollapsedLeaf(otherKey, otherVal);
        }

        int[] discBits = extractDiscBits();
        int m = discBits.length;
        int[] rawSpks = unpackAllSpks();

        // Find deeper LCA bit between left neighbor (idx - 1) and right neighbor (idx + 1)
        int bL = (idx > 0) ? (31 - Integer.numberOfLeadingZeros(rawSpks[idx - 1] ^ rawSpks[idx])) : 32;
        int bR = (idx + 1 < cnt) ? (31 - Integer.numberOfLeadingZeros(rawSpks[idx] ^ rawSpks[idx + 1])) : 32;
        int parentBitPos = Math.min(bL, bR);

        // If idx was the LEFT child (bR < bL), clear parentBitPos on its right sibling subtree
        if (bR < bL) {
            int prefixAboveMask = (parentBitPos + 1 >= m)
                    ? 0
                    : (((1 << (m - parentBitPos - 1)) - 1) << (parentBitPos + 1));
            int siblingPrefix = rawSpks[idx] & prefixAboveMask;
            int clearBit = ~(1 << parentBitPos);
            for (int j = idx + 1; j < cnt; j++) {
                if ((rawSpks[j] & prefixAboveMask) != siblingPrefix) {
                    break;
                }
                rawSpks[j] &= clearBit;
            }
        }

        // Remove slot idx
        int newCnt = cnt - 1;
        int[] remSpks = new int[newCnt];
        Object[] newEntries = new Object[newCnt << 1];
        System.arraycopy(rawSpks, 0, remSpks, 0, idx);
        System.arraycopy(entries, 0, newEntries, 0, idx << 1);
        int tail = newCnt - idx;
        if (tail > 0) {
            System.arraycopy(rawSpks, idx + 1, remSpks, idx, tail);
            System.arraycopy(entries, (idx + 1) << 1, newEntries, idx << 1, tail << 1);
        }

        // Compress out any discriminative bit that became unused (orSpks + Integer.compress)
        int usedMask = 0;
        for (int i = 0; i < newCnt; i++) {
            usedMask |= remSpks[i];
        }
        int newM = Integer.bitCount(usedMask);
        int[] newDisc = (newM == m) ? discBits : filterDiscBits(discBits, m, usedMask, newM);
        if (newM != m) {
            for (int i = 0; i < newCnt; i++) {
                remSpks[i] = Integer.compress(remSpks[i], usedMask);
            }
        }
        HotNode shrunk = create(newDisc, newM, remSpks, newEntries, newCnt);
        return shrunk.tryMergeChildCompounds();
    }

    /**
     * Delete-time sibling merging (verified as {@code inlineCompounds} in {@code HOT/Tree.lean}):
     * inlines child {@link HotNode}s into this node whenever total fanout remains &le; {@link #MAX_FANOUT}.
     */
    HotNode tryMergeChildCompounds() {
        int cnt = count();
        if (cnt >= MAX_FANOUT) {
            return this;
        }
        int budget = MAX_FANOUT - cnt;
        // Quick scan: check if ANY child compound node fits within remaining budget
        int firstMergeable = -1;
        for (int i = 0; i < cnt; i++) {
            if (entries[i << 1] == null) {
                HotNode child = (HotNode) entries[(i << 1) + 1];
                if (child.count() - 1 <= budget) {
                    firstMergeable = i;
                    break;
                }
            }
        }
        if (firstMergeable < 0) {
            return this;
        }

        // Inline child compound nodes greedily while budget permits
        HotNode cur = this;
        while (true) {
            int curCnt = cur.count();
            int curBudget = MAX_FANOUT - curCnt;
            int targetIdx = -1;
            for (int i = 0; i < curCnt; i++) {
                if (cur.entries[i << 1] == null) {
                    HotNode child = (HotNode) cur.entries[(i << 1) + 1];
                    if (child.count() - 1 <= curBudget) {
                        targetIdx = i;
                        break;
                    }
                }
            }
            if (targetIdx < 0) {
                return cur;
            }
            HotNode child = (HotNode) cur.entries[(targetIdx << 1) + 1];
            cur = inlineSingleChild(cur, targetIdx, child);
        }
    }

    /**
     * Inlines child compound node {@code child} at slot {@code slotIdx} of {@code parent}
     * using {@link Integer#expand} ({@code PDEP}) to align parent and child SPKs over their
     * merged sorted discriminative bit set.
     */
    private static HotNode inlineSingleChild(HotNode parent, int slotIdx, HotNode child) {
        int[] pDisc = parent.extractDiscBits();
        int[] cDisc = child.extractDiscBits();
        int pm = pDisc.length;
        int cm = cDisc.length;

        // Merge sorted discriminative bits without duplicates
        int[] merged = new int[pm + cm];
        int i = 0, j = 0, k = 0;
        while (i < pm && j < cm) {
            if (pDisc[i] < cDisc[j]) {
                merged[k++] = pDisc[i++];
            } else if (pDisc[i] > cDisc[j]) {
                merged[k++] = cDisc[j++];
            } else {
                merged[k++] = pDisc[i++];
                j++;
            }
        }
        while (i < pm) {
            merged[k++] = pDisc[i++];
        }
        while (j < cm) {
            merged[k++] = cDisc[j++];
        }
        int mm = k;

        // Build PDEP keep masks for parent and child bits inside merged[0..mm-1]
        int pKeepMask = 0;
        int cKeepMask = 0;
        i = 0;
        j = 0;
        for (int idx = 0; idx < mm; idx++) {
            int bitPos = mm - 1 - idx;
            if (i < pm && pDisc[i] == merged[idx]) {
                pKeepMask |= 1 << bitPos;
                i++;
            }
            if (j < cm && cDisc[j] == merged[idx]) {
                cKeepMask |= 1 << bitPos;
                j++;
            }
        }

        int pCnt = parent.count();
        int cCnt = child.count();
        int[] pSpks = parent.unpackAllSpks();
        int[] cSpks = child.unpackAllSpks();

        int newCnt = pCnt - 1 + cCnt;
        int[] newSpks = new int[newCnt];
        Object[] newEntries = new Object[newCnt << 1];

        for (int idx = 0; idx < slotIdx; idx++) {
            newSpks[idx] = Integer.expand(pSpks[idx], pKeepMask);
        }
        System.arraycopy(parent.entries, 0, newEntries, 0, slotIdx << 1);

        int parentSlotPrefix = Integer.expand(pSpks[slotIdx], pKeepMask);
        for (int idx = 0; idx < cCnt; idx++) {
            newSpks[slotIdx + idx] = parentSlotPrefix | Integer.expand(cSpks[idx], cKeepMask);
        }
        System.arraycopy(child.entries, 0, newEntries, slotIdx << 1, cCnt << 1);

        int tail = pCnt - slotIdx - 1;
        for (int idx = 0; idx < tail; idx++) {
            newSpks[slotIdx + cCnt + idx] = Integer.expand(pSpks[slotIdx + 1 + idx], pKeepMask);
        }
        if (tail > 0) {
            System.arraycopy(parent.entries, (slotIdx + 1) << 1, newEntries, (slotIdx + cCnt) << 1, tail << 1);
        }

        return create(merged, mm, newSpks, newEntries, newCnt);
    }

    /* ============================================================================
     * Bit/Array Utilities
     * ============================================================================ */

    private static int findBitIndex(int[] sorted, int len, int target) {
        int lo = 0, hi = len - 1;
        while (lo <= hi) {
            int mid = (lo + hi) >>> 1;
            int v = sorted[mid];
            if (v < target) {
                lo = mid + 1;
            } else if (v > target) {
                hi = mid - 1;
            } else {
                return mid;
            }
        }
        return -(lo + 1);
    }

    private static int[] insertInt(int[] arr, int len, int idx, int val) {
        int[] out = new int[len + 1];
        System.arraycopy(arr, 0, out, 0, idx);
        out[idx] = val;
        System.arraycopy(arr, idx, out, idx + 1, len - idx);
        return out;
    }

    private static int[] filterDiscBits(int[] discBits, int m, int usedMask, int newM) {
        int[] out = new int[newM];
        int pos = 0;
        for (int i = 0; i < m; i++) {
            if (((usedMask >>> (m - 1 - i)) & 1) != 0) {
                out[pos++] = discBits[i];
            }
        }
        return out;
    }
}

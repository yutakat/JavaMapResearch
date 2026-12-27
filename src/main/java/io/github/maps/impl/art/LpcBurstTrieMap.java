package io.github.maps.impl.art;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.util.Arrays;
import java.util.Objects;
import java.util.function.BiConsumer;

/**
 * **LPC-Burst-Trie ({@code LpcBurstTrieMap<V>})** — Standalone Non-Byte-Aligned
 * Level- and Path-Compressed Burst Trie (referring to Nilsson &amp; Karlsson 1999 / Linux
 * {@code fib_trie}) backed by flat unsorted SWAR {@code NodeWH} leaves ({@code B = 64}).
 *
 * <p>Uses only two node types inside a 4-byte-aligned bump arena:
 * <ul>
 *   <li>{@code KIND_LPC}: Non-byte-aligned bit-level path compression ({@code pBits ∈ 0..2040})
 *       plus dynamic direct-indexed {@code 2^stride} branching ({@code stride ∈ 1..8},
 *       byte-contained {@code (bitOut & 7) + stride <= 8}) with Linux {@code fib_trie}-style
 *       level-compression doubling ({@code stride -> stride + 1}) when fill &ge; 50%.</li>
 *   <li>{@code KIND_NODEWH}: Flat unsorted 8-way SWAR leaf ({@code cap = 64}), storing
 *       byte-aligned suffixes from {@code bitPos >>> 3}.</li>
 * </ul>
 *
 * <p>Formal verification of bit-extraction bounds, non-byte-boundary doubling invariant,
 * level-compression doubling equivalence ({@code lookup_doubleStride}), and binary leaf
 * burst soundness is in {@code formal/lpctrie/LpcTrie/Model.lean}.
 */
public final class LpcBurstTrieMap<V> {

    public static final int DEFAULT_LEAF_CAP = 64;

    private static final VarHandle INT_LE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private static final long SWAR_ONES = 0x0101_0101_0101_0101L;
    private static final long SWAR_HIGH = 0x8080_8080_8080_8080L;

    private static final int TAG_SHIFT = 29;
    private static final int ID_MASK = (1 << TAG_SHIFT) - 1;

    static final int REF_EMPTY   = 0;
    static final int KIND_LPC    = 1;
    static final int KIND_NODEWH = 2;

    // 4-byte-aligned bump arena (64 KiB chunks)
    private static final int CHUNK_SHIFT = 14;
    private static final int CHUNK_WORDS = 1 << CHUNK_SHIFT;
    private static final int CHUNK_WORD_MASK = CHUNK_WORDS - 1;
    private static final int CHUNK_BYTES = CHUNK_WORDS << 2;

    // KIND_LPC header (32 bits):
    //   bits  0..2  : kind (3b = KIND_LPC)
    //   bits  3..6  : stride (4b: 1..8)
    //   bit   7     : hasTerm (1b)
    //   bits  8..19 : pBits (12b: 0..2040)
    //   bits 20..28 : nonEmpty (9b: 0..256)
    //   bits 29..31 : reserved (3b)
    // Layout: [0..3] hdr | [4..] ceil4(pfxBytes) | [(1<<stride)*4] children | [opt 4B termId]
    private static final int LPC_PFX_OFF = 4;
    private static final int MAX_PBITS = 2040; // 255 * 8 bits

    private static final int WH_LEN_BITS = 13;
    private static final int WH_LEN_MASK = (1 << WH_LEN_BITS) - 1;
    private static final int WH_MAX_OFF = (1 << (31 - WH_LEN_BITS)) - 1;
    private static final int WH_FLAG_SORTED = 1 << 30;
    private static final byte[] EMPTY_BYTES = new byte[0];

    private static final class NodeWH {
        int count;
        int cap;
        int arenaPos;
        int meta;
        Object[] vals;
        byte[] buf;

        NodeWH(int initCap, int initArenaCap, boolean sorted) {
            int c = Math.max(2, initCap);
            this.cap = c;
            this.meta = sorted ? WH_FLAG_SORTED : 0;
            this.vals = new Object[c];
            this.buf = new byte[arenaBase(c) + Math.max(0, initArenaCap)];
        }

        static int tagsBytes(int cap) { return (cap + 7) & ~7; }
        static int arenaBase(int cap) { return tagsBytes(cap) + (cap << 2); }
        boolean isSorted() { return (meta & WH_FLAG_SORTED) != 0; }
        void setSorted(boolean s) { if (s) meta |= WH_FLAG_SORTED; else meta &= ~WH_FLAG_SORTED; }

        void appendEntry(byte tag, byte[] src, int off, int len, Object value, int maxCap) {
            ensureSpace(count + 1, len, maxCap);
            int slot = count;
            int offBase = tagsBytes(cap);
            int aBase = offBase + (cap << 2);
            int dstOff = arenaPos;
            if (len > 0) {
                System.arraycopy(src, off, buf, aBase + dstOff, len);
                arenaPos = dstOff + len;
            }
            buf[slot] = tag;
            INT_LE.set(buf, offBase + (slot << 2), (dstOff << WH_LEN_BITS) | len);
            vals[slot] = value;
            count = slot + 1;
            setSorted(false);
        }

        void ensureSpace(int needSlots, int needBytes, int maxCap) {
            int curCap = cap;
            int curOffBase = tagsBytes(curCap);
            int curABase = curOffBase + (curCap << 2);
            int curArenaCap = buf.length - curABase;
            boolean growSlots = needSlots > curCap;
            boolean growArena = arenaPos + needBytes > curArenaCap;
            if (!growSlots && !growArena) return;

            int newCap = growSlots ? Math.min(maxCap, Math.max(needSlots, curCap + Math.max(4, curCap >>> 2))) : curCap;
            int newArenaCap = growArena
                    ? Math.min(WH_MAX_OFF, Math.max(arenaPos + needBytes, curArenaCap + Math.max(24, curArenaCap >>> 2)))
                    : Math.max(curArenaCap, arenaPos);
            if (growSlots) vals = Arrays.copyOf(vals, newCap);
            int newOffBase = tagsBytes(newCap);
            int newABase = newOffBase + (newCap << 2);
            byte[] newBuf = new byte[newABase + newArenaCap];
            if (count > 0) {
                System.arraycopy(buf, 0, newBuf, 0, count);
                System.arraycopy(buf, curOffBase, newBuf, newOffBase, count << 2);
                if (arenaPos > 0) System.arraycopy(buf, curABase, newBuf, newABase, arenaPos);
            }
            this.cap = newCap;
            this.buf = newBuf;
        }
    }

    private final int leafCap;
    private byte[][] chunks = new byte[16][];
    private int chunkCount = 0;
    private int nextWord = 1; // word 0 reserved for REF_EMPTY

    private NodeWH[] leaves = new NodeWH[16];
    private int leafCount = 0;

    private Object[] termVals = new Object[16];
    private int termValCount = 0;

    private int root = REF_EMPTY;
    private int size = 0;
    private long liveArenaBytes = 0;
    private long deadArenaBytes = 0;
    private int doubleCount = 0;

    private Object putPrevValue;
    private boolean putInserted;

    public LpcBurstTrieMap() { this(DEFAULT_LEAF_CAP); }

    public LpcBurstTrieMap(int leafCap) {
        if (leafCap < 2 || leafCap > 256) throw new IllegalArgumentException("leafCap: " + leafCap);
        this.leafCap = leafCap;
        allocChunk();
    }

    private void allocChunk() {
        if (chunkCount == chunks.length) chunks = Arrays.copyOf(chunks, chunks.length << 1);
        chunks[chunkCount++] = new byte[CHUNK_BYTES];
    }

    private static int makeRef(int kind, int id) { return (kind << TAG_SHIFT) | (id & ID_MASK); }
    private static int refKind(int ref) { return ref >>> TAG_SHIFT; }
    private static int refId(int ref) { return ref & ID_MASK; }
    private static int ceil4(int n) { return (n + 3) & ~3; }

    private static int pfxByteLen(int bitPosIn, int pBits) {
        if (pBits == 0) return 0;
        return ((bitPosIn & 7) + pBits + 7) >>> 3;
    }

    private int allocWords(int words) {
        int curChunk = nextWord >>> CHUNK_SHIFT;
        int offInChunk = nextWord & CHUNK_WORD_MASK;
        if (offInChunk + words > CHUNK_WORDS) {
            nextWord = (curChunk + 1) << CHUNK_SHIFT;
            curChunk++;
        }
        while (curChunk >= chunkCount) allocChunk();
        int wordId = nextWord;
        nextWord += words;
        liveArenaBytes += (long) words << 2;
        return wordId;
    }

    private void retireNode(int byteSize) {
        liveArenaBytes -= byteSize;
        deadArenaBytes += byteSize;
    }

    private byte[] chunkOf(int wordId) { return chunks[wordId >>> CHUNK_SHIFT]; }
    private int byteOff(int wordId) { return (wordId & CHUNK_WORD_MASK) << 2; }

    private int allocLeaf(int initCap, int initArena, boolean sorted) {
        if (leafCount == leaves.length) leaves = Arrays.copyOf(leaves, leaves.length << 1);
        int id = leafCount++;
        leaves[id] = new NodeWH(initCap, initArena, sorted);
        return makeRef(KIND_NODEWH, id);
    }

    private int allocTermVal(Object val) {
        if (termValCount == termVals.length) termVals = Arrays.copyOf(termVals, termVals.length << 1);
        int id = termValCount++;
        termVals[id] = val;
        return id;
    }

    private static int packLpcHdr(int stride, boolean hasTerm, int pBits, int nonEmpty) {
        return KIND_LPC
                | ((stride & 0xF) << 3)
                | (hasTerm ? (1 << 7) : 0)
                | ((pBits & 0xFFF) << 8)
                | ((nonEmpty & 0x1FF) << 20);
    }

    private static int lpcStride(int hdr)   { return (hdr >>> 3) & 0xF; }
    private static boolean lpcHasTerm(int hdr) { return (hdr & (1 << 7)) != 0; }
    private static int lpcPBits(int hdr)    { return (hdr >>> 8) & 0xFFF; }
    private static int lpcNonEmpty(int hdr) { return (hdr >>> 20) & 0x1FF; }

    private static int lpcSizeBytes(int bitPosIn, int pBits, int stride, boolean hasTerm) {
        return 4 + ceil4(pfxByteLen(bitPosIn, pBits)) + ((1 << stride) << 2) + (hasTerm ? 4 : 0);
    }

    private static int lpcChildrenOff(int base, int bitPosIn, int pBits) {
        return base + LPC_PFX_OFF + ceil4(pfxByteLen(bitPosIn, pBits));
    }

    private static int lpcTermOff(int base, int bitPosIn, int pBits, int stride) {
        return lpcChildrenOff(base, bitPosIn, pBits) + ((1 << stride) << 2);
    }

    /** Extract MSB-first bit at global bit offset {@code pos} from {@code key}. */
    private static int bitAt(byte[] key, int pos) {
        int bi = pos >>> 3;
        if (bi >= key.length) return 0;
        return ((key[bi] & 0xFF) >>> (7 - (pos & 7))) & 1;
    }

    /** Extract {@code stride} bits starting at {@code bitOut} (with {@code (bitOut & 7) + stride <= 8}). */
    private static int extractBits(byte[] key, int bitOut, int stride) {
        int b = key[bitOut >>> 3] & 0xFF;
        int shift = 8 - ((bitOut & 7) + stride);
        return (b >>> shift) & ((1 << stride) - 1);
    }

    /** Read relative bit {@code i} ({@code 0 <= i < pBits}) from an LPC node's stored prefix. */
    private static int pfxBitAt(byte[] c, int pfxBase, int bitPosIn, int relBit) {
        int rIn = bitPosIn & 7;
        int bitInPfx = rIn + relBit;
        int b = c[pfxBase + (bitInPfx >>> 3)] & 0xFF;
        return (b >>> (7 - (bitInPfx & 7))) & 1;
    }

    /** Write bit-prefix from {@code srcKey[bitPosIn .. bitPosIn + pBits - 1]} into arena at {@code dstOff}, masking unused edge bits to 0. */
    private static void writeBitPrefixFromKey(byte[] dst, int dstOff, byte[] srcKey, int bitPosIn, int pBits) {
        if (pBits == 0) return;
        int rIn = bitPosIn & 7;
        int firstByte = bitPosIn >>> 3;
        int nBytes = ((rIn + pBits + 7) >>> 3);
        if (nBytes == 1) {
            int mask = ((1 << pBits) - 1) << (8 - rIn - pBits);
            dst[dstOff] = (byte) ((srcKey[firstByte] & 0xFF) & mask);
        } else {
            int leadMask = 0xFF >>> rIn;
            dst[dstOff] = (byte) ((srcKey[firstByte] & 0xFF) & leadMask);
            if (nBytes > 2) {
                System.arraycopy(srcKey, firstByte + 1, dst, dstOff + 1, nBytes - 2);
            }
            int tailBits = ((rIn + pBits - 1) & 7) + 1;
            int trailMask = (0xFF << (8 - tailBits)) & 0xFF;
            dst[dstOff + nBytes - 1] = (byte) ((srcKey[firstByte + nBytes - 1] & 0xFF) & trailMask);
        }
    }

    /** Write a sub-slice of an existing node's bit-prefix starting at {@code oldBitPos + skipBits} of length {@code newPBits}. */
    private static void writeBitPrefixSlice(byte[] dst, int dstOff, byte[] src, int srcPfxBase,
                                            int oldBitPos, int skipBits, int newPBits) {
        if (newPBits == 0) return;
        int newBitPos = oldBitPos + skipBits;
        int oldFirstByte = oldBitPos >>> 3;
        int newFirstByte = newBitPos >>> 3;
        int byteDelta = newFirstByte - oldFirstByte;
        int rNew = newBitPos & 7;
        int nBytes = ((rNew + newPBits + 7) >>> 3);
        if (nBytes == 1) {
            int mask = ((1 << newPBits) - 1) << (8 - rNew - newPBits);
            dst[dstOff] = (byte) ((src[srcPfxBase + byteDelta] & 0xFF) & mask);
        } else {
            int leadMask = 0xFF >>> rNew;
            dst[dstOff] = (byte) ((src[srcPfxBase + byteDelta] & 0xFF) & leadMask);
            if (nBytes > 2) {
                System.arraycopy(src, srcPfxBase + byteDelta + 1, dst, dstOff + 1, nBytes - 2);
            }
            int tailBits = ((rNew + newPBits - 1) & 7) + 1;
            int trailMask = (0xFF << (8 - tailBits)) & 0xFF;
            dst[dstOff + nBytes - 1] = (byte) ((src[srcPfxBase + byteDelta + nBytes - 1] & 0xFF) & trailMask);
        }
    }

    /** Match {@code key} against an LPC node's bit-prefix {@code [bitPosIn .. bitPosIn + pBits - 1]}. */
    private static boolean matchBitPrefix(byte[] c, int pfxBase, byte[] key, int bitPosIn, int pBits) {
        int rIn = bitPosIn & 7;
        int firstByte = bitPosIn >>> 3;
        int nBytes = ((rIn + pBits + 7) >>> 3);
        if (firstByte + nBytes > key.length) return false;
        if (nBytes == 1) {
            int mask = ((1 << pBits) - 1) << (8 - rIn - pBits);
            return ((key[firstByte] & 0xFF) & mask) == (c[pfxBase] & 0xFF);
        }
        int leadMask = 0xFF >>> rIn;
        if (((key[firstByte] & 0xFF) & leadMask) != (c[pfxBase] & 0xFF)) return false;
        for (int i = 1; i < nBytes - 1; i++) {
            if (key[firstByte + i] != c[pfxBase + i]) return false;
        }
        int tailBits = ((rIn + pBits - 1) & 7) + 1;
        int trailMask = (0xFF << (8 - tailBits)) & 0xFF;
        return ((key[firstByte + nBytes - 1] & 0xFF) & trailMask) == (c[pfxBase + nBytes - 1] & 0xFF);
    }

    /** Find first relative bit {@code c ∈ [0..pBits]} where {@code key} diverges from or ends before node's bit-prefix. */
    private static int findPrefixMismatchBit(byte[] c, int pfxBase, byte[] key, int bitPosIn, int pBits) {
        int keyBits = key.length << 3;
        for (int i = 0; i < pBits; i++) {
            int gBit = bitPosIn + i;
            if (gBit >= keyBits) return i;
            if (bitAt(key, gBit) != pfxBitAt(c, pfxBase, bitPosIn, i)) return i;
        }
        return pBits;
    }

    private int allocLpcFromKey(int bitPosIn, int pBits, byte[] srcKey, int stride,
                                boolean hasTerm, int termId, int nonEmpty) {
        int bytes = lpcSizeBytes(bitPosIn, pBits, stride, hasTerm);
        int wid = allocWords(bytes >>> 2);
        byte[] c = chunkOf(wid);
        int base = byteOff(wid);
        INT_LE.set(c, base, packLpcHdr(stride, hasTerm, pBits, nonEmpty));
        if (pBits > 0) writeBitPrefixFromKey(c, base + LPC_PFX_OFF, srcKey, bitPosIn, pBits);
        if (hasTerm) INT_LE.set(c, lpcTermOff(base, bitPosIn, pBits, stride), termId);
        return makeRef(KIND_LPC, wid);
    }

    private int allocLpcFromSlice(int newBitPos, int newPBits, byte[] src, int srcPfxBase,
                                  int oldBitPos, int skipBits, int stride,
                                  boolean hasTerm, int termId, int nonEmpty) {
        int bytes = lpcSizeBytes(newBitPos, newPBits, stride, hasTerm);
        int wid = allocWords(bytes >>> 2);
        byte[] c = chunkOf(wid);
        int base = byteOff(wid);
        INT_LE.set(c, base, packLpcHdr(stride, hasTerm, newPBits, nonEmpty));
        if (newPBits > 0) {
            writeBitPrefixSlice(c, base + LPC_PFX_OFF, src, srcPfxBase, oldBitPos, skipBits, newPBits);
        }
        if (hasTerm) INT_LE.set(c, lpcTermOff(base, newBitPos, newPBits, stride), termId);
        return makeRef(KIND_LPC, wid);
    }

    // ==================== Public Map API ====================

    public int size() { return size; }
    public boolean isEmpty() { return size == 0; }
    public long liveArenaBytes() { return liveArenaBytes; }
    public long deadArenaBytes() { return deadArenaBytes; }
    public int doubleCount() { return doubleCount; }

    public V get(String key) {
        if (key == null) return null;
        int len = key.length();
        for (int i = 0; i < len; i++) {
            if (key.charAt(i) >= 0x80) return lookup(key.getBytes(StandardCharsets.UTF_8));
        }
        return lookupAscii(key, len);
    }

    public V getBytes(byte[] key) {
        return lookup(key);
    }

    @SuppressWarnings("unchecked")
    private V lookupAscii(String key, int keyLen) {
        int ref = root;
        int bitPos = 0;
        while (ref != REF_EMPTY) {
            if (refKind(ref) == KIND_NODEWH) {
                return (V) leafGetAscii(leaves[refId(ref)], key, keyLen, bitPos >>> 3);
            }
            int wid = refId(ref);
            byte[] c = chunkOf(wid);
            int base = byteOff(wid);
            int hdr = (int) INT_LE.get(c, base);
            int pBits = lpcPBits(hdr);
            if (pBits > 0) {
                if (!matchBitPrefixAscii(c, base + LPC_PFX_OFF, key, keyLen, bitPos, pBits)) return null;
            }
            int bitOut = bitPos + pBits;
            int byteOut = bitOut >>> 3;
            int rOut = bitOut & 7;
            if (rOut == 0 && keyLen == byteOut) {
                if (!lpcHasTerm(hdr)) return null;
                int termId = (int) INT_LE.get(c, lpcTermOff(base, bitPos, pBits, lpcStride(hdr)));
                return (V) termVals[termId];
            }
            if (byteOut >= keyLen) return null;
            int stride = lpcStride(hdr);
            int idx = ((key.charAt(byteOut) & 0xFF) >>> (8 - rOut - stride)) & ((1 << stride) - 1);
            int cOff = lpcChildrenOff(base, bitPos, pBits);
            ref = (int) INT_LE.get(c, cOff + (idx << 2));
            bitPos = bitOut + stride;
        }
        return null;
    }

    private static boolean matchBitPrefixAscii(byte[] c, int pfxBase, String key, int keyLen, int bitPosIn, int pBits) {
        int rIn = bitPosIn & 7;
        int firstByte = bitPosIn >>> 3;
        int nBytes = ((rIn + pBits + 7) >>> 3);
        if (firstByte + nBytes > keyLen) return false;
        if (nBytes == 1) {
            int mask = ((1 << pBits) - 1) << (8 - rIn - pBits);
            return ((key.charAt(firstByte) & 0xFF) & mask) == (c[pfxBase] & 0xFF);
        }
        int leadMask = 0xFF >>> rIn;
        if (((key.charAt(firstByte) & 0xFF) & leadMask) != (c[pfxBase] & 0xFF)) return false;
        for (int i = 1; i < nBytes - 1; i++) {
            if ((key.charAt(firstByte + i) & 0xFF) != (c[pfxBase + i] & 0xFF)) return false;
        }
        int tailBits = ((rIn + pBits - 1) & 7) + 1;
        int trailMask = (0xFF << (8 - tailBits)) & 0xFF;
        return ((key.charAt(firstByte + nBytes - 1) & 0xFF) & trailMask) == (c[pfxBase + nBytes - 1] & 0xFF);
    }

    private static byte computeTagAscii(String key, int off, int len) {
        int h = len * 0x9E3779B1;
        if (len > 0) h ^= (key.charAt(off) & 0xFF) * 31;
        if (len > 1) h ^= (key.charAt(off + len - 1) & 0xFF) * 131;
        if (len > 3) h ^= (key.charAt(off + (len >>> 1)) & 0xFF) * 17;
        h ^= (h >>> 16);
        return (byte) ((h ^ (h >>> 8)) & 0xFF);
    }

    private static Object leafGetAscii(NodeWH wh, String key, int keyLen, int byteBase) {
        int sLen = keyLen - byteBase;
        if (sLen < 0) return null;
        int n = wh.count;
        if (n == 0) return null;
        byte tag = computeTagAscii(key, byteBase, sLen);
        byte[] buf = wh.buf;
        int offBase = NodeWH.tagsBytes(wh.cap);
        int aBase = offBase + (wh.cap << 2);
        long pattern = (tag & 0xFFL) * SWAR_ONES;
        int i = 0;
        for (; i + 8 <= n; i += 8) {
            long word = (long) LONG_LE.get(buf, i);
            long xor = word ^ pattern;
            long eq = (xor - SWAR_ONES) & ~xor & SWAR_HIGH;
            while (eq != 0L) {
                int slot = i + (Long.numberOfTrailingZeros(eq) >>> 3);
                int meta = (int) INT_LE.get(buf, offBase + (slot << 2));
                if ((meta & WH_LEN_MASK) == sLen) {
                    int sOff = aBase + (meta >>> WH_LEN_BITS);
                    if (equalsAscii(buf, sOff, key, byteBase, sLen)) return wh.vals[slot];
                }
                eq &= eq - 1;
            }
        }
        for (; i < n; i++) {
            if (buf[i] == tag) {
                int meta = (int) INT_LE.get(buf, offBase + (i << 2));
                if ((meta & WH_LEN_MASK) == sLen) {
                    int sOff = aBase + (meta >>> WH_LEN_BITS);
                    if (equalsAscii(buf, sOff, key, byteBase, sLen)) return wh.vals[i];
                }
            }
        }
        return null;
    }

    private static boolean equalsAscii(byte[] buf, int bOff, String key, int sOff, int len) {
        for (int i = 0; i < len; i++) {
            if ((buf[bOff + i] & 0xFF) != key.charAt(sOff + i)) return false;
        }
        return true;
    }

    @SuppressWarnings("unchecked")
    private V lookup(byte[] key) {
        int ref = root;
        int bitPos = 0;
        while (ref != REF_EMPTY) {
            if (refKind(ref) == KIND_NODEWH) {
                return (V) leafGet(leaves[refId(ref)], key, bitPos >>> 3);
            }
            int wid = refId(ref);
            byte[] c = chunkOf(wid);
            int base = byteOff(wid);
            int hdr = (int) INT_LE.get(c, base);
            int pBits = lpcPBits(hdr);
            if (pBits > 0) {
                if (!matchBitPrefix(c, base + LPC_PFX_OFF, key, bitPos, pBits)) return null;
            }
            int bitOut = bitPos + pBits;
            int byteOut = bitOut >>> 3;
            int rOut = bitOut & 7;
            if (rOut == 0 && key.length == byteOut) {
                if (!lpcHasTerm(hdr)) return null;
                int termId = (int) INT_LE.get(c, lpcTermOff(base, bitPos, pBits, lpcStride(hdr)));
                return (V) termVals[termId];
            }
            if (byteOut >= key.length) return null;
            int stride = lpcStride(hdr);
            int idx = ((key[byteOut] & 0xFF) >>> (8 - rOut - stride)) & ((1 << stride) - 1);
            int cOff = lpcChildrenOff(base, bitPos, pBits);
            ref = (int) INT_LE.get(c, cOff + (idx << 2));
            bitPos = bitOut + stride;
        }
        return null;
    }

    public V put(String key, V value) {
        Objects.requireNonNull(key, "key");
        Objects.requireNonNull(value, "value");
        return putBytes(key.getBytes(StandardCharsets.UTF_8), value);
    }

    @SuppressWarnings("unchecked")
    public V putBytes(byte[] key, V value) {
        Objects.requireNonNull(key, "key");
        Objects.requireNonNull(value, "value");
        putPrevValue = null;
        putInserted = false;
        root = insert(root, 0, key, value);
        if (putInserted) size++;
        return (V) putPrevValue;
    }

    private int insert(int ref, int bitPos, byte[] key, Object value) {
        if (ref == REF_EMPTY) {
            int lRef = allocLeaf(4, Math.max(24, key.length - (bitPos >>> 3) + 8), true);
            NodeWH wh = leaves[refId(lRef)];
            int byteBase = bitPos >>> 3;
            int sLen = key.length - byteBase;
            wh.appendEntry(computeTag(key, byteBase, sLen), key, byteBase, sLen, value, leafCap);
            wh.setSorted(true);
            putInserted = true;
            return lRef;
        }

        if (refKind(ref) == KIND_NODEWH) {
            NodeWH wh = leaves[refId(ref)];
            int byteBase = bitPos >>> 3;
            int sLen = key.length - byteBase;
            byte tag = computeTag(key, byteBase, sLen);
            int existing = leafFindSlot(wh, tag, key, byteBase, sLen);
            if (existing >= 0) {
                putPrevValue = wh.vals[existing];
                wh.vals[existing] = value;
                return ref;
            }
            putInserted = true;
            if (wh.count < leafCap) {
                wh.appendEntry(tag, key, byteBase, sLen, value, leafCap);
                return ref;
            }
            // Leaf overflow: burst into a KIND_LPC node starting at bitPos!
            int bursted = burstLeaf(wh, bitPos, key, byteBase, sLen, value);
            leaves[refId(ref)] = null; // allow GC of bursted leaf
            return bursted;
        }

        // KIND_LPC
        int wid = refId(ref);
        byte[] c = chunkOf(wid);
        int base = byteOff(wid);
        int hdr = (int) INT_LE.get(c, base);
        int pBits = lpcPBits(hdr);
        int stride = lpcStride(hdr);
        boolean hasTerm = lpcHasTerm(hdr);
        int nonEmpty = lpcNonEmpty(hdr);

        if (pBits > 0) {
            int mismatch = findPrefixMismatchBit(c, base + LPC_PFX_OFF, key, bitPos, pBits);
            if (mismatch < pBits) {
                return splitPrefix(ref, bitPos, mismatch, key, value);
            }
        }

        int bitOut = bitPos + pBits;
        int byteOut = bitOut >>> 3;
        int rOut = bitOut & 7;

        // Terminal key right at bitOut (only possible when rOut == 0)
        if (rOut == 0 && key.length == byteOut) {
            if (hasTerm) {
                int tOff = lpcTermOff(base, bitPos, pBits, stride);
                int tid = (int) INT_LE.get(c, tOff);
                putPrevValue = termVals[tid];
                termVals[tid] = value;
                return ref;
            }
            putInserted = true;
            int tid = allocTermVal(value);
            return addTermToLpc(ref, bitPos, tid);
        }

        int idx = extractBits(key, bitOut, stride);
        int cOff = lpcChildrenOff(base, bitPos, pBits);
        int child = (int) INT_LE.get(c, cOff + (idx << 2));
        int childBitPos = bitOut + stride;

        // Level-compression doubling check (Linux fib_trie-style: fill >= 50% and stride < 8 - rOut):
        // If child is a full NodeWH about to overflow and key is not already present,
        // double this LPC node's stride BEFORE bursting the leaf!
        if (child != REF_EMPTY && refKind(child) == KIND_NODEWH) {
            NodeWH wh = leaves[refId(child)];
            int cByteBase = childBitPos >>> 3;
            int sLen = key.length - cByteBase;
            byte tag = computeTag(key, cByteBase, sLen);
            int existing = leafFindSlot(wh, tag, key, cByteBase, sLen);
            if (existing >= 0) {
                putPrevValue = wh.vals[existing];
                wh.vals[existing] = value;
                return ref;
            }
            if (wh.count >= leafCap && rOut + stride + 1 <= 8
                    && nonEmpty >= 2 && (nonEmpty << 1) >= (1 << stride)) {
                int doubled = doubleStride(ref, bitPos);
                return insert(doubled, bitPos, key, value);
            }
        }

        int newChild = insert(child, childBitPos, key, value);
        if (newChild != child) {
            // Re-read chunk/base in case arena grew (chunks array may have resized, existing byte[] unchanged)
            c = chunkOf(wid);
            INT_LE.set(c, cOff + (idx << 2), newChild);
            if (child == REF_EMPTY) {
                nonEmpty++;
                INT_LE.set(c, base, packLpcHdr(stride, hasTerm, pBits, nonEmpty));
            }
        }
        return ref;
    }

    /**
     * Split a {@code KIND_LPC} node at relative bit {@code mismatch < pBits}.
     * Allocates a new parent {@code KIND_LPC} with {@code pBits' = mismatch, stride = 1},
     * trims the old node's prefix to {@code pBits - mismatch - 1}, and places the new key
     * either in the parent's terminal slot or as a new {@code NodeWH} sibling.
     */
    private int splitPrefix(int oldRef, int bitPos, int mismatch, byte[] key, Object value) {
        int oldWid = refId(oldRef);
        byte[] oldC = chunkOf(oldWid);
        int oldBase = byteOff(oldWid);
        int oldHdr = (int) INT_LE.get(oldC, oldBase);
        int oldPBits = lpcPBits(oldHdr);
        int oldStride = lpcStride(oldHdr);
        boolean oldHasTerm = lpcHasTerm(oldHdr);
        int oldNonEmpty = lpcNonEmpty(oldHdr);
        int oldTermId = oldHasTerm ? (int) INT_LE.get(oldC, lpcTermOff(oldBase, bitPos, oldPBits, oldStride)) : -1;

        int splitBit = bitPos + mismatch;
        int oldBit = pfxBitAt(oldC, oldBase + LPC_PFX_OFF, bitPos, mismatch);

        // 1. Allocate trimmed copy of old node starting at splitBit + 1
        int trimmedBitPos = splitBit + 1;
        int trimmedPBits = oldPBits - mismatch - 1;
        int trimmedRef = allocLpcFromSlice(trimmedBitPos, trimmedPBits,
                oldC, oldBase + LPC_PFX_OFF, bitPos, mismatch + 1,
                oldStride, oldHasTerm, oldTermId, oldNonEmpty);
        int oldCOff = lpcChildrenOff(oldBase, bitPos, oldPBits);
        int trimWid = refId(trimmedRef);
        int trimCOff = lpcChildrenOff(byteOff(trimWid), trimmedBitPos, trimmedPBits);
        System.arraycopy(oldC, oldCOff, chunkOf(trimWid), trimCOff, (1 << oldStride) << 2);
        retireNode(lpcSizeBytes(bitPos, oldPBits, oldStride, oldHasTerm));

        // 2. Allocate new parent at bitPos with pBits' = mismatch, stride = 1
        putInserted = true;
        boolean newIsTerm = (key.length << 3) == splitBit;
        int parentTermId = newIsTerm ? allocTermVal(value) : -1;
        int parentNonEmpty = newIsTerm ? 1 : 2;
        int parentRef = allocLpcFromSlice(bitPos, mismatch,
                oldC, oldBase + LPC_PFX_OFF, bitPos, 0,
                1, newIsTerm, parentTermId, parentNonEmpty);
        int pWid = refId(parentRef);
        byte[] pC = chunkOf(pWid);
        int pCOff = lpcChildrenOff(byteOff(pWid), bitPos, mismatch);
        INT_LE.set(pC, pCOff + (oldBit << 2), trimmedRef);

        if (!newIsTerm) {
            int newBit = 1 - oldBit;
            int newByteBase = trimmedBitPos >>> 3;
            int sLen = key.length - newByteBase;
            int lRef = allocLeaf(4, Math.max(24, sLen + 8), true);
            NodeWH wh = leaves[refId(lRef)];
            wh.appendEntry(computeTag(key, newByteBase, sLen), key, newByteBase, sLen, value, leafCap);
            wh.setSorted(true);
            INT_LE.set(pC, pCOff + (newBit << 2), lRef);
        }
        return parentRef;
    }

    /** Reallocate a {@code KIND_LPC} node with {@code hasTerm = true} (+4B). */
    private int addTermToLpc(int oldRef, int bitPos, int termId) {
        int oldWid = refId(oldRef);
        byte[] oldC = chunkOf(oldWid);
        int oldBase = byteOff(oldWid);
        int oldHdr = (int) INT_LE.get(oldC, oldBase);
        int pBits = lpcPBits(oldHdr);
        int stride = lpcStride(oldHdr);
        int nonEmpty = lpcNonEmpty(oldHdr);

        int newRef = allocLpcFromSlice(bitPos, pBits, oldC, oldBase + LPC_PFX_OFF,
                bitPos, 0, stride, true, termId, nonEmpty);
        int nWid = refId(newRef);
        System.arraycopy(oldC, lpcChildrenOff(oldBase, bitPos, pBits),
                chunkOf(nWid), lpcChildrenOff(byteOff(nWid), bitPos, pBits),
                (1 << stride) << 2);
        retireNode(lpcSizeBytes(bitPos, pBits, stride, false));
        return newRef;
    }

    /**
     * Level-compression doubling ({@code stride -> stride + 1}), implementing the Lean 4-verified
     * {@code doubleStride} / {@code splitChildForDouble} transformation.
     */
    private int doubleStride(int oldRef, int bitPos) {
        doubleCount++;
        int oldWid = refId(oldRef);
        byte[] oldC = chunkOf(oldWid);
        int oldBase = byteOff(oldWid);
        int oldHdr = (int) INT_LE.get(oldC, oldBase);
        int pBits = lpcPBits(oldHdr);
        int oldStride = lpcStride(oldHdr);
        boolean hasTerm = lpcHasTerm(oldHdr);
        int termId = hasTerm ? (int) INT_LE.get(oldC, lpcTermOff(oldBase, bitPos, pBits, oldStride)) : -1;

        int bitOut = bitPos + pBits;
        int childBitPos = bitOut + oldStride;
        int newStride = oldStride + 1;
        int oldSlots = 1 << oldStride;
        int oldCOff = lpcChildrenOff(oldBase, bitPos, pBits);

        int[] newChildren = new int[1 << newStride];
        int newNonEmpty = 0;

        for (int i = 0; i < oldSlots; i++) {
            int child = (int) INT_LE.get(oldC, oldCOff + (i << 2));
            if (child == REF_EMPTY) continue;

            if (refKind(child) == KIND_NODEWH) {
                NodeWH wh = leaves[refId(child)];
                int oldByteBase = childBitPos >>> 3;
                int newByteBase = (childBitPos + 1) >>> 3;
                int strip = newByteBase - oldByteBase; // 0 or 1
                int bitInByte = childBitPos & 7;

                int c0 = 0, c1 = 0, b0 = 0, b1 = 0;
                int offBase = NodeWH.tagsBytes(wh.cap);
                int aBase = offBase + (wh.cap << 2);
                for (int j = 0; j < wh.count; j++) {
                    int meta = (int) INT_LE.get(wh.buf, offBase + (j << 2));
                    int off = meta >>> WH_LEN_BITS;
                    int len = meta & WH_LEN_MASK;
                    int bit = ((wh.buf[aBase + off] & 0xFF) >>> (7 - bitInByte)) & 1;
                    if (bit == 0) { c0++; b0 += len - strip; }
                    else          { c1++; b1 += len - strip; }
                }
                int lRef = c0 > 0 ? allocLeaf(Math.max(4, c0 + 4), Math.max(16, b0 + 16), false) : REF_EMPTY;
                int rRef = c1 > 0 ? allocLeaf(Math.max(4, c1 + 4), Math.max(16, b1 + 16), false) : REF_EMPTY;
                NodeWH lWh = lRef != REF_EMPTY ? leaves[refId(lRef)] : null;
                NodeWH rWh = rRef != REF_EMPTY ? leaves[refId(rRef)] : null;
                for (int j = 0; j < wh.count; j++) {
                    int meta = (int) INT_LE.get(wh.buf, offBase + (j << 2));
                    int off = meta >>> WH_LEN_BITS;
                    int len = meta & WH_LEN_MASK;
                    int bit = ((wh.buf[aBase + off] & 0xFF) >>> (7 - bitInByte)) & 1;
                    int nOff = aBase + off + strip;
                    int nLen = len - strip;
                    byte tag = computeTag(wh.buf, nOff, nLen);
                    if (bit == 0) lWh.appendEntry(tag, wh.buf, nOff, nLen, wh.vals[j], leafCap);
                    else          rWh.appendEntry(tag, wh.buf, nOff, nLen, wh.vals[j], leafCap);
                }
                leaves[refId(child)] = null; // allow GC of split leaf
                newChildren[i << 1] = lRef;
                newChildren[(i << 1) | 1] = rRef;
                if (lRef != REF_EMPTY) newNonEmpty++;
                if (rRef != REF_EMPTY) newNonEmpty++;
            } else {
                // KIND_LPC child
                int cWid = refId(child);
                byte[] cC = chunkOf(cWid);
                int cBase = byteOff(cWid);
                int cHdr = (int) INT_LE.get(cC, cBase);
                int cPBits = lpcPBits(cHdr);
                int cStride = lpcStride(cHdr);
                boolean cHasTerm = lpcHasTerm(cHdr);
                int cNonEmpty = lpcNonEmpty(cHdr);
                int cTermId = cHasTerm ? (int) INT_LE.get(cC, lpcTermOff(cBase, childBitPos, cPBits, cStride)) : -1;
                int cKidsOff = lpcChildrenOff(cBase, childBitPos, cPBits);

                if (cPBits == 0) {
                    if (cStride == 1) {
                        // Level compression! Absorb binary child completely.
                        int lChild = (int) INT_LE.get(cC, cKidsOff);
                        int rChild = (int) INT_LE.get(cC, cKidsOff + 4);
                        newChildren[i << 1] = lChild;
                        newChildren[(i << 1) | 1] = rChild;
                        if (lChild != REF_EMPTY) newNonEmpty++;
                        if (rChild != REF_EMPTY) newNonEmpty++;
                    } else {
                        // Halve multi-bit child into two (cStride - 1) nodes
                        int half = 1 << (cStride - 1);
                        int lNonEmpty = 0, rNonEmpty = 0;
                        for (int h = 0; h < half; h++) {
                            if ((int) INT_LE.get(cC, cKidsOff + (h << 2)) != REF_EMPTY) lNonEmpty++;
                            if ((int) INT_LE.get(cC, cKidsOff + ((half + h) << 2)) != REF_EMPTY) rNonEmpty++;
                        }
                        if (lNonEmpty > 0) {
                            int lNode = allocLpcFromKey(childBitPos + 1, 0, EMPTY_BYTES, cStride - 1, false, -1, lNonEmpty);
                            int lw = refId(lNode);
                            System.arraycopy(cC, cKidsOff, chunkOf(lw),
                                    lpcChildrenOff(byteOff(lw), childBitPos + 1, 0), half << 2);
                            newChildren[i << 1] = lNode;
                            newNonEmpty++;
                        }
                        if (rNonEmpty > 0) {
                            int rNode = allocLpcFromKey(childBitPos + 1, 0, EMPTY_BYTES, cStride - 1, false, -1, rNonEmpty);
                            int rw = refId(rNode);
                            System.arraycopy(cC, cKidsOff + (half << 2), chunkOf(rw),
                                    lpcChildrenOff(byteOff(rw), childBitPos + 1, 0), half << 2);
                            newChildren[(i << 1) | 1] = rNode;
                            newNonEmpty++;
                        }
                    }
                    retireNode(lpcSizeBytes(childBitPos, 0, cStride, cHasTerm));
                } else {
                    // cPBits >= 1: consume child's first prefix bit into parent's doubled stride
                    int firstBit = pfxBitAt(cC, cBase + LPC_PFX_OFF, childBitPos, 0);
                    int trimmed = allocLpcFromSlice(childBitPos + 1, cPBits - 1,
                            cC, cBase + LPC_PFX_OFF, childBitPos, 1,
                            cStride, cHasTerm, cTermId, cNonEmpty);
                    int tw = refId(trimmed);
                    System.arraycopy(cC, cKidsOff, chunkOf(tw),
                            lpcChildrenOff(byteOff(tw), childBitPos + 1, cPBits - 1),
                            (1 << cStride) << 2);
                    retireNode(lpcSizeBytes(childBitPos, cPBits, cStride, cHasTerm));
                    newChildren[(i << 1) | firstBit] = trimmed;
                    newNonEmpty++;
                }
            }
        }

        int newRef = allocLpcFromSlice(bitPos, pBits, oldC, oldBase + LPC_PFX_OFF,
                bitPos, 0, newStride, hasTerm, termId, newNonEmpty);
        int nWid = refId(newRef);
        byte[] nC = chunkOf(nWid);
        int nCOff = lpcChildrenOff(byteOff(nWid), bitPos, pBits);
        for (int s = 0; s < newChildren.length; s++) {
            INT_LE.set(nC, nCOff + (s << 2), newChildren[s]);
        }
        retireNode(lpcSizeBytes(bitPos, pBits, oldStride, hasTerm));
        return newRef;
    }

    /**
     * Burst an overflowing {@code NodeWH} leaf (with {@code wh.count == leafCap} existing entries
     * plus one new entry {@code (newKey, newVal)}) into a {@code KIND_LPC} subtree starting at {@code bitPos}.
     */
    private int burstLeaf(NodeWH wh, int bitPos, byte[] newKey, int newOff, int newLen, Object newVal) {
        int n = wh.count + 1;
        byte[][] suffixes = new byte[n][];
        Object[] vals = new Object[n];
        int offBase = NodeWH.tagsBytes(wh.cap);
        int aBase = offBase + (wh.cap << 2);
        for (int i = 0; i < wh.count; i++) {
            int meta = (int) INT_LE.get(wh.buf, offBase + (i << 2));
            int off = meta >>> WH_LEN_BITS;
            int len = meta & WH_LEN_MASK;
            byte[] s = new byte[len];
            if (len > 0) System.arraycopy(wh.buf, aBase + off, s, 0, len);
            suffixes[i] = s;
            vals[i] = wh.vals[i];
        }
        byte[] ns = new byte[newLen];
        if (newLen > 0) System.arraycopy(newKey, newOff, ns, 0, newLen);
        suffixes[wh.count] = ns;
        vals[wh.count] = newVal;

        return buildSubtreeFromSuffixes(suffixes, vals, n, bitPos, bitPos >>> 3);
    }

    /**
     * Recursively builds a {@code KIND_LPC} / {@code NodeWH} subtree for {@code count} entries
     * whose stored suffixes begin at byte {@code suffixByteBase}, starting trie routing at {@code bitPos}.
     */
    private int buildSubtreeFromSuffixes(byte[][] suffixes, Object[] vals, int count,
                                         int bitPos, int suffixByteBase) {
        if (count == 0) return REF_EMPTY;
        int curByteBase = bitPos >>> 3;
        int strip = curByteBase - suffixByteBase;
        if (count <= leafCap) {
            int totalBytes = 0;
            for (int i = 0; i < count; i++) totalBytes += suffixes[i].length - strip;
            int lRef = allocLeaf(Math.max(4, count + 4), Math.max(16, totalBytes + 16), false);
            NodeWH wh = leaves[refId(lRef)];
            for (int i = 0; i < count; i++) {
                byte[] s = suffixes[i];
                int len = s.length - strip;
                wh.appendEntry(computeTag(s, strip, len), s, strip, len, vals[i], leafCap);
            }
            return lRef;
        }

        // Compute longest common bit prefix starting at bitPos across all `count` suffixes
        int relStartBit = bitPos - (suffixByteBase << 3);
        int minBitLen = suffixes[0].length << 3;
        for (int i = 1; i < count; i++) {
            int bl = suffixes[i].length << 3;
            if (bl < minBitLen) minBitLen = bl;
        }
        int maxCommon = minBitLen - relStartBit;
        int lcpBits = maxCommon;
        byte[] s0 = suffixes[0];
        for (int i = 1; i < count && lcpBits > 0; i++) {
            byte[] si = suffixes[i];
            int matched = commonBits(s0, si, relStartBit, lcpBits);
            if (matched < lcpBits) lcpBits = matched;
        }

        // Handle very long shared prefixes (> MAX_PBITS) by chaining a stride-1 node
        int pBits = Math.min(lcpBits, MAX_PBITS);
        int bitOut = bitPos + pBits;
        int relBitOut = bitOut - (suffixByteBase << 3);

        // Extract terminal entry if any key terminates exactly at bitOut (only possible when bitOut % 8 == 0)
        int termIdx = -1;
        if ((bitOut & 7) == 0) {
            for (int i = 0; i < count; i++) {
                if ((suffixes[i].length << 3) == relBitOut) {
                    termIdx = i;
                    break;
                }
            }
        }

        int c0 = 0, c1 = 0;
        for (int i = 0; i < count; i++) {
            if (i == termIdx) continue;
            if (bitAt(suffixes[i], relBitOut) == 0) c0++; else c1++;
        }

        byte[][] leftS = c0 > 0 ? new byte[c0][] : null;
        Object[] leftV = c0 > 0 ? new Object[c0] : null;
        byte[][] rightS = c1 > 0 ? new byte[c1][] : null;
        Object[] rightV = c1 > 0 ? new Object[c1] : null;
        int li = 0, ri = 0;
        for (int i = 0; i < count; i++) {
            if (i == termIdx) continue;
            if (bitAt(suffixes[i], relBitOut) == 0) {
                leftS[li] = suffixes[i]; leftV[li++] = vals[i];
            } else {
                rightS[ri] = suffixes[i]; rightV[ri++] = vals[i];
            }
        }

        boolean hasTerm = termIdx >= 0;
        int termId = hasTerm ? allocTermVal(vals[termIdx]) : -1;
        int nonEmpty = (c0 > 0 ? 1 : 0) + (c1 > 0 ? 1 : 0);

        // Allocate KIND_LPC node with stride = 1 and prefix copied from s0[relStartBit .. relStartBit + pBits - 1]
        int bytes = lpcSizeBytes(bitPos, pBits, 1, hasTerm);
        int wid = allocWords(bytes >>> 2);
        byte[] c = chunkOf(wid);
        int base = byteOff(wid);
        INT_LE.set(c, base, packLpcHdr(1, hasTerm, pBits, nonEmpty));
        if (pBits > 0) writeBitPrefixFromKey(c, base + LPC_PFX_OFF, s0, relStartBit, pBits);
        if (hasTerm) INT_LE.set(c, lpcTermOff(base, bitPos, pBits, 1), termId);

        int lChild = c0 > 0 ? buildSubtreeFromSuffixes(leftS, leftV, c0, bitOut + 1, suffixByteBase) : REF_EMPTY;
        int rChild = c1 > 0 ? buildSubtreeFromSuffixes(rightS, rightV, c1, bitOut + 1, suffixByteBase) : REF_EMPTY;
        c = chunkOf(wid);
        int cOff = lpcChildrenOff(base, bitPos, pBits);
        INT_LE.set(c, cOff, lChild);
        INT_LE.set(c, cOff + 4, rChild);
        return makeRef(KIND_LPC, wid);
    }

    /** Count common MSB-first bits between {@code a} and {@code b} starting at bit {@code startBit} up to {@code maxBits}. */
    private static int commonBits(byte[] a, byte[] b, int startBit, int maxBits) {
        int matched = 0;
        int r = startBit & 7;
        int bi = startBit >>> 3;
        if (r != 0 && maxBits > 0) {
            int remInByte = Math.min(8 - r, maxBits);
            int xor = ((a[bi] ^ b[bi]) & 0xFF) & (0xFF >>> r);
            if (xor != 0) {
                int lz = Integer.numberOfLeadingZeros(xor) - 24 - r;
                return Math.min(lz, remInByte);
            }
            matched += remInByte;
            bi++;
        }
        while (matched + 8 <= maxBits) {
            int xor = (a[bi] ^ b[bi]) & 0xFF;
            if (xor != 0) {
                return matched + (Integer.numberOfLeadingZeros(xor) - 24);
            }
            matched += 8;
            bi++;
        }
        if (matched < maxBits) {
            int rem = maxBits - matched;
            int xor = ((a[bi] ^ b[bi]) & 0xFF) & ((0xFF << (8 - rem)) & 0xFF);
            if (xor != 0) {
                return matched + Math.min(rem, Integer.numberOfLeadingZeros(xor) - 24);
            }
            matched += rem;
        }
        return matched;
    }

    // ==================== NodeWH SWAR Helpers ====================

    private static byte computeTag(byte[] key, int off, int len) {
        int h = len * 0x9E3779B1;
        if (len > 0) h ^= (key[off] & 0xFF) * 31;
        if (len > 1) h ^= (key[off + len - 1] & 0xFF) * 131;
        if (len > 3) h ^= (key[off + (len >>> 1)] & 0xFF) * 17;
        h ^= (h >>> 16);
        return (byte) ((h ^ (h >>> 8)) & 0xFF);
    }

    private static int leafFindSlot(NodeWH wh, byte tag, byte[] key, int off, int len) {
        int n = wh.count;
        if (n == 0) return -1;
        byte[] buf = wh.buf;
        int offBase = NodeWH.tagsBytes(wh.cap);
        int aBase = offBase + (wh.cap << 2);
        long pattern = (tag & 0xFFL) * SWAR_ONES;
        int i = 0;
        for (; i + 8 <= n; i += 8) {
            long word = (long) LONG_LE.get(buf, i);
            long xor = word ^ pattern;
            long eq = (xor - SWAR_ONES) & ~xor & SWAR_HIGH;
            while (eq != 0L) {
                int slot = i + (Long.numberOfTrailingZeros(eq) >>> 3);
                int meta = (int) INT_LE.get(buf, offBase + (slot << 2));
                if ((meta & WH_LEN_MASK) == len) {
                    int sOff = aBase + (meta >>> WH_LEN_BITS);
                    if (Arrays.equals(buf, sOff, sOff + len, key, off, off + len)) return slot;
                }
                eq &= eq - 1;
            }
        }
        for (; i < n; i++) {
            if (buf[i] == tag) {
                int meta = (int) INT_LE.get(buf, offBase + (i << 2));
                if ((meta & WH_LEN_MASK) == len) {
                    int sOff = aBase + (meta >>> WH_LEN_BITS);
                    if (Arrays.equals(buf, sOff, sOff + len, key, off, off + len)) return i;
                }
            }
        }
        return -1;
    }

    private static Object leafGet(NodeWH wh, byte[] key, int byteBase) {
        int sLen = key.length - byteBase;
        if (sLen < 0) return null;
        int slot = leafFindSlot(wh, computeTag(key, byteBase, sLen), key, byteBase, sLen);
        return slot >= 0 ? wh.vals[slot] : null;
    }

    private static void ensureLeafSorted(NodeWH wh) {
        if (wh.isSorted() || wh.count <= 1) {
            wh.setSorted(true);
            return;
        }
        int n = wh.count;
        byte[] buf = wh.buf;
        int offBase = NodeWH.tagsBytes(wh.cap);
        int aBase = offBase + (wh.cap << 2);
        int[] metas = new int[n];
        byte[] tags = new byte[n];
        Object[] vals = new Object[n];
        Integer[] order = new Integer[n];
        for (int i = 0; i < n; i++) {
            metas[i] = (int) INT_LE.get(buf, offBase + (i << 2));
            tags[i] = buf[i];
            vals[i] = wh.vals[i];
            order[i] = i;
        }
        Arrays.sort(order, (a, b) -> {
            int ma = metas[a], mb = metas[b];
            int oa = aBase + (ma >>> WH_LEN_BITS), la = ma & WH_LEN_MASK;
            int ob = aBase + (mb >>> WH_LEN_BITS), lb = mb & WH_LEN_MASK;
            return Arrays.compareUnsigned(buf, oa, oa + la, buf, ob, ob + lb);
        });
        for (int i = 0; i < n; i++) {
            int idx = order[i];
            buf[i] = tags[idx];
            INT_LE.set(buf, offBase + (i << 2), metas[idx]);
            wh.vals[i] = vals[idx];
        }
        wh.setSorted(true);
    }

    // ==================== Ordered Iteration ====================

    public void forEach(BiConsumer<String, V> consumer) {
        if (root == REF_EMPTY) return;
        byte[] path = new byte[256];
        walkForEach(root, 0, path, consumer, null);
    }

    public void rangeScan(BiConsumer<byte[], V> consumer) {
        if (root == REF_EMPTY) return;
        byte[] path = new byte[256];
        walkForEach(root, 0, path, null, consumer);
    }

    @SuppressWarnings("unchecked")
    private void walkForEach(int ref, int bitPos, byte[] path,
                             BiConsumer<String, V> strConsumer, BiConsumer<byte[], V> byteConsumer) {
        if (ref == REF_EMPTY) return;
        if (refKind(ref) == KIND_NODEWH) {
            NodeWH wh = leaves[refId(ref)];
            ensureLeafSorted(wh);
            int byteBase = bitPos >>> 3;
            int offBase = NodeWH.tagsBytes(wh.cap);
            int aBase = offBase + (wh.cap << 2);
            for (int i = 0; i < wh.count; i++) {
                int meta = (int) INT_LE.get(wh.buf, offBase + (i << 2));
                int off = aBase + (meta >>> WH_LEN_BITS);
                int len = meta & WH_LEN_MASK;
                int totalLen = byteBase + len;
                if (totalLen > path.length) path = Arrays.copyOf(path, Math.max(totalLen, path.length << 1));
                if (len > 0) System.arraycopy(wh.buf, off, path, byteBase, len);
                if (strConsumer != null) {
                    strConsumer.accept(new String(path, 0, totalLen, StandardCharsets.UTF_8), (V) wh.vals[i]);
                } else {
                    byteConsumer.accept(Arrays.copyOf(path, totalLen), (V) wh.vals[i]);
                }
            }
            return;
        }

        int wid = refId(ref);
        byte[] c = chunkOf(wid);
        int base = byteOff(wid);
        int hdr = (int) INT_LE.get(c, base);
        int pBits = lpcPBits(hdr);
        int stride = lpcStride(hdr);
        boolean hasTerm = lpcHasTerm(hdr);

        int bitOut = bitPos + pBits;
        int byteOut = bitOut >>> 3;
        int rOut = bitOut & 7;
        int needLen = byteOut + 1;
        if (needLen > path.length) path = Arrays.copyOf(path, Math.max(needLen, path.length << 1));

        // Copy bit-prefix into path
        if (pBits > 0) {
            int rIn = bitPos & 7;
            int firstByte = bitPos >>> 3;
            int nBytes = ((rIn + pBits + 7) >>> 3);
            if (rIn == 0) {
                System.arraycopy(c, base + LPC_PFX_OFF, path, firstByte, nBytes);
            } else {
                int keepMask = (0xFF << (8 - rIn)) & 0xFF;
                path[firstByte] = (byte) ((path[firstByte] & keepMask) | (c[base + LPC_PFX_OFF] & 0xFF));
                if (nBytes > 1) {
                    System.arraycopy(c, base + LPC_PFX_OFF + 1, path, firstByte + 1, nBytes - 1);
                }
            }
        }

        if (hasTerm) {
            int tid = (int) INT_LE.get(c, lpcTermOff(base, bitPos, pBits, stride));
            if (strConsumer != null) {
                strConsumer.accept(new String(path, 0, byteOut, StandardCharsets.UTF_8), (V) termVals[tid]);
            } else {
                byteConsumer.accept(Arrays.copyOf(path, byteOut), (V) termVals[tid]);
            }
        }

        int cOff = lpcChildrenOff(base, bitPos, pBits);
        int slots = 1 << stride;
        int shift = 8 - rOut - stride;
        int keepTop = rOut == 0 ? 0 : ((0xFF << (8 - rOut)) & 0xFF);
        byte savedByte = path[byteOut];
        for (int i = 0; i < slots; i++) {
            int child = (int) INT_LE.get(c, cOff + (i << 2));
            if (child == REF_EMPTY) continue;
            path[byteOut] = (byte) ((savedByte & keepTop) | (i << shift));
            walkForEach(child, bitOut + stride, path, strConsumer, byteConsumer);
        }
        path[byteOut] = savedByte;
    }

    // ==================== Stats & Structural Validation ====================

    public record Stats(int lpcNodes, int whLeaves, int[] strideHist, int doubles,
                        double avgLeafFillPct, long liveArenaBytes, long deadArenaBytes) {}

    public Stats stats() {
        int[] counts = new int[2];
        int[] strideHist = new int[9];
        long[] whKeys = new long[1];
        collectStats(root, 0, counts, strideHist, whKeys);
        double fill = counts[1] == 0 ? 0.0 : (100.0 * whKeys[0]) / ((long) counts[1] * leafCap);
        return new Stats(counts[0], counts[1], strideHist, doubleCount, fill, liveArenaBytes, deadArenaBytes);
    }

    private void collectStats(int ref, int bitPos, int[] counts, int[] strideHist, long[] whKeys) {
        if (ref == REF_EMPTY) return;
        if (refKind(ref) == KIND_NODEWH) {
            counts[1]++;
            whKeys[0] += leaves[refId(ref)].count;
            return;
        }
        counts[0]++;
        int wid = refId(ref);
        byte[] c = chunkOf(wid);
        int base = byteOff(wid);
        int hdr = (int) INT_LE.get(c, base);
        int pBits = lpcPBits(hdr);
        int stride = lpcStride(hdr);
        strideHist[stride]++;
        int cOff = lpcChildrenOff(base, bitPos, pBits);
        int slots = 1 << stride;
        for (int i = 0; i < slots; i++) {
            collectStats((int) INT_LE.get(c, cOff + (i << 2)), bitPos + pBits + stride, counts, strideHist, whKeys);
        }
    }

    /** Exhaustively verifies all Lean 4 invariants across the entire tree. */
    public void validate() {
        int[] total = new int[1];
        byte[] path = new byte[256];
        validateNode(root, 0, path, total);
        if (total[0] != size) {
            throw new AssertionError("Total key count mismatch: walked=" + total[0] + ", size=" + size);
        }
    }

    private void validateNode(int ref, int bitPos, byte[] path, int[] total) {
        if (ref == REF_EMPTY) return;
        if (refKind(ref) == KIND_NODEWH) {
            NodeWH wh = leaves[refId(ref)];
            if (wh == null) throw new AssertionError("Null leaf at ref " + ref);
            if (wh.count <= 0 || wh.count > leafCap) {
                throw new AssertionError("Invalid leaf count " + wh.count + " (cap=" + leafCap + ")");
            }
            int byteBase = bitPos >>> 3;
            int rIn = bitPos & 7;
            int offBase = NodeWH.tagsBytes(wh.cap);
            int aBase = offBase + (wh.cap << 2);
            for (int i = 0; i < wh.count; i++) {
                int meta = (int) INT_LE.get(wh.buf, offBase + (i << 2));
                int off = aBase + (meta >>> WH_LEN_BITS);
                int len = meta & WH_LEN_MASK;
                if (rIn > 0) {
                    if (len <= 0) throw new AssertionError("Empty suffix at non-byte-aligned bitPos=" + bitPos);
                    int mask = (0xFF << (8 - rIn)) & 0xFF;
                    if (((wh.buf[off] & 0xFF) & mask) != ((path[byteBase] & 0xFF) & mask)) {
                        throw new AssertionError("Leaf suffix top bits mismatch at bitPos=" + bitPos);
                    }
                }
            }
            total[0] += wh.count;
            return;
        }

        if (refKind(ref) != KIND_LPC) throw new AssertionError("Unknown kind: " + refKind(ref));
        int wid = refId(ref);
        byte[] c = chunkOf(wid);
        int base = byteOff(wid);
        int hdr = (int) INT_LE.get(c, base);
        int pBits = lpcPBits(hdr);
        int stride = lpcStride(hdr);
        boolean hasTerm = lpcHasTerm(hdr);
        int nonEmpty = lpcNonEmpty(hdr);

        int bitOut = bitPos + pBits;
        int byteOut = bitOut >>> 3;
        int rOut = bitOut & 7;

        if (stride < 1 || stride > 8) throw new AssertionError("Invalid stride=" + stride);
        if (rOut + stride > 8) throw new AssertionError("Stride crosses byte boundary: rOut=" + rOut + ", stride=" + stride);
        if (hasTerm && rOut != 0) throw new AssertionError("Terminal value at non-byte-aligned bitOut=" + bitOut);

        if (byteOut + 1 > path.length) path = Arrays.copyOf(path, Math.max(byteOut + 1, path.length << 1));
        if (pBits > 0) {
            int rIn = bitPos & 7;
            int firstByte = bitPos >>> 3;
            int nBytes = ((rIn + pBits + 7) >>> 3);
            if (rIn == 0) {
                System.arraycopy(c, base + LPC_PFX_OFF, path, firstByte, nBytes);
            } else {
                int keepMask = (0xFF << (8 - rIn)) & 0xFF;
                path[firstByte] = (byte) ((path[firstByte] & keepMask) | (c[base + LPC_PFX_OFF] & 0xFF));
                if (nBytes > 1) System.arraycopy(c, base + LPC_PFX_OFF + 1, path, firstByte + 1, nBytes - 1);
            }
        }
        if (hasTerm) total[0]++;

        int cOff = lpcChildrenOff(base, bitPos, pBits);
        int slots = 1 << stride;
        int actualNonEmpty = 0;
        int shift = 8 - rOut - stride;
        int keepTop = rOut == 0 ? 0 : ((0xFF << (8 - rOut)) & 0xFF);
        byte savedByte = path[byteOut];
        for (int i = 0; i < slots; i++) {
            int child = (int) INT_LE.get(c, cOff + (i << 2));
            if (child != REF_EMPTY) {
                actualNonEmpty++;
                path[byteOut] = (byte) ((savedByte & keepTop) | (i << shift));
                validateNode(child, bitOut + stride, path, total);
            }
        }
        path[byteOut] = savedByte;
        if (actualNonEmpty != nonEmpty) {
            throw new AssertionError("nonEmpty mismatch: hdr=" + nonEmpty + ", actual=" + actualNonEmpty);
        }
    }
}

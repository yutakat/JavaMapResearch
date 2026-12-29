package io.github.maps.impl.hot;

import jdk.incubator.vector.ByteVector;
import jdk.incubator.vector.ShortVector;
import jdk.incubator.vector.VectorSpecies;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.util.Arrays;
import java.util.Objects;
import java.util.function.BiConsumer;

/**
 * **Burst-HOT ({@code BurstHotMap<V>})** — Arena-packed Height Optimized Trie internal nodes
 * ({@code TAG_SINGLE} / {@code TAG_MULTI}, fanout {@code 2..32}, SWAR SPK search,
 * {@code DIRECT_SHIFT} + {@code Long.compress} BMI2 {@code PEXT}) over flat unsorted SWAR
 * {@code NodeWH} leaves ({@code B = 64}) with **per-leaf Longest Common Prefix ({@code leafLcp})**
 * compression.
 *
 * <p>Combines:
 * <ul>
 *   <li>**Height 2 at 65K / Height 3 at 512K**: ~70 L1-resident arena-packed HOT nodes at 65K.</li>
 *   <li>**Multi-byte non-contiguous discriminative bit extraction**: 1-hop routing across 1–8 bytes
 *       (skipping constant ASCII nibbles and hex gaps automatically).</li>
 *   <li>**Full prefix compression on long keys ({@code URL}, {@code ZIPF_TEXT})**: Each {@code NodeWH}
 *       stores the shared {@code leafLcp} once per ~43 keys and only raw suffixes per entry.</li>
 * </ul>
 */
public final class BurstHotMap<V> {

    public static final int DEFAULT_LEAF_CAP = 64;

    static final int MAX_FANOUT = 32;
    static final int SPK_8 = 0;
    static final int SPK_16 = 1;
    static final int SPK_32 = 2;
    static final int DIRECT_SHIFT_BIT = 1 << 14;

    private static final VarHandle INT_LE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LONG_BE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.BIG_ENDIAN);

    private static final VectorSpecies<Byte> BYTE_256 = ByteVector.SPECIES_256;
    private static final VectorSpecies<Short> SHORT_256 = ShortVector.SPECIES_256;

    private static final long SWAR_ONES = 0x0101_0101_0101_0101L;
    private static final long SWAR_HIGH = 0x8080_8080_8080_8080L;

    private static final int TAG_SHIFT = 29;
    private static final int ID_MASK = (1 << TAG_SHIFT) - 1;

    static final int REF_EMPTY  = 0;
    static final int TAG_NODEWH = 1;
    static final int TAG_SINGLE = 2;
    static final int TAG_MULTI  = 3;

    // 4-byte-aligned bump arena (64 KiB chunks)
    private static final int CHUNK_SHIFT = 14;
    private static final int CHUNK_WORDS = 1 << CHUNK_SHIFT;
    private static final int CHUNK_WORD_MASK = CHUNK_WORDS - 1;
    private static final int CHUNK_BYTES = CHUNK_WORDS << 2;

    private static final int SINGLE_MASK_OFF = 4;
    private static final int SINGLE_SPK_OFF  = 12;
    private static final int MULTI_MASK_OFF  = 4;
    private static final int MULTI_BOFF_OFF  = 12;

    private static final int WH_LEN_BITS = 13;
    private static final int WH_LEN_MASK = (1 << WH_LEN_BITS) - 1;
    private static final int WH_MAX_OFF = (1 << (31 - WH_LEN_BITS)) - 1;
    private static final int WH_FLAG_SORTED = 1 << 30;
    private static final byte[] EMPTY_BYTES = new byte[0];

    private static final class NodeWH {
        byte[] lcp;
        int minBit; // all keys in this leaf agree on bits [0 .. minBit - 1]
        int count;
        int cap;
        int arenaPos;
        int meta;
        Object[] vals;
        byte[] buf;

        NodeWH(byte[] lcp, int minBit, int initCap, int initArenaCap, boolean sorted) {
            this.lcp = lcp;
            this.minBit = minBit;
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

        /** Shrinks {@code lcp} from {@code lcp.length} to {@code newLcpLen}, prepending the delta to all existing suffixes. */
        void shrinkLcp(int newLcpLen) {
            int oldLcpLen = lcp.length;
            int delta = oldLcpLen - newLcpLen;
            if (delta <= 0) return;
            byte[] oldLcp = this.lcp;
            int n = this.count;
            int curCap = this.cap;
            int offBase = tagsBytes(curCap);
            int aBase = offBase + (curCap << 2);
            int newTotalBytes = arenaPos + n * delta;
            byte[] newBuf = new byte[aBase + Math.max(newTotalBytes + 24, buf.length - aBase)];
            int dst = 0;
            for (int i = 0; i < n; i++) {
                int m = (int) INT_LE.get(buf, offBase + (i << 2));
                int sOff = m >>> WH_LEN_BITS;
                int sLen = m & WH_LEN_MASK;
                int nLen = delta + sLen;
                System.arraycopy(oldLcp, newLcpLen, newBuf, aBase + dst, delta);
                if (sLen > 0) System.arraycopy(buf, aBase + sOff, newBuf, aBase + dst + delta, sLen);
                newBuf[i] = tagOfBytes(newBuf, aBase + dst, nLen);
                INT_LE.set(newBuf, offBase + (i << 2), (dst << WH_LEN_BITS) | nLen);
                dst += nLen;
            }
            this.lcp = newLcpLen > 0 ? Arrays.copyOf(oldLcp, newLcpLen) : EMPTY_BYTES;
            this.buf = newBuf;
            this.arenaPos = dst;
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

    public record Stats(int size, int singleNodes, int multiNodes, int whLeaves, int maxDepth, double avgLeafFill) {}

    private final int leafCap;
    private final boolean useAvx2;
    private byte[][] nodeChunks = new byte[8][];
    private int nodeChunkCount = 0;
    private int nextWord = 1;

    private NodeWH[] whNodes = new NodeWH[16];
    private int whCount = 0;
    private int[] whFree = new int[16];
    private int whFreeTop = 0;

    private int root = REF_EMPTY;
    private int size = 0;

    private boolean splitOccurred;
    private int splitBit;
    private int splitLeftRef;
    private int splitRightRef;

    public BurstHotMap() { this(DEFAULT_LEAF_CAP, false); }

    public BurstHotMap(int leafCap) { this(leafCap, false); }

    public BurstHotMap(int leafCap, boolean useAvx2) {
        if (leafCap < 2 || leafCap > 256) throw new IllegalArgumentException("leafCap: " + leafCap);
        this.leafCap = leafCap;
        this.useAvx2 = useAvx2;
        allocNodeChunk();
    }

    private void allocNodeChunk() {
        if (nodeChunkCount == nodeChunks.length) nodeChunks = Arrays.copyOf(nodeChunks, nodeChunks.length << 1);
        nodeChunks[nodeChunkCount++] = new byte[CHUNK_BYTES];
    }

    private int allocWords(int words) {
        int curChunk = nextWord >>> CHUNK_SHIFT;
        int off = nextWord & CHUNK_WORD_MASK;
        if (off + words > CHUNK_WORDS) {
            nextWord = (curChunk + 1) << CHUNK_SHIFT;
            curChunk++;
        }
        while (curChunk >= nodeChunkCount) allocNodeChunk();
        int id = nextWord;
        nextWord += words;
        return id;
    }

    private int allocWh(byte[] lcp, int minBit, int initCap, int initArena, boolean sorted) {
        int id;
        if (whFreeTop > 0) {
            id = whFree[--whFreeTop];
        } else {
            if (whCount == whNodes.length) whNodes = Arrays.copyOf(whNodes, whNodes.length << 1);
            id = whCount++;
        }
        whNodes[id] = new NodeWH(lcp, minBit, initCap, initArena, sorted);
        return id;
    }

    private void freeWh(int id) {
        whNodes[id] = null;
        if (whFreeTop == whFree.length) whFree = Arrays.copyOf(whFree, whFree.length << 1);
        whFree[whFreeTop++] = id;
    }

    private static int makeRef(int tag, int id) { return (tag << TAG_SHIFT) | (id & ID_MASK); }
    private static int refTag(int ref) { return ref >>> TAG_SHIFT; }
    private static int refId(int ref) { return ref & ID_MASK; }
    private static int ceil4(int n) { return (n + 3) & ~3; }

    private static int spkWordsFor(int count, int spkW) {
        return switch (spkW) {
            case SPK_8 -> (count + 7) >>> 3;
            case SPK_16 -> (count + 3) >>> 2;
            default -> (count + 1) >>> 1;
        };
    }

    private static int spkWidthForBits(int bits) {
        if (bits <= 8) return SPK_8;
        if (bits <= 16) return SPK_16;
        return SPK_32;
    }

    private static int bitAt(byte[] key, int bitPos) {
        int bi = bitPos >>> 3;
        if (bi >= key.length) return 0;
        return ((key[bi] & 0xFF) >>> (7 - (bitPos & 7))) & 1;
    }

    private static int firstDiffBit(byte[] a, byte[] b) {
        int minLen = Math.min(a.length, b.length);
        for (int i = 0; i < minLen; i++) {
            int xor = (a[i] ^ b[i]) & 0xFF;
            if (xor != 0) return (i << 3) + (Integer.numberOfLeadingZeros(xor) - 24);
        }
        if (a.length == b.length) return -1;
        byte[] longer = a.length > b.length ? a : b;
        for (int i = minLen; i < longer.length; i++) {
            int v = longer[i] & 0xFF;
            if (v != 0) return (i << 3) + (Integer.numberOfLeadingZeros(v) - 24);
        }
        return (minLen << 3) + 7;
    }

    private static long loadBE64Bytes(byte[] key, int baseByte) {
        int rem = key.length - baseByte;
        if (rem >= 8) {
            return (long) LONG_BE.get(key, baseByte);
        }
        long w = 0L;
        for (int i = 0; i < rem; i++) w |= (key[baseByte + i] & 0xFFL) << (56 - (i << 3));
        return w;
    }

    private static long loadBE64Ascii(String key, int keyLen, int baseByte) {
        int rem = keyLen - baseByte;
        if (rem >= 8) {
            return ((key.charAt(baseByte) & 0xFFL) << 56)
                    | ((key.charAt(baseByte + 1) & 0xFFL) << 48)
                    | ((key.charAt(baseByte + 2) & 0xFFL) << 40)
                    | ((key.charAt(baseByte + 3) & 0xFFL) << 32)
                    | ((key.charAt(baseByte + 4) & 0xFFL) << 24)
                    | ((key.charAt(baseByte + 5) & 0xFFL) << 16)
                    | ((key.charAt(baseByte + 6) & 0xFFL) << 8)
                    | (key.charAt(baseByte + 7) & 0xFFL);
        }
        long w = 0L;
        for (int i = 0; i < rem; i++) w |= (key.charAt(baseByte + i) & 0xFFL) << (56 - (i << 3));
        return w;
    }

    // ==================== Arena SWAR & AVX2 Vector SPK Search ====================

    private int searchSpk(byte[] slab, int spkOff, int cnt, int spkW, int dense) {
        if (useAvx2) {
            return switch (spkW) {
                case SPK_8 -> searchSpk8Avx2(slab, spkOff, cnt, dense);
                case SPK_16 -> searchSpk16Avx2(slab, spkOff, cnt, dense);
                default -> searchSpk32Arena(slab, spkOff, cnt, dense);
            };
        }
        return searchSpkArena(slab, spkOff, cnt, spkW, dense);
    }

    private static int searchSpk8Avx2(byte[] slab, int spkOff, int cnt, int dense) {
        if (spkOff + 32 > slab.length) return searchSpk8Arena(slab, spkOff, cnt, dense);
        ByteVector v = ByteVector.fromArray(BYTE_256, slab, spkOff);
        long mask = v.and((byte) (~dense)).eq((byte) 0).toLong();
        long valid = (cnt == 32) ? 0xFFFF_FFFFL : ((1L << cnt) - 1L);
        long matched = mask & valid;
        return matched != 0L ? (63 - Long.numberOfLeadingZeros(matched)) : 0;
    }

    private static int searchSpk16Avx2(byte[] slab, int spkOff, int cnt, int dense) {
        if (spkOff + 64 > slab.length) return searchSpk16Arena(slab, spkOff, cnt, dense);
        short notD = (short) (~dense);
        if (cnt > 16) {
            ShortVector hi = ByteVector.fromArray(BYTE_256, slab, spkOff + 32).reinterpretAsShorts();
            long hiMask = hi.and(notD).eq((short) 0).toLong();
            long hiValid = (cnt == 32) ? 0xFFFFL : ((1L << (cnt - 16)) - 1L);
            long matched = hiMask & hiValid;
            if (matched != 0L) return 16 + (63 - Long.numberOfLeadingZeros(matched));
        }
        ShortVector lo = ByteVector.fromArray(BYTE_256, slab, spkOff).reinterpretAsShorts();
        long loMask = lo.and(notD).eq((short) 0).toLong();
        long loValid = (cnt >= 16) ? 0xFFFFL : ((1L << cnt) - 1L);
        long matched = loMask & loValid;
        return matched != 0L ? (63 - Long.numberOfLeadingZeros(matched)) : 0;
    }

    private static int searchSpkArena(byte[] slab, int spkOff, int cnt, int spkW, int dense) {
        return switch (spkW) {
            case SPK_8 -> searchSpk8Arena(slab, spkOff, cnt, dense);
            case SPK_16 -> searchSpk16Arena(slab, spkOff, cnt, dense);
            default -> searchSpk32Arena(slab, spkOff, cnt, dense);
        };
    }

    private static int searchSpk8Arena(byte[] slab, int spkOff, int cnt, int dense) {
        long notD = ((~dense) & 0xFFL) * 0x0101_0101_0101_0101L;
        long laneMask = 0x8080_8080_8080_8080L >>> (((-cnt) & 7) << 3);
        for (int w = (cnt - 1) >>> 3; w >= 0; w--) {
            long diff = ((long) LONG_LE.get(slab, spkOff + (w << 3))) & notD;
            long nonZero = ((diff & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | diff;
            long matched = (~nonZero) & laneMask;
            if (matched != 0L) return (w << 3) + 7 - (Long.numberOfLeadingZeros(matched) >>> 3);
            laneMask = 0x8080_8080_8080_8080L;
        }
        return 0;
    }

    private static int searchSpk16Arena(byte[] slab, int spkOff, int cnt, int dense) {
        long notD = ((~dense) & 0xFFFFL) * 0x0001_0001_0001_0001L;
        long laneMask = 0x8000_8000_8000_8000L >>> (((-cnt) & 3) << 4);
        for (int w = (cnt - 1) >>> 2; w >= 0; w--) {
            long diff = ((long) LONG_LE.get(slab, spkOff + (w << 3))) & notD;
            long nonZero = ((diff & 0x7FFF_7FFF_7FFF_7FFFL) + 0x7FFF_7FFF_7FFF_7FFFL) | diff;
            long matched = (~nonZero) & laneMask;
            if (matched != 0L) return (w << 2) + 3 - (Long.numberOfLeadingZeros(matched) >>> 4);
            laneMask = 0x8000_8000_8000_8000L;
        }
        return 0;
    }

    private static int searchSpk32Arena(byte[] slab, int spkOff, int cnt, int dense) {
        long notD = ((~dense) & 0x7FFF_FFFFL) * 0x0000_0001_0000_0001L;
        long laneMask = 0x8000_0000_8000_0000L >>> ((cnt & 1) << 5);
        for (int w = (cnt - 1) >>> 1; w >= 0; w--) {
            long diff = ((long) LONG_LE.get(slab, spkOff + (w << 3))) & notD;
            long matched = (~(diff + 0x7FFF_FFFF_7FFF_FFFFL)) & laneMask;
            if (matched != 0L) return (w << 1) + (matched < 0L ? 1 : 0);
            laneMask = 0x8000_0000_8000_0000L;
        }
        return 0;
    }

    // ==================== Public Lookup API ====================

    public int size() { return size; }
    public boolean isEmpty() { return size == 0; }

    public V get(String key) {
        if (key == null || root == REF_EMPTY) return null;
        int len = key.length();
        for (int i = 0; i < len; i++) {
            if (key.charAt(i) >= 0x80) return getBytes(key.getBytes(StandardCharsets.UTF_8));
        }
        return getAscii(key, len);
    }

    @SuppressWarnings("unchecked")
    public V getBytes(byte[] key) {
        if (root == REF_EMPTY) return null;
        int ref = root;
        while (true) {
            int tag = refTag(ref);
            int id = refId(ref);
            if (tag == TAG_NODEWH) {
                NodeWH wh = whNodes[id];
                byte[] lcp = wh.lcp;
                int lcpLen = lcp.length;
                if (key.length < lcpLen) return null;
                if (lcpLen > 0 && !Arrays.equals(lcp, 0, lcpLen, key, 0, lcpLen)) return null;
                int rem = key.length - lcpLen;
                int slot = findSlotInWhBytes(wh, tagOfBytes(key, lcpLen, rem), key, lcpLen, rem);
                return slot >= 0 ? (V) wh.vals[slot] : null;
            }
            byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
            int base = (id & CHUNK_WORD_MASK) << 2;
            int meta = (int) INT_LE.get(slab, base);
            int cnt = meta & 0x3F;
            int spkW = (meta >>> 6) & 3;
            int dense;
            int spkOff;
            if (tag == TAG_SINGLE) {
                long mask = (long) LONG_LE.get(slab, base + SINGLE_MASK_OFF);
                long word = loadBE64Bytes(key, meta >>> 15);
                dense = (meta & DIRECT_SHIFT_BIT) != 0
                        ? (int) ((word & mask) >>> ((meta >>> 8) & 0x3F))
                        : (int) Long.compress(word, mask);
                spkOff = base + SINGLE_SPK_OFF;
            } else {
                int numBytes = (meta >>> 8) & 0x1F;
                dense = extractMultiBytes(slab, base, meta, numBytes, key);
                spkOff = base + MULTI_BOFF_OFF + (numBytes << 2) + ceil4(numBytes);
            }
            int idx = searchSpk(slab, spkOff, cnt, spkW, dense);
            int childrenOff = spkOff + (spkWordsFor(cnt, spkW) << 3);
            ref = (int) INT_LE.get(slab, childrenOff + (idx << 2));
        }
    }

    @SuppressWarnings("unchecked")
    private V getAscii(String key, int keyLen) {
        int ref = root;
        while (true) {
            int tag = refTag(ref);
            int id = refId(ref);
            if (tag == TAG_NODEWH) {
                NodeWH wh = whNodes[id];
                byte[] lcp = wh.lcp;
                int lcpLen = lcp.length;
                if (keyLen < lcpLen) return null;
                if (lcpLen > 0 && !equalsAscii(lcp, 0, key, 0, lcpLen)) return null;
                int rem = keyLen - lcpLen;
                int slot = findSlotInWhAscii(wh, tagOfAscii(key, lcpLen, rem), key, lcpLen, rem);
                return slot >= 0 ? (V) wh.vals[slot] : null;
            }
            byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
            int base = (id & CHUNK_WORD_MASK) << 2;
            int meta = (int) INT_LE.get(slab, base);
            int cnt = meta & 0x3F;
            int spkW = (meta >>> 6) & 3;
            int dense;
            int spkOff;
            if (tag == TAG_SINGLE) {
                long mask = (long) LONG_LE.get(slab, base + SINGLE_MASK_OFF);
                long word = loadBE64Ascii(key, keyLen, meta >>> 15);
                dense = (meta & DIRECT_SHIFT_BIT) != 0
                        ? (int) ((word & mask) >>> ((meta >>> 8) & 0x3F))
                        : (int) Long.compress(word, mask);
                spkOff = base + SINGLE_SPK_OFF;
            } else {
                int numBytes = (meta >>> 8) & 0x1F;
                dense = extractMultiAscii(slab, base, meta, numBytes, key, keyLen);
                spkOff = base + MULTI_BOFF_OFF + (numBytes << 2) + ceil4(numBytes);
            }
            int idx = searchSpk(slab, spkOff, cnt, spkW, dense);
            int childrenOff = spkOff + (spkWordsFor(cnt, spkW) << 3);
            ref = (int) INT_LE.get(slab, childrenOff + (idx << 2));
        }
    }

    private static int extractMultiBytes(byte[] slab, int base, int meta, int numBytes, byte[] key) {
        int bOffBase = base + MULTI_BOFF_OFF;
        if ((meta & (1 << 18)) != 0) {
            long gathered = 0L;
            int kLen = key.length;
            for (int i = 0; i < numBytes; i++) {
                int bo = (int) INT_LE.get(slab, bOffBase + (i << 2));
                if (bo < kLen) gathered |= (key[bo] & 0xFFL) << (56 - (i << 3));
            }
            return (int) Long.compress(gathered, (long) LONG_LE.get(slab, base + MULTI_MASK_OFF));
        }
        int bMaskBase = bOffBase + (numBytes << 2);
        int dense = 0;
        int kLen = key.length;
        for (int i = 0; i < numBytes; i++) {
            int bo = (int) INT_LE.get(slab, bOffBase + (i << 2));
            int bm = slab[bMaskBase + i] & 0xFF;
            int b = bo < kLen ? (key[bo] & 0xFF) : 0;
            dense = (dense << Integer.bitCount(bm)) | Integer.compress(b, bm);
        }
        return dense;
    }

    private static int extractMultiAscii(byte[] slab, int base, int meta, int numBytes, String key, int kLen) {
        int bOffBase = base + MULTI_BOFF_OFF;
        if ((meta & (1 << 18)) != 0) {
            long gathered = 0L;
            for (int i = 0; i < numBytes; i++) {
                int bo = (int) INT_LE.get(slab, bOffBase + (i << 2));
                if (bo < kLen) gathered |= (key.charAt(bo) & 0xFFL) << (56 - (i << 3));
            }
            return (int) Long.compress(gathered, (long) LONG_LE.get(slab, base + MULTI_MASK_OFF));
        }
        int bMaskBase = bOffBase + (numBytes << 2);
        int dense = 0;
        for (int i = 0; i < numBytes; i++) {
            int bo = (int) INT_LE.get(slab, bOffBase + (i << 2));
            int bm = slab[bMaskBase + i] & 0xFF;
            int b = bo < kLen ? (key.charAt(bo) & 0xFF) : 0;
            dense = (dense << Integer.bitCount(bm)) | Integer.compress(b, bm);
        }
        return dense;
    }

    // ==================== Dynamic Put with Path-Bound Leaf Absorption & Split ====================

    public V put(String key, V value) {
        Objects.requireNonNull(key, "key");
        Objects.requireNonNull(value, "value");
        return putBytes(key.getBytes(StandardCharsets.UTF_8), value);
    }

    @SuppressWarnings("unchecked")
    public V putBytes(byte[] key, V value) {
        Objects.requireNonNull(key, "key");
        Objects.requireNonNull(value, "value");
        if (root == REF_EMPTY) {
            int whId = allocWh(key.length > 0 ? key.clone() : EMPTY_BYTES, 0, 4, 16, true);
            whNodes[whId].appendEntry(tagOfBytes(EMPTY_BYTES, 0, 0), EMPTY_BYTES, 0, 0, value, leafCap);
            whNodes[whId].setSorted(true);
            root = makeRef(TAG_NODEWH, whId);
            size = 1;
            return null;
        }

        // Phase 1: descend to candidate NodeWH leaf
        int cur = root;
        while (refTag(cur) != TAG_NODEWH) {
            cur = descendOne(cur, key);
        }

        int whId = refId(cur);
        NodeWH wh = whNodes[whId];
        byte[] lcp = wh.lcp;
        int lcpLen = lcp.length;

        // Check exact match if key shares wh.lcp
        if (key.length >= lcpLen && (lcpLen == 0 || Arrays.equals(lcp, 0, lcpLen, key, 0, lcpLen))) {
            int rem = key.length - lcpLen;
            byte kt = tagOfBytes(key, lcpLen, rem);
            int slot = findSlotInWhBytes(wh, kt, key, lcpLen, rem);
            if (slot >= 0) {
                V old = (V) wh.vals[slot];
                wh.vals[slot] = value;
                return old;
            }
        }

        // Check prefix invariant against wh's representative key (entry 0):
        // All keys in wh agree on [0 .. wh.minBit - 1].
        byte[] repKey = reconstructEntryKey(wh, 0);
        int mBit = firstDiffBit(repKey, key);
        if (mBit < 0) {
            V old = (V) wh.vals[0];
            wh.vals[0] = value;
            return old;
        }

        if (mBit < wh.minBit) {
            // Key diverged above wh's own bit-prefix -> insert new 1-key NodeWH at mBit!
            int newWhId = allocWh(key.length > 0 ? key.clone() : EMPTY_BYTES, mBit + 1, 4, 16, true);
            whNodes[newWhId].appendEntry(tagOfBytes(EMPTY_BYTES, 0, 0), EMPTY_BYTES, 0, 0, value, leafCap);
            whNodes[newWhId].setSorted(true);
            int newLeafRef = makeRef(TAG_NODEWH, newWhId);
            splitOccurred = false;
            int res = insertAt(root, mBit, newLeafRef, key);
            root = splitOccurred ? createTwoEntry(splitBit, splitLeftRef, splitRightRef) : res;
            size++;
            return null;
        }

        // Normal case (mBit >= wh.minBit): key belongs inside wh's bit-prefix!
        if (wh.count < leafCap) {
            int newLcpLen = commonPrefixLen(lcp, key);
            if (newLcpLen < lcpLen) wh.shrinkLcp(newLcpLen);
            int rem = key.length - newLcpLen;
            wh.appendEntry(tagOfBytes(key, newLcpLen, rem), key, newLcpLen, rem, value, leafCap);
            size++;
            return null;
        }

        // Leaf overflow (wh.count == leafCap): split wh into (leftWh, rightWh) at MSB differing bit >= wh.minBit!
        int n = wh.count + 1;
        byte[][] fullKeys = new byte[n][];
        Object[] vals = new Object[n];
        extractFullKeys(wh, fullKeys, vals);
        fullKeys[wh.count] = key;
        vals[wh.count] = value;

        byte[] minK = fullKeys[0], maxK = fullKeys[0];
        for (int i = 1; i < n; i++) {
            if (Arrays.compareUnsigned(fullKeys[i], minK) < 0) minK = fullKeys[i];
            if (Arrays.compareUnsigned(fullKeys[i], maxK) > 0) maxK = fullKeys[i];
        }
        int leafSplitBit = firstDiffBit(minK, maxK);

        int lc = 0, rc = 0;
        for (int i = 0; i < n; i++) {
            if (bitAt(fullKeys[i], leafSplitBit) == 0) lc++; else rc++;
        }
        byte[][] lKeys = new byte[lc][]; Object[] lVals = new Object[lc];
        byte[][] rKeys = new byte[rc][]; Object[] rVals = new Object[rc];
        int li = 0, ri = 0;
        for (int i = 0; i < n; i++) {
            if (bitAt(fullKeys[i], leafSplitBit) == 0) { lKeys[li] = fullKeys[i]; lVals[li++] = vals[i]; }
            else { rKeys[ri] = fullKeys[i]; rVals[ri++] = vals[i]; }
        }
        freeWh(whId);
        int leftRef = buildWhFromFullKeys(lKeys, lVals, lc, leafSplitBit + 1);
        int rightRef = buildWhFromFullKeys(rKeys, rVals, rc, leafSplitBit + 1);

        if (refTag(root) == TAG_NODEWH) {
            root = createTwoEntry(leafSplitBit, leftRef, rightRef);
        } else {
            splitOccurred = false;
            int res = replaceLeafWithSplit(root, leafSplitBit, leftRef, rightRef, lKeys[0]);
            root = splitOccurred ? createTwoEntry(splitBit, splitLeftRef, splitRightRef) : res;
        }
        size++;
        return null;
    }

    private int buildWhFromFullKeys(byte[][] keys, Object[] vals, int n, int minBit) {
        int lcpLen = keys[0].length;
        for (int i = 1; i < n && lcpLen > 0; i++) {
            lcpLen = commonPrefixLen(keys[0], lcpLen, keys[i]);
        }
        byte[] lcp = lcpLen > 0 ? Arrays.copyOf(keys[0], lcpLen) : EMPTY_BYTES;
        int totalSuf = 0;
        for (int i = 0; i < n; i++) totalSuf += keys[i].length - lcpLen;
        int whId = allocWh(lcp, minBit, Math.min(leafCap, n + 4), totalSuf + 24, false);
        NodeWH wh = whNodes[whId];
        for (int i = 0; i < n; i++) {
            byte[] k = keys[i];
            int rem = k.length - lcpLen;
            wh.appendEntry(tagOfBytes(k, lcpLen, rem), k, lcpLen, rem, vals[i], leafCap);
        }
        return makeRef(TAG_NODEWH, whId);
    }

    private static int commonPrefixLen(byte[] a, byte[] b) {
        return commonPrefixLen(a, a.length, b);
    }

    private static int commonPrefixLen(byte[] a, int aLen, byte[] b) {
        int lim = Math.min(aLen, b.length);
        int i = 0;
        while (i < lim && a[i] == b[i]) i++;
        return i;
    }

    /** Descends to the leaf matching {@code routeKey} and replaces it with {@code SplitResult(sBit, leftRef, rightRef)}. */
    private int replaceLeafWithSplit(int ref, int sBit, int leftRef, int rightRef, byte[] routeKey) {
        int tag = refTag(ref);
        if (tag == TAG_NODEWH) {
            splitOccurred = true;
            splitBit = sBit;
            splitLeftRef = leftRef;
            splitRightRef = rightRef;
            return REF_EMPTY;
        }
        int id = refId(ref);
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int meta = (int) INT_LE.get(slab, base);
        int cnt = meta & 0x3F;
        int spkW = (meta >>> 6) & 3;
        int spkOff = (tag == TAG_SINGLE)
                ? base + SINGLE_SPK_OFF
                : base + MULTI_BOFF_OFF + (((meta >>> 8) & 0x1F) << 2) + ceil4((meta >>> 8) & 0x1F);
        int childrenOff = spkOff + (spkWordsFor(cnt, spkW) << 3);

        int dense;
        if (tag == TAG_SINGLE) {
            long mask = (long) LONG_LE.get(slab, base + SINGLE_MASK_OFF);
            long word = loadBE64Bytes(routeKey, meta >>> 15);
            dense = (meta & DIRECT_SHIFT_BIT) != 0
                    ? (int) ((word & mask) >>> ((meta >>> 8) & 0x3F))
                    : (int) Long.compress(word, mask);
        } else {
            dense = extractMultiBytes(slab, base, meta, (meta >>> 8) & 0x1F, routeKey);
        }
        int idx = searchSpkArena(slab, spkOff, cnt, spkW, dense);
        int childRef = (int) INT_LE.get(slab, childrenOff + (idx << 2));
        int nextChild = replaceLeafWithSplit(childRef, sBit, leftRef, rightRef, routeKey);
        if (!splitOccurred) {
            if (nextChild != childRef) {
                byte[] curSlab = nodeChunks[id >>> CHUNK_SHIFT];
                INT_LE.set(curSlab, childrenOff + (idx << 2), nextChild);
            }
            return ref;
        }
        int sb = splitBit;
        int sl = splitLeftRef;
        int sr = splitRightRef;
        splitOccurred = false;
        int[] discBits = extractDiscBits(tag, slab, base, meta);
        int[] rawSpks = unpackRawSpks(tag, slab, base, meta, spkOff, cnt, spkW);
        return integrateSplitChild(discBits, rawSpks, readChildren(slab, childrenOff, cnt), cnt, idx, sb, sl, sr);
    }

    private int descendOne(int ref, byte[] key) {
        int tag = refTag(ref);
        int id = refId(ref);
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int meta = (int) INT_LE.get(slab, base);
        int cnt = meta & 0x3F;
        int spkW = (meta >>> 6) & 3;
        int dense;
        int spkOff;
        if (tag == TAG_SINGLE) {
            long mask = (long) LONG_LE.get(slab, base + SINGLE_MASK_OFF);
            long word = loadBE64Bytes(key, meta >>> 15);
            dense = (meta & DIRECT_SHIFT_BIT) != 0
                    ? (int) ((word & mask) >>> ((meta >>> 8) & 0x3F))
                    : (int) Long.compress(word, mask);
            spkOff = base + SINGLE_SPK_OFF;
        } else {
            int numBytes = (meta >>> 8) & 0x1F;
            dense = extractMultiBytes(slab, base, meta, numBytes, key);
            spkOff = base + MULTI_BOFF_OFF + (numBytes << 2) + ceil4(numBytes);
        }
        int idx = searchSpkArena(slab, spkOff, cnt, spkW, dense);
        int childrenOff = spkOff + (spkWordsFor(cnt, spkW) << 3);
        return (int) INT_LE.get(slab, childrenOff + (idx << 2));
    }

    private int insertAt(int ref, int mBit, int newLeafRef, byte[] key) {
        int tag = refTag(ref);
        if (tag == TAG_NODEWH) {
            boolean newBit = bitAt(key, mBit) != 0;
            return createTwoEntry(mBit, newBit ? ref : newLeafRef, newBit ? newLeafRef : ref);
        }
        int id = refId(ref);
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int meta = (int) INT_LE.get(slab, base);
        int cnt = meta & 0x3F;
        int spkW = (meta >>> 6) & 3;

        int[] discBits = extractDiscBits(tag, slab, base, meta);
        if (mBit < discBits[0]) {
            boolean newBit = bitAt(key, mBit) != 0;
            return createTwoEntry(mBit, newBit ? ref : newLeafRef, newBit ? newLeafRef : ref);
        }

        int spkOff = (tag == TAG_SINGLE)
                ? base + SINGLE_SPK_OFF
                : base + MULTI_BOFF_OFF + (((meta >>> 8) & 0x1F) << 2) + ceil4((meta >>> 8) & 0x1F);
        int childrenOff = spkOff + (spkWordsFor(cnt, spkW) << 3);
        int dense = extractDenseRaw(discBits, key);
        int[] rawSpks = unpackRawSpks(tag, slab, base, meta, spkOff, cnt, spkW);
        int idx = searchRawSpks(rawSpks, cnt, dense);

        int bitsAbove = 0;
        while (bitsAbove < discBits.length && discBits[bitsAbove] < mBit) bitsAbove++;
        int shift = discBits.length - bitsAbove;
        int prefixMask = bitsAbove == 0 ? 0 : (((1 << bitsAbove) - 1) << shift);
        int targetPrefix = rawSpks[idx] & prefixMask;
        int lo = idx;
        while (lo > 0 && (rawSpks[lo - 1] & prefixMask) == targetPrefix) lo--;
        int hi = idx;
        while (hi + 1 < cnt && (rawSpks[hi + 1] & prefixMask) == targetPrefix) hi++;

        if (lo == hi) {
            int childRef = (int) INT_LE.get(slab, childrenOff + (lo << 2));
            if (refTag(childRef) != TAG_NODEWH && mBit >= minDiscBitOf(childRef)) {
                int nextChild = insertAt(childRef, mBit, newLeafRef, key);
                if (!splitOccurred) {
                    if (nextChild != childRef) {
                        byte[] curSlab = nodeChunks[id >>> CHUNK_SHIFT];
                        INT_LE.set(curSlab, childrenOff + (lo << 2), nextChild);
                    }
                    return ref;
                }
                int sb = splitBit, sl = splitLeftRef, sr = splitRightRef;
                splitOccurred = false;
                return integrateSplitChild(discBits, rawSpks, readChildren(slab, childrenOff, cnt), cnt, lo, sb, sl, sr);
            }
        }
        boolean newBit = bitAt(key, mBit) != 0;
        return integrateNewEntry(discBits, rawSpks, readChildren(slab, childrenOff, cnt), cnt, lo, hi, mBit, newBit, newLeafRef);
    }

    private int integrateSplitChild(int[] discBits, int[] rawSpks, int[] children, int cnt,
                                    int pos, int sBit, int leftChild, int rightChild) {
        int[] merged = insertDiscBit(discBits, sBit, rawSpks, cnt);
        int bitPos = findBitIndex(merged, sBit);
        int bitMask = 1 << (merged.length - 1 - bitPos);
        int baseSpk = rawSpks[pos];

        int newCnt = cnt + 1;
        int[] newSpks = new int[newCnt];
        int[] newKids = new int[newCnt];
        System.arraycopy(rawSpks, 0, newSpks, 0, pos);
        System.arraycopy(children, 0, newKids, 0, pos);
        newSpks[pos] = baseSpk & ~bitMask;
        newKids[pos] = leftChild;
        newSpks[pos + 1] = baseSpk | bitMask;
        newKids[pos + 1] = rightChild;
        System.arraycopy(rawSpks, pos + 1, newSpks, pos + 2, cnt - pos - 1);
        System.arraycopy(children, pos + 1, newKids, pos + 2, cnt - pos - 1);

        return (newCnt <= MAX_FANOUT)
                ? createNode(merged, merged.length, newSpks, newKids, newCnt)
                : splitNode(merged, newSpks, newKids, newCnt);
    }

    private int integrateNewEntry(int[] discBits, int[] rawSpks, int[] children, int cnt,
                                  int lo, int hi, int mBit, boolean newBit, int newLeafRef) {
        int[] merged = insertDiscBit(discBits, mBit, rawSpks, cnt);
        int bitPos = findBitIndex(merged, mBit);
        int shift = merged.length - 1 - bitPos;
        int bitMask = 1 << shift;
        int prefixMask = (bitPos == 0) ? 0 : (((1 << bitPos) - 1) << (shift + 1));
        int sharedPrefix = rawSpks[lo] & prefixMask;

        int newCnt = cnt + 1;
        int[] newSpks = new int[newCnt];
        int[] newKids = new int[newCnt];
        if (newBit) {
            int ins = hi + 1;
            System.arraycopy(rawSpks, 0, newSpks, 0, ins);
            System.arraycopy(children, 0, newKids, 0, ins);
            newSpks[ins] = sharedPrefix | bitMask;
            newKids[ins] = newLeafRef;
            int tail = cnt - ins;
            if (tail > 0) {
                System.arraycopy(rawSpks, ins, newSpks, ins + 1, tail);
                System.arraycopy(children, ins, newKids, ins + 1, tail);
            }
        } else {
            System.arraycopy(rawSpks, 0, newSpks, 0, lo);
            System.arraycopy(children, 0, newKids, 0, lo);
            newSpks[lo] = sharedPrefix;
            newKids[lo] = newLeafRef;
            for (int i = lo; i <= hi; i++) {
                newSpks[i + 1] = rawSpks[i] | bitMask;
                newKids[i + 1] = children[i];
            }
            int tail = cnt - (hi + 1);
            if (tail > 0) {
                System.arraycopy(rawSpks, hi + 1, newSpks, hi + 2, tail);
                System.arraycopy(children, hi + 1, newKids, hi + 2, tail);
            }
        }
        return (newCnt <= MAX_FANOUT)
                ? createNode(merged, merged.length, newSpks, newKids, newCnt)
                : splitNode(merged, newSpks, newKids, newCnt);
    }

    private int splitNode(int[] discBits, int[] spks, int[] kids, int cnt) {
        int msbMask = 1 << (discBits.length - 1);
        int leftCnt = 0;
        while (leftCnt < cnt && (spks[leftCnt] & msbMask) == 0) leftCnt++;
        int rightCnt = cnt - leftCnt;
        int leftRef = (leftCnt == 1) ? kids[0] : buildCompactHalf(discBits, spks, kids, 0, leftCnt);
        int rightRef = (rightCnt == 1) ? kids[leftCnt] : buildCompactHalf(discBits, spks, kids, leftCnt, rightCnt);
        splitOccurred = true;
        splitBit = discBits[0];
        splitLeftRef = leftRef;
        splitRightRef = rightRef;
        return REF_EMPTY;
    }

    private int buildCompactHalf(int[] discBits, int[] allSpks, int[] allKids, int start, int len) {
        int dLen = discBits.length;
        int union = 0;
        int allSet = (1 << (dLen - 1)) - 1;
        for (int i = 0; i < len; i++) union |= (allSpks[start + i] & allSet);
        int keepCount = Integer.bitCount(union);
        int[] keepBits = new int[keepCount];
        int k = 0;
        for (int i = 1; i < dLen; i++) {
            if ((union & (1 << (dLen - 1 - i))) != 0) keepBits[k++] = discBits[i];
        }
        int[] compSpks = new int[len];
        int[] compKids = new int[len];
        for (int i = 0; i < len; i++) {
            compSpks[i] = Integer.compress(allSpks[start + i] & allSet, union);
            compKids[i] = allKids[start + i];
        }
        return createNode(keepBits, keepCount, compSpks, compKids, len);
    }

    private static int[] insertDiscBit(int[] discBits, int newBit, int[] rawSpks, int cnt) {
        int pos = 0;
        while (pos < discBits.length && discBits[pos] < newBit) pos++;
        if (pos < discBits.length && discBits[pos] == newBit) return discBits;
        int[] out = new int[discBits.length + 1];
        System.arraycopy(discBits, 0, out, 0, pos);
        out[pos] = newBit;
        System.arraycopy(discBits, pos, out, pos + 1, discBits.length - pos);
        int lowMask = (1 << (discBits.length - pos)) - 1;
        for (int i = 0; i < cnt; i++) {
            int s = rawSpks[i];
            rawSpks[i] = ((s & ~lowMask) << 1) | (s & lowMask);
        }
        return out;
    }

    private static int findBitIndex(int[] bits, int target) {
        for (int i = 0; i < bits.length; i++) if (bits[i] == target) return i;
        throw new AssertionError("Bit not found: " + target);
    }

    private int createTwoEntry(int mBit, int leftRef, int rightRef) {
        return createNode(new int[]{mBit}, 1, new int[]{0, 1}, new int[]{leftRef, rightRef}, 2);
    }

    private int createNode(int[] discBits, int discCount, int[] rawSpks, int[] children, int count) {
        int minByte = discBits[0] >>> 3;
        int maxByte = discBits[discCount - 1] >>> 3;
        if (maxByte - minByte < 8 && minByte < (1 << 17)) {
            long wordMask = 0L;
            int baseBit = minByte << 3;
            for (int i = 0; i < discCount; i++) wordMask |= 1L << (63 - (discBits[i] - baseBit));
            int tz = Long.numberOfTrailingZeros(wordMask);
            int lz = Long.numberOfLeadingZeros(wordMask);
            int span = 64 - lz - tz;
            boolean direct = span <= 31;
            int spkW = spkWidthForBits(direct ? span : discCount);
            int[] packedSrc = rawSpks;
            if (direct) {
                int directMask32 = (int) (wordMask >>> tz);
                packedSrc = new int[count];
                for (int i = 0; i < count; i++) packedSrc[i] = Integer.expand(rawSpks[i], directMask32);
            }
            int spkWords = spkWordsFor(count, spkW);
            int bytes = SINGLE_SPK_OFF + (spkWords << 3) + (count << 2);
            int id = allocWords(bytes >>> 2);
            byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
            int base = (id & CHUNK_WORD_MASK) << 2;
            int meta = count | (spkW << 6) | (direct ? ((tz << 8) | DIRECT_SHIFT_BIT) : 0) | (minByte << 15);
            INT_LE.set(slab, base, meta);
            LONG_LE.set(slab, base + SINGLE_MASK_OFF, wordMask);
            writePackedSpksArena(slab, base + SINGLE_SPK_OFF, packedSrc, count, spkW);
            int cOff = base + SINGLE_SPK_OFF + (spkWords << 3);
            for (int i = 0; i < count; i++) INT_LE.set(slab, cOff + (i << 2), children[i]);
            return makeRef(TAG_SINGLE, id);
        }

        int[] tempOff = new int[discCount];
        byte[] tempMask = new byte[discCount];
        int numBytes = 0;
        for (int i = 0; i < discCount; i++) {
            int bo = discBits[i] >>> 3;
            int bm = 1 << (7 - (discBits[i] & 7));
            if (numBytes > 0 && tempOff[numBytes - 1] == bo) {
                tempMask[numBytes - 1] = (byte) ((tempMask[numBytes - 1] & 0xFF) | bm);
            } else {
                tempOff[numBytes] = bo;
                tempMask[numBytes] = (byte) bm;
                numBytes++;
            }
        }
        boolean gatherable = numBytes <= 8;
        long gatherMask = 0L;
        if (gatherable) {
            for (int i = 0; i < numBytes; i++) gatherMask |= (tempMask[i] & 0xFFL) << (56 - (i << 3));
        }
        int spkW = spkWidthForBits(discCount);
        int spkWords = spkWordsFor(count, spkW);
        int spkRel = MULTI_BOFF_OFF + (numBytes << 2) + ceil4(numBytes);
        int bytes = spkRel + (spkWords << 3) + (count << 2);
        int id = allocWords(bytes >>> 2);
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int meta = count | (spkW << 6) | (numBytes << 8) | (discCount << 13) | (gatherable ? (1 << 18) : 0);
        INT_LE.set(slab, base, meta);
        LONG_LE.set(slab, base + MULTI_MASK_OFF, gatherMask);
        for (int i = 0; i < numBytes; i++) INT_LE.set(slab, base + MULTI_BOFF_OFF + (i << 2), tempOff[i]);
        System.arraycopy(tempMask, 0, slab, base + MULTI_BOFF_OFF + (numBytes << 2), numBytes);
        writePackedSpksArena(slab, base + spkRel, rawSpks, count, spkW);
        int cOff = base + spkRel + (spkWords << 3);
        for (int i = 0; i < count; i++) INT_LE.set(slab, cOff + (i << 2), children[i]);
        return makeRef(TAG_MULTI, id);
    }

    private static void writePackedSpksArena(byte[] slab, int spkOff, int[] vals, int count, int spkW) {
        int words = spkWordsFor(count, spkW);
        for (int w = 0; w < words; w++) LONG_LE.set(slab, spkOff + (w << 3), 0L);
        switch (spkW) {
            case SPK_8 -> {
                for (int i = 0; i < count; i++) {
                    int off = spkOff + ((i >>> 3) << 3);
                    LONG_LE.set(slab, off, ((long) LONG_LE.get(slab, off)) | ((vals[i] & 0xFFL) << ((i & 7) << 3)));
                }
            }
            case SPK_16 -> {
                for (int i = 0; i < count; i++) {
                    int off = spkOff + ((i >>> 2) << 3);
                    LONG_LE.set(slab, off, ((long) LONG_LE.get(slab, off)) | ((vals[i] & 0xFFFFL) << ((i & 3) << 4)));
                }
            }
            default -> {
                for (int i = 0; i < count; i++) {
                    int off = spkOff + ((i >>> 1) << 3);
                    LONG_LE.set(slab, off, ((long) LONG_LE.get(slab, off)) | ((vals[i] & 0x7FFF_FFFFL) << ((i & 1) << 5)));
                }
            }
        }
    }

    private int minDiscBitOf(int ref) {
        int tag = refTag(ref);
        int id = refId(ref);
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int meta = (int) INT_LE.get(slab, base);
        if (tag == TAG_SINGLE) {
            long mask = (long) LONG_LE.get(slab, base + SINGLE_MASK_OFF);
            return ((meta >>> 15) << 3) + Long.numberOfLeadingZeros(mask);
        }
        int bo = (int) INT_LE.get(slab, base + MULTI_BOFF_OFF);
        int numBytes = (meta >>> 8) & 0x1F;
        int bm = slab[base + MULTI_BOFF_OFF + (numBytes << 2)] & 0xFF;
        return (bo << 3) + (Integer.numberOfLeadingZeros(bm) - 24);
    }

    private int maxDiscBitOf(int ref) {
        int tag = refTag(ref);
        int id = refId(ref);
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int meta = (int) INT_LE.get(slab, base);
        if (tag == TAG_SINGLE) {
            long mask = (long) LONG_LE.get(slab, base + SINGLE_MASK_OFF);
            return ((meta >>> 15) << 3) + (63 - Long.numberOfTrailingZeros(mask));
        }
        int numBytes = (meta >>> 8) & 0x1F;
        int bo = (int) INT_LE.get(slab, base + MULTI_BOFF_OFF + ((numBytes - 1) << 2));
        int bm = slab[base + MULTI_BOFF_OFF + (numBytes << 2) + numBytes - 1] & 0xFF;
        return (bo << 3) + (7 - Integer.numberOfTrailingZeros(bm));
    }

    private static int[] extractDiscBits(int tag, byte[] slab, int base, int meta) {
        if (tag == TAG_SINGLE) {
            long mask = (long) LONG_LE.get(slab, base + SINGLE_MASK_OFF);
            int baseBit = (meta >>> 15) << 3;
            int dc = Long.bitCount(mask);
            int[] out = new int[dc];
            long m = mask;
            for (int i = 0; i < dc; i++) {
                int lz = Long.numberOfLeadingZeros(m);
                out[i] = baseBit + lz;
                m ^= (Long.MIN_VALUE >>> lz);
            }
            return out;
        }
        int numBytes = (meta >>> 8) & 0x1F;
        int dc = (meta >>> 13) & 0x1F;
        int[] out = new int[dc];
        int bOffBase = base + MULTI_BOFF_OFF;
        int bMaskBase = bOffBase + (numBytes << 2);
        int k = 0;
        for (int i = 0; i < numBytes; i++) {
            int bo = (int) INT_LE.get(slab, bOffBase + (i << 2));
            int bm = slab[bMaskBase + i] & 0xFF;
            while (bm != 0) {
                int lz = Integer.numberOfLeadingZeros(bm) - 24;
                out[k++] = (bo << 3) + lz;
                bm ^= (0x80 >>> lz);
            }
        }
        return out;
    }

    private static int extractDenseRaw(int[] discBits, byte[] key) {
        int dense = 0;
        for (int i = 0; i < discBits.length; i++) dense = (dense << 1) | bitAt(key, discBits[i]);
        return dense;
    }

    private static int[] unpackRawSpks(int tag, byte[] slab, int base, int meta, int spkOff, int cnt, int spkW) {
        int[] out = new int[cnt];
        switch (spkW) {
            case SPK_8 -> {
                for (int i = 0; i < cnt; i++) {
                    long w = (long) LONG_LE.get(slab, spkOff + ((i >>> 3) << 3));
                    out[i] = (int) ((w >>> ((i & 7) << 3)) & 0xFFL);
                }
            }
            case SPK_16 -> {
                for (int i = 0; i < cnt; i++) {
                    long w = (long) LONG_LE.get(slab, spkOff + ((i >>> 2) << 3));
                    out[i] = (int) ((w >>> ((i & 3) << 4)) & 0xFFFFL);
                }
            }
            default -> {
                for (int i = 0; i < cnt; i++) {
                    long w = (long) LONG_LE.get(slab, spkOff + ((i >>> 1) << 3));
                    out[i] = (int) ((w >>> ((i & 1) << 5)) & 0x7FFF_FFFFL);
                }
            }
        }
        if (tag == TAG_SINGLE && (meta & DIRECT_SHIFT_BIT) != 0) {
            long mask = (long) LONG_LE.get(slab, base + SINGLE_MASK_OFF);
            int directMask32 = (int) (mask >>> ((meta >>> 8) & 0x3F));
            for (int i = 0; i < cnt; i++) out[i] = Integer.compress(out[i], directMask32);
        }
        return out;
    }

    private static int searchRawSpks(int[] rawSpks, int cnt, int dense) {
        int notD = ~dense;
        for (int i = cnt - 1; i >= 0; i--) if ((rawSpks[i] & notD) == 0) return i;
        return 0;
    }

    private static int[] readChildren(byte[] slab, int childrenOff, int cnt) {
        int[] out = new int[cnt];
        for (int i = 0; i < cnt; i++) out[i] = (int) INT_LE.get(slab, childrenOff + (i << 2));
        return out;
    }

    // ==================== NodeWH SWAR Helpers ====================

    private static byte tagOfBytes(byte[] key, int off, int len) {
        int h = len * 0x9E3779B1;
        if (len > 0) h ^= (key[off] & 0xFF) * 31;
        if (len > 1) h ^= (key[off + len - 1] & 0xFF) * 131;
        if (len > 3) h ^= (key[off + (len >>> 1)] & 0xFF) * 17;
        h ^= (h >>> 16);
        return (byte) ((h ^ (h >>> 8)) & 0xFF);
    }

    private static byte tagOfAscii(String key, int off, int len) {
        int h = len * 0x9E3779B1;
        if (len > 0) h ^= (key.charAt(off) & 0xFF) * 31;
        if (len > 1) h ^= (key.charAt(off + len - 1) & 0xFF) * 131;
        if (len > 3) h ^= (key.charAt(off + (len >>> 1)) & 0xFF) * 17;
        h ^= (h >>> 16);
        return (byte) ((h ^ (h >>> 8)) & 0xFF);
    }

    private static int findSlotInWhBytes(NodeWH wh, byte tag, byte[] key, int off, int len) {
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

    private static int findSlotInWhAscii(NodeWH wh, byte tag, String key, int off, int len) {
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
                    if (equalsAscii(buf, sOff, key, off, len)) return slot;
                }
                eq &= eq - 1;
            }
        }
        for (; i < n; i++) {
            if (buf[i] == tag) {
                int meta = (int) INT_LE.get(buf, offBase + (i << 2));
                if ((meta & WH_LEN_MASK) == len) {
                    int sOff = aBase + (meta >>> WH_LEN_BITS);
                    if (equalsAscii(buf, sOff, key, off, len)) return i;
                }
            }
        }
        return -1;
    }

    private static boolean equalsAscii(byte[] buf, int bOff, String key, int sOff, int len) {
        for (int i = 0; i < len; i++) {
            if ((buf[bOff + i] & 0xFF) != key.charAt(sOff + i)) return false;
        }
        return true;
    }

    private static byte[] reconstructEntryKey(NodeWH wh, int slot) {
        int offBase = NodeWH.tagsBytes(wh.cap);
        int aBase = offBase + (wh.cap << 2);
        int m = (int) INT_LE.get(wh.buf, offBase + (slot << 2));
        int sOff = m >>> WH_LEN_BITS;
        int sLen = m & WH_LEN_MASK;
        int lcpLen = wh.lcp.length;
        byte[] full = new byte[lcpLen + sLen];
        if (lcpLen > 0) System.arraycopy(wh.lcp, 0, full, 0, lcpLen);
        if (sLen > 0) System.arraycopy(wh.buf, aBase + sOff, full, lcpLen, sLen);
        return full;
    }

    private static void extractFullKeys(NodeWH wh, byte[][] outKeys, Object[] outVals) {
        int offBase = NodeWH.tagsBytes(wh.cap);
        int aBase = offBase + (wh.cap << 2);
        byte[] lcp = wh.lcp;
        int lcpLen = lcp.length;
        for (int i = 0; i < wh.count; i++) {
            int m = (int) INT_LE.get(wh.buf, offBase + (i << 2));
            int sOff = m >>> WH_LEN_BITS;
            int sLen = m & WH_LEN_MASK;
            byte[] full = new byte[lcpLen + sLen];
            if (lcpLen > 0) System.arraycopy(lcp, 0, full, 0, lcpLen);
            if (sLen > 0) System.arraycopy(wh.buf, aBase + sOff, full, lcpLen, sLen);
            outKeys[i] = full;
            outVals[i] = wh.vals[i];
        }
    }

    private static void ensureLeafSorted(NodeWH wh) {
        if (wh.isSorted() || wh.count <= 1) { wh.setSorted(true); return; }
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

    // ==================== Ordered Iteration & Stats ====================

    public void rangeScan(BiConsumer<byte[], V> consumer) {
        if (root == REF_EMPTY) return;
        walkScan(root, consumer);
    }

    @SuppressWarnings("unchecked")
    private void walkScan(int ref, BiConsumer<byte[], V> consumer) {
        int tag = refTag(ref);
        int id = refId(ref);
        if (tag == TAG_NODEWH) {
            NodeWH wh = whNodes[id];
            ensureLeafSorted(wh);
            byte[] lcp = wh.lcp;
            int lcpLen = lcp.length;
            int offBase = NodeWH.tagsBytes(wh.cap);
            int aBase = offBase + (wh.cap << 2);
            for (int i = 0; i < wh.count; i++) {
                int m = (int) INT_LE.get(wh.buf, offBase + (i << 2));
                int sOff = aBase + (m >>> WH_LEN_BITS);
                int sLen = m & WH_LEN_MASK;
                byte[] full = new byte[lcpLen + sLen];
                if (lcpLen > 0) System.arraycopy(lcp, 0, full, 0, lcpLen);
                if (sLen > 0) System.arraycopy(wh.buf, sOff, full, lcpLen, sLen);
                consumer.accept(full, (V) wh.vals[i]);
            }
            return;
        }
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int meta = (int) INT_LE.get(slab, base);
        int cnt = meta & 0x3F;
        int spkW = (meta >>> 6) & 3;
        int spkOff = (tag == TAG_SINGLE)
                ? base + SINGLE_SPK_OFF
                : base + MULTI_BOFF_OFF + (((meta >>> 8) & 0x1F) << 2) + ceil4((meta >>> 8) & 0x1F);
        int cOff = spkOff + (spkWordsFor(cnt, spkW) << 3);
        for (int i = 0; i < cnt; i++) {
            walkScan((int) INT_LE.get(slab, cOff + (i << 2)), consumer);
        }
    }

    public Stats stats() {
        int[] c = new int[5]; // single, multi, wh, maxDepth, whKeys
        if (root != REF_EMPTY) collectStats(root, 0, c);
        double avgFill = c[2] == 0 ? 0.0 : (double) c[4] / c[2];
        return new Stats(size, c[0], c[1], c[2], c[3], avgFill);
    }

    private void collectStats(int ref, int depth, int[] c) {
        int tag = refTag(ref);
        int id = refId(ref);
        if (tag == TAG_NODEWH) {
            c[2]++;
            c[4] += whNodes[id].count;
            if (depth > c[3]) c[3] = depth;
            return;
        }
        if (tag == TAG_SINGLE) c[0]++; else c[1]++;
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int meta = (int) INT_LE.get(slab, base);
        int cnt = meta & 0x3F;
        int spkW = (meta >>> 6) & 3;
        int spkOff = (tag == TAG_SINGLE)
                ? base + SINGLE_SPK_OFF
                : base + MULTI_BOFF_OFF + (((meta >>> 8) & 0x1F) << 2) + ceil4((meta >>> 8) & 0x1F);
        int cOff = spkOff + (spkWordsFor(cnt, spkW) << 3);
        for (int i = 0; i < cnt; i++) {
            collectStats((int) INT_LE.get(slab, cOff + (i << 2)), depth + 1, c);
        }
    }
}

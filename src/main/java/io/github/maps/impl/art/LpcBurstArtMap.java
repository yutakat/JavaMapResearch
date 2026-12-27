package io.github.maps.impl.art;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.util.Arrays;
import java.util.Objects;
import java.util.function.BiConsumer;

/**
 * **LPC Burst-ART ({@code LpcBurstArtMap<V>})** — Option B hybrid combining:
 * <ul>
 *   <li>**Upper regime**: Exact-byte PopART ({@code KIND_NODE8} 1-long SWAR + {@code KIND_NODEP}
 *       256-bit {@code POPCNT}), identical to {@link BurstBARTrieMap} and {@link CritBitBurstArtMap}.</li>
 *   <li>**Bottom regime (Virtual Wormhole)**: Non-byte-aligned Level- &amp; Path-Compressed
 *       ({@code KIND_LPC}) multi-bit stride nodes ({@code stride ∈ 1..8}, {@code 2^stride} direct-indexed
 *       slots, doubling {@code stride -> stride + 1} at &ge; 50% fill) over flat SWAR {@code NodeWH}
 *       leaves ({@code B = 64}), bursting locally into {@code Node8}/{@code NodeP} once
 *       {@code vwLeaves >= T} and {@code totalKeys >= distinctBytes * E} ({@code T = 12, E = 32}).</li>
 * </ul>
 */
public final class LpcBurstArtMap<V> {

    public static final int DEFAULT_LEAF_CAP = 64;
    public static final int DEFAULT_BURST_THRESHOLD = 12;
    public static final int DEFAULT_MIN_CHILD_FILL = 32;

    private static final VarHandle INT_LE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private static final long SWAR_ONES = 0x0101_0101_0101_0101L;
    private static final long SWAR_HIGH = 0x8080_8080_8080_8080L;

    private static final int TAG_SHIFT = 29;
    private static final int ID_MASK = (1 << TAG_SHIFT) - 1;

    static final int REF_EMPTY   = 0;
    static final int KIND_NODE8  = 1;
    static final int KIND_NODEP  = 2;
    static final int KIND_LPC    = 3; // variable-stride 2^k direct-indexed bit node inside VW
    static final int KIND_NODEWH = 4;

    private static final int CHUNK_SHIFT = 14;
    private static final int CHUNK_WORDS = 1 << CHUNK_SHIFT;
    private static final int CHUNK_WORD_MASK = CHUNK_WORDS - 1;
    private static final int CHUNK_BYTES = CHUNK_WORDS << 2;

    private static final int N8_KEYS_OFF   = 4;
    private static final int N8_PREFIX_OFF = 12;
    private static final int NP_BM_OFF     = 4;
    private static final int NP_PREFIX_OFF = 36;

    // KIND_LPC layout (8-byte header):
    // [0..3] hdr0: kind(3b:3) | bitInByte(3b:3..5) | stride(4b:6..9) | prefixByte(8b:10..17)
    //              | pLen(8b:18..25) | hasTerm(1b:26) | isVwRoot(1b:27)
    // [4..7] hdr1: nonEmpty(9b:0..8) | vwLeaves(10b:9..18)
    // [8..]  ceil4(pLen) prefix bytes | (1 << stride)*4 child refs | opt 4B termId
    private static final int LPC_HDR1_OFF   = 4;
    private static final int LPC_PREFIX_OFF = 8;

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

    public record Stats(int size, int node8Count, int nodePCount, int lpcCount, int nodeWHCount,
                        int burstCount, int doubleCount, double avgLeafFill) {}

    private final int leafCap;
    private final int burstThreshold;
    private final int minChildFill;

    private byte[][] nodeChunks = new byte[8][];
    private int nodeChunkCount = 0;
    private int nextWord = 1;

    private NodeWH[] whNodes = new NodeWH[16];
    private int whCount = 0;
    private int[] whFree = new int[16];
    private int whFreeTop = 0;

    private Object[] termVals = new Object[16];
    private int termValCount = 0;

    private int root = REF_EMPTY;
    private int size = 0;
    private int burstCount = 0;
    private int doubleCount = 0;

    private Object oldValue;
    private boolean found;
    private int vwAddedLeaves;

    public LpcBurstArtMap() {
        this(DEFAULT_LEAF_CAP, DEFAULT_BURST_THRESHOLD, DEFAULT_MIN_CHILD_FILL);
    }

    public LpcBurstArtMap(int leafCap, int burstThreshold, int minChildFill) {
        if (leafCap < 4 || leafCap > 256) throw new IllegalArgumentException("leafCap");
        if (burstThreshold < 2 || burstThreshold > 256) throw new IllegalArgumentException("burstThreshold");
        this.leafCap = leafCap;
        this.burstThreshold = burstThreshold;
        this.minChildFill = Math.max(0, minChildFill);
        allocChunk();
    }

    private void allocChunk() {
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
        while (curChunk >= nodeChunkCount) allocChunk();
        int id = nextWord;
        nextWord += words;
        return id;
    }

    private int allocWh(int initCap, int initArena, boolean sorted) {
        int id;
        if (whFreeTop > 0) {
            id = whFree[--whFreeTop];
        } else {
            if (whCount == whNodes.length) whNodes = Arrays.copyOf(whNodes, whNodes.length << 1);
            id = whCount++;
        }
        whNodes[id] = new NodeWH(initCap, initArena, sorted);
        return id;
    }

    private void freeWh(int id) {
        whNodes[id] = null;
        if (whFreeTop == whFree.length) whFree = Arrays.copyOf(whFree, whFree.length << 1);
        whFree[whFreeTop++] = id;
    }

    private int allocTermVal(Object v) {
        if (termValCount == termVals.length) termVals = Arrays.copyOf(termVals, termVals.length << 1);
        int id = termValCount++;
        termVals[id] = v;
        return id;
    }

    private static int makeRef(int kind, int id) { return (kind << TAG_SHIFT) | (id & ID_MASK); }
    private static int refTag(int ref) { return ref >>> TAG_SHIFT; }
    private static int refId(int ref) { return ref & ID_MASK; }
    private static int ceil4(int n) { return (n + 3) & ~3; }

    private static int packArtHdr(int kind, int count, int pLen, boolean hasTerm) {
        return kind | ((count & 0x1FF) << 3) | ((pLen & 0xFF) << 12) | (hasTerm ? (1 << 20) : 0);
    }

    private static int packLpcHdr0(int bitInByte, int stride, int pfxByte, int pLen, boolean hasTerm, boolean isVwRoot) {
        return KIND_LPC
                | ((bitInByte & 7) << 3)
                | ((stride & 0xF) << 6)
                | ((pfxByte & 0xFF) << 10)
                | ((pLen & 0xFF) << 18)
                | (hasTerm ? (1 << 26) : 0)
                | (isVwRoot ? (1 << 27) : 0);
    }

    private static int packLpcHdr1(int nonEmpty, int vwLeaves) {
        return (nonEmpty & 0x1FF) | ((vwLeaves & 0x3FF) << 9);
    }

    private static int lpcBitInByte(int hdr0) { return (hdr0 >>> 3) & 7; }
    private static int lpcStride(int hdr0)    { return (hdr0 >>> 6) & 0xF; }
    private static int lpcPfxByte(int hdr0)   { return (hdr0 >>> 10) & 0xFF; }
    private static int lpcPLen(int hdr0)      { return (hdr0 >>> 18) & 0xFF; }
    private static boolean lpcHasTerm(int hdr0)  { return (hdr0 & (1 << 26)) != 0; }
    private static boolean lpcIsVwRoot(int hdr0) { return (hdr0 & (1 << 27)) != 0; }
    private static int lpcNonEmpty(int hdr1)  { return hdr1 & 0x1FF; }
    private static int lpcVwLeaves(int hdr1)  { return (hdr1 >>> 9) & 0x3FF; }

    private static int lpcChildrenOff(int base, int pLen) { return base + LPC_PREFIX_OFF + ceil4(pLen); }

    private int allocLpc(int bitInByte, int stride, int pfxByte, int pLen, byte[] pfxSrc, int pfxOff,
                         boolean hasTerm, int termId, boolean isVwRoot, int nonEmpty, int vwLeaves) {
        int slots = 1 << stride;
        int bytes = LPC_PREFIX_OFF + ceil4(pLen) + (slots << 2) + (hasTerm ? 4 : 0);
        int id = allocWords(bytes >>> 2);
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        INT_LE.set(slab, base, packLpcHdr0(bitInByte, stride, pfxByte, pLen, hasTerm, isVwRoot));
        INT_LE.set(slab, base + LPC_HDR1_OFF, packLpcHdr1(nonEmpty, vwLeaves));
        if (pLen > 0) System.arraycopy(pfxSrc, pfxOff, slab, base + LPC_PREFIX_OFF, pLen);
        if (hasTerm) INT_LE.set(slab, lpcChildrenOff(base, pLen) + (slots << 2), termId);
        return makeRef(KIND_LPC, id);
    }

    // ==================== Public API ====================

    public int size() { return size; }
    public boolean isEmpty() { return size == 0; }

    public V get(String key) {
        if (key == null) return null;
        int len = key.length();
        for (int i = 0; i < len; i++) {
            if (key.charAt(i) >= 0x80) return getBytes(key.getBytes(StandardCharsets.UTF_8));
        }
        return getAscii(key, len);
    }

    @SuppressWarnings("unchecked")
    public V getBytes(byte[] key) {
        int ref = root;
        int depth = 0;
        while (ref != REF_EMPTY) {
            int tag = refTag(ref);
            int id = refId(ref);
            if (tag == KIND_NODEWH) {
                NodeWH wh = whNodes[id];
                int rem = key.length - depth;
                if (rem < 0) return null;
                int slot = findSlotInWhBytes(wh, tagOfBytes(key, depth, rem), key, depth, rem);
                return slot >= 0 ? (V) wh.vals[slot] : null;
            }
            byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
            int base = (id & CHUNK_WORD_MASK) << 2;
            int hdr = (int) INT_LE.get(slab, base);
            if (tag == KIND_LPC) {
                int pLen = lpcPLen(hdr);
                if (pLen > 0) {
                    if (depth + pLen > key.length) return null;
                    if (!Arrays.equals(slab, base + LPC_PREFIX_OFF, base + LPC_PREFIX_OFF + pLen, key, depth, depth + pLen)) {
                        return null;
                    }
                    depth += pLen;
                }
                int stride = lpcStride(hdr);
                int cOff = lpcChildrenOff(base, pLen);
                if (depth == key.length) {
                    if (!lpcHasTerm(hdr)) return null;
                    return (V) termVals[(int) INT_LE.get(slab, cOff + ((1 << stride) << 2))];
                }
                int b = key[depth] & 0xFF;
                int bitInByte = lpcBitInByte(hdr);
                if (bitInByte > 0) {
                    int mask = (0xFF << (8 - bitInByte)) & 0xFF;
                    if ((b & mask) != lpcPfxByte(hdr)) return null;
                }
                int idx = (b >>> (8 - bitInByte - stride)) & ((1 << stride) - 1);
                ref = (int) INT_LE.get(slab, cOff + (idx << 2));
                continue;
            }
            // KIND_NODE8 or KIND_NODEP
            int count = (hdr >>> 3) & 0x1FF;
            int pLen = (hdr >>> 12) & 0xFF;
            boolean hasTerm = (hdr & (1 << 20)) != 0;
            int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;
            if (pLen > 0) {
                if (depth + pLen > key.length) return null;
                if (!Arrays.equals(slab, base + pOffRel, base + pOffRel + pLen, key, depth, depth + pLen)) return null;
                depth += pLen;
            }
            int cOff = base + pOffRel + ceil4(pLen);
            if (depth == key.length) {
                return hasTerm ? (V) termVals[(int) INT_LE.get(slab, cOff + (count << 2))] : null;
            }
            int b = key[depth] & 0xFF;
            int idx;
            if (tag == KIND_NODE8) {
                idx = findKeyInNode8((long) LONG_LE.get(slab, base + N8_KEYS_OFF), count, b);
            } else {
                int wi = b >>> 6;
                int bmOff = base + NP_BM_OFF;
                long w = (long) LONG_LE.get(slab, bmOff + (wi << 3));
                long bit = 1L << b;
                if ((w & bit) == 0L) return null;
                idx = popcntBefore(slab, bmOff, wi) + Long.bitCount(w & (bit - 1L));
            }
            if (idx < 0) return null;
            ref = (int) INT_LE.get(slab, cOff + (idx << 2));
            depth++;
        }
        return null;
    }

    @SuppressWarnings("unchecked")
    private V getAscii(String key, int keyLen) {
        int ref = root;
        int depth = 0;
        while (ref != REF_EMPTY) {
            int tag = refTag(ref);
            int id = refId(ref);
            if (tag == KIND_NODEWH) {
                NodeWH wh = whNodes[id];
                int rem = keyLen - depth;
                if (rem < 0) return null;
                int slot = findSlotInWhAscii(wh, tagOfAscii(key, depth, rem), key, depth, rem);
                return slot >= 0 ? (V) wh.vals[slot] : null;
            }
            byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
            int base = (id & CHUNK_WORD_MASK) << 2;
            int hdr = (int) INT_LE.get(slab, base);
            if (tag == KIND_LPC) {
                int pLen = lpcPLen(hdr);
                if (pLen > 0) {
                    if (depth + pLen > keyLen) return null;
                    if (!equalsAscii(slab, base + LPC_PREFIX_OFF, key, depth, pLen)) return null;
                    depth += pLen;
                }
                int stride = lpcStride(hdr);
                int cOff = lpcChildrenOff(base, pLen);
                if (depth == keyLen) {
                    if (!lpcHasTerm(hdr)) return null;
                    return (V) termVals[(int) INT_LE.get(slab, cOff + ((1 << stride) << 2))];
                }
                int b = key.charAt(depth) & 0xFF;
                int bitInByte = lpcBitInByte(hdr);
                if (bitInByte > 0) {
                    int mask = (0xFF << (8 - bitInByte)) & 0xFF;
                    if ((b & mask) != lpcPfxByte(hdr)) return null;
                }
                int idx = (b >>> (8 - bitInByte - stride)) & ((1 << stride) - 1);
                ref = (int) INT_LE.get(slab, cOff + (idx << 2));
                continue;
            }
            int count = (hdr >>> 3) & 0x1FF;
            int pLen = (hdr >>> 12) & 0xFF;
            boolean hasTerm = (hdr & (1 << 20)) != 0;
            int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;
            if (pLen > 0) {
                if (depth + pLen > keyLen) return null;
                if (!equalsAscii(slab, base + pOffRel, key, depth, pLen)) return null;
                depth += pLen;
            }
            int cOff = base + pOffRel + ceil4(pLen);
            if (depth == keyLen) {
                return hasTerm ? (V) termVals[(int) INT_LE.get(slab, cOff + (count << 2))] : null;
            }
            int b = key.charAt(depth) & 0xFF;
            int idx;
            if (tag == KIND_NODE8) {
                idx = findKeyInNode8((long) LONG_LE.get(slab, base + N8_KEYS_OFF), count, b);
            } else {
                int wi = b >>> 6;
                int bmOff = base + NP_BM_OFF;
                long w = (long) LONG_LE.get(slab, bmOff + (wi << 3));
                long bit = 1L << b;
                if ((w & bit) == 0L) return null;
                idx = popcntBefore(slab, bmOff, wi) + Long.bitCount(w & (bit - 1L));
            }
            if (idx < 0) return null;
            ref = (int) INT_LE.get(slab, cOff + (idx << 2));
            depth++;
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
        oldValue = null;
        found = false;
        vwAddedLeaves = 0;
        root = insert(root, key, value, 0);
        if (!found) size++;
        return (V) oldValue;
    }

    private int insert(int ref, byte[] key, V value, int depth) {
        if (ref == REF_EMPTY) {
            int rem = key.length - depth;
            int whId = allocWh(4, Math.max(16, rem + 12), true);
            whNodes[whId].appendEntry(tagOfBytes(key, depth, rem), key, depth, rem, value, leafCap);
            whNodes[whId].setSorted(true);
            return makeRef(KIND_NODEWH, whId);
        }

        int tag = refTag(ref);
        int id = refId(ref);

        if (tag == KIND_NODEWH) {
            // Standalone leaf (root or direct child of Node8/NodeP)
            NodeWH wh = whNodes[id];
            int rem = key.length - depth;
            byte kt = tagOfBytes(key, depth, rem);
            int slot = findSlotInWhBytes(wh, kt, key, depth, rem);
            if (slot >= 0) {
                oldValue = wh.vals[slot];
                wh.vals[slot] = value;
                found = true;
                return ref;
            }
            if (wh.count < leafCap) {
                wh.appendEntry(kt, key, depth, rem, value, leafCap);
                return ref;
            }
            int n = wh.count + 1;
            byte[][] sufs = new byte[n][];
            Object[] vals = new Object[n];
            extractWhEntries(wh, sufs, vals);
            sufs[wh.count] = rem > 0 ? Arrays.copyOfRange(key, depth, key.length) : EMPTY_BYTES;
            vals[wh.count] = value;
            freeWh(id);
            return buildLpcVwFromKeys(sufs, vals, n);
        }

        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int hdr = (int) INT_LE.get(slab, base);

        if (tag == KIND_LPC) {
            int pLen = lpcPLen(hdr);
            boolean isVwRoot = lpcIsVwRoot(hdr);
            if (pLen > 0) {
                int c = 0;
                int lim = Math.min(pLen, key.length - depth);
                while (c < lim && slab[base + LPC_PREFIX_OFF + c] == key[depth + c]) c++;
                if (c < pLen) {
                    return splitLpcPrefix(id, ref, hdr, c, key, value, depth);
                }
                depth += pLen;
            }
            int stride = lpcStride(hdr);
            boolean hasTerm = lpcHasTerm(hdr);
            int cOff = lpcChildrenOff(base, pLen);
            if (depth == key.length) {
                if (hasTerm) {
                    int tid = (int) INT_LE.get(slab, cOff + ((1 << stride) << 2));
                    oldValue = termVals[tid];
                    termVals[tid] = value;
                    found = true;
                    return ref;
                }
                return addTerminalToLpc(id, hdr, value);
            }

            int b = key[depth] & 0xFF;
            int bitInByte = lpcBitInByte(hdr);
            int pfxByte = lpcPfxByte(hdr);
            if (bitInByte > 0) {
                int mask = (0xFF << (8 - bitInByte)) & 0xFF;
                int diff = (b & mask) ^ pfxByte;
                if (diff != 0) {
                    return insertLpcAbove(id, ref, hdr, diff, b, key, value, depth);
                }
            }

            int idx = (b >>> (8 - bitInByte - stride)) & ((1 << stride) - 1);
            int childRef = (int) INT_LE.get(slab, cOff + (idx << 2));

            // Level-compression doubling check BEFORE bursting an overflowing VW leaf!
            if (childRef != REF_EMPTY && refTag(childRef) == KIND_NODEWH) {
                NodeWH wh = whNodes[refId(childRef)];
                int rem = key.length - depth;
                byte kt = tagOfBytes(key, depth, rem);
                int slot = findSlotInWhBytes(wh, kt, key, depth, rem);
                if (slot >= 0) {
                    oldValue = wh.vals[slot];
                    wh.vals[slot] = value;
                    found = true;
                    return ref;
                }
                int hdr1 = (int) INT_LE.get(slab, base + LPC_HDR1_OFF);
                int nonEmpty = lpcNonEmpty(hdr1);
                if (wh.count >= leafCap && bitInByte + stride + 1 <= 8
                        && nonEmpty >= 2 && (nonEmpty << 1) >= (1 << stride)) {
                    int doubled = doubleLpcStride(id, hdr);
                    return insert(doubled, key, value, depth - pLen);
                }
            }

            int prevAdded = vwAddedLeaves;
            vwAddedLeaves = 0;
            int nextChild;
            if (childRef == REF_EMPTY) {
                int rem = key.length - depth;
                int whId = allocWh(4, Math.max(16, rem + 12), true);
                whNodes[whId].appendEntry(tagOfBytes(key, depth, rem), key, depth, rem, value, leafCap);
                whNodes[whId].setSorted(true);
                nextChild = makeRef(KIND_NODEWH, whId);
                vwAddedLeaves = 1;
            } else if (refTag(childRef) == KIND_NODEWH) {
                nextChild = insertIntoVwLeaf(refId(childRef), key, value, depth);
            } else {
                nextChild = insert(childRef, key, value, depth);
            }

            if (nextChild != childRef) {
                byte[] curSlab = nodeChunks[id >>> CHUNK_SHIFT];
                int curBase = (id & CHUNK_WORD_MASK) << 2;
                INT_LE.set(curSlab, lpcChildrenOff(curBase, pLen) + (idx << 2), nextChild);
                if (childRef == REF_EMPTY) {
                    int h1 = (int) INT_LE.get(curSlab, curBase + LPC_HDR1_OFF);
                    INT_LE.set(curSlab, curBase + LPC_HDR1_OFF, packLpcHdr1(lpcNonEmpty(h1) + 1, lpcVwLeaves(h1)));
                }
            }

            if (isVwRoot) {
                if (vwAddedLeaves > 0) {
                    byte[] curSlab = nodeChunks[id >>> CHUNK_SHIFT];
                    int curBase = (id & CHUNK_WORD_MASK) << 2;
                    int h1 = (int) INT_LE.get(curSlab, curBase + LPC_HDR1_OFF);
                    int leavesNow = Math.min(1023, lpcVwLeaves(h1) + vwAddedLeaves);
                    INT_LE.set(curSlab, curBase + LPC_HDR1_OFF, packLpcHdr1(lpcNonEmpty(h1), leavesNow));
                    if (leavesNow >= burstThreshold && shouldBurstVw(ref)) {
                        vwAddedLeaves = prevAdded;
                        return burstVwToArt(ref);
                    }
                }
                vwAddedLeaves = prevAdded;
            } else {
                vwAddedLeaves = prevAdded + vwAddedLeaves;
            }
            return ref;
        }

        // KIND_NODE8 or KIND_NODEP (Upper exact-byte PopART regime)
        int count = (hdr >>> 3) & 0x1FF;
        int pLen = (hdr >>> 12) & 0xFF;
        boolean hasTerm = (hdr & (1 << 20)) != 0;
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;
        if (pLen > 0) {
            int c = 0;
            int lim = Math.min(pLen, key.length - depth);
            while (c < lim && slab[base + pOffRel + c] == key[depth + c]) c++;
            if (c < pLen) {
                return splitArtPrefix(tag, id, ref, hdr, c, key, value, depth);
            }
            depth += pLen;
        }
        int cOff = base + pOffRel + ceil4(pLen);
        if (depth == key.length) {
            if (hasTerm) {
                int tid = (int) INT_LE.get(slab, cOff + (count << 2));
                oldValue = termVals[tid];
                termVals[tid] = value;
                found = true;
                return ref;
            }
            return addTerminalToArt(tag, id, value);
        }

        int b = key[depth] & 0xFF;
        int idx;
        if (tag == KIND_NODE8) {
            idx = findKeyInNode8((long) LONG_LE.get(slab, base + N8_KEYS_OFF), count, b);
        } else {
            int wi = b >>> 6;
            int bmOff = base + NP_BM_OFF;
            long w = (long) LONG_LE.get(slab, bmOff + (wi << 3));
            long bit = 1L << b;
            idx = ((w & bit) == 0L) ? -1 : (popcntBefore(slab, bmOff, wi) + Long.bitCount(w & (bit - 1L)));
        }
        if (idx < 0) {
            int rem = key.length - (depth + 1);
            int whId = allocWh(4, Math.max(16, rem + 12), true);
            whNodes[whId].appendEntry(tagOfBytes(key, depth + 1, rem), key, depth + 1, rem, value, leafCap);
            whNodes[whId].setSorted(true);
            return addChildToArtNode(tag, id, b, makeRef(KIND_NODEWH, whId));
        }
        int childRef = (int) INT_LE.get(slab, cOff + (idx << 2));
        int nextChild = insert(childRef, key, value, depth + 1);
        if (nextChild != childRef) {
            byte[] curSlab = nodeChunks[id >>> CHUNK_SHIFT];
            int curBase = (id & CHUNK_WORD_MASK) << 2;
            INT_LE.set(curSlab, curBase + pOffRel + ceil4(pLen) + (idx << 2), nextChild);
        }
        return ref;
    }

    /** Doubles {@code stride -> stride + 1} on a {@code KIND_LPC} node inside a virtual Wormhole. */
    private int doubleLpcStride(int oldId, int oldHdr0) {
        doubleCount++;
        byte[] oldSlab = nodeChunks[oldId >>> CHUNK_SHIFT];
        int oldBase = (oldId & CHUNK_WORD_MASK) << 2;
        int bitInByte = lpcBitInByte(oldHdr0);
        int oldStride = lpcStride(oldHdr0);
        int pfxByte = lpcPfxByte(oldHdr0);
        int pLen = lpcPLen(oldHdr0);
        boolean hasTerm = lpcHasTerm(oldHdr0);
        boolean isVwRoot = lpcIsVwRoot(oldHdr0);
        int oldHdr1 = (int) INT_LE.get(oldSlab, oldBase + LPC_HDR1_OFF);
        int oldVwLeaves = lpcVwLeaves(oldHdr1);
        int oldSlots = 1 << oldStride;
        int oldCOff = lpcChildrenOff(oldBase, pLen);
        int termId = hasTerm ? (int) INT_LE.get(oldSlab, oldCOff + (oldSlots << 2)) : -1;

        int splitBit = bitInByte + oldStride; // 1..7
        int shift = 7 - splitBit;
        int newStride = oldStride + 1;
        int[] newChildren = new int[1 << newStride];
        int newNonEmpty = 0;
        int addedLeaves = 0;

        for (int i = 0; i < oldSlots; i++) {
            int child = (int) INT_LE.get(oldSlab, oldCOff + (i << 2));
            if (child == REF_EMPTY) continue;

            int cTag = refTag(child);
            int cId = refId(child);
            if (cTag == KIND_NODEWH) {
                NodeWH wh = whNodes[cId];
                int offBase = NodeWH.tagsBytes(wh.cap);
                int aBase = offBase + (wh.cap << 2);
                int c0 = 0, c1 = 0, b0 = 0, b1 = 0;
                for (int j = 0; j < wh.count; j++) {
                    int meta = (int) INT_LE.get(wh.buf, offBase + (j << 2));
                    int off = meta >>> WH_LEN_BITS;
                    int len = meta & WH_LEN_MASK;
                    int bit = ((wh.buf[aBase + off] & 0xFF) >>> shift) & 1;
                    if (bit == 0) { c0++; b0 += len; } else { c1++; b1 += len; }
                }
                if (c0 == 0) {
                    newChildren[(i << 1) | 1] = child;
                    newNonEmpty++;
                } else if (c1 == 0) {
                    newChildren[i << 1] = child;
                    newNonEmpty++;
                } else {
                    int lId = allocWh(Math.min(leafCap, c0 + 4), b0 + 24, false);
                    int rId = allocWh(Math.min(leafCap, c1 + 4), b1 + 24, false);
                    NodeWH lWh = whNodes[lId];
                    NodeWH rWh = whNodes[rId];
                    for (int j = 0; j < wh.count; j++) {
                        int meta = (int) INT_LE.get(wh.buf, offBase + (j << 2));
                        int off = meta >>> WH_LEN_BITS;
                        int len = meta & WH_LEN_MASK;
                        int bit = ((wh.buf[aBase + off] & 0xFF) >>> shift) & 1;
                        if (bit == 0) lWh.appendEntry(wh.buf[j], wh.buf, aBase + off, len, wh.vals[j], leafCap);
                        else          rWh.appendEntry(wh.buf[j], wh.buf, aBase + off, len, wh.vals[j], leafCap);
                    }
                    freeWh(cId);
                    newChildren[i << 1] = makeRef(KIND_NODEWH, lId);
                    newChildren[(i << 1) | 1] = makeRef(KIND_NODEWH, rId);
                    newNonEmpty += 2;
                    addedLeaves++;
                }
            } else if (cTag == KIND_LPC) {
                byte[] cSlab = nodeChunks[cId >>> CHUNK_SHIFT];
                int cBase = (cId & CHUNK_WORD_MASK) << 2;
                int cHdr0 = (int) INT_LE.get(cSlab, cBase);
                if (lpcIsVwRoot(cHdr0)) {
                    // Deeper width-1 VW child: its prefix[0] is the carved byte h
                    int h = cSlab[cBase + LPC_PREFIX_OFF] & 0xFF;
                    newChildren[(i << 1) | ((h >>> shift) & 1)] = child;
                    newNonEmpty++;
                } else {
                    int cBit = lpcBitInByte(cHdr0);
                    int cStride = lpcStride(cHdr0);
                    int cPfx = lpcPfxByte(cHdr0);
                    int cKidsOff = lpcChildrenOff(cBase, 0);
                    if (cBit == splitBit) {
                        if (cStride == 1) {
                            // Level compression! Absorb binary child completely.
                            int lc = (int) INT_LE.get(cSlab, cKidsOff);
                            int rc = (int) INT_LE.get(cSlab, cKidsOff + 4);
                            newChildren[i << 1] = lc;
                            newChildren[(i << 1) | 1] = rc;
                            if (lc != REF_EMPTY) newNonEmpty++;
                            if (rc != REF_EMPTY) newNonEmpty++;
                        } else {
                            // Halve multi-bit child into two (cStride - 1) nodes
                            int half = 1 << (cStride - 1);
                            int lne = 0, rne = 0;
                            for (int h = 0; h < half; h++) {
                                if ((int) INT_LE.get(cSlab, cKidsOff + (h << 2)) != REF_EMPTY) lne++;
                                if ((int) INT_LE.get(cSlab, cKidsOff + ((half + h) << 2)) != REF_EMPTY) rne++;
                            }
                            if (lne > 0) {
                                int ln = allocLpc(splitBit + 1, cStride - 1, cPfx, 0, EMPTY_BYTES, 0, false, -1, false, lne, 0);
                                int lid = refId(ln);
                                System.arraycopy(cSlab, cKidsOff, nodeChunks[lid >>> CHUNK_SHIFT],
                                        lpcChildrenOff((lid & CHUNK_WORD_MASK) << 2, 0), half << 2);
                                newChildren[i << 1] = ln;
                                newNonEmpty++;
                            }
                            if (rne > 0) {
                                int rn = allocLpc(splitBit + 1, cStride - 1, cPfx | (1 << shift), 0, EMPTY_BYTES, 0, false, -1, false, rne, 0);
                                int rid = refId(rn);
                                System.arraycopy(cSlab, cKidsOff + (half << 2), nodeChunks[rid >>> CHUNK_SHIFT],
                                        lpcChildrenOff((rid & CHUNK_WORD_MASK) << 2, 0), half << 2);
                                newChildren[(i << 1) | 1] = rn;
                                newNonEmpty++;
                            }
                        }
                    } else {
                        // cBit > splitBit: c's prefixByte already fixes splitBit!
                        newChildren[(i << 1) | ((cPfx >>> shift) & 1)] = child;
                        newNonEmpty++;
                    }
                }
            } else {
                // Width-1 Node8 or NodeP child burst from a carved VW: prefix[0] is h
                byte[] cSlab = nodeChunks[cId >>> CHUNK_SHIFT];
                int cBase = (cId & CHUNK_WORD_MASK) << 2;
                int pOffRel = (cTag == KIND_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;
                int h = cSlab[cBase + pOffRel] & 0xFF;
                newChildren[(i << 1) | ((h >>> shift) & 1)] = child;
                newNonEmpty++;
            }
        }

        int newVwLeaves = isVwRoot ? Math.min(1023, oldVwLeaves + addedLeaves) : 0;
        if (!isVwRoot && addedLeaves > 0) vwAddedLeaves += addedLeaves;
        int newRef = allocLpc(bitInByte, newStride, pfxByte, pLen, oldSlab, oldBase + LPC_PREFIX_OFF,
                hasTerm, termId, isVwRoot, newNonEmpty, newVwLeaves);
        int nId = refId(newRef);
        byte[] nSlab = nodeChunks[nId >>> CHUNK_SHIFT];
        int nCOff = lpcChildrenOff((nId & CHUNK_WORD_MASK) << 2, pLen);
        for (int s = 0; s < newChildren.length; s++) INT_LE.set(nSlab, nCOff + (s << 2), newChildren[s]);
        if (isVwRoot && newVwLeaves >= burstThreshold && shouldBurstVw(newRef)) {
            return burstVwToArt(newRef);
        }
        return newRef;
    }

    private int insertIntoVwLeaf(int whId, byte[] key, V value, int depth) {
        NodeWH wh = whNodes[whId];
        int rem = key.length - depth;
        byte kt = tagOfBytes(key, depth, rem);
        int slot = findSlotInWhBytes(wh, kt, key, depth, rem);
        if (slot >= 0) {
            oldValue = wh.vals[slot];
            wh.vals[slot] = value;
            found = true;
            return makeRef(KIND_NODEWH, whId);
        }
        if (wh.count < leafCap) {
            wh.appendEntry(kt, key, depth, rem, value, leafCap);
            return makeRef(KIND_NODEWH, whId);
        }
        int n = wh.count + 1;
        byte[][] sufs = new byte[n][];
        Object[] vals = new Object[n];
        extractWhEntries(wh, sufs, vals);
        sufs[wh.count] = rem > 0 ? Arrays.copyOfRange(key, depth, key.length) : EMPTY_BYTES;
        vals[wh.count] = value;
        freeWh(whId);

        int minB = 255, maxB = 0;
        for (int i = 0; i < n; i++) {
            int b = sufs[i][0] & 0xFF;
            if (b < minB) minB = b;
            if (b > maxB) maxB = b;
        }
        if (minB == maxB) {
            return buildLpcVwFromKeys(sufs, vals, n);
        }
        vwAddedLeaves += 1;
        int bitInByte = Integer.numberOfLeadingZeros(minB ^ maxB) - 24;
        int shift = 7 - bitInByte;
        int lc = 0, rc = 0, lb = 0, rb = 0;
        for (int i = 0; i < n; i++) {
            if (((sufs[i][0] >>> shift) & 1) == 0) { lc++; lb += sufs[i].length; }
            else { rc++; rb += sufs[i].length; }
        }
        int lId = allocWh(Math.min(leafCap, lc + 4), lb + 24, false);
        int rId = allocWh(Math.min(leafCap, rc + 4), rb + 24, false);
        NodeWH lWh = whNodes[lId], rWh = whNodes[rId];
        for (int i = 0; i < n; i++) {
            byte[] s = sufs[i];
            if (((s[0] >>> shift) & 1) == 0) lWh.appendEntry(tagOfBytes(s, 0, s.length), s, 0, s.length, vals[i], leafCap);
            else rWh.appendEntry(tagOfBytes(s, 0, s.length), s, 0, s.length, vals[i], leafCap);
        }
        int pfxByte = minB & ((0xFF00 >>> bitInByte) & 0xFF);
        int lpcRef = allocLpc(bitInByte, 1, pfxByte, 0, EMPTY_BYTES, 0, false, -1, false, 2, 0);
        int lid = refId(lpcRef);
        byte[] slab = nodeChunks[lid >>> CHUNK_SHIFT];
        int cOff = lpcChildrenOff((lid & CHUNK_WORD_MASK) << 2, 0);
        INT_LE.set(slab, cOff, makeRef(KIND_NODEWH, lId));
        INT_LE.set(slab, cOff + 4, makeRef(KIND_NODEWH, rId));
        return lpcRef;
    }

    private int insertLpcAbove(int oldId, int oldRef, int oldHdr0, int diffBits, int b,
                               byte[] key, V value, int depth) {
        int newBit = Integer.numberOfLeadingZeros(diffBits) - 24;
        int newPfxByte = b & ((0xFF00 >>> newBit) & 0xFF);
        boolean wasVwRoot = lpcIsVwRoot(oldHdr0);
        int oldPLen = lpcPLen(oldHdr0);
        boolean oldHasTerm = lpcHasTerm(oldHdr0);
        int oldStride = lpcStride(oldHdr0);

        byte[] oldSlab = nodeChunks[oldId >>> CHUNK_SHIFT];
        int oldBase = (oldId & CHUNK_WORD_MASK) << 2;
        int oldHdr1 = (int) INT_LE.get(oldSlab, oldBase + LPC_HDR1_OFF);
        int oldVwLeaves = lpcVwLeaves(oldHdr1);
        int oldTermId = oldHasTerm ? (int) INT_LE.get(oldSlab, lpcChildrenOff(oldBase, oldPLen) + ((1 << oldStride) << 2)) : -1;

        int demotedOldRef = oldRef;
        if (wasVwRoot) {
            demotedOldRef = allocLpc(lpcBitInByte(oldHdr0), oldStride, lpcPfxByte(oldHdr0),
                    0, EMPTY_BYTES, 0, false, -1, false, lpcNonEmpty(oldHdr1), 0);
            int dId = refId(demotedOldRef);
            System.arraycopy(oldSlab, lpcChildrenOff(oldBase, oldPLen),
                    nodeChunks[dId >>> CHUNK_SHIFT], lpcChildrenOff((dId & CHUNK_WORD_MASK) << 2, 0),
                    (1 << oldStride) << 2);
        }

        int rem = key.length - depth;
        int newWhId = allocWh(4, Math.max(16, rem + 12), true);
        whNodes[newWhId].appendEntry(tagOfBytes(key, depth, rem), key, depth, rem, value, leafCap);
        whNodes[newWhId].setSorted(true);
        int newLeafRef = makeRef(KIND_NODEWH, newWhId);

        int newBitVal = (b >>> (7 - newBit)) & 1;
        int leftChild = (newBitVal == 0) ? newLeafRef : demotedOldRef;
        int rightChild = (newBitVal == 0) ? demotedOldRef : newLeafRef;

        int newVwLeaves = wasVwRoot ? Math.min(1023, oldVwLeaves + 1) : 0;
        int parentRef = allocLpc(newBit, 1, newPfxByte, wasVwRoot ? oldPLen : 0,
                oldSlab, oldBase + LPC_PREFIX_OFF,
                wasVwRoot && oldHasTerm, oldTermId, wasVwRoot, 2, newVwLeaves);
        int pId = refId(parentRef);
        byte[] pSlab = nodeChunks[pId >>> CHUNK_SHIFT];
        int pCOff = lpcChildrenOff((pId & CHUNK_WORD_MASK) << 2, wasVwRoot ? oldPLen : 0);
        INT_LE.set(pSlab, pCOff, leftChild);
        INT_LE.set(pSlab, pCOff + 4, rightChild);

        if (wasVwRoot) {
            if (newVwLeaves >= burstThreshold && shouldBurstVw(parentRef)) {
                return burstVwToArt(parentRef);
            }
        } else {
            vwAddedLeaves += 1;
        }
        return parentRef;
    }

    private int splitLpcPrefix(int oldId, int oldRef, int oldHdr0, int c, byte[] key, V value, int depth) {
        byte[] oldSlab = nodeChunks[oldId >>> CHUNK_SHIFT];
        int oldBase = (oldId & CHUNK_WORD_MASK) << 2;
        int oldPLen = lpcPLen(oldHdr0);
        int oldStride = lpcStride(oldHdr0);
        boolean oldHasTerm = lpcHasTerm(oldHdr0);
        int oldHdr1 = (int) INT_LE.get(oldSlab, oldBase + LPC_HDR1_OFF);
        int oldTermId = oldHasTerm ? (int) INT_LE.get(oldSlab, lpcChildrenOff(oldBase, oldPLen) + ((1 << oldStride) << 2)) : -1;

        int oldByte = oldSlab[oldBase + LPC_PREFIX_OFF + c] & 0xFF;
        int remOldPLen = oldPLen - c; // >= 1, starts with oldByte (preserves width-1 invariant!)
        int trimmedOld = allocLpc(lpcBitInByte(oldHdr0), oldStride, lpcPfxByte(oldHdr0),
                remOldPLen, oldSlab, oldBase + LPC_PREFIX_OFF + c,
                oldHasTerm, oldTermId, true, lpcNonEmpty(oldHdr1), lpcVwLeaves(oldHdr1));
        int tId = refId(trimmedOld);
        System.arraycopy(oldSlab, lpcChildrenOff(oldBase, oldPLen),
                nodeChunks[tId >>> CHUNK_SHIFT], lpcChildrenOff((tId & CHUNK_WORD_MASK) << 2, remOldPLen),
                (1 << oldStride) << 2);

        if (depth + c == key.length) {
            int tid = allocTermVal(value);
            int bitInByte = 0;
            int parent = allocLpc(bitInByte, 1, 0, c, oldSlab, oldBase + LPC_PREFIX_OFF, true, tid, true, 1, 1);
            int pId = refId(parent);
            byte[] pSlab = nodeChunks[pId >>> CHUNK_SHIFT];
            int pCOff = lpcChildrenOff((pId & CHUNK_WORD_MASK) << 2, c);
            int bit = (oldByte >>> 7) & 1;
            INT_LE.set(pSlab, pCOff + (bit << 2), trimmedOld);
            return parent;
        }
        int newByte = key[depth + c] & 0xFF;
        int diffBit = Integer.numberOfLeadingZeros(oldByte ^ newByte) - 24;
        int pfxByte = oldByte & ((0xFF00 >>> diffBit) & 0xFF);
        int rem = key.length - (depth + c);
        int whId = allocWh(4, Math.max(16, rem + 12), true);
        whNodes[whId].appendEntry(tagOfBytes(key, depth + c, rem), key, depth + c, rem, value, leafCap);
        whNodes[whId].setSorted(true);
        int newLeafRef = makeRef(KIND_NODEWH, whId);

        int parent = allocLpc(diffBit, 1, pfxByte, c, oldSlab, oldBase + LPC_PREFIX_OFF, false, -1, true, 2, 1);
        int pId = refId(parent);
        byte[] pSlab = nodeChunks[pId >>> CHUNK_SHIFT];
        int pCOff = lpcChildrenOff((pId & CHUNK_WORD_MASK) << 2, c);
        int oldBit = (oldByte >>> (7 - diffBit)) & 1;
        INT_LE.set(pSlab, pCOff + (oldBit << 2), trimmedOld);
        INT_LE.set(pSlab, pCOff + ((1 - oldBit) << 2), newLeafRef);
        return parent;
    }

    private int addTerminalToLpc(int oldId, int oldHdr0, V value) {
        byte[] oldSlab = nodeChunks[oldId >>> CHUNK_SHIFT];
        int oldBase = (oldId & CHUNK_WORD_MASK) << 2;
        int pLen = lpcPLen(oldHdr0);
        int stride = lpcStride(oldHdr0);
        int oldHdr1 = (int) INT_LE.get(oldSlab, oldBase + LPC_HDR1_OFF);
        int tid = allocTermVal(value);
        int newRef = allocLpc(lpcBitInByte(oldHdr0), stride, lpcPfxByte(oldHdr0),
                pLen, oldSlab, oldBase + LPC_PREFIX_OFF,
                true, tid, lpcIsVwRoot(oldHdr0), lpcNonEmpty(oldHdr1), lpcVwLeaves(oldHdr1));
        int nId = refId(newRef);
        System.arraycopy(oldSlab, lpcChildrenOff(oldBase, pLen),
                nodeChunks[nId >>> CHUNK_SHIFT], lpcChildrenOff((nId & CHUNK_WORD_MASK) << 2, pLen),
                (1 << stride) << 2);
        return newRef;
    }

    /** Builds a fresh {@code KIND_LPC} virtual Wormhole root from {@code n} suffixes (with LCP stripped). */
    private int buildLpcVwFromKeys(byte[][] sufs, Object[] vals, int n) {
        int lcp = sufs[0].length;
        for (int i = 1; i < n && lcp > 0; i++) {
            byte[] a = sufs[0], b = sufs[i];
            int lim = Math.min(lcp, b.length);
            int c = 0;
            while (c < lim && a[c] == b[c]) c++;
            lcp = c;
        }
        int pLen = Math.min(lcp, 255);
        byte[] pfx = pLen > 0 ? Arrays.copyOf(sufs[0], pLen) : EMPTY_BYTES;

        int termIdx = -1;
        for (int i = 0; i < n; i++) {
            if (sufs[i].length == pLen) { termIdx = i; break; }
        }
        int remN = termIdx >= 0 ? n - 1 : n;
        byte[][] remS = new byte[remN][];
        Object[] remV = new Object[remN];
        int k = 0;
        for (int i = 0; i < n; i++) {
            if (i == termIdx) continue;
            remS[k] = pLen > 0 ? Arrays.copyOfRange(sufs[i], pLen, sufs[i].length) : sufs[i];
            remV[k++] = vals[i];
        }

        boolean hasTerm = termIdx >= 0;
        int termId = hasTerm ? allocTermVal(vals[termIdx]) : -1;

        int minB = 255, maxB = 0;
        for (int i = 0; i < remN; i++) {
            int b = remS[i][0] & 0xFF;
            if (b < minB) minB = b;
            if (b > maxB) maxB = b;
        }
        if (minB == maxB) {
            // Long shared prefix > 255 or terminal + single next byte
            int child = (remN <= leafCap)
                    ? makeLeafFromArrays(remS, remV, remN)
                    : buildLpcVwFromKeys(remS, remV, remN);
            int parent = allocLpc(0, 1, 0, pLen, pfx, 0, hasTerm, termId, true, 1, 1);
            int pId = refId(parent);
            INT_LE.set(nodeChunks[pId >>> CHUNK_SHIFT], lpcChildrenOff((pId & CHUNK_WORD_MASK) << 2, pLen) + (((minB >>> 7) & 1) << 2), child);
            return parent;
        }

        int bitInByte = Integer.numberOfLeadingZeros(minB ^ maxB) - 24;
        int shift = 7 - bitInByte;
        int lc = 0, rc = 0;
        for (int i = 0; i < remN; i++) {
            if (((remS[i][0] >>> shift) & 1) == 0) lc++; else rc++;
        }
        byte[][] lS = new byte[lc][]; Object[] lV = new Object[lc];
        byte[][] rS = new byte[rc][]; Object[] rV = new Object[rc];
        int li = 0, ri = 0;
        for (int i = 0; i < remN; i++) {
            if (((remS[i][0] >>> shift) & 1) == 0) { lS[li] = remS[i]; lV[li++] = remV[i]; }
            else { rS[ri] = remS[i]; rV[ri++] = remV[i]; }
        }
        int lChild = (lc <= leafCap) ? makeLeafFromArrays(lS, lV, lc) : buildLpcVwFromKeys(lS, lV, lc);
        int rChild = (rc <= leafCap) ? makeLeafFromArrays(rS, rV, rc) : buildLpcVwFromKeys(rS, rV, rc);
        int pfxByte = minB & ((0xFF00 >>> bitInByte) & 0xFF);
        int parent = allocLpc(bitInByte, 1, pfxByte, pLen, pfx, 0, hasTerm, termId, true, 2, 2);
        int pId = refId(parent);
        byte[] pSlab = nodeChunks[pId >>> CHUNK_SHIFT];
        int pCOff = lpcChildrenOff((pId & CHUNK_WORD_MASK) << 2, pLen);
        INT_LE.set(pSlab, pCOff, lChild);
        INT_LE.set(pSlab, pCOff + 4, rChild);
        return parent;
    }

    private int makeLeafFromArrays(byte[][] sufs, Object[] vals, int n) {
        int totalB = 0;
        for (int i = 0; i < n; i++) totalB += sufs[i].length;
        int whId = allocWh(Math.min(leafCap, n + 4), totalB + 24, false);
        NodeWH wh = whNodes[whId];
        for (int i = 0; i < n; i++) {
            byte[] s = sufs[i];
            wh.appendEntry(tagOfBytes(s, 0, s.length), s, 0, s.length, vals[i], leafCap);
        }
        return makeRef(KIND_NODEWH, whId);
    }

    // ==================== Adaptive Burst Guard & Local VW -> ART Burst ====================

    private boolean shouldBurstVw(int vwRootRef) {
        if (minChildFill <= 0) return true;
        long[] seen = new long[4];
        int[] totals = new int[2]; // [0] = totalKeys, [1] = carvedInternalChildren
        scanVwForGuard(vwRootRef, true, seen, totals);
        int distinct = Long.bitCount(seen[0]) + Long.bitCount(seen[1]) + Long.bitCount(seen[2]) + Long.bitCount(seen[3]);
        return distinct > 0 && totals[0] >= distinct * minChildFill;
    }

    private void scanVwForGuard(int ref, boolean isRoot, long[] seen, int[] totals) {
        if (ref == REF_EMPTY) return;
        int tag = refTag(ref);
        int id = refId(ref);
        if (tag == KIND_NODEWH) {
            NodeWH wh = whNodes[id];
            int offBase = NodeWH.tagsBytes(wh.cap);
            int aBase = offBase + (wh.cap << 2);
            for (int i = 0; i < wh.count; i++) {
                int meta = (int) INT_LE.get(wh.buf, offBase + (i << 2));
                int b = wh.buf[aBase + (meta >>> WH_LEN_BITS)] & 0xFF;
                seen[b >>> 6] |= (1L << b);
            }
            totals[0] += wh.count;
            return;
        }
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        if (tag == KIND_LPC) {
            int hdr0 = (int) INT_LE.get(slab, base);
            if (!isRoot && lpcIsVwRoot(hdr0)) {
                int h = slab[base + LPC_PREFIX_OFF] & 0xFF;
                seen[h >>> 6] |= (1L << h);
                totals[0] += leafCap; // carved subtree has > leafCap keys
                return;
            }
            int pLen = isRoot ? lpcPLen(hdr0) : 0;
            int slots = 1 << lpcStride(hdr0);
            int cOff = lpcChildrenOff(base, pLen);
            for (int i = 0; i < slots; i++) {
                scanVwForGuard((int) INT_LE.get(slab, cOff + (i << 2)), false, seen, totals);
            }
            return;
        }
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;
        int h = slab[base + pOffRel] & 0xFF;
        seen[h >>> 6] |= (1L << h);
        totals[0] += leafCap;
    }

    /** Bursts a {@code KIND_LPC} virtual Wormhole locally into exact-byte {@code KIND_NODE8} / {@code KIND_NODEP}. */
    private int burstVwToArt(int vwRootRef) {
        burstCount++;
        int rId = refId(vwRootRef);
        byte[] rSlab = nodeChunks[rId >>> CHUNK_SHIFT];
        int rBase = (rId & CHUNK_WORD_MASK) << 2;
        int rHdr0 = (int) INT_LE.get(rSlab, rBase);
        int pLen = lpcPLen(rHdr0);
        boolean hasTerm = lpcHasTerm(rHdr0);
        int stride = lpcStride(rHdr0);
        int termId = hasTerm ? (int) INT_LE.get(rSlab, lpcChildrenOff(rBase, pLen) + ((1 << stride) << 2)) : -1;
        byte[] pfx = pLen > 0 ? Arrays.copyOfRange(rSlab, rBase + LPC_PREFIX_OFF, rBase + LPC_PREFIX_OFF + pLen) : EMPTY_BYTES;

        int[] counts = new int[256];
        int[] byteTotals = new int[256];
        int[] carved = new int[256]; // existing width-1 deeper internal children
        collectVwCounts(vwRootRef, true, counts, byteTotals, carved);

        byte[][][] bucketS = new byte[256][][];
        Object[][][] bucketV = new Object[256][][];
        int[] pos = new int[256];
        for (int b = 0; b < 256; b++) {
            if (counts[b] > 0) {
                bucketS[b] = new byte[counts[b]][];
                bucketV[b] = new Object[1][counts[b]];
            }
        }
        drainVwLeaves(vwRootRef, true, bucketS, bucketV, pos);

        int distinct = 0;
        int[] childRefs = new int[256];
        for (int b = 0; b < 256; b++) {
            if (carved[b] != REF_EMPTY) {
                childRefs[b] = stripFirstPrefixByte(carved[b]);
                distinct++;
            } else if (counts[b] > 0) {
                int c = counts[b];
                if (c <= leafCap) {
                    int whId = allocWh(Math.min(leafCap, c + 4), byteTotals[b] + 24, false);
                    NodeWH wh = whNodes[whId];
                    byte[][] bs = bucketS[b];
                    Object[] bv = bucketV[b][0];
                    for (int i = 0; i < c; i++) {
                        byte[] s = bs[i];
                        wh.appendEntry(tagOfBytes(s, 0, s.length), s, 0, s.length, bv[i], leafCap);
                    }
                    childRefs[b] = makeRef(KIND_NODEWH, whId);
                } else {
                    childRefs[b] = buildLpcVwFromKeys(bucketS[b], bucketV[b][0], c);
                }
                distinct++;
            }
        }

        return allocArtNodeFromBuckets(pfx, pLen, hasTerm, termId, childRefs, distinct);
    }

    private void collectVwCounts(int ref, boolean isRoot, int[] counts, int[] byteTotals, int[] carved) {
        if (ref == REF_EMPTY) return;
        int tag = refTag(ref);
        int id = refId(ref);
        if (tag == KIND_NODEWH) {
            NodeWH wh = whNodes[id];
            int offBase = NodeWH.tagsBytes(wh.cap);
            int aBase = offBase + (wh.cap << 2);
            for (int i = 0; i < wh.count; i++) {
                int meta = (int) INT_LE.get(wh.buf, offBase + (i << 2));
                int off = meta >>> WH_LEN_BITS;
                int len = meta & WH_LEN_MASK;
                int b = wh.buf[aBase + off] & 0xFF;
                counts[b]++;
                byteTotals[b] += len - 1;
            }
            return;
        }
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        if (tag == KIND_LPC) {
            int hdr0 = (int) INT_LE.get(slab, base);
            if (!isRoot && lpcIsVwRoot(hdr0)) {
                carved[slab[base + LPC_PREFIX_OFF] & 0xFF] = ref;
                return;
            }
            int pLen = isRoot ? lpcPLen(hdr0) : 0;
            int slots = 1 << lpcStride(hdr0);
            int cOff = lpcChildrenOff(base, pLen);
            for (int i = 0; i < slots; i++) {
                collectVwCounts((int) INT_LE.get(slab, cOff + (i << 2)), false, counts, byteTotals, carved);
            }
            return;
        }
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;
        carved[slab[base + pOffRel] & 0xFF] = ref;
    }

    private void drainVwLeaves(int ref, boolean isRoot, byte[][][] bucketS, Object[][][] bucketV, int[] pos) {
        if (ref == REF_EMPTY) return;
        int tag = refTag(ref);
        int id = refId(ref);
        if (tag == KIND_NODEWH) {
            NodeWH wh = whNodes[id];
            int offBase = NodeWH.tagsBytes(wh.cap);
            int aBase = offBase + (wh.cap << 2);
            for (int i = 0; i < wh.count; i++) {
                int meta = (int) INT_LE.get(wh.buf, offBase + (i << 2));
                int off = meta >>> WH_LEN_BITS;
                int len = meta & WH_LEN_MASK;
                int b = wh.buf[aBase + off] & 0xFF;
                int p = pos[b]++;
                byte[] stripped = len > 1 ? Arrays.copyOfRange(wh.buf, aBase + off + 1, aBase + off + len) : EMPTY_BYTES;
                bucketS[b][p] = stripped;
                bucketV[b][0][p] = wh.vals[i];
            }
            freeWh(id);
            return;
        }
        if (tag != KIND_LPC) return;
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int hdr0 = (int) INT_LE.get(slab, base);
        if (!isRoot && lpcIsVwRoot(hdr0)) return;
        int pLen = isRoot ? lpcPLen(hdr0) : 0;
        int slots = 1 << lpcStride(hdr0);
        int cOff = lpcChildrenOff(base, pLen);
        for (int i = 0; i < slots; i++) {
            drainVwLeaves((int) INT_LE.get(slab, cOff + (i << 2)), false, bucketS, bucketV, pos);
        }
    }

    private int stripFirstPrefixByte(int ref) {
        int tag = refTag(ref);
        int id = refId(ref);
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int hdr = (int) INT_LE.get(slab, base);
        if (tag == KIND_LPC) {
            int pLen = lpcPLen(hdr);
            int stride = lpcStride(hdr);
            boolean hasTerm = lpcHasTerm(hdr);
            int hdr1 = (int) INT_LE.get(slab, base + LPC_HDR1_OFF);
            int tid = hasTerm ? (int) INT_LE.get(slab, lpcChildrenOff(base, pLen) + ((1 << stride) << 2)) : -1;
            int nr = allocLpc(lpcBitInByte(hdr), stride, lpcPfxByte(hdr),
                    pLen - 1, slab, base + LPC_PREFIX_OFF + 1,
                    hasTerm, tid, true, lpcNonEmpty(hdr1), lpcVwLeaves(hdr1));
            int nid = refId(nr);
            System.arraycopy(slab, lpcChildrenOff(base, pLen),
                    nodeChunks[nid >>> CHUNK_SHIFT], lpcChildrenOff((nid & CHUNK_WORD_MASK) << 2, pLen - 1),
                    (1 << stride) << 2);
            return nr;
        }
        int count = (hdr >>> 3) & 0x1FF;
        int pLen = (hdr >>> 12) & 0xFF;
        boolean hasTerm = (hdr & (1 << 20)) != 0;
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;
        int newPLen = pLen - 1;
        int bytes = pOffRel + ceil4(newPLen) + (count << 2) + (hasTerm ? 4 : 0);
        int nid = allocWords(bytes >>> 2);
        byte[] ns = nodeChunks[nid >>> CHUNK_SHIFT];
        int nb = (nid & CHUNK_WORD_MASK) << 2;
        INT_LE.set(ns, nb, packArtHdr(tag, count, newPLen, hasTerm));
        System.arraycopy(slab, base + 4, ns, nb + 4, pOffRel - 4);
        if (newPLen > 0) System.arraycopy(slab, base + pOffRel + 1, ns, nb + pOffRel, newPLen);
        System.arraycopy(slab, base + pOffRel + ceil4(pLen), ns, nb + pOffRel + ceil4(newPLen), (count << 2) + (hasTerm ? 4 : 0));
        return makeRef(tag, nid);
    }

    // ==================== Exact-Byte PopART Node8 / NodeP Helpers ====================

    private int allocArtNodeFromBuckets(byte[] pfx, int pLen, boolean hasTerm, int termId, int[] childRefs, int distinct) {
        if (distinct <= 8) {
            int bytes = N8_PREFIX_OFF + ceil4(pLen) + (distinct << 2) + (hasTerm ? 4 : 0);
            int id = allocWords(bytes >>> 2);
            byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
            int base = (id & CHUNK_WORD_MASK) << 2;
            INT_LE.set(slab, base, packArtHdr(KIND_NODE8, distinct, pLen, hasTerm));
            long keys = 0L;
            if (pLen > 0) System.arraycopy(pfx, 0, slab, base + N8_PREFIX_OFF, pLen);
            int cOff = base + N8_PREFIX_OFF + ceil4(pLen);
            int slot = 0;
            for (int b = 0; b < 256; b++) {
                if (childRefs[b] != REF_EMPTY) {
                    keys |= ((long) b) << (slot << 3);
                    INT_LE.set(slab, cOff + (slot << 2), childRefs[b]);
                    slot++;
                }
            }
            LONG_LE.set(slab, base + N8_KEYS_OFF, keys);
            if (hasTerm) INT_LE.set(slab, cOff + (distinct << 2), termId);
            return makeRef(KIND_NODE8, id);
        }
        int bytes = NP_PREFIX_OFF + ceil4(pLen) + (distinct << 2) + (hasTerm ? 4 : 0);
        int id = allocWords(bytes >>> 2);
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        INT_LE.set(slab, base, packArtHdr(KIND_NODEP, distinct, pLen, hasTerm));
        long w0 = 0L, w1 = 0L, w2 = 0L, w3 = 0L;
        if (pLen > 0) System.arraycopy(pfx, 0, slab, base + NP_PREFIX_OFF, pLen);
        int cOff = base + NP_PREFIX_OFF + ceil4(pLen);
        int slot = 0;
        for (int b = 0; b < 256; b++) {
            if (childRefs[b] != REF_EMPTY) {
                int wi = b >>> 6;
                long bit = 1L << b;
                if (wi == 0) w0 |= bit; else if (wi == 1) w1 |= bit; else if (wi == 2) w2 |= bit; else w3 |= bit;
                INT_LE.set(slab, cOff + (slot << 2), childRefs[b]);
                slot++;
            }
        }
        LONG_LE.set(slab, base + NP_BM_OFF, w0);
        LONG_LE.set(slab, base + NP_BM_OFF + 8, w1);
        LONG_LE.set(slab, base + NP_BM_OFF + 16, w2);
        LONG_LE.set(slab, base + NP_BM_OFF + 24, w3);
        if (hasTerm) INT_LE.set(slab, cOff + (distinct << 2), termId);
        return makeRef(KIND_NODEP, id);
    }

    private int splitArtPrefix(int tag, int oldId, int oldRef, int oldHdr, int c, byte[] key, V value, int depth) {
        byte[] oldSlab = nodeChunks[oldId >>> CHUNK_SHIFT];
        int oldBase = (oldId & CHUNK_WORD_MASK) << 2;
        int count = (oldHdr >>> 3) & 0x1FF;
        int oldPLen = (oldHdr >>> 12) & 0xFF;
        boolean oldHasTerm = (oldHdr & (1 << 20)) != 0;
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;

        int oldByte = oldSlab[oldBase + pOffRel + c] & 0xFF;
        int newOldPLen = oldPLen - c - 1;
        int oldBytes = pOffRel + ceil4(newOldPLen) + (count << 2) + (oldHasTerm ? 4 : 0);
        int trimmedId = allocWords(oldBytes >>> 2);
        byte[] ts = nodeChunks[trimmedId >>> CHUNK_SHIFT];
        int tb = (trimmedId & CHUNK_WORD_MASK) << 2;
        INT_LE.set(ts, tb, packArtHdr(tag, count, newOldPLen, oldHasTerm));
        System.arraycopy(oldSlab, oldBase + 4, ts, tb + 4, pOffRel - 4);
        if (newOldPLen > 0) System.arraycopy(oldSlab, oldBase + pOffRel + c + 1, ts, tb + pOffRel, newOldPLen);
        System.arraycopy(oldSlab, oldBase + pOffRel + ceil4(oldPLen), ts, tb + pOffRel + ceil4(newOldPLen),
                (count << 2) + (oldHasTerm ? 4 : 0));
        int trimmedOld = makeRef(tag, trimmedId);

        byte[] pfx = c > 0 ? Arrays.copyOfRange(oldSlab, oldBase + pOffRel, oldBase + pOffRel + c) : EMPTY_BYTES;
        int[] childRefs = new int[256];
        childRefs[oldByte] = trimmedOld;
        if (depth + c == key.length) {
            return allocArtNodeFromBuckets(pfx, c, true, allocTermVal(value), childRefs, 1);
        }
        int newByte = key[depth + c] & 0xFF;
        int rem = key.length - (depth + c + 1);
        int whId = allocWh(4, Math.max(16, rem + 12), true);
        whNodes[whId].appendEntry(tagOfBytes(key, depth + c + 1, rem), key, depth + c + 1, rem, value, leafCap);
        whNodes[whId].setSorted(true);
        childRefs[newByte] = makeRef(KIND_NODEWH, whId);
        return allocArtNodeFromBuckets(pfx, c, false, -1, childRefs, 2);
    }

    private int addTerminalToArt(int tag, int oldId, V value) {
        byte[] oldSlab = nodeChunks[oldId >>> CHUNK_SHIFT];
        int oldBase = (oldId & CHUNK_WORD_MASK) << 2;
        int oldHdr = (int) INT_LE.get(oldSlab, oldBase);
        int count = (oldHdr >>> 3) & 0x1FF;
        int pLen = (oldHdr >>> 12) & 0xFF;
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;
        int bytes = pOffRel + ceil4(pLen) + (count << 2) + 4;
        int nid = allocWords(bytes >>> 2);
        byte[] ns = nodeChunks[nid >>> CHUNK_SHIFT];
        int nb = (nid & CHUNK_WORD_MASK) << 2;
        INT_LE.set(ns, nb, packArtHdr(tag, count, pLen, true));
        System.arraycopy(oldSlab, oldBase + 4, ns, nb + 4, bytes - 8);
        INT_LE.set(ns, nb + bytes - 4, allocTermVal(value));
        return makeRef(tag, nid);
    }

    private int addChildToArtNode(int tag, int oldId, int b, int newChildRef) {
        byte[] oldSlab = nodeChunks[oldId >>> CHUNK_SHIFT];
        int oldBase = (oldId & CHUNK_WORD_MASK) << 2;
        int oldHdr = (int) INT_LE.get(oldSlab, oldBase);
        int count = (oldHdr >>> 3) & 0x1FF;
        int pLen = (oldHdr >>> 12) & 0xFF;
        boolean hasTerm = (oldHdr & (1 << 20)) != 0;
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;
        int oldCOff = oldBase + pOffRel + ceil4(pLen);
        int termId = hasTerm ? (int) INT_LE.get(oldSlab, oldCOff + (count << 2)) : -1;

        if (tag == KIND_NODE8 && count < 8) {
            long oldKeys = (long) LONG_LE.get(oldSlab, oldBase + N8_KEYS_OFF);
            int ins = 0;
            while (ins < count && (((int) (oldKeys >>> (ins << 3))) & 0xFF) < b) ins++;
            long newKeys = 0L;
            int bytes = N8_PREFIX_OFF + ceil4(pLen) + ((count + 1) << 2) + (hasTerm ? 4 : 0);
            int nid = allocWords(bytes >>> 2);
            byte[] ns = nodeChunks[nid >>> CHUNK_SHIFT];
            int nb = (nid & CHUNK_WORD_MASK) << 2;
            INT_LE.set(ns, nb, packArtHdr(KIND_NODE8, count + 1, pLen, hasTerm));
            if (pLen > 0) System.arraycopy(oldSlab, oldBase + N8_PREFIX_OFF, ns, nb + N8_PREFIX_OFF, pLen);
            int newCOff = nb + N8_PREFIX_OFF + ceil4(pLen);
            for (int i = 0; i < ins; i++) {
                newKeys |= (((oldKeys >>> (i << 3)) & 0xFFL) << (i << 3));
                INT_LE.set(ns, newCOff + (i << 2), (int) INT_LE.get(oldSlab, oldCOff + (i << 2)));
            }
            newKeys |= ((long) b) << (ins << 3);
            INT_LE.set(ns, newCOff + (ins << 2), newChildRef);
            for (int i = ins; i < count; i++) {
                newKeys |= (((oldKeys >>> (i << 3)) & 0xFFL) << ((i + 1) << 3));
                INT_LE.set(ns, newCOff + ((i + 1) << 2), (int) INT_LE.get(oldSlab, oldCOff + (i << 2)));
            }
            LONG_LE.set(ns, nb + N8_KEYS_OFF, newKeys);
            if (hasTerm) INT_LE.set(ns, newCOff + ((count + 1) << 2), termId);
            return makeRef(KIND_NODE8, nid);
        }

        // Promote Node8(8) -> NodeP(9), or grow NodeP(count -> count + 1)
        int newCount = count + 1;
        int bytes = NP_PREFIX_OFF + ceil4(pLen) + (newCount << 2) + (hasTerm ? 4 : 0);
        int nid = allocWords(bytes >>> 2);
        byte[] ns = nodeChunks[nid >>> CHUNK_SHIFT];
        int nb = (nid & CHUNK_WORD_MASK) << 2;
        INT_LE.set(ns, nb, packArtHdr(KIND_NODEP, newCount, pLen, hasTerm));
        if (pLen > 0) System.arraycopy(oldSlab, oldBase + pOffRel, ns, nb + NP_PREFIX_OFF, pLen);
        int newCOff = nb + NP_PREFIX_OFF + ceil4(pLen);

        if (tag == KIND_NODE8) {
            long oldKeys = (long) LONG_LE.get(oldSlab, oldBase + N8_KEYS_OFF);
            long w0 = 0L, w1 = 0L, w2 = 0L, w3 = 0L;
            int ins = 0;
            while (ins < count && (((int) (oldKeys >>> (ins << 3))) & 0xFF) < b) ins++;
            for (int i = 0; i < count; i++) {
                int kb = ((int) (oldKeys >>> (i << 3))) & 0xFF;
                int wi = kb >>> 6;
                long bit = 1L << kb;
                if (wi == 0) w0 |= bit; else if (wi == 1) w1 |= bit; else if (wi == 2) w2 |= bit; else w3 |= bit;
                int dst = i < ins ? i : i + 1;
                INT_LE.set(ns, newCOff + (dst << 2), (int) INT_LE.get(oldSlab, oldCOff + (i << 2)));
            }
            int wi = b >>> 6;
            long bit = 1L << b;
            if (wi == 0) w0 |= bit; else if (wi == 1) w1 |= bit; else if (wi == 2) w2 |= bit; else w3 |= bit;
            INT_LE.set(ns, newCOff + (ins << 2), newChildRef);
            LONG_LE.set(ns, nb + NP_BM_OFF, w0);
            LONG_LE.set(ns, nb + NP_BM_OFF + 8, w1);
            LONG_LE.set(ns, nb + NP_BM_OFF + 16, w2);
            LONG_LE.set(ns, nb + NP_BM_OFF + 24, w3);
        } else {
            System.arraycopy(oldSlab, oldBase + NP_BM_OFF, ns, nb + NP_BM_OFF, 32);
            int wi = b >>> 6;
            long w = (long) LONG_LE.get(ns, nb + NP_BM_OFF + (wi << 3));
            long bit = 1L << b;
            int ins = popcntBefore(ns, nb + NP_BM_OFF, wi) + Long.bitCount(w & (bit - 1L));
            LONG_LE.set(ns, nb + NP_BM_OFF + (wi << 3), w | bit);
            if (ins > 0) System.arraycopy(oldSlab, oldCOff, ns, newCOff, ins << 2);
            INT_LE.set(ns, newCOff + (ins << 2), newChildRef);
            if (ins < count) System.arraycopy(oldSlab, oldCOff + (ins << 2), ns, newCOff + ((ins + 1) << 2), (count - ins) << 2);
        }
        if (hasTerm) INT_LE.set(ns, newCOff + (newCount << 2), termId);
        return makeRef(KIND_NODEP, nid);
    }

    private static int findKeyInNode8(long keys, int count, int b) {
        long xor = keys ^ ((b & 0xFFL) * SWAR_ONES);
        long eq = (xor - SWAR_ONES) & ~xor & SWAR_HIGH;
        if (eq == 0L) return -1;
        int idx = Long.numberOfTrailingZeros(eq) >>> 3;
        return idx < count ? idx : -1;
    }

    private static int popcntBefore(byte[] slab, int bmOff, int wordIdx) {
        int sum = 0;
        for (int i = 0; i < wordIdx; i++) sum += Long.bitCount((long) LONG_LE.get(slab, bmOff + (i << 3)));
        return sum;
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

    private static void extractWhEntries(NodeWH wh, byte[][] sufs, Object[] vals) {
        int offBase = NodeWH.tagsBytes(wh.cap);
        int aBase = offBase + (wh.cap << 2);
        for (int i = 0; i < wh.count; i++) {
            int meta = (int) INT_LE.get(wh.buf, offBase + (i << 2));
            int off = meta >>> WH_LEN_BITS;
            int len = meta & WH_LEN_MASK;
            sufs[i] = len > 0 ? Arrays.copyOfRange(wh.buf, aBase + off, aBase + off + len) : EMPTY_BYTES;
            vals[i] = wh.vals[i];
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
        walkScan(root, new byte[256], 0, consumer);
    }

    @SuppressWarnings("unchecked")
    private void walkScan(int ref, byte[] path, int depth, BiConsumer<byte[], V> consumer) {
        if (ref == REF_EMPTY) return;
        int tag = refTag(ref);
        int id = refId(ref);
        if (tag == KIND_NODEWH) {
            NodeWH wh = whNodes[id];
            ensureLeafSorted(wh);
            int offBase = NodeWH.tagsBytes(wh.cap);
            int aBase = offBase + (wh.cap << 2);
            for (int i = 0; i < wh.count; i++) {
                int meta = (int) INT_LE.get(wh.buf, offBase + (i << 2));
                int off = aBase + (meta >>> WH_LEN_BITS);
                int len = meta & WH_LEN_MASK;
                byte[] full = new byte[depth + len];
                if (depth > 0) System.arraycopy(path, 0, full, 0, depth);
                if (len > 0) System.arraycopy(wh.buf, off, full, depth, len);
                consumer.accept(full, (V) wh.vals[i]);
            }
            return;
        }
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int hdr = (int) INT_LE.get(slab, base);
        if (tag == KIND_LPC) {
            int pLen = lpcPLen(hdr);
            if (pLen > 0) {
                if (depth + pLen > path.length) path = Arrays.copyOf(path, Math.max(depth + pLen, path.length << 1));
                System.arraycopy(slab, base + LPC_PREFIX_OFF, path, depth, pLen);
                depth += pLen;
            }
            int stride = lpcStride(hdr);
            int slots = 1 << stride;
            int cOff = lpcChildrenOff(base, pLen);
            if (lpcHasTerm(hdr)) {
                int tid = (int) INT_LE.get(slab, cOff + (slots << 2));
                consumer.accept(Arrays.copyOf(path, depth), (V) termVals[tid]);
            }
            for (int i = 0; i < slots; i++) {
                int child = (int) INT_LE.get(slab, cOff + (i << 2));
                if (child != REF_EMPTY) walkScan(child, path, depth, consumer);
            }
            return;
        }
        int count = (hdr >>> 3) & 0x1FF;
        int pLen = (hdr >>> 12) & 0xFF;
        boolean hasTerm = (hdr & (1 << 20)) != 0;
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;
        if (depth + pLen + 1 > path.length) path = Arrays.copyOf(path, Math.max(depth + pLen + 1, path.length << 1));
        if (pLen > 0) {
            System.arraycopy(slab, base + pOffRel, path, depth, pLen);
            depth += pLen;
        }
        int cOff = base + pOffRel + ceil4(pLen);
        if (hasTerm) {
            int tid = (int) INT_LE.get(slab, cOff + (count << 2));
            consumer.accept(Arrays.copyOf(path, depth), (V) termVals[tid]);
        }
        if (tag == KIND_NODE8) {
            long keys = (long) LONG_LE.get(slab, base + N8_KEYS_OFF);
            for (int i = 0; i < count; i++) {
                path[depth] = (byte) ((keys >>> (i << 3)) & 0xFFL);
                walkScan((int) INT_LE.get(slab, cOff + (i << 2)), path, depth + 1, consumer);
            }
        } else {
            int slot = 0;
            for (int wi = 0; wi < 4; wi++) {
                long w = (long) LONG_LE.get(slab, base + NP_BM_OFF + (wi << 3));
                while (w != 0L) {
                    int bit = Long.numberOfTrailingZeros(w);
                    path[depth] = (byte) ((wi << 6) | bit);
                    walkScan((int) INT_LE.get(slab, cOff + (slot << 2)), path, depth + 1, consumer);
                    slot++;
                    w &= w - 1;
                }
            }
        }
    }

    public Stats stats() {
        int[] c = new int[5]; // N8, NP, LPC, WH, whKeys
        collectStats(root, c);
        double avgFill = c[3] == 0 ? 0.0 : (double) c[4] / c[3];
        return new Stats(size, c[0], c[1], c[2], c[3], burstCount, doubleCount, avgFill);
    }

    private void collectStats(int ref, int[] c) {
        if (ref == REF_EMPTY) return;
        int tag = refTag(ref);
        int id = refId(ref);
        if (tag == KIND_NODEWH) { c[3]++; c[4] += whNodes[id].count; return; }
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int hdr = (int) INT_LE.get(slab, base);
        if (tag == KIND_LPC) {
            c[2]++;
            int slots = 1 << lpcStride(hdr);
            int cOff = lpcChildrenOff(base, lpcPLen(hdr));
            for (int i = 0; i < slots; i++) collectStats((int) INT_LE.get(slab, cOff + (i << 2)), c);
            return;
        }
        if (tag == KIND_NODE8) c[0]++; else c[1]++;
        int count = (hdr >>> 3) & 0x1FF;
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;
        int cOff = base + pOffRel + ceil4((hdr >>> 12) & 0xFF);
        for (int i = 0; i < count; i++) collectStats((int) INT_LE.get(slab, cOff + (i << 2)), c);
    }
}

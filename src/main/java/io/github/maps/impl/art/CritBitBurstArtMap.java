package io.github.maps.impl.art;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.util.Arrays;
import java.util.Objects;
import java.util.function.BiConsumer;

/**
 * **Crit-Bit Burst-ART ({@code CritBitBurstArtMap<V>})** — Controlled ablation of
 * {@link BurstBARTrieMap} replacing {@code NodePR} (1-hop 256-bit range-bitmap + arbitrary byte
 * median splits) with a **Crit-Bit binary virtual Wormhole** ({@code KIND_CRITBIT}, 12-byte
 * binary nodes splitting on the most-significant differing bit {@code bitIdx ∈ 0..7}) while
 * keeping the exact same upper PopART ({@code Node8} / {@code NodeP}), flat {@code NodeWH} leaves
 * ({@code B = 64}), and adaptive {@code T = 12, E = 32} virtual-Wormhole burst rule.
 */
public final class CritBitBurstArtMap<V> {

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

    static final int REF_EMPTY    = 0;
    static final int KIND_NODE8   = 1;
    static final int KIND_NODEP   = 2;
    static final int KIND_CRITBIT = 3; // binary discriminative-bit node (left=bit0, right=bit1)
    static final int KIND_NODEWH  = 4;

    private static final int CHUNK_SHIFT = 14;
    private static final int CHUNK_WORDS = 1 << CHUNK_SHIFT;
    private static final int CHUNK_WORD_MASK = CHUNK_WORDS - 1;
    private static final int CHUNK_BYTES = CHUNK_WORDS << 2;

    private static final int N8_KEYS_OFF   = 4;
    private static final int N8_PREFIX_OFF = 12;
    private static final int NP_BM_OFF     = 4;
    private static final int NP_PREFIX_OFF = 36;

    // KIND_CRITBIT layout (12 B when pLen==0 && !hasTerm):
    // [0..3] hdr: kind(3b:3) | bitIdx(3b: 0=MSB..7=LSB) | prefixByte(8b: bits 6..13)
    //             | pLen(8b: bits 14..21) | hasTerm(1b: bit 22) | isVwRoot(1b: bit 23) | vwLeaves(8b: bits 24..31)
    // [4..7] leftRef (bit == 0)
    // [8..11] rightRef (bit == 1)
    // [12..] ceil4(pLen) prefix bytes | opt 4B termId
    private static final int CB_LEFT_OFF   = 4;
    private static final int CB_RIGHT_OFF  = 8;
    private static final int CB_PREFIX_OFF = 12;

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
            byte[] nb = new byte[newABase + newArenaCap];
            System.arraycopy(buf, 0, nb, 0, count);
            System.arraycopy(buf, curOffBase, nb, newOffBase, count << 2);
            if (arenaPos > 0) System.arraycopy(buf, curABase, nb, newABase, arenaPos);
            this.cap = newCap;
            this.buf = nb;
        }

        void ensureSorted() {
            if (isSorted() || count <= 1) {
                setSorted(true);
                return;
            }
            int n = count;
            int offBase = tagsBytes(cap);
            int aBase = offBase + (cap << 2);
            byte[] b = this.buf;
            Object[] v = this.vals;
            for (int i = 1; i < n; i++) {
                byte tagI = b[i];
                int olI = (int) INT_LE.get(b, offBase + (i << 2));
                int posI = aBase + (olI >>> WH_LEN_BITS);
                int lenI = olI & WH_LEN_MASK;
                Object valI = v[i];
                int j = i - 1;
                while (j >= 0) {
                    int olJ = (int) INT_LE.get(b, offBase + (j << 2));
                    int posJ = aBase + (olJ >>> WH_LEN_BITS);
                    int lenJ = olJ & WH_LEN_MASK;
                    if (Arrays.compareUnsigned(b, posJ, posJ + lenJ, b, posI, posI + lenI) <= 0) break;
                    b[j + 1] = b[j];
                    INT_LE.set(b, offBase + ((j + 1) << 2), olJ);
                    v[j + 1] = v[j];
                    j--;
                }
                b[j + 1] = tagI;
                INT_LE.set(b, offBase + ((j + 1) << 2), olI);
                v[j + 1] = valI;
            }
            setSorted(true);
        }
    }

    public record Stats(
            int size,
            int node8Count,
            int nodePCount,
            int critBitCount,
            int nodeWHCount,
            int burstCount,
            double avgLeafFill
    ) {}

    private final int leafCap;
    private final int burstThreshold;
    private final int minChildFill;
    private int root = REF_EMPTY;
    private int size;
    private int burstCount;

    private byte[][] nodeChunks;
    private int chunkIdx;
    private int wordPos;

    private Object[] termVals;
    private int termNext;

    private NodeWH[] whNodes;
    private int whNext;
    private int[] freeWhNodes;
    private int freeWhCount;

    private Object oldValue;
    private boolean found;
    private boolean vwSplitOccurred;

    public CritBitBurstArtMap() {
        this(DEFAULT_LEAF_CAP, DEFAULT_BURST_THRESHOLD, DEFAULT_MIN_CHILD_FILL);
    }

    public CritBitBurstArtMap(int leafCap, int burstThreshold, int minChildFill) {
        this.leafCap = leafCap;
        this.burstThreshold = burstThreshold;
        this.minChildFill = minChildFill;
    }

    public int size() { return size; }
    public boolean isEmpty() { return size == 0; }
    public int burstCount() { return burstCount; }

    /* ===================== Hot-Path Lookup (0 B/op) ===================== */

    @SuppressWarnings("unchecked")
    public V getBytes(byte[] key) {
        Objects.requireNonNull(key, "key");
        return getBytes(key, 0, key.length);
    }

    @SuppressWarnings("unchecked")
    public V getBytes(byte[] key, int keyOff, int keyLen) {
        int ref = this.root;
        int depth = 0;
        while (ref != REF_EMPTY) {
            int tag = ref >>> TAG_SHIFT;
            int id = ref & ID_MASK;
            if (tag == KIND_NODEWH) {
                return (V) getFromWhBytes(whNodes[id], key, keyOff + depth, keyLen - depth);
            }
            byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
            int base = (id & CHUNK_WORD_MASK) << 2;
            int hdr = (int) INT_LE.get(slab, base);
            if (tag == KIND_CRITBIT) {
                int pLen = (hdr >>> 14) & 0xFF;
                if (pLen > 0) {
                    if (depth + pLen > keyLen) return null;
                    if (!Arrays.equals(slab, base + CB_PREFIX_OFF, base + CB_PREFIX_OFF + pLen,
                            key, keyOff + depth, keyOff + depth + pLen)) return null;
                    depth += pLen;
                }
                if (depth == keyLen) {
                    if ((hdr & (1 << 22)) == 0) return null;
                    return (V) termVals[(int) INT_LE.get(slab, base + CB_PREFIX_OFF + ceil4(pLen))];
                }
                int bitIdx = (hdr >>> 3) & 0x7;
                int pfxMask = (0xFF00 >>> bitIdx) & 0xFF;
                int b = key[keyOff + depth] & 0xFF;
                if ((b & pfxMask) != ((hdr >>> 6) & 0xFF)) return null;
                int bit = (b >>> (7 - bitIdx)) & 1;
                ref = (int) INT_LE.get(slab, base + (bit == 0 ? CB_LEFT_OFF : CB_RIGHT_OFF));
            } else if (tag == KIND_NODE8) {
                int pLen = (hdr >>> 12) & 0xFF;
                if (pLen > 0) {
                    if (depth + pLen > keyLen) return null;
                    if (!Arrays.equals(slab, base + N8_PREFIX_OFF, base + N8_PREFIX_OFF + pLen,
                            key, keyOff + depth, keyOff + depth + pLen)) return null;
                    depth += pLen;
                }
                int count = (hdr >>> 3) & 0x1FF;
                int chOff = base + N8_PREFIX_OFF + ceil4(pLen);
                if (depth == keyLen) {
                    return (hdr & (1 << 20)) != 0 ? (V) termVals[(int) INT_LE.get(slab, chOff + (count << 2))] : null;
                }
                int idx = findKeyInNode8((long) LONG_LE.get(slab, base + N8_KEYS_OFF), count, key[keyOff + depth] & 0xFF);
                if (idx < 0) return null;
                depth++;
                ref = (int) INT_LE.get(slab, chOff + (idx << 2));
            } else { // KIND_NODEP
                int pLen = (hdr >>> 12) & 0xFF;
                if (pLen > 0) {
                    if (depth + pLen > keyLen) return null;
                    if (!Arrays.equals(slab, base + NP_PREFIX_OFF, base + NP_PREFIX_OFF + pLen,
                            key, keyOff + depth, keyOff + depth + pLen)) return null;
                    depth += pLen;
                }
                int chOff = base + NP_PREFIX_OFF + ceil4(pLen);
                if (depth == keyLen) {
                    if ((hdr & (1 << 20)) == 0) return null;
                    int count = (hdr >>> 3) & 0x1FF;
                    return (V) termVals[(int) INT_LE.get(slab, chOff + (count << 2))];
                }
                int b = key[keyOff + depth] & 0xFF;
                int wi = b >>> 6;
                int bmOff = base + NP_BM_OFF;
                long w = (long) LONG_LE.get(slab, bmOff + (wi << 3));
                long bit = 1L << b;
                if ((w & bit) == 0L) return null;
                int idx = popcntBefore(slab, bmOff, wi) + Long.bitCount(w & (bit - 1L));
                depth++;
                ref = (int) INT_LE.get(slab, chOff + (idx << 2));
            }
        }
        return null;
    }

    /** Zero-allocation String lookup for ASCII keys (UTF-8 fallback for non-ASCII). */
    @SuppressWarnings("unchecked")
    public V get(String key) {
        Objects.requireNonNull(key, "key");
        int slen = key.length();
        for (int i = 0; i < slen; i++) {
            if (key.charAt(i) > 0x7F) return getBytes(key.getBytes(StandardCharsets.UTF_8));
        }
        int ref = this.root;
        int depth = 0;
        while (ref != REF_EMPTY) {
            int tag = ref >>> TAG_SHIFT;
            int id = ref & ID_MASK;
            if (tag == KIND_NODEWH) {
                return (V) getFromWhAscii(whNodes[id], key, depth, slen - depth);
            }
            byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
            int base = (id & CHUNK_WORD_MASK) << 2;
            int hdr = (int) INT_LE.get(slab, base);
            if (tag == KIND_CRITBIT) {
                int pLen = (hdr >>> 14) & 0xFF;
                if (pLen > 0) {
                    if (depth + pLen > slen) return null;
                    int pOff = base + CB_PREFIX_OFF;
                    for (int i = 0; i < pLen; i++) {
                        if ((slab[pOff + i] & 0xFF) != key.charAt(depth + i)) return null;
                    }
                    depth += pLen;
                }
                if (depth == slen) {
                    if ((hdr & (1 << 22)) == 0) return null;
                    return (V) termVals[(int) INT_LE.get(slab, base + CB_PREFIX_OFF + ceil4(pLen))];
                }
                int bitIdx = (hdr >>> 3) & 0x7;
                int pfxMask = (0xFF00 >>> bitIdx) & 0xFF;
                int b = key.charAt(depth);
                if ((b & pfxMask) != ((hdr >>> 6) & 0xFF)) return null;
                int bit = (b >>> (7 - bitIdx)) & 1;
                ref = (int) INT_LE.get(slab, base + (bit == 0 ? CB_LEFT_OFF : CB_RIGHT_OFF));
            } else if (tag == KIND_NODE8) {
                int pLen = (hdr >>> 12) & 0xFF;
                if (pLen > 0) {
                    if (depth + pLen > slen) return null;
                    int pOff = base + N8_PREFIX_OFF;
                    for (int i = 0; i < pLen; i++) {
                        if ((slab[pOff + i] & 0xFF) != key.charAt(depth + i)) return null;
                    }
                    depth += pLen;
                }
                int count = (hdr >>> 3) & 0x1FF;
                int chOff = base + N8_PREFIX_OFF + ceil4(pLen);
                if (depth == slen) {
                    return (hdr & (1 << 20)) != 0 ? (V) termVals[(int) INT_LE.get(slab, chOff + (count << 2))] : null;
                }
                int idx = findKeyInNode8((long) LONG_LE.get(slab, base + N8_KEYS_OFF), count, key.charAt(depth));
                if (idx < 0) return null;
                depth++;
                ref = (int) INT_LE.get(slab, chOff + (idx << 2));
            } else { // KIND_NODEP
                int pLen = (hdr >>> 12) & 0xFF;
                if (pLen > 0) {
                    if (depth + pLen > slen) return null;
                    int pOff = base + NP_PREFIX_OFF;
                    for (int i = 0; i < pLen; i++) {
                        if ((slab[pOff + i] & 0xFF) != key.charAt(depth + i)) return null;
                    }
                    depth += pLen;
                }
                int chOff = base + NP_PREFIX_OFF + ceil4(pLen);
                if (depth == slen) {
                    if ((hdr & (1 << 20)) == 0) return null;
                    int count = (hdr >>> 3) & 0x1FF;
                    return (V) termVals[(int) INT_LE.get(slab, chOff + (count << 2))];
                }
                int b = key.charAt(depth);
                int wi = b >>> 6;
                int bmOff = base + NP_BM_OFF;
                long w = (long) LONG_LE.get(slab, bmOff + (wi << 3));
                long bit = 1L << b;
                if ((w & bit) == 0L) return null;
                int idx = popcntBefore(slab, bmOff, wi) + Long.bitCount(w & (bit - 1L));
                depth++;
                ref = (int) INT_LE.get(slab, chOff + (idx << 2));
            }
        }
        return null;
    }

    public V put(String key, V value) {
        Objects.requireNonNull(key, "key");
        return putBytes(key.getBytes(StandardCharsets.UTF_8), value);
    }

    @SuppressWarnings("unchecked")
    public V putBytes(byte[] key, V value) {
        Objects.requireNonNull(key, "key");
        found = false;
        oldValue = null;
        if (root == REF_EMPTY) {
            int whId = allocWh(4, Math.max(16, key.length + 12), false);
            whNodes[whId].appendEntry(tagOfBytes(key, 0, key.length), key, 0, key.length, value, leafCap);
            root = makeRef(KIND_NODEWH, whId);
            size = 1;
            return null;
        }
        root = insert(root, key, value, 0);
        if (!found) size++;
        return (V) oldValue;
    }

    private int insert(int ref, byte[] key, V value, int depth) {
        int tag = ref >>> TAG_SHIFT;
        int id = ref & ID_MASK;
        if (tag == KIND_NODEWH) {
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
            return splitStandaloneWh(id, key, value, depth);
        }

        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int hdr = (int) INT_LE.get(slab, base);

        if (tag == KIND_CRITBIT) {
            boolean isVwRoot = (hdr & (1 << 23)) != 0;
            int pLen = (hdr >>> 14) & 0xFF;
            boolean hasTerm = (hdr & (1 << 22)) != 0;
            if (pLen > 0) {
                int max = Math.min(pLen, key.length - depth);
                int c = 0;
                int pOff = base + CB_PREFIX_OFF;
                while (c < max && slab[pOff + c] == key[depth + c]) c++;
                if (c < pLen) {
                    return splitCritBitPrefix(id, c, key, value, depth);
                }
                depth += pLen;
            }
            if (depth == key.length) {
                if (hasTerm) {
                    int termId = (int) INT_LE.get(slab, base + CB_PREFIX_OFF + ceil4(pLen));
                    oldValue = termVals[termId];
                    termVals[termId] = value;
                    found = true;
                    return ref;
                }
                return addTerminalToCritBit(id, value);
            }
            int bitIdx = (hdr >>> 3) & 0x7;
            int pfxByte = (hdr >>> 6) & 0xFF;
            int pfxMask = (0xFF00 >>> bitIdx) & 0xFF;
            int b = key[depth] & 0xFF;
            int diffBits = (b & pfxMask) ^ pfxByte;
            if (diffBits != 0) {
                // Insert new Crit-Bit node ABOVE this node (preserving parent.bitIdx < child.bitIdx!)
                return insertCritBitAbove(id, ref, hdr, diffBits, b, key, value, depth);
            }
            int bit = (b >>> (7 - bitIdx)) & 1;
            int chOff = base + (bit == 0 ? CB_LEFT_OFF : CB_RIGHT_OFF);
            int childRef = (int) INT_LE.get(slab, chOff);

            boolean savedSplit = vwSplitOccurred;
            if (isVwRoot) vwSplitOccurred = false;

            int nextChild;
            if ((childRef >>> TAG_SHIFT) == KIND_NODEWH) {
                nextChild = insertIntoVwLeaf(childRef & ID_MASK, key, value, depth);
            } else {
                nextChild = insert(childRef, key, value, depth);
            }

            if (nextChild != childRef) {
                byte[] curSlab = nodeChunks[id >>> CHUNK_SHIFT];
                int curBase = (id & CHUNK_WORD_MASK) << 2;
                INT_LE.set(curSlab, curBase + (bit == 0 ? CB_LEFT_OFF : CB_RIGHT_OFF), nextChild);
            }

            if (isVwRoot) {
                boolean didSplit = vwSplitOccurred;
                vwSplitOccurred = savedSplit;
                if (didSplit) {
                    byte[] curSlab = nodeChunks[id >>> CHUNK_SHIFT];
                    int curBase = (id & CHUNK_WORD_MASK) << 2;
                    int curHdr = (int) INT_LE.get(curSlab, curBase);
                    int vwLeaves = ((curHdr >>> 24) & 0xFF) + 1;
                    int newHdr = (curHdr & 0x00FF_FFFF) | (Math.min(255, vwLeaves) << 24);
                    INT_LE.set(curSlab, curBase, newHdr);
                    if (vwLeaves >= burstThreshold && shouldBurstCritBitVw(ref)) {
                        return burstCritBitVwToArt(id);
                    }
                }
            }
            return ref;
        }

        // KIND_NODE8 or KIND_NODEP (exact-byte PopART!)
        int count = (hdr >>> 3) & 0x1FF;
        int pLen = (hdr >>> 12) & 0xFF;
        boolean hasTerm = (hdr & (1 << 20)) != 0;
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;

        if (pLen > 0) {
            int max = Math.min(pLen, key.length - depth);
            int c = 0;
            int pOff = base + pOffRel;
            while (c < max && slab[pOff + c] == key[depth + c]) c++;
            if (c < pLen) {
                return splitArtPrefix(tag, id, c, key, value, depth);
            }
            depth += pLen;
        }
        int childrenOff = base + pOffRel + ceil4(pLen);
        if (depth == key.length) {
            if (hasTerm) {
                int termId = (int) INT_LE.get(slab, childrenOff + (count << 2));
                oldValue = termVals[termId];
                termVals[termId] = value;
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
            int whId = allocWh(4, Math.max(16, rem + 12), false);
            whNodes[whId].appendEntry(tagOfBytes(key, depth + 1, rem), key, depth + 1, rem, value, leafCap);
            return addChildToArtNode(tag, id, b, makeRef(KIND_NODEWH, whId));
        }
        int childRef = (int) INT_LE.get(slab, childrenOff + (idx << 2));
        int nextChild = insert(childRef, key, value, depth + 1);
        if (nextChild != childRef) {
            byte[] curSlab = nodeChunks[id >>> CHUNK_SHIFT];
            int curBase = (id & CHUNK_WORD_MASK) << 2;
            INT_LE.set(curSlab, curBase + pOffRel + ceil4(pLen) + (idx << 2), nextChild);
        }
        return ref;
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
        // Leaf inside Crit-Bit VW overflowed -> split on MSB differing bit of byte at depth!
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
            // All B + 1 keys share byte h = minB -> build a deeper VW/ART node with prefix starting with h!
            return buildCritBitVwFromKeys(sufs, vals, n);
        }
        vwSplitOccurred = true;
        int bitIdx = Integer.numberOfLeadingZeros(minB ^ maxB) - 24;
        int shift = 7 - bitIdx;
        int lc = 0, rc = 0, lb = 0, rb = 0;
        for (int i = 0; i < n; i++) {
            if (((sufs[i][0] >>> shift) & 1) == 0) { lc++; lb += sufs[i].length; }
            else { rc++; rb += sufs[i].length; }
        }
        int lWhId = allocWh(Math.min(leafCap, lc + 4), lb + 24, false);
        int rWhId = allocWh(Math.min(leafCap, rc + 4), rb + 24, false);
        NodeWH lWh = whNodes[lWhId];
        NodeWH rWh = whNodes[rWhId];
        for (int i = 0; i < n; i++) {
            byte[] s = sufs[i];
            if (((s[0] >>> shift) & 1) == 0) lWh.appendEntry(tagOfBytes(s, 0, s.length), s, 0, s.length, vals[i], leafCap);
            else rWh.appendEntry(tagOfBytes(s, 0, s.length), s, 0, s.length, vals[i], leafCap);
        }
        int pfxByte = minB & ((0xFF00 >>> bitIdx) & 0xFF);
        return allocCritBit(bitIdx, pfxByte, 0, false, EMPTY_BYTES, makeRef(KIND_NODEWH, lWhId), makeRef(KIND_NODEWH, rWhId), false, -1);
    }

    /** Inserts a new {@code KIND_CRITBIT} node above {@code oldRef} when {@code b} differs in a higher bit. */
    private int insertCritBitAbove(int oldId, int oldRef, int oldHdr, int diffBits, int b,
                                   byte[] key, V value, int depth) {
        int newBitIdx = Integer.numberOfLeadingZeros(diffBits) - 24;
        int newPfxByte = b & ((0xFF00 >>> newBitIdx) & 0xFF);
        boolean wasVwRoot = (oldHdr & (1 << 23)) != 0;
        int oldPLen = (oldHdr >>> 14) & 0xFF;
        boolean oldHasTerm = (oldHdr & (1 << 22)) != 0;
        int oldVwLeaves = (oldHdr >>> 24) & 0xFF;

        byte[] oldSlab = nodeChunks[oldId >>> CHUNK_SHIFT];
        int oldBase = (oldId & CHUNK_WORD_MASK) << 2;
        byte[] topPfx = oldPLen > 0 ? Arrays.copyOfRange(oldSlab, oldBase + CB_PREFIX_OFF, oldBase + CB_PREFIX_OFF + oldPLen) : EMPTY_BYTES;
        int topTermId = oldHasTerm ? (int) INT_LE.get(oldSlab, oldBase + CB_PREFIX_OFF + ceil4(oldPLen)) : -1;

        int oldBitIdx = (oldHdr >>> 3) & 0x7;
        int oldPfxByte = (oldHdr >>> 6) & 0xFF;
        int oldLeft = (int) INT_LE.get(oldSlab, oldBase + CB_LEFT_OFF);
        int oldRight = (int) INT_LE.get(oldSlab, oldBase + CB_RIGHT_OFF);
        int demotedOld = allocCritBit(oldBitIdx, oldPfxByte, 0, false, EMPTY_BYTES, oldLeft, oldRight, false, -1);

        int rem = key.length - depth;
        int whId = allocWh(4, Math.max(16, rem + 12), false);
        whNodes[whId].appendEntry(tagOfBytes(key, depth, rem), key, depth, rem, value, leafCap);
        int newLeafRef = makeRef(KIND_NODEWH, whId);

        int newBit = (b >>> (7 - newBitIdx)) & 1;
        int leftRef = (newBit == 0) ? newLeafRef : demotedOld;
        int rightRef = (newBit == 0) ? demotedOld : newLeafRef;

        if (!wasVwRoot) {
            vwSplitOccurred = true;
            return allocCritBit(newBitIdx, newPfxByte, 0, false, EMPTY_BYTES, leftRef, rightRef, false, -1);
        }
        int newLeaves = Math.min(255, oldVwLeaves + 1);
        int newRoot = allocCritBit(newBitIdx, newPfxByte, newLeaves, true, topPfx, leftRef, rightRef, oldHasTerm, topTermId);
        if (newLeaves >= burstThreshold && shouldBurstCritBitVw(newRoot)) {
            return burstCritBitVwToArt(newRoot & ID_MASK);
        }
        return newRoot;
    }

    private int splitStandaloneWh(int whId, byte[] newKey, V newVal, int depth) {
        NodeWH wh = whNodes[whId];
        int n = wh.count + 1;
        byte[][] keys = new byte[n][];
        Object[] vals = new Object[n];
        extractWhEntries(wh, keys, vals);
        int rem = newKey.length - depth;
        keys[wh.count] = rem > 0 ? Arrays.copyOfRange(newKey, depth, newKey.length) : EMPTY_BYTES;
        vals[wh.count] = newVal;
        freeWh(whId);
        return buildCritBitVwFromKeys(keys, vals, n);
    }

    private int buildCritBitVwFromKeys(byte[][] keys, Object[] vals, int n) {
        byte[] first = keys[0];
        int cpLen = Math.min(255, first.length);
        for (int i = 1; i < n && cpLen > 0; i++) {
            byte[] k = keys[i];
            int max = Math.min(cpLen, k.length);
            int m = 0;
            while (m < max && first[m] == k[m]) m++;
            cpLen = m;
        }
        byte[] prefix = cpLen > 0 ? Arrays.copyOf(first, cpLen) : EMPTY_BYTES;

        boolean hasTerm = false;
        int termId = -1;
        byte[][] remKeys = new byte[n][];
        Object[] remVals = new Object[n];
        int remCount = 0;
        int minB = 255, maxB = 0;
        for (int i = 0; i < n; i++) {
            byte[] k = keys[i];
            if (k.length == cpLen) {
                hasTerm = true;
                termId = allocTermVal(vals[i]);
            } else {
                byte[] suf = Arrays.copyOfRange(k, cpLen, k.length);
                remKeys[remCount] = suf;
                remVals[remCount] = vals[i];
                remCount++;
                int b = suf[0] & 0xFF;
                if (b < minB) minB = b;
                if (b > maxB) maxB = b;
            }
        }

        if (remCount == 0) {
            // Single terminal key after stripping prefix -> 0-child Node8? Use 1-child Node8 never needed since n >= 2
            throw new IllegalStateException("Expected >= 1 remaining key");
        }
        if (remCount <= leafCap) {
            // Single remaining leaf after stripping LCP -> put under 1-child? Wait: if hasTerm, we need a Node8 with 0?
            // Use Node8 if all share first byte, or build 1-byte Node8/CritBit!
            if (minB == maxB) {
                // Strip minB into a 1-child Node8!
                int h = minB;
                int totBytes = 0;
                for (int i = 0; i < remCount; i++) totBytes += remKeys[i].length - 1;
                int whId = allocWh(Math.min(leafCap, remCount + 4), totBytes + 24, false);
                NodeWH wh = whNodes[whId];
                for (int i = 0; i < remCount; i++) {
                    byte[] s = remKeys[i];
                    wh.appendEntry(tagOfBytes(s, 1, s.length - 1), s, 1, s.length - 1, remVals[i], leafCap);
                }
                return allocNode8(new int[]{h}, prefix, new int[]{makeRef(KIND_NODEWH, whId)}, 1, hasTerm, termId);
            }
            // Split on MSB differing bit into 2 leaves under Crit-Bit VW root
            return buildCritBit2Way(prefix, hasTerm, termId, remKeys, remVals, remCount, minB, maxB);
        }

        if (minB == maxB) {
            // Prefix chain > 255 bytes! Strip minB into a 1-child Node8 and recurse!
            int h = minB;
            byte[][] subKeys = new byte[remCount][];
            for (int i = 0; i < remCount; i++) {
                subKeys[i] = remKeys[i].length > 1 ? Arrays.copyOfRange(remKeys[i], 1, remKeys[i].length) : EMPTY_BYTES;
            }
            int child = buildCritBitVwFromKeys(subKeys, remVals, remCount);
            return allocNode8(new int[]{h}, prefix, new int[]{child}, 1, hasTerm, termId);
        }
        return buildCritBit2Way(prefix, hasTerm, termId, remKeys, remVals, remCount, minB, maxB);
    }

    private int buildCritBit2Way(byte[] prefix, boolean hasTerm, int termId,
                                 byte[][] remKeys, Object[] remVals, int remCount, int minB, int maxB) {
        int bitIdx = Integer.numberOfLeadingZeros(minB ^ maxB) - 24;
        int shift = 7 - bitIdx;
        int lc = 0, rc = 0, lb = 0, rb = 0;
        for (int i = 0; i < remCount; i++) {
            if (((remKeys[i][0] >>> shift) & 1) == 0) { lc++; lb += remKeys[i].length; }
            else { rc++; rb += remKeys[i].length; }
        }
        int lWhId = allocWh(Math.min(leafCap, lc + 4), lb + 24, false);
        int rWhId = allocWh(Math.min(leafCap, rc + 4), rb + 24, false);
        NodeWH lWh = whNodes[lWhId];
        NodeWH rWh = whNodes[rWhId];
        for (int i = 0; i < remCount; i++) {
            byte[] s = remKeys[i];
            if (((s[0] >>> shift) & 1) == 0) lWh.appendEntry(tagOfBytes(s, 0, s.length), s, 0, s.length, remVals[i], leafCap);
            else rWh.appendEntry(tagOfBytes(s, 0, s.length), s, 0, s.length, remVals[i], leafCap);
        }
        int pfxByte = minB & ((0xFF00 >>> bitIdx) & 0xFF);
        return allocCritBit(bitIdx, pfxByte, 2, true, prefix, makeRef(KIND_NODEWH, lWhId), makeRef(KIND_NODEWH, rWhId), hasTerm, termId);
    }

    private boolean shouldBurstCritBitVw(int vwRootRef) {
        if (minChildFill <= 0) return true;
        long[] seen = new long[4];
        int[] tot = {0};
        scanVwStats(vwRootRef, true, seen, tot);
        int distinct = Long.bitCount(seen[0]) + Long.bitCount(seen[1]) + Long.bitCount(seen[2]) + Long.bitCount(seen[3]);
        return tot[0] >= distinct * minChildFill;
    }

    private void scanVwStats(int ref, boolean isRoot, long[] seen, int[] tot) {
        int tag = ref >>> TAG_SHIFT;
        int id = ref & ID_MASK;
        if (tag == KIND_NODEWH) {
            NodeWH wh = whNodes[id];
            int cnt = wh.count;
            tot[0] += cnt;
            int offBase = NodeWH.tagsBytes(wh.cap);
            int aBase = offBase + (wh.cap << 2);
            byte[] buf = wh.buf;
            for (int j = 0; j < cnt; j++) {
                int ol = (int) INT_LE.get(buf, offBase + (j << 2));
                int b = buf[aBase + (ol >>> WH_LEN_BITS)] & 0xFF;
                seen[b >>> 6] |= (1L << b);
            }
            return;
        }
        if (tag == KIND_CRITBIT) {
            byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
            int base = (id & CHUNK_WORD_MASK) << 2;
            int hdr = (int) INT_LE.get(slab, base);
            if (!isRoot && (hdr & (1 << 23)) != 0) {
                // Deeper nested VW (width-1 prefix[0] == h)
                int b = slab[base + CB_PREFIX_OFF] & 0xFF;
                seen[b >>> 6] |= (1L << b);
                tot[0] += leafCap;
                return;
            }
            scanVwStats((int) INT_LE.get(slab, base + CB_LEFT_OFF), false, seen, tot);
            scanVwStats((int) INT_LE.get(slab, base + CB_RIGHT_OFF), false, seen, tot);
            return;
        }
        // Deeper ART node inside VW (prefix[0] == h)
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;
        int b = slab[base + pOffRel] & 0xFF;
        seen[b >>> 6] |= (1L << b);
        tot[0] += leafCap;
    }

    private int burstCritBitVwToArt(int vwRootId) {
        burstCount++;
        byte[] slab = nodeChunks[vwRootId >>> CHUNK_SHIFT];
        int base = (vwRootId & CHUNK_WORD_MASK) << 2;
        int hdr = (int) INT_LE.get(slab, base);
        int pLen = (hdr >>> 14) & 0xFF;
        boolean hasTerm = (hdr & (1 << 22)) != 0;
        byte[] pfx = pLen > 0 ? Arrays.copyOfRange(slab, base + CB_PREFIX_OFF, base + CB_PREFIX_OFF + pLen) : EMPTY_BYTES;
        int termId = hasTerm ? (int) INT_LE.get(slab, base + CB_PREFIX_OFF + ceil4(pLen)) : -1;

        int[] exactChild = new int[256];
        int[] totalWh = {0};
        countVwEntries(makeRef(KIND_CRITBIT, vwRootId), true, totalWh);

        byte[][] allSufs = new byte[totalWh[0]][];
        Object[] allVals = new Object[totalWh[0]];
        int[] allFb = new int[totalWh[0]];
        int[] bucketCounts = new int[256];
        int[] pos = {0};
        collectVwEntries(makeRef(KIND_CRITBIT, vwRootId), true, exactChild, allSufs, allVals, allFb, bucketCounts, pos);

        int[] starts = new int[256];
        int sum = 0;
        for (int b = 0; b < 256; b++) { starts[b] = sum; sum += bucketCounts[b]; }
        int[] wp = starts.clone();
        byte[][] sortedSufs = new byte[totalWh[0]][];
        Object[] sortedVals = new Object[totalWh[0]];
        for (int i = 0; i < pos[0]; i++) {
            int w = wp[allFb[i]]++;
            sortedSufs[w] = allSufs[i];
            sortedVals[w] = allVals[i];
        }
        for (int b = 0; b < 256; b++) {
            int cnt = bucketCounts[b];
            if (cnt == 0) continue;
            int s = starts[b];
            if (cnt <= leafCap) {
                int totBytes = 0;
                for (int i = 0; i < cnt; i++) totBytes += sortedSufs[s + i].length;
                int whId = allocWh(Math.min(leafCap, cnt + 4), totBytes + 24, false);
                NodeWH wh = whNodes[whId];
                for (int i = 0; i < cnt; i++) {
                    byte[] suf = sortedSufs[s + i];
                    wh.appendEntry(tagOfBytes(suf, 0, suf.length), suf, 0, suf.length, sortedVals[s + i], leafCap);
                }
                exactChild[b] = makeRef(KIND_NODEWH, whId);
            } else {
                exactChild[b] = buildCritBitVwFromKeys(
                        Arrays.copyOfRange(sortedSufs, s, s + cnt),
                        Arrays.copyOfRange(sortedVals, s, s + cnt), cnt);
            }
        }

        int distinct = 0;
        for (int b = 0; b < 256; b++) if (exactChild[b] != REF_EMPTY) distinct++;
        if (distinct <= 8) {
            int[] ks = new int[distinct];
            int[] chs = new int[distinct];
            int k = 0;
            for (int b = 0; b < 256; b++) if (exactChild[b] != REF_EMPTY) { ks[k] = b; chs[k] = exactChild[b]; k++; }
            return allocNode8(ks, pfx, chs, distinct, hasTerm, termId);
        }
        long[] bm = new long[4];
        int[] chs = new int[distinct];
        int k = 0;
        for (int b = 0; b < 256; b++) if (exactChild[b] != REF_EMPTY) { bm[b >>> 6] |= (1L << b); chs[k++] = exactChild[b]; }
        return allocNodeP(bm, pfx, chs, distinct, hasTerm, termId);
    }

    private void countVwEntries(int ref, boolean isRoot, int[] totalWh) {
        int tag = ref >>> TAG_SHIFT;
        int id = ref & ID_MASK;
        if (tag == KIND_NODEWH) { totalWh[0] += whNodes[id].count; return; }
        if (tag == KIND_CRITBIT) {
            byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
            int base = (id & CHUNK_WORD_MASK) << 2;
            int hdr = (int) INT_LE.get(slab, base);
            if (!isRoot && (hdr & (1 << 23)) != 0) return;
            countVwEntries((int) INT_LE.get(slab, base + CB_LEFT_OFF), false, totalWh);
            countVwEntries((int) INT_LE.get(slab, base + CB_RIGHT_OFF), false, totalWh);
        }
    }

    private void collectVwEntries(int ref, boolean isRoot, int[] exactChild,
                                  byte[][] allSufs, Object[] allVals, int[] allFb,
                                  int[] bucketCounts, int[] pos) {
        int tag = ref >>> TAG_SHIFT;
        int id = ref & ID_MASK;
        if (tag == KIND_NODEWH) {
            NodeWH wh = whNodes[id];
            int cnt = wh.count;
            int offBase = NodeWH.tagsBytes(wh.cap);
            int aBase = offBase + (wh.cap << 2);
            byte[] buf = wh.buf;
            for (int j = 0; j < cnt; j++) {
                int ol = (int) INT_LE.get(buf, offBase + (j << 2));
                int off = ol >>> WH_LEN_BITS;
                int len = ol & WH_LEN_MASK;
                int fb = buf[aBase + off] & 0xFF;
                int p = pos[0]++;
                allFb[p] = fb;
                allSufs[p] = len > 1 ? Arrays.copyOfRange(buf, aBase + off + 1, aBase + off + len) : EMPTY_BYTES;
                allVals[p] = wh.vals[j];
                bucketCounts[fb]++;
            }
            freeWh(id);
            return;
        }
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int hdr = (int) INT_LE.get(slab, base);
        if (tag == KIND_CRITBIT && (isRoot || (hdr & (1 << 23)) == 0)) {
            collectVwEntries((int) INT_LE.get(slab, base + CB_LEFT_OFF), false, exactChild, allSufs, allVals, allFb, bucketCounts, pos);
            collectVwEntries((int) INT_LE.get(slab, base + CB_RIGHT_OFF), false, exactChild, allSufs, allVals, allFb, bucketCounts, pos);
            return;
        }
        // Deeper width-1 subtree (prefix[0] == h) -> strip prefix[0] and place at exactChild[h]
        if (tag == KIND_CRITBIT) {
            int pLen = (hdr >>> 14) & 0xFF;
            boolean hasTerm = (hdr & (1 << 22)) != 0;
            int h = slab[base + CB_PREFIX_OFF] & 0xFF;
            byte[] remPfx = pLen > 1 ? Arrays.copyOfRange(slab, base + CB_PREFIX_OFF + 1, base + CB_PREFIX_OFF + pLen) : EMPTY_BYTES;
            int termId = hasTerm ? (int) INT_LE.get(slab, base + CB_PREFIX_OFF + ceil4(pLen)) : -1;
            int left = (int) INT_LE.get(slab, base + CB_LEFT_OFF);
            int right = (int) INT_LE.get(slab, base + CB_RIGHT_OFF);
            exactChild[h] = allocCritBit((hdr >>> 3) & 0x7, (hdr >>> 6) & 0xFF, (hdr >>> 24) & 0xFF, true, remPfx, left, right, hasTerm, termId);
        } else {
            int count = (hdr >>> 3) & 0x1FF;
            int pLen = (hdr >>> 12) & 0xFF;
            boolean hasTerm = (hdr & (1 << 20)) != 0;
            int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;
            int h = slab[base + pOffRel] & 0xFF;
            byte[] remPfx = pLen > 1 ? Arrays.copyOfRange(slab, base + pOffRel + 1, base + pOffRel + pLen) : EMPTY_BYTES;
            exactChild[h] = reallocateArtWithPrefix(tag, id, count, pLen, hasTerm, remPfx);
        }
    }

    private int splitCritBitPrefix(int oldId, int c, byte[] key, V value, int depth) {
        byte[] oldSlab = nodeChunks[oldId >>> CHUNK_SHIFT];
        int oldBase = (oldId & CHUNK_WORD_MASK) << 2;
        int oldHdr = (int) INT_LE.get(oldSlab, oldBase);
        int oldPLen = (oldHdr >>> 14) & 0xFF;
        boolean oldHasTerm = (oldHdr & (1 << 22)) != 0;
        byte[] topPrefix = c > 0 ? Arrays.copyOfRange(oldSlab, oldBase + CB_PREFIX_OFF, oldBase + CB_PREFIX_OFF + c) : EMPTY_BYTES;
        int oldByte = oldSlab[oldBase + CB_PREFIX_OFF + c] & 0xFF;
        byte[] remOldPfx = (c + 1 < oldPLen)
                ? Arrays.copyOfRange(oldSlab, oldBase + CB_PREFIX_OFF + c + 1, oldBase + CB_PREFIX_OFF + oldPLen)
                : EMPTY_BYTES;
        int oldLeft = (int) INT_LE.get(oldSlab, oldBase + CB_LEFT_OFF);
        int oldRight = (int) INT_LE.get(oldSlab, oldBase + CB_RIGHT_OFF);
        int oldTermId = oldHasTerm ? (int) INT_LE.get(oldSlab, oldBase + CB_PREFIX_OFF + ceil4(oldPLen)) : -1;
        int trimmedOld = allocCritBit((oldHdr >>> 3) & 0x7, (oldHdr >>> 6) & 0xFF, (oldHdr >>> 24) & 0xFF, true, remOldPfx, oldLeft, oldRight, oldHasTerm, oldTermId);

        if (depth + c == key.length) {
            int termId = allocTermVal(value);
            return allocNode8(new int[]{oldByte}, topPrefix, new int[]{trimmedOld}, 1, true, termId);
        }
        int newByte = key[depth + c] & 0xFF;
        int remNew = key.length - (depth + c + 1);
        int whId = allocWh(4, Math.max(16, remNew + 12), false);
        whNodes[whId].appendEntry(tagOfBytes(key, depth + c + 1, remNew), key, depth + c + 1, remNew, value, leafCap);
        int newWhRef = makeRef(KIND_NODEWH, whId);
        if (oldByte < newByte) {
            return allocNode8(new int[]{oldByte, newByte}, topPrefix, new int[]{trimmedOld, newWhRef}, 2, false, -1);
        }
        return allocNode8(new int[]{newByte, oldByte}, topPrefix, new int[]{newWhRef, trimmedOld}, 2, false, -1);
    }

    private int addTerminalToCritBit(int oldId, V value) {
        byte[] oldSlab = nodeChunks[oldId >>> CHUNK_SHIFT];
        int oldBase = (oldId & CHUNK_WORD_MASK) << 2;
        int oldHdr = (int) INT_LE.get(oldSlab, oldBase);
        int pLen = (oldHdr >>> 14) & 0xFF;
        byte[] pfx = pLen > 0 ? Arrays.copyOfRange(oldSlab, oldBase + CB_PREFIX_OFF, oldBase + CB_PREFIX_OFF + pLen) : EMPTY_BYTES;
        int left = (int) INT_LE.get(oldSlab, oldBase + CB_LEFT_OFF);
        int right = (int) INT_LE.get(oldSlab, oldBase + CB_RIGHT_OFF);
        int termId = allocTermVal(value);
        return allocCritBit((oldHdr >>> 3) & 0x7, (oldHdr >>> 6) & 0xFF, (oldHdr >>> 24) & 0xFF, (oldHdr & (1 << 23)) != 0, pfx, left, right, true, termId);
    }

    private int splitArtPrefix(int oldTag, int oldId, int c, byte[] key, V value, int depth) {
        byte[] oldSlab = nodeChunks[oldId >>> CHUNK_SHIFT];
        int oldBase = (oldId & CHUNK_WORD_MASK) << 2;
        int oldHdr = (int) INT_LE.get(oldSlab, oldBase);
        int oldCount = (oldHdr >>> 3) & 0x1FF;
        int oldPLen = (oldHdr >>> 12) & 0xFF;
        boolean oldHasTerm = (oldHdr & (1 << 20)) != 0;
        int pOffRel = (oldTag == KIND_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;
        byte[] topPrefix = c > 0 ? Arrays.copyOfRange(oldSlab, oldBase + pOffRel, oldBase + pOffRel + c) : EMPTY_BYTES;
        int oldByte = oldSlab[oldBase + pOffRel + c] & 0xFF;
        byte[] remOldPfx = (c + 1 < oldPLen)
                ? Arrays.copyOfRange(oldSlab, oldBase + pOffRel + c + 1, oldBase + pOffRel + oldPLen)
                : EMPTY_BYTES;
        int trimmedOld = reallocateArtWithPrefix(oldTag, oldId, oldCount, oldPLen, oldHasTerm, remOldPfx);
        if (depth + c == key.length) {
            int termId = allocTermVal(value);
            return allocNode8(new int[]{oldByte}, topPrefix, new int[]{trimmedOld}, 1, true, termId);
        }
        int newByte = key[depth + c] & 0xFF;
        int remNew = key.length - (depth + c + 1);
        int whId = allocWh(4, Math.max(16, remNew + 12), false);
        whNodes[whId].appendEntry(tagOfBytes(key, depth + c + 1, remNew), key, depth + c + 1, remNew, value, leafCap);
        int newWhRef = makeRef(KIND_NODEWH, whId);
        if (oldByte < newByte) {
            return allocNode8(new int[]{oldByte, newByte}, topPrefix, new int[]{trimmedOld, newWhRef}, 2, false, -1);
        }
        return allocNode8(new int[]{newByte, oldByte}, topPrefix, new int[]{newWhRef, trimmedOld}, 2, false, -1);
    }

    private int addTerminalToArt(int tag, int oldId, V value) {
        byte[] oldSlab = nodeChunks[oldId >>> CHUNK_SHIFT];
        int oldBase = (oldId & CHUNK_WORD_MASK) << 2;
        int oldHdr = (int) INT_LE.get(oldSlab, oldBase);
        int count = (oldHdr >>> 3) & 0x1FF;
        int pLen = (oldHdr >>> 12) & 0xFF;
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;
        byte[] pfx = pLen > 0 ? Arrays.copyOfRange(oldSlab, oldBase + pOffRel, oldBase + pOffRel + pLen) : EMPTY_BYTES;
        int chOff = oldBase + pOffRel + ceil4(pLen);
        int[] children = new int[count];
        for (int i = 0; i < count; i++) children[i] = (int) INT_LE.get(oldSlab, chOff + (i << 2));
        int termId = allocTermVal(value);
        if (tag == KIND_NODE8) {
            long oldKeys = (long) LONG_LE.get(oldSlab, oldBase + N8_KEYS_OFF);
            int[] ks = new int[count];
            for (int i = 0; i < count; i++) ks[i] = (int) ((oldKeys >>> (i << 3)) & 0xFFL);
            return allocNode8(ks, pfx, children, count, true, termId);
        }
        return allocNodeP(readBitmap(oldSlab, oldBase + NP_BM_OFF), pfx, children, count, true, termId);
    }

    private int addChildToArtNode(int tag, int oldId, int newByte, int newChildRef) {
        byte[] oldSlab = nodeChunks[oldId >>> CHUNK_SHIFT];
        int oldBase = (oldId & CHUNK_WORD_MASK) << 2;
        int oldHdr = (int) INT_LE.get(oldSlab, oldBase);
        int count = (oldHdr >>> 3) & 0x1FF;
        int pLen = (oldHdr >>> 12) & 0xFF;
        boolean hasTerm = (oldHdr & (1 << 20)) != 0;
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;
        byte[] pfx = pLen > 0 ? Arrays.copyOfRange(oldSlab, oldBase + pOffRel, oldBase + pOffRel + pLen) : EMPTY_BYTES;
        int chOff = oldBase + pOffRel + ceil4(pLen);
        int termId = hasTerm ? (int) INT_LE.get(oldSlab, chOff + (count << 2)) : -1;

        if (tag == KIND_NODE8) {
            long oldKeys = (long) LONG_LE.get(oldSlab, oldBase + N8_KEYS_OFF);
            if (count < 8) {
                int[] ks = new int[count + 1];
                int[] chs = new int[count + 1];
                int out = 0;
                boolean inserted = false;
                for (int i = 0; i < count; i++) {
                    int kb = (int) ((oldKeys >>> (i << 3)) & 0xFFL);
                    if (!inserted && newByte < kb) { ks[out] = newByte; chs[out] = newChildRef; out++; inserted = true; }
                    ks[out] = kb; chs[out] = (int) INT_LE.get(oldSlab, chOff + (i << 2)); out++;
                }
                if (!inserted) { ks[out] = newByte; chs[out] = newChildRef; }
                return allocNode8(ks, pfx, chs, count + 1, hasTerm, termId);
            }
            long[] bm = new long[4];
            int[] chs = new int[9];
            int out = 0;
            boolean inserted = false;
            for (int i = 0; i < 8; i++) {
                int kb = (int) ((oldKeys >>> (i << 3)) & 0xFFL);
                if (!inserted && newByte < kb) { bm[newByte >>> 6] |= (1L << newByte); chs[out++] = newChildRef; inserted = true; }
                bm[kb >>> 6] |= (1L << kb); chs[out++] = (int) INT_LE.get(oldSlab, chOff + (i << 2));
            }
            if (!inserted) { bm[newByte >>> 6] |= (1L << newByte); chs[out] = newChildRef; }
            return allocNodeP(bm, pfx, chs, 9, hasTerm, termId);
        }
        long[] bm = readBitmap(oldSlab, oldBase + NP_BM_OFF);
        int wi = newByte >>> 6;
        long bit = 1L << newByte;
        int insPos = 0;
        for (int i = 0; i < wi; i++) insPos += Long.bitCount(bm[i]);
        insPos += Long.bitCount(bm[wi] & (bit - 1L));
        bm[wi] |= bit;
        int[] chs = new int[count + 1];
        for (int i = 0; i < insPos; i++) chs[i] = (int) INT_LE.get(oldSlab, chOff + (i << 2));
        chs[insPos] = newChildRef;
        for (int i = insPos; i < count; i++) chs[i + 1] = (int) INT_LE.get(oldSlab, chOff + (i << 2));
        return allocNodeP(bm, pfx, chs, count + 1, hasTerm, termId);
    }

    private int reallocateArtWithPrefix(int tag, int oldId, int count, int oldPLen, boolean hasTerm, byte[] newPrefix) {
        byte[] oldSlab = nodeChunks[oldId >>> CHUNK_SHIFT];
        int oldBase = (oldId & CHUNK_WORD_MASK) << 2;
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;
        int chOff = oldBase + pOffRel + ceil4(oldPLen);
        int[] children = new int[count];
        for (int i = 0; i < count; i++) children[i] = (int) INT_LE.get(oldSlab, chOff + (i << 2));
        int termId = hasTerm ? (int) INT_LE.get(oldSlab, chOff + (count << 2)) : -1;
        if (tag == KIND_NODE8) {
            long oldKeys = (long) LONG_LE.get(oldSlab, oldBase + N8_KEYS_OFF);
            int[] ks = new int[count];
            for (int i = 0; i < count; i++) ks[i] = (int) ((oldKeys >>> (i << 3)) & 0xFFL);
            return allocNode8(ks, newPrefix, children, count, hasTerm, termId);
        }
        return allocNodeP(readBitmap(oldSlab, oldBase + NP_BM_OFF), newPrefix, children, count, hasTerm, termId);
    }

    /* ===================== Ordered Full Scan & Stats ===================== */

    public void rangeScan(BiConsumer<byte[], V> consumer) {
        if (root == REF_EMPTY) return;
        byte[][] path = {new byte[256]};
        scanDfs(root, path, 0, consumer);
    }

    @SuppressWarnings("unchecked")
    private void scanDfs(int ref, byte[][] path, int depth, BiConsumer<byte[], V> consumer) {
        int tag = ref >>> TAG_SHIFT;
        int id = ref & ID_MASK;
        if (tag == KIND_NODEWH) {
            NodeWH wh = whNodes[id];
            wh.ensureSorted();
            int offBase = NodeWH.tagsBytes(wh.cap);
            int aBase = offBase + (wh.cap << 2);
            byte[] buf = wh.buf;
            for (int i = 0; i < wh.count; i++) {
                int ol = (int) INT_LE.get(buf, offBase + (i << 2));
                int pos = aBase + (ol >>> WH_LEN_BITS);
                int len = ol & WH_LEN_MASK;
                byte[] full = new byte[depth + len];
                if (depth > 0) System.arraycopy(path[0], 0, full, 0, depth);
                if (len > 0) System.arraycopy(buf, pos, full, depth, len);
                consumer.accept(full, (V) wh.vals[i]);
            }
            return;
        }
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int hdr = (int) INT_LE.get(slab, base);
        if (tag == KIND_CRITBIT) {
            int pLen = (hdr >>> 14) & 0xFF;
            boolean hasTerm = (hdr & (1 << 22)) != 0;
            if (pLen > 0) {
                ensurePathCap(path, depth + pLen);
                System.arraycopy(slab, base + CB_PREFIX_OFF, path[0], depth, pLen);
                depth += pLen;
            }
            if (hasTerm) {
                int termId = (int) INT_LE.get(slab, base + CB_PREFIX_OFF + ceil4(pLen));
                consumer.accept(depth > 0 ? Arrays.copyOf(path[0], depth) : EMPTY_BYTES, (V) termVals[termId]);
            }
            scanDfs((int) INT_LE.get(slab, base + CB_LEFT_OFF), path, depth, consumer);
            scanDfs((int) INT_LE.get(slab, base + CB_RIGHT_OFF), path, depth, consumer);
            return;
        }
        int count = (hdr >>> 3) & 0x1FF;
        int pLen = (hdr >>> 12) & 0xFF;
        boolean hasTerm = (hdr & (1 << 20)) != 0;
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;
        if (pLen > 0) {
            ensurePathCap(path, depth + pLen);
            System.arraycopy(slab, base + pOffRel, path[0], depth, pLen);
            depth += pLen;
        }
        int chOff = base + pOffRel + ceil4(pLen);
        if (hasTerm) {
            int termId = (int) INT_LE.get(slab, chOff + (count << 2));
            consumer.accept(depth > 0 ? Arrays.copyOf(path[0], depth) : EMPTY_BYTES, (V) termVals[termId]);
        }
        ensurePathCap(path, depth + 1);
        if (tag == KIND_NODE8) {
            long keys = (long) LONG_LE.get(slab, base + N8_KEYS_OFF);
            for (int i = 0; i < count; i++) {
                path[0][depth] = (byte) ((keys >>> (i << 3)) & 0xFFL);
                scanDfs((int) INT_LE.get(slab, chOff + (i << 2)), path, depth + 1, consumer);
            }
        } else {
            int bmOff = base + NP_BM_OFF;
            int slot = 0;
            for (int wi = 0; wi < 4; wi++) {
                long bits = (long) LONG_LE.get(slab, bmOff + (wi << 3));
                while (bits != 0L) {
                    int b = (wi << 6) | Long.numberOfTrailingZeros(bits);
                    bits &= bits - 1L;
                    path[0][depth] = (byte) b;
                    scanDfs((int) INT_LE.get(slab, chOff + (slot << 2)), path, depth + 1, consumer);
                    slot++;
                }
            }
        }
    }

    public Stats stats() {
        int[] c = new int[5]; // [keys, n8, np, cb, wh]
        if (root != REF_EMPTY) collectStats(root, c);
        double avgFill = c[4] > 0 ? (double) c[0] / c[4] : 0.0;
        return new Stats(c[0], c[1], c[2], c[3], c[4], burstCount, avgFill);
    }

    private void collectStats(int ref, int[] c) {
        int tag = ref >>> TAG_SHIFT;
        int id = ref & ID_MASK;
        if (tag == KIND_NODEWH) { c[4]++; c[0] += whNodes[id].count; return; }
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int hdr = (int) INT_LE.get(slab, base);
        if (tag == KIND_CRITBIT) {
            c[3]++;
            if ((hdr & (1 << 22)) != 0) c[0]++;
            collectStats((int) INT_LE.get(slab, base + CB_LEFT_OFF), c);
            collectStats((int) INT_LE.get(slab, base + CB_RIGHT_OFF), c);
            return;
        }
        int count = (hdr >>> 3) & 0x1FF;
        int pLen = (hdr >>> 12) & 0xFF;
        if ((hdr & (1 << 20)) != 0) c[0]++;
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;
        if (tag == KIND_NODE8) c[1]++; else c[2]++;
        int chOff = base + pOffRel + ceil4(pLen);
        for (int i = 0; i < count; i++) collectStats((int) INT_LE.get(slab, chOff + (i << 2)), c);
    }

    /* ===================== Helpers ===================== */

    private int getHdr(int ref) {
        int id = ref & ID_MASK;
        return (int) INT_LE.get(nodeChunks[id >>> CHUNK_SHIFT], (id & CHUNK_WORD_MASK) << 2);
    }

    private static void ensurePathCap(byte[][] holder, int need) {
        if (need > holder[0].length) holder[0] = Arrays.copyOf(holder[0], Math.max(need, holder[0].length << 1));
    }

    private static int ceil4(int n) { return (n + 3) & ~3; }

    private int allocWords(int words) {
        if (nodeChunks == null) {
            nodeChunks = new byte[8][];
            nodeChunks[0] = new byte[CHUNK_BYTES];
            chunkIdx = 0;
            wordPos = 1;
        }
        if (wordPos + words > CHUNK_WORDS) {
            chunkIdx++;
            if (chunkIdx >= nodeChunks.length) nodeChunks = Arrays.copyOf(nodeChunks, nodeChunks.length << 1);
            nodeChunks[chunkIdx] = new byte[CHUNK_BYTES];
            wordPos = 0;
        }
        int off = wordPos;
        wordPos += words;
        return (chunkIdx << CHUNK_SHIFT) | off;
    }

    private int allocCritBit(int bitIdx, int pfxByte, int vwLeaves, boolean isVwRoot, byte[] prefix,
                             int leftRef, int rightRef, boolean hasTerm, int termValId) {
        int pLen = prefix.length;
        int totalBytes = CB_PREFIX_OFF + ceil4(pLen) + (hasTerm ? 4 : 0);
        int id = allocWords(totalBytes >>> 2);
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int hdr = KIND_CRITBIT | (bitIdx << 3) | ((pfxByte & 0xFF) << 6)
                | (pLen << 14) | (hasTerm ? (1 << 22) : 0) | (isVwRoot ? (1 << 23) : 0)
                | ((Math.min(255, vwLeaves)) << 24);
        INT_LE.set(slab, base, hdr);
        INT_LE.set(slab, base + CB_LEFT_OFF, leftRef);
        INT_LE.set(slab, base + CB_RIGHT_OFF, rightRef);
        if (pLen > 0) System.arraycopy(prefix, 0, slab, base + CB_PREFIX_OFF, pLen);
        if (hasTerm) INT_LE.set(slab, base + CB_PREFIX_OFF + ceil4(pLen), termValId);
        return makeRef(KIND_CRITBIT, id);
    }

    private int allocNode8(int[] keys, byte[] prefix, int[] children, int count, boolean hasTerm, int termValId) {
        int pLen = prefix.length;
        int totalBytes = N8_PREFIX_OFF + ceil4(pLen) + (count << 2) + (hasTerm ? 4 : 0);
        int id = allocWords(totalBytes >>> 2);
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int hdr = KIND_NODE8 | (count << 3) | (pLen << 12) | (hasTerm ? (1 << 20) : 0);
        INT_LE.set(slab, base, hdr);
        long packed = 0L;
        for (int i = 0; i < count; i++) packed |= ((long) (keys[i] & 0xFF)) << (i << 3);
        LONG_LE.set(slab, base + N8_KEYS_OFF, packed);
        if (pLen > 0) System.arraycopy(prefix, 0, slab, base + N8_PREFIX_OFF, pLen);
        int chOff = base + N8_PREFIX_OFF + ceil4(pLen);
        for (int i = 0; i < count; i++) INT_LE.set(slab, chOff + (i << 2), children[i]);
        if (hasTerm) INT_LE.set(slab, chOff + (count << 2), termValId);
        return makeRef(KIND_NODE8, id);
    }

    private int allocNodeP(long[] bm, byte[] prefix, int[] children, int count, boolean hasTerm, int termValId) {
        int pLen = prefix.length;
        int totalBytes = NP_PREFIX_OFF + ceil4(pLen) + (count << 2) + (hasTerm ? 4 : 0);
        int id = allocWords(totalBytes >>> 2);
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int hdr = KIND_NODEP | (count << 3) | (pLen << 12) | (hasTerm ? (1 << 20) : 0);
        INT_LE.set(slab, base, hdr);
        LONG_LE.set(slab, base + NP_BM_OFF, bm[0]);
        LONG_LE.set(slab, base + NP_BM_OFF + 8, bm[1]);
        LONG_LE.set(slab, base + NP_BM_OFF + 16, bm[2]);
        LONG_LE.set(slab, base + NP_BM_OFF + 24, bm[3]);
        if (pLen > 0) System.arraycopy(prefix, 0, slab, base + NP_PREFIX_OFF, pLen);
        int chOff = base + NP_PREFIX_OFF + ceil4(pLen);
        for (int i = 0; i < count; i++) INT_LE.set(slab, chOff + (i << 2), children[i]);
        if (hasTerm) INT_LE.set(slab, chOff + (count << 2), termValId);
        return makeRef(KIND_NODEP, id);
    }

    private static int findKeyInNode8(long keys, int count, int b) {
        long diff = keys ^ ((b & 0xFFL) * SWAR_ONES);
        long eq = (diff - SWAR_ONES) & ~diff & SWAR_HIGH;
        if (eq == 0L) return -1;
        int idx = Long.numberOfTrailingZeros(eq) >>> 3;
        return idx < count ? idx : -1;
    }

    private static int popcntBefore(byte[] slab, int bmOff, int wordIdx) {
        return switch (wordIdx) {
            case 0 -> 0;
            case 1 -> Long.bitCount((long) LONG_LE.get(slab, bmOff));
            case 2 -> Long.bitCount((long) LONG_LE.get(slab, bmOff))
                    + Long.bitCount((long) LONG_LE.get(slab, bmOff + 8));
            default -> Long.bitCount((long) LONG_LE.get(slab, bmOff))
                    + Long.bitCount((long) LONG_LE.get(slab, bmOff + 8))
                    + Long.bitCount((long) LONG_LE.get(slab, bmOff + 16));
        };
    }

    private static long[] readBitmap(byte[] slab, int bmOff) {
        return new long[]{
                (long) LONG_LE.get(slab, bmOff),
                (long) LONG_LE.get(slab, bmOff + 8),
                (long) LONG_LE.get(slab, bmOff + 16),
                (long) LONG_LE.get(slab, bmOff + 24)
        };
    }

    private int allocTermVal(Object val) {
        int id = termNext++;
        if (termVals == null) termVals = new Object[16];
        else if (id >= termVals.length) termVals = Arrays.copyOf(termVals, termVals.length << 1);
        termVals[id] = val;
        return id;
    }

    private int allocWh(int initCap, int initArenaCap, boolean sorted) {
        int id;
        if (freeWhCount > 0) id = freeWhNodes[--freeWhCount];
        else {
            id = whNext++;
            if (whNodes == null) whNodes = new NodeWH[16];
            else if (id >= whNodes.length) whNodes = Arrays.copyOf(whNodes, whNodes.length << 1);
        }
        whNodes[id] = new NodeWH(initCap, initArenaCap, sorted);
        return id;
    }

    private void freeWh(int id) {
        whNodes[id] = null;
        if (freeWhNodes == null) freeWhNodes = new int[16];
        else if (freeWhCount == freeWhNodes.length) freeWhNodes = Arrays.copyOf(freeWhNodes, freeWhNodes.length << 1);
        freeWhNodes[freeWhCount++] = id;
    }

    private static void extractWhEntries(NodeWH wh, byte[][] outKeys, Object[] outVals) {
        int count = wh.count;
        int offBase = NodeWH.tagsBytes(wh.cap);
        int aBase = offBase + (wh.cap << 2);
        byte[] buf = wh.buf;
        for (int i = 0; i < count; i++) {
            int ol = (int) INT_LE.get(buf, offBase + (i << 2));
            int off = ol >>> WH_LEN_BITS;
            int len = ol & WH_LEN_MASK;
            outKeys[i] = len > 0 ? Arrays.copyOfRange(buf, aBase + off, aBase + off + len) : EMPTY_BYTES;
            outVals[i] = wh.vals[i];
        }
    }

    private static Object getFromWhBytes(NodeWH wh, byte[] key, int off, int len) {
        int slot = findSlotInWhBytes(wh, tagOfBytes(key, off, len), key, off, len);
        return slot >= 0 ? wh.vals[slot] : null;
    }

    private static int findSlotInWhBytes(NodeWH wh, byte tag, byte[] target, int targetOff, int targetLen) {
        int count = wh.count;
        if (count == 0) return -1;
        long pattern = (tag & 0xFFL) * SWAR_ONES;
        byte[] buf = wh.buf;
        int offBase = NodeWH.tagsBytes(wh.cap);
        int aBase = offBase + (wh.cap << 2);
        for (int base = 0; base < count; base += 8) {
            long word = (long) LONG_LE.get(buf, base);
            long diff = word ^ pattern;
            long mask = (diff - SWAR_ONES) & ~diff & SWAR_HIGH;
            while (mask != 0L) {
                int slot = base + (Long.numberOfTrailingZeros(mask) >>> 3);
                mask &= mask - 1L;
                if (slot >= count) break;
                int ol = (int) INT_LE.get(buf, offBase + (slot << 2));
                if ((ol & WH_LEN_MASK) == targetLen) {
                    int pos = aBase + (ol >>> WH_LEN_BITS);
                    if (Arrays.equals(buf, pos, pos + targetLen, target, targetOff, targetOff + targetLen)) return slot;
                }
            }
        }
        return -1;
    }

    private static Object getFromWhAscii(NodeWH wh, String s, int off, int len) {
        int count = wh.count;
        if (count == 0) return null;
        byte tag = tagOfAscii(s, off, len);
        long pattern = (tag & 0xFFL) * SWAR_ONES;
        byte[] buf = wh.buf;
        int offBase = NodeWH.tagsBytes(wh.cap);
        int aBase = offBase + (wh.cap << 2);
        for (int base = 0; base < count; base += 8) {
            long word = (long) LONG_LE.get(buf, base);
            long diff = word ^ pattern;
            long mask = (diff - SWAR_ONES) & ~diff & SWAR_HIGH;
            while (mask != 0L) {
                int slot = base + (Long.numberOfTrailingZeros(mask) >>> 3);
                mask &= mask - 1L;
                if (slot >= count) break;
                int ol = (int) INT_LE.get(buf, offBase + (slot << 2));
                if ((ol & WH_LEN_MASK) == len) {
                    int pos = aBase + (ol >>> WH_LEN_BITS);
                    boolean match = true;
                    for (int i = 0; i < len; i++) {
                        if ((buf[pos + i] & 0xFF) != s.charAt(off + i)) { match = false; break; }
                    }
                    if (match) return wh.vals[slot];
                }
            }
        }
        return null;
    }

    private static byte tagOfBytes(byte[] src, int off, int len) {
        int h = len * 0x9E3779B9;
        if (len > 0) {
            h ^= (src[off] & 0xFF) * 0x85EBCA6B;
            h ^= (src[off + (len >>> 1)] & 0xFF) * 0xC2B2AE35;
            h ^= (src[off + len - 1] & 0xFF) * 0x27D4EB2F;
        }
        h ^= (h >>> 16);
        int t = (h ^ (h >>> 8)) & 0xFF;
        return (byte) (t == 0 ? 1 : t);
    }

    private static byte tagOfAscii(String s, int off, int len) {
        int h = len * 0x9E3779B9;
        if (len > 0) {
            h ^= s.charAt(off) * 0x85EBCA6B;
            h ^= s.charAt(off + (len >>> 1)) * 0xC2B2AE35;
            h ^= s.charAt(off + len - 1) * 0x27D4EB2F;
        }
        h ^= (h >>> 16);
        int t = (h ^ (h >>> 8)) & 0xFF;
        return (byte) (t == 0 ? 1 : t);
    }

    private static int makeRef(int kind, int id) { return (kind << TAG_SHIFT) | id; }
}

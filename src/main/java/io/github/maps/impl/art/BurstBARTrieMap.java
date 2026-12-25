package io.github.maps.impl.art;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.util.Arrays;
import java.util.Objects;
import java.util.function.BiConsumer;

/**
 * **BurstBARTrie ({@code BurstBARTrieMap<V>})** — Hybrid 3-node-type arena-packed B-ARTrie combining:
 * <ul>
 *   <li>{@code KIND_NODE8R}: 4-byte-aligned 8-slot **SWAR range node** ({@code count ∈ [1, 8]}):
 *       {@code [0..3] header | [4..11] long boundaries (lo_1..lo_{k-1}, lo_0=0 implicit) | [12..] ceil4(prefixLen) | count*4B children | optional 4B terminalValId}.
 *       Routes any 1..8 contiguous byte ranges in 1 {@code long} load + 8 branchless scalar SWAR ALU ops + 1 {@code POPCNT}
 *       (24 bytes smaller than {@code NodePR} per node; formally verified in {@code formal/bitmapbtree/BitmapBTree/Node8R.lean}).</li>
 *   <li>{@code KIND_NODEPR}: 4-byte-aligned 256-bit **range-bitmap node** ({@code count ∈ [9, 256]}):
 *       {@code [0..3] header | [4..35] 256-bit bitmap | [36..] ceil4(prefixLen) | count*4B children | optional 4B terminalValId}.
 *       Promoted seamlessly from {@code Node8R} when {@code count > 8}.</li>
 *   <li>{@code KIND_NODEWH}: flat unsorted SWAR leaf bucket (cap {@code B = 64} or {@code 32}, O(1) unsorted append,
 *       8-way SWAR lookup, lazy on-demand sort for range scans, ~68% dynamic fill via 2-way median range splits).</li>
 * </ul>
 *
 * <p>Backed by the Lean 4 formal proofs in {@code formal/bitmapbtree/} (8/8 Lake jobs, 0 {@code sorry}s).
 */
public final class BurstBARTrieMap<V> {

    public static final int DEFAULT_LEAF_CAP = 64;

    private static final VarHandle INT_LE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private static final long SWAR_ONES = 0x0101_0101_0101_0101L;
    private static final long SWAR_HIGH = 0x8080_8080_8080_8080L;
    private static final long SWAR_LOW7 = 0x7F7F_7F7F_7F7F_7F7FL;

    // 32-bit NodeRef encoding: [3-bit tag | 29-bit id]; REF_EMPTY == 0
    private static final int TAG_SHIFT = 29;
    private static final int ID_MASK = (1 << TAG_SHIFT) - 1;

    static final int REF_EMPTY   = 0;
    static final int KIND_NODE8R = 1;
    static final int KIND_NODEPR = 2;
    static final int KIND_NODEWH = 3;

    // Shared 4-byte-aligned internal node bump arena (64 KiB chunks = 16384 words/chunk)
    // Word 0 of chunk 0 is reserved so no valid internal node ever lives at offset 0.
    private static final int CHUNK_SHIFT = 14;
    private static final int CHUNK_WORDS = 1 << CHUNK_SHIFT;
    private static final int CHUNK_WORD_MASK = CHUNK_WORDS - 1;
    private static final int CHUNK_BYTES = CHUNK_WORDS << 2;

    private static final int N8R_BOUNDS_OFF = 4;
    private static final int N8R_PREFIX_OFF = 12;

    private static final int PR_BITMAP_OFF = 4;
    private static final int PR_PREFIX_OFF = 36;

    // Packed (off << 13) | len inside NodeWH
    private static final int WH_LEN_BITS = 13;
    private static final int WH_LEN_MASK = (1 << WH_LEN_BITS) - 1;
    private static final int WH_MAX_OFF = (1 << (31 - WH_LEN_BITS)) - 1;
    private static final int WH_FLAG_SORTED = 1 << 30;
    private static final byte[] EMPTY_BYTES = new byte[0];

    private static final class NodeWH {
        int count;
        int cap;
        int arenaPos;
        int meta; // bit 30 = SORTED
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
            int node8RCount,
            int nodePRCount,
            int nodeWHCount,
            int emptySlotCount,
            double avgLeafFill,
            long liveInternalBytes,
            long deadInternalBytes
    ) {}

    private final int leafCap;
    private int root = REF_EMPTY;
    private int size;

    // Shared 4-byte-aligned internal node bump arena (Node8R + NodePR)
    private byte[][] nodeChunks;
    private int chunkIdx;
    private int wordPos;
    private long liveInternalBytes;
    private long deadInternalBytes;

    // Terminal values referenced by 4B int id in Node8R / NodePR optional terminal slot
    private Object[] termVals;
    private int termNext;

    // NodeWH table with free list
    private NodeWH[] whNodes;
    private int whNext;
    private int[] freeWhNodes;
    private int freeWhCount;

    // Mutation scratch
    private Object oldValue;
    private boolean found;

    public BurstBARTrieMap() {
        this(DEFAULT_LEAF_CAP);
    }

    public BurstBARTrieMap(int leafCap) {
        if (leafCap < 2 || leafCap > 256) {
            throw new IllegalArgumentException("leafCap must be in [2, 256]: " + leafCap);
        }
        this.leafCap = leafCap;
    }

    public int size() { return size; }
    public boolean isEmpty() { return size == 0; }
    public int leafCap() { return leafCap; }
    public long liveInternalBytes() { return liveInternalBytes; }
    public long deadInternalBytes() { return deadInternalBytes; }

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
            int pLen = (hdr >>> 12) & 0xFF;
            if (tag == KIND_NODE8R) {
                if (pLen > 0) {
                    if (depth + pLen > keyLen) return null;
                    if (!Arrays.equals(slab, base + N8R_PREFIX_OFF, base + N8R_PREFIX_OFF + pLen,
                            key, keyOff + depth, keyOff + depth + pLen)) {
                        return null;
                    }
                    depth += pLen;
                }
                int count = (hdr >>> 3) & 0x1FF;
                int chOff = base + N8R_PREFIX_OFF + ceil4(pLen);
                if (depth == keyLen) {
                    if ((hdr & (1 << 20)) == 0) return null;
                    return (V) termVals[(int) INT_LE.get(slab, chOff + (count << 2))];
                }
                int idx = routeNode8R((long) LONG_LE.get(slab, base + N8R_BOUNDS_OFF), count, key[keyOff + depth] & 0xFF);
                ref = (int) INT_LE.get(slab, chOff + (idx << 2));
            } else {
                if (pLen > 0) {
                    if (depth + pLen > keyLen) return null;
                    if (!Arrays.equals(slab, base + PR_PREFIX_OFF, base + PR_PREFIX_OFF + pLen,
                            key, keyOff + depth, keyOff + depth + pLen)) {
                        return null;
                    }
                    depth += pLen;
                }
                int chOff = base + PR_PREFIX_OFF + ceil4(pLen);
                if (depth == keyLen) {
                    if ((hdr & (1 << 20)) == 0) return null;
                    int count = (hdr >>> 3) & 0x1FF;
                    return (V) termVals[(int) INT_LE.get(slab, chOff + (count << 2))];
                }
                int b = key[keyOff + depth] & 0xFF;
                int wordIdx = b >>> 6;
                int bitIdx = b & 63;
                int bmOff = base + PR_BITMAP_OFF;
                long w = (long) LONG_LE.get(slab, bmOff + (wordIdx << 3));
                long mask = (bitIdx == 63) ? -1L : ((1L << (bitIdx + 1)) - 1L);
                int idx = popcntBefore(slab, bmOff, wordIdx) + Long.bitCount(w & mask) - 1;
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
            if (key.charAt(i) > 0x7F) {
                return getBytes(key.getBytes(StandardCharsets.UTF_8));
            }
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
            int pLen = (hdr >>> 12) & 0xFF;
            if (tag == KIND_NODE8R) {
                if (pLen > 0) {
                    if (depth + pLen > slen) return null;
                    int pOff = base + N8R_PREFIX_OFF;
                    for (int i = 0; i < pLen; i++) {
                        if ((slab[pOff + i] & 0xFF) != key.charAt(depth + i)) return null;
                    }
                    depth += pLen;
                }
                int count = (hdr >>> 3) & 0x1FF;
                int chOff = base + N8R_PREFIX_OFF + ceil4(pLen);
                if (depth == slen) {
                    if ((hdr & (1 << 20)) == 0) return null;
                    return (V) termVals[(int) INT_LE.get(slab, chOff + (count << 2))];
                }
                int idx = routeNode8R((long) LONG_LE.get(slab, base + N8R_BOUNDS_OFF), count, key.charAt(depth));
                ref = (int) INT_LE.get(slab, chOff + (idx << 2));
            } else {
                if (pLen > 0) {
                    if (depth + pLen > slen) return null;
                    int pOff = base + PR_PREFIX_OFF;
                    for (int i = 0; i < pLen; i++) {
                        if ((slab[pOff + i] & 0xFF) != key.charAt(depth + i)) return null;
                    }
                    depth += pLen;
                }
                int chOff = base + PR_PREFIX_OFF + ceil4(pLen);
                if (depth == slen) {
                    if ((hdr & (1 << 20)) == 0) return null;
                    int count = (hdr >>> 3) & 0x1FF;
                    return (V) termVals[(int) INT_LE.get(slab, chOff + (count << 2))];
                }
                int b = key.charAt(depth);
                int wordIdx = b >>> 6;
                int bitIdx = b & 63;
                int bmOff = base + PR_BITMAP_OFF;
                long w = (long) LONG_LE.get(slab, bmOff + (wordIdx << 3));
                long mask = (bitIdx == 63) ? -1L : ((1L << (bitIdx + 1)) - 1L);
                int idx = popcntBefore(slab, bmOff, wordIdx) + Long.bitCount(w & mask) - 1;
                ref = (int) INT_LE.get(slab, chOff + (idx << 2));
            }
        }
        return null;
    }

    /** Lean 4 verified branchless 8-lane SWAR unsigned-byte range routing (1 <= count <= 8). */
    private static int routeNode8R(long bounds, int count, int b) {
        long x = (b & 0xFFL) * SWAR_ONES;
        long sub = (x | SWAR_HIGH) - (bounds & SWAR_LOW7);
        long ge = ((x & ~bounds) | (~(x ^ bounds) & sub)) & SWAR_HIGH;
        long mask = (1L << ((count - 1) << 3)) - 1L;
        return Long.bitCount(ge & mask);
    }

    public V put(String key, V value) {
        Objects.requireNonNull(key, "key");
        return putBytes(key.getBytes(StandardCharsets.UTF_8), value);
    }

    @SuppressWarnings("unchecked")
    public static <V> BurstBARTrieMap<V> fromObjectArrays(Object[] keys, Object[] vals) {
        BurstBARTrieMap<V> m = new BurstBARTrieMap<>();
        for (int i = 0; i < keys.length; i++) {
            m.put((String) keys[i], (V) vals[i]);
        }
        return m;
    }

    /* ===================== Put / Prefix Split / Leaf Split ===================== */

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
            return splitRootWh(id, key, value);
        }

        // KIND_NODE8R or KIND_NODEPR
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int hdr = (int) INT_LE.get(slab, base);
        int count = (hdr >>> 3) & 0x1FF;
        int pLen = (hdr >>> 12) & 0xFF;
        boolean hasTerm = (hdr & (1 << 20)) != 0;
        int pOffRel = (tag == KIND_NODE8R) ? N8R_PREFIX_OFF : PR_PREFIX_OFF;

        // 1. Check prefix mismatch
        if (pLen > 0) {
            int max = Math.min(pLen, key.length - depth);
            int c = 0;
            int pOff = base + pOffRel;
            while (c < max && slab[pOff + c] == key[depth + c]) c++;
            if (c < pLen) {
                return splitInternalPrefix(tag, id, c, key, value, depth);
            }
            depth += pLen;
        }

        int childrenOff = base + pOffRel + ceil4(pLen);

        // 2. Terminal key (depth == key.length)
        if (depth == key.length) {
            if (hasTerm) {
                int termId = (int) INT_LE.get(slab, childrenOff + (count << 2));
                oldValue = termVals[termId];
                termVals[termId] = value;
                found = true;
                return ref;
            }
            return addTerminalToInternal(tag, id, value);
        }

        // 3. Inclusive-rank routing (does NOT increment depth)
        int b = key[depth] & 0xFF;
        int idx;
        if (tag == KIND_NODE8R) {
            idx = routeNode8R((long) LONG_LE.get(slab, base + N8R_BOUNDS_OFF), count, b);
        } else {
            int wordIdx = b >>> 6;
            int bitIdx = b & 63;
            int bmOff = base + PR_BITMAP_OFF;
            long w = (long) LONG_LE.get(slab, bmOff + (wordIdx << 3));
            long mask = (bitIdx == 63) ? -1L : ((1L << (bitIdx + 1)) - 1L);
            idx = popcntBefore(slab, bmOff, wordIdx) + Long.bitCount(w & mask) - 1;
        }
        int childRef = (int) INT_LE.get(slab, childrenOff + (idx << 2));

        // 3a. REF_EMPTY slot -> allocate single-entry NodeWH
        if (childRef == REF_EMPTY) {
            int rem = key.length - depth;
            int whId = allocWh(4, Math.max(16, rem + 12), false);
            whNodes[whId].appendEntry(tagOfBytes(key, depth, rem), key, depth, rem, value, leafCap);
            INT_LE.set(slab, childrenOff + (idx << 2), makeRef(KIND_NODEWH, whId));
            return ref;
        }

        // 3b. Child is KIND_NODEWH
        if ((childRef >>> TAG_SHIFT) == KIND_NODEWH) {
            int whId = childRef & ID_MASK;
            NodeWH wh = whNodes[whId];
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
            return splitChildWhInParent(tag, id, idx, whId, key, value, depth);
        }

        // 3c. Child is internal (Node8R or NodePR) -> recurse
        int nextChild = insert(childRef, key, value, depth);
        if (nextChild != childRef) {
            byte[] curSlab = nodeChunks[id >>> CHUNK_SHIFT];
            int curBase = (id & CHUNK_WORD_MASK) << 2;
            INT_LE.set(curSlab, curBase + pOffRel + ceil4(pLen) + (idx << 2), nextChild);
        }
        return ref;
    }

    private int splitInternalPrefix(int oldTag, int oldId, int c, byte[] key, V value, int depth) {
        byte[] oldSlab = nodeChunks[oldId >>> CHUNK_SHIFT];
        int oldBase = (oldId & CHUNK_WORD_MASK) << 2;
        int oldHdr = (int) INT_LE.get(oldSlab, oldBase);
        int oldCount = (oldHdr >>> 3) & 0x1FF;
        int oldPLen = (oldHdr >>> 12) & 0xFF;
        boolean oldHasTerm = (oldHdr & (1 << 20)) != 0;
        int oldPOffRel = (oldTag == KIND_NODE8R) ? N8R_PREFIX_OFF : PR_PREFIX_OFF;

        byte[] topPrefix = c > 0 ? Arrays.copyOfRange(oldSlab, oldBase + oldPOffRel, oldBase + oldPOffRel + c) : EMPTY_BYTES;
        byte[] remOldPrefix = Arrays.copyOfRange(oldSlab, oldBase + oldPOffRel + c, oldBase + oldPOffRel + oldPLen);
        int oldByte = remOldPrefix[0] & 0xFF;

        long[] oldBm = readInternalBitmap(oldTag, oldSlab, oldBase, oldCount);
        int oldChOff = oldBase + oldPOffRel + ceil4(oldPLen);
        int[] oldChildren = new int[oldCount];
        for (int i = 0; i < oldCount; i++) oldChildren[i] = (int) INT_LE.get(oldSlab, oldChOff + (i << 2));
        int oldTermId = oldHasTerm ? (int) INT_LE.get(oldSlab, oldChOff + (oldCount << 2)) : -1;

        int oldSize = internalByteSize(oldTag, oldPLen, oldCount, oldHasTerm);
        deadInternalBytes += oldSize;
        liveInternalBytes -= oldSize;
        int trimmedOldRef = allocInternalNode(oldBm, remOldPrefix, oldChildren, oldCount, oldHasTerm, oldTermId);

        long[] pBm = new long[4];
        pBm[0] |= 1L;
        pBm[oldByte >>> 6] |= (1L << oldByte);
        if (oldByte < 255) {
            int nextB = oldByte + 1;
            pBm[nextB >>> 6] |= (1L << nextB);
        }
        int pCount = popcount256(pBm); // 1, 2, or 3 -> always Node8R!
        int[] pChildren = new int[pCount];
        pChildren[routeIdx(pBm, oldByte)] = trimmedOldRef;

        if (depth + c == key.length) {
            int termId = allocTermVal(value);
            return allocInternalNode(pBm, topPrefix, pChildren, pCount, true, termId);
        }
        int newByte = key[depth + c] & 0xFF;
        int newSlot = routeIdx(pBm, newByte);
        int remNew = key.length - (depth + c);
        int whId = allocWh(4, Math.max(16, remNew + 12), false);
        whNodes[whId].appendEntry(tagOfBytes(key, depth + c, remNew), key, depth + c, remNew, value, leafCap);
        pChildren[newSlot] = makeRef(KIND_NODEWH, whId);
        return allocInternalNode(pBm, topPrefix, pChildren, pCount, false, -1);
    }

    private int addTerminalToInternal(int oldTag, int oldId, V value) {
        byte[] oldSlab = nodeChunks[oldId >>> CHUNK_SHIFT];
        int oldBase = (oldId & CHUNK_WORD_MASK) << 2;
        int oldHdr = (int) INT_LE.get(oldSlab, oldBase);
        int count = (oldHdr >>> 3) & 0x1FF;
        int pLen = (oldHdr >>> 12) & 0xFF;
        int pOffRel = (oldTag == KIND_NODE8R) ? N8R_PREFIX_OFF : PR_PREFIX_OFF;

        long[] bm = readInternalBitmap(oldTag, oldSlab, oldBase, count);
        byte[] pfx = pLen > 0 ? Arrays.copyOfRange(oldSlab, oldBase + pOffRel, oldBase + pOffRel + pLen) : EMPTY_BYTES;
        int chOff = oldBase + pOffRel + ceil4(pLen);
        int[] children = new int[count];
        for (int i = 0; i < count; i++) children[i] = (int) INT_LE.get(oldSlab, chOff + (i << 2));

        int oldSize = internalByteSize(oldTag, pLen, count, false);
        deadInternalBytes += oldSize;
        liveInternalBytes -= oldSize;
        int termId = allocTermVal(value);
        return allocInternalNode(bm, pfx, children, count, true, termId);
    }

    private int splitRootWh(int whId, byte[] newKey, V newVal) {
        NodeWH wh = whNodes[whId];
        int n = wh.count + 1;
        byte[][] keys = new byte[n][];
        Object[] vals = new Object[n];
        extractWhEntries(wh, keys, vals);
        keys[wh.count] = newKey;
        vals[wh.count] = newVal;
        freeWh(whId);
        return buildInternalFromKeys(keys, vals, n);
    }

    private int splitChildWhInParent(int parentTag, int parentId, int slotIdx, int whId,
                                     byte[] newKey, V newVal, int depth) {
        NodeWH wh = whNodes[whId];
        int n = wh.count + 1;
        byte[][] sufs = new byte[n][];
        Object[] vals = new Object[n];
        extractWhEntries(wh, sufs, vals);
        int rem = newKey.length - depth;
        sufs[wh.count] = rem > 0 ? Arrays.copyOfRange(newKey, depth, newKey.length) : EMPTY_BYTES;
        vals[wh.count] = newVal;
        freeWh(whId);

        int[] freq = new int[256];
        int dominantByte = -1;
        for (int i = 0; i < n; i++) {
            int b = sufs[i][0] & 0xFF;
            if (++freq[b] > leafCap) dominantByte = b;
        }

        byte[] pSlab = nodeChunks[parentId >>> CHUNK_SHIFT];
        int pBase = (parentId & CHUNK_WORD_MASK) << 2;
        int pHdr = (int) INT_LE.get(pSlab, pBase);
        int pCount = (pHdr >>> 3) & 0x1FF;
        int pLen = (pHdr >>> 12) & 0xFF;
        boolean pHasTerm = (pHdr & (1 << 20)) != 0;
        int pOffRel = (parentTag == KIND_NODE8R) ? N8R_PREFIX_OFF : PR_PREFIX_OFF;

        long[] pBm = readInternalBitmap(parentTag, pSlab, pBase, pCount);
        byte[] pPfx = pLen > 0 ? Arrays.copyOfRange(pSlab, pBase + pOffRel, pBase + pOffRel + pLen) : EMPTY_BYTES;
        int pChOff = pBase + pOffRel + ceil4(pLen);
        int[] pChildren = new int[pCount];
        for (int i = 0; i < pCount; i++) pChildren[i] = (int) INT_LE.get(pSlab, pChOff + (i << 2));
        int pTermId = pHasTerm ? (int) INT_LE.get(pSlab, pChOff + (pCount << 2)) : -1;

        int lo = rangeStartByte(pBm, slotIdx);
        int hi = rangeEndByte(pBm, slotIdx, pCount);

        if (dominantByte >= 0) {
            int h = dominantByte;
            int childInternal = buildInternalFromKeys(sufs, vals, n);
            if (lo == h && hi == h) {
                byte[] curSlab = nodeChunks[parentId >>> CHUNK_SHIFT];
                int curBase = (parentId & CHUNK_WORD_MASK) << 2;
                INT_LE.set(curSlab, curBase + pOffRel + ceil4(pLen) + (slotIdx << 2), childInternal);
                return makeRef(parentTag, parentId);
            }
            int added = (lo < h ? 1 : 0) + (h < hi ? 1 : 0);
            int newCount = pCount + added;
            long[] newBm = pBm.clone();
            if (lo < h) newBm[h >>> 6] |= (1L << h);
            if (h < hi) {
                int hp1 = h + 1;
                newBm[hp1 >>> 6] |= (1L << hp1);
            }
            int[] newChildren = new int[newCount];
            System.arraycopy(pChildren, 0, newChildren, 0, slotIdx);
            int out = slotIdx;
            if (lo < h) newChildren[out++] = REF_EMPTY;
            newChildren[out++] = childInternal;
            if (h < hi) newChildren[out++] = REF_EMPTY;
            if (slotIdx + 1 < pCount) {
                System.arraycopy(pChildren, slotIdx + 1, newChildren, out, pCount - slotIdx - 1);
            }
            int oldBytes = internalByteSize(parentTag, pLen, pCount, pHasTerm);
            deadInternalBytes += oldBytes;
            liveInternalBytes -= oldBytes;
            return allocInternalNode(newBm, pPfx, newChildren, newCount, pHasTerm, pTermId);
        }

        // Case B: median split of [lo, hi] at boundary mid
        int mid = pickMedianBoundary(freq, lo, hi, n);
        int leftCount = 0, rightCount = 0, leftBytes = 0, rightBytes = 0;
        for (int i = 0; i < n; i++) {
            int b = sufs[i][0] & 0xFF;
            if (b < mid) { leftCount++; leftBytes += sufs[i].length; }
            else { rightCount++; rightBytes += sufs[i].length; }
        }
        int leftWhId = allocWh(Math.min(leafCap, leftCount + 4), leftBytes + 24, false);
        int rightWhId = allocWh(Math.min(leafCap, rightCount + 4), rightBytes + 24, false);
        NodeWH leftWh = whNodes[leftWhId];
        NodeWH rightWh = whNodes[rightWhId];
        for (int i = 0; i < n; i++) {
            byte[] s = sufs[i];
            if ((s[0] & 0xFF) < mid) leftWh.appendEntry(tagOfBytes(s, 0, s.length), s, 0, s.length, vals[i], leafCap);
            else rightWh.appendEntry(tagOfBytes(s, 0, s.length), s, 0, s.length, vals[i], leafCap);
        }

        long[] newBm = pBm.clone();
        newBm[mid >>> 6] |= (1L << mid);
        int newCount = pCount + 1;
        int[] newChildren = new int[newCount];
        System.arraycopy(pChildren, 0, newChildren, 0, slotIdx);
        newChildren[slotIdx] = makeRef(KIND_NODEWH, leftWhId);
        newChildren[slotIdx + 1] = makeRef(KIND_NODEWH, rightWhId);
        if (slotIdx + 1 < pCount) {
            System.arraycopy(pChildren, slotIdx + 1, newChildren, slotIdx + 2, pCount - slotIdx - 1);
        }
        int oldBytes = internalByteSize(parentTag, pLen, pCount, pHasTerm);
        deadInternalBytes += oldBytes;
        liveInternalBytes -= oldBytes;
        return allocInternalNode(newBm, pPfx, newChildren, newCount, pHasTerm, pTermId);
    }

    private int buildInternalFromKeys(byte[][] keys, Object[] vals, int n) {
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
        int[] freq = new int[256];
        int dominantByte = -1;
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
                if (++freq[b] > leafCap) dominantByte = b;
            }
        }

        if (remCount == 0) {
            long[] bm = new long[]{1L, 0L, 0L, 0L};
            return allocInternalNode(bm, prefix, new int[]{REF_EMPTY}, 1, hasTerm, termId);
        }

        if (remCount <= leafCap) {
            int totalBytes = 0;
            for (int i = 0; i < remCount; i++) totalBytes += remKeys[i].length;
            int whId = allocWh(Math.min(leafCap, remCount + 4), totalBytes + 24, false);
            NodeWH wh = whNodes[whId];
            for (int i = 0; i < remCount; i++) {
                byte[] s = remKeys[i];
                wh.appendEntry(tagOfBytes(s, 0, s.length), s, 0, s.length, remVals[i], leafCap);
            }
            long[] bm = new long[]{1L, 0L, 0L, 0L};
            return allocInternalNode(bm, prefix, new int[]{makeRef(KIND_NODEWH, whId)}, 1, hasTerm, termId);
        }

        if (dominantByte >= 0) {
            int h = dominantByte;
            long[] bm = new long[4];
            bm[0] |= 1L;
            bm[h >>> 6] |= (1L << h);
            if (h < 255) {
                int hp1 = h + 1;
                bm[hp1 >>> 6] |= (1L << hp1);
            }
            int cnt = popcount256(bm);
            int[] children = new int[cnt];
            children[routeIdx(bm, h)] = buildInternalFromKeys(remKeys, remVals, remCount);
            return allocInternalNode(bm, prefix, children, cnt, hasTerm, termId);
        }

        int mid = pickMedianBoundary(freq, 0, 255, remCount);
        int lc = 0, rc = 0, lb = 0, rb = 0;
        for (int i = 0; i < remCount; i++) {
            int b = remKeys[i][0] & 0xFF;
            if (b < mid) { lc++; lb += remKeys[i].length; }
            else { rc++; rb += remKeys[i].length; }
        }
        int lWhId = allocWh(Math.min(leafCap, lc + 4), lb + 24, false);
        int rWhId = allocWh(Math.min(leafCap, rc + 4), rb + 24, false);
        NodeWH lWh = whNodes[lWhId];
        NodeWH rWh = whNodes[rWhId];
        for (int i = 0; i < remCount; i++) {
            byte[] s = remKeys[i];
            if ((s[0] & 0xFF) < mid) lWh.appendEntry(tagOfBytes(s, 0, s.length), s, 0, s.length, remVals[i], leafCap);
            else rWh.appendEntry(tagOfBytes(s, 0, s.length), s, 0, s.length, remVals[i], leafCap);
        }
        long[] bm = new long[4];
        bm[0] |= 1L;
        bm[mid >>> 6] |= (1L << mid);
        return allocInternalNode(bm, prefix, new int[]{makeRef(KIND_NODEWH, lWhId), makeRef(KIND_NODEWH, rWhId)}, 2, hasTerm, termId);
    }

    private int pickMedianBoundary(int[] freq, int lo, int hi, int total) {
        int target = total >>> 1;
        int acc = 0;
        int bestMid = -1;
        int bestDiff = Integer.MAX_VALUE;
        for (int b = lo; b < hi; b++) {
            acc += freq[b];
            if (acc > 0 && acc <= leafCap && (total - acc) > 0 && (total - acc) <= leafCap) {
                int diff = Math.abs(acc - target);
                if (diff < bestDiff) {
                    bestDiff = diff;
                    bestMid = b + 1;
                }
            }
        }
        if (bestMid < 0) {
            throw new IllegalStateException("No valid median split boundary for [" + lo + ", " + hi + "], total=" + total);
        }
        return bestMid;
    }

    /* ===================== Range Scan ===================== */

    public void rangeScan(byte[] start, BiConsumer<byte[], V> consumer) {
        rangeScan(start, Integer.MAX_VALUE, consumer);
    }

    public int rangeScan(byte[] start, int limit, BiConsumer<byte[], V> consumer) {
        Objects.requireNonNull(consumer, "consumer");
        if (root == REF_EMPTY || limit <= 0) return 0;
        byte[] bound = (start == null) ? EMPTY_BYTES : start;
        int[] emitted = new int[1];
        byte[][] pathHolder = {new byte[256]};
        rangeScanDfs(root, pathHolder, 0, bound, bound.length > 0, limit, emitted, consumer);
        return emitted[0];
    }

    @SuppressWarnings("unchecked")
    private void rangeScanDfs(int ref, byte[][] pathHolder, int depth, byte[] start,
                              boolean checkBound, int limit, int[] emitted,
                              BiConsumer<byte[], V> consumer) {
        if (ref == REF_EMPTY || emitted[0] >= limit) return;
        int tag = ref >>> TAG_SHIFT;
        int id = ref & ID_MASK;
        if (tag == KIND_NODEWH) {
            NodeWH wh = whNodes[id];
            wh.ensureSorted();
            int count = wh.count;
            int offBase = NodeWH.tagsBytes(wh.cap);
            int aBase = offBase + (wh.cap << 2);
            byte[] buf = wh.buf;
            for (int i = 0; i < count && emitted[0] < limit; i++) {
                int ol = (int) INT_LE.get(buf, offBase + (i << 2));
                int pos = aBase + (ol >>> WH_LEN_BITS);
                int len = ol & WH_LEN_MASK;
                if (checkBound) {
                    int sRem = start.length - depth;
                    if (sRem > 0) {
                        int cmp = Arrays.compareUnsigned(buf, pos, pos + len, start, depth, start.length);
                        if (cmp < 0) continue;
                    }
                }
                byte[] full = new byte[depth + len];
                if (depth > 0) System.arraycopy(pathHolder[0], 0, full, 0, depth);
                if (len > 0) System.arraycopy(buf, pos, full, depth, len);
                consumer.accept(full, (V) wh.vals[i]);
                emitted[0]++;
            }
            return;
        }

        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int hdr = (int) INT_LE.get(slab, base);
        int count = (hdr >>> 3) & 0x1FF;
        int pLen = (hdr >>> 12) & 0xFF;
        boolean hasTerm = (hdr & (1 << 20)) != 0;
        int pOffRel = (tag == KIND_NODE8R) ? N8R_PREFIX_OFF : PR_PREFIX_OFF;

        boolean childCheckBound = checkBound;
        if (pLen > 0) {
            if (depth + pLen > pathHolder[0].length) {
                pathHolder[0] = Arrays.copyOf(pathHolder[0], Math.max(depth + pLen, pathHolder[0].length << 1));
            }
            System.arraycopy(slab, base + pOffRel, pathHolder[0], depth, pLen);
            if (checkBound) {
                int sRem = start.length - depth;
                if (sRem <= 0) {
                    childCheckBound = false;
                } else {
                    int cmpLen = Math.min(pLen, sRem);
                    int cmp = Arrays.compareUnsigned(slab, base + pOffRel, base + pOffRel + cmpLen,
                            start, depth, depth + cmpLen);
                    if (cmp < 0) return;
                    if (cmp > 0 || sRem < pLen) childCheckBound = false;
                }
            }
            depth += pLen;
        }

        int childrenOff = base + pOffRel + ceil4(pLen);
        if (!childCheckBound || start.length <= depth) {
            if (hasTerm && emitted[0] < limit) {
                int termId = (int) INT_LE.get(slab, childrenOff + (count << 2));
                consumer.accept(depth > 0 ? Arrays.copyOf(pathHolder[0], depth) : EMPTY_BYTES, (V) termVals[termId]);
                emitted[0]++;
            }
            for (int i = 0; i < count && emitted[0] < limit; i++) {
                int ch = (int) INT_LE.get(slab, childrenOff + (i << 2));
                if (ch != REF_EMPTY) {
                    rangeScanDfs(ch, pathHolder, depth, start, false, limit, emitted, consumer);
                }
            }
            return;
        }

        int b = start[depth] & 0xFF;
        int startSlot;
        if (tag == KIND_NODE8R) {
            startSlot = routeNode8R((long) LONG_LE.get(slab, base + N8R_BOUNDS_OFF), count, b);
        } else {
            int wordIdx = b >>> 6;
            int bitIdx = b & 63;
            int bmOff = base + PR_BITMAP_OFF;
            long w = (long) LONG_LE.get(slab, bmOff + (wordIdx << 3));
            long mask = (bitIdx == 63) ? -1L : ((1L << (bitIdx + 1)) - 1L);
            startSlot = popcntBefore(slab, bmOff, wordIdx) + Long.bitCount(w & mask) - 1;
        }
        for (int i = startSlot; i < count && emitted[0] < limit; i++) {
            int ch = (int) INT_LE.get(slab, childrenOff + (i << 2));
            if (ch != REF_EMPTY) {
                rangeScanDfs(ch, pathHolder, depth, start, i == startSlot, limit, emitted, consumer);
            }
        }
    }

    /* ===================== Structural validate() & Stats ===================== */

    public Stats validate() {
        int[] counters = new int[5]; // [totalKeys, node8Rs, nodePRs, nodeWHs, emptySlots]
        if (root != REF_EMPTY) {
            validateDfs(root, 0, 255, 0, EMPTY_BYTES, true, counters);
        }
        if (counters[0] != this.size) {
            throw new AssertionError("Total key count mismatch: walked=" + counters[0] + ", size=" + this.size);
        }
        double avgFill = counters[3] > 0 ? (double) counters[0] / counters[3] : 0.0;
        return new Stats(this.size, counters[1], counters[2], counters[3], counters[4],
                avgFill, liveInternalBytes, deadInternalBytes);
    }

    private void validateDfs(int ref, int expectedLo, int expectedHi, int depth,
                             byte[] pathPrefix, boolean isRoot, int[] counters) {
        if (ref == REF_EMPTY) {
            counters[4]++;
            return;
        }
        int tag = ref >>> TAG_SHIFT;
        int id = ref & ID_MASK;
        if (tag == KIND_NODEWH) {
            NodeWH wh = whNodes[id];
            if (wh == null) throw new AssertionError("Null NodeWH at id=" + id);
            if (wh.count <= 0 || wh.count > leafCap) {
                throw new AssertionError("Leaf size out of range [1, " + leafCap + "]: " + wh.count);
            }
            counters[3]++;
            counters[0] += wh.count;
            int offBase = NodeWH.tagsBytes(wh.cap);
            int aBase = offBase + (wh.cap << 2);
            byte[] buf = wh.buf;
            for (int i = 0; i < wh.count; i++) {
                int ol = (int) INT_LE.get(buf, offBase + (i << 2));
                int pos = aBase + (ol >>> WH_LEN_BITS);
                int len = ol & WH_LEN_MASK;
                if (!isRoot) {
                    if (len == 0) throw new AssertionError("Non-root NodeWH has empty suffix at depth=" + depth);
                    int b = buf[pos] & 0xFF;
                    if (b < expectedLo || b > expectedHi) {
                        throw new AssertionError("Key byte " + b + " outside [" + expectedLo + ", " + expectedHi + "]");
                    }
                }
            }
            return;
        }
        if (tag != KIND_NODE8R && tag != KIND_NODEPR) {
            throw new AssertionError("Unknown node tag: " + tag);
        }
        if (id == 0) throw new AssertionError("Internal node allocated at reserved offset 0");

        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int hdr = (int) INT_LE.get(slab, base);
        int hdrKind = hdr & 0x7;
        int count = (hdr >>> 3) & 0x1FF;
        int pLen = (hdr >>> 12) & 0xFF;
        boolean hasTerm = (hdr & (1 << 20)) != 0;
        if (hdrKind != tag) throw new AssertionError("Header kind mismatch: " + hdrKind + " vs " + tag);

        int pOffRel = (tag == KIND_NODE8R) ? N8R_PREFIX_OFF : PR_PREFIX_OFF;
        long[] bm;
        if (tag == KIND_NODE8R) {
            if (count < 1 || count > 8) throw new AssertionError("Node8R count out of [1,8]: " + count);
            long bounds = (long) LONG_LE.get(slab, base + N8R_BOUNDS_OFF);
            int prev = 0;
            for (int i = 0; i < count - 1; i++) {
                int b = (int) ((bounds >>> (i << 3)) & 0xFFL);
                if (b <= prev) throw new AssertionError("Node8R boundaries not strictly increasing: " + prev + ", " + b);
                prev = b;
            }
            bm = readInternalBitmap(KIND_NODE8R, slab, base, count);
            counters[1]++;
        } else {
            if (count < 9 || count > 256) throw new AssertionError("NodePR count out of [9,256]: " + count);
            bm = readBitmap(slab, base + PR_BITMAP_OFF);
            if ((bm[0] & 1L) == 0L) throw new AssertionError("NodePR bit 0 is not set!");
            int pop = popcount256(bm);
            if (count != pop) throw new AssertionError("NodePR count=" + count + " != popcount=" + pop);
            counters[2]++;
        }

        if (!isRoot) {
            if (expectedLo != expectedHi) {
                throw new AssertionError("Non-root internal node range not width-1: [" + expectedLo + ", " + expectedHi + "]");
            }
            if (pLen < 1) throw new AssertionError("Non-root internal node has prefixLen=0!");
            int p0 = slab[base + pOffRel] & 0xFF;
            if (p0 != expectedLo) {
                throw new AssertionError("Non-root internal node prefix[0]=" + p0 + " != expectedLo=" + expectedLo);
            }
        }

        byte[] nextPrefix = new byte[depth + pLen];
        if (depth > 0) System.arraycopy(pathPrefix, 0, nextPrefix, 0, depth);
        if (pLen > 0) System.arraycopy(slab, base + pOffRel, nextPrefix, depth, pLen);
        int dOut = depth + pLen;
        if (hasTerm) counters[0]++;

        int childrenOff = base + pOffRel + ceil4(pLen);
        int slot = 0;
        int prevBit = -1;
        for (int wi = 0; wi < 4; wi++) {
            long bits = bm[wi];
            while (bits != 0L) {
                int b = (wi << 6) | Long.numberOfTrailingZeros(bits);
                if (prevBit >= 0) {
                    int ch = (int) INT_LE.get(slab, childrenOff + ((slot - 1) << 2));
                    validateDfs(ch, prevBit, b - 1, dOut, nextPrefix, false, counters);
                }
                prevBit = b;
                slot++;
                bits &= bits - 1L;
            }
        }
        int lastCh = (int) INT_LE.get(slab, childrenOff + ((count - 1) << 2));
        validateDfs(lastCh, prevBit, 255, dOut, nextPrefix, false, counters);
    }

    /* ===================== Arena & Bitmap Helpers ===================== */

    private static int ceil4(int n) { return (n + 3) & ~3; }

    private static int internalByteSize(int tag, int prefixLen, int count, boolean hasTerminal) {
        int baseHdr = (tag == KIND_NODE8R) ? N8R_PREFIX_OFF : PR_PREFIX_OFF;
        return baseHdr + ceil4(prefixLen) + (count << 2) + (hasTerminal ? 4 : 0);
    }

    private int allocInternalNode(long[] bm, byte[] prefix, int[] children, int count,
                                  boolean hasTerminal, int termValId) {
        int tag = (count <= 8) ? KIND_NODE8R : KIND_NODEPR;
        int pLen = prefix.length;
        int totalBytes = internalByteSize(tag, pLen, count, hasTerminal);
        int words = totalBytes >>> 2;
        if (nodeChunks == null) {
            nodeChunks = new byte[8][];
            nodeChunks[0] = new byte[CHUNK_BYTES];
            chunkIdx = 0;
            wordPos = 1; // Reserve word 0
        }
        if (wordPos + words > CHUNK_WORDS) {
            chunkIdx++;
            if (chunkIdx >= nodeChunks.length) {
                nodeChunks = Arrays.copyOf(nodeChunks, nodeChunks.length << 1);
            }
            nodeChunks[chunkIdx] = new byte[CHUNK_BYTES];
            wordPos = 0;
        }
        int wordOff = wordPos;
        wordPos += words;
        byte[] slab = nodeChunks[chunkIdx];
        int base = wordOff << 2;

        int hdr = tag | (count << 3) | (pLen << 12) | (hasTerminal ? (1 << 20) : 0);
        INT_LE.set(slab, base, hdr);

        int pOffRel;
        if (tag == KIND_NODE8R) {
            long bounds = packBoundsFromBitmap(bm);
            LONG_LE.set(slab, base + N8R_BOUNDS_OFF, bounds);
            pOffRel = N8R_PREFIX_OFF;
        } else {
            LONG_LE.set(slab, base + PR_BITMAP_OFF, bm[0]);
            LONG_LE.set(slab, base + PR_BITMAP_OFF + 8, bm[1]);
            LONG_LE.set(slab, base + PR_BITMAP_OFF + 16, bm[2]);
            LONG_LE.set(slab, base + PR_BITMAP_OFF + 24, bm[3]);
            pOffRel = PR_PREFIX_OFF;
        }

        if (pLen > 0) System.arraycopy(prefix, 0, slab, base + pOffRel, pLen);
        int chOff = base + pOffRel + ceil4(pLen);
        for (int i = 0; i < count; i++) {
            INT_LE.set(slab, chOff + (i << 2), children[i]);
        }
        if (hasTerminal) {
            INT_LE.set(slab, chOff + (count << 2), termValId);
        }
        liveInternalBytes += totalBytes;
        return makeRef(tag, (chunkIdx << CHUNK_SHIFT) | wordOff);
    }

    /** Packs set bits strictly > 0 from {@code bm} into little-endian byte lanes 0..6 of a long. */
    private static long packBoundsFromBitmap(long[] bm) {
        long packed = 0L;
        int lane = 0;
        for (int wi = 0; wi < 4; wi++) {
            long bits = (wi == 0) ? (bm[0] & ~1L) : bm[wi];
            while (bits != 0L) {
                int b = (wi << 6) | Long.numberOfTrailingZeros(bits);
                packed |= ((long) b) << (lane << 3);
                lane++;
                bits &= bits - 1L;
            }
        }
        return packed;
    }

    private static long[] readInternalBitmap(int tag, byte[] slab, int base, int count) {
        if (tag == KIND_NODEPR) {
            return readBitmap(slab, base + PR_BITMAP_OFF);
        }
        long[] bm = new long[4];
        bm[0] = 1L;
        long bounds = (long) LONG_LE.get(slab, base + N8R_BOUNDS_OFF);
        for (int i = 0; i < count - 1; i++) {
            int b = (int) ((bounds >>> (i << 3)) & 0xFFL);
            bm[b >>> 6] |= (1L << b);
        }
        return bm;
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

    private static int popcount256(long[] bm) {
        return Long.bitCount(bm[0]) + Long.bitCount(bm[1]) + Long.bitCount(bm[2]) + Long.bitCount(bm[3]);
    }

    private static int routeIdx(long[] bm, int b) {
        int wi = b >>> 6;
        int bi = b & 63;
        int before = 0;
        for (int i = 0; i < wi; i++) before += Long.bitCount(bm[i]);
        long mask = (bi == 63) ? -1L : ((1L << (bi + 1)) - 1L);
        return before + Long.bitCount(bm[wi] & mask) - 1;
    }

    private static int rangeStartByte(long[] bm, int slotIdx) {
        int rem = slotIdx;
        for (int wi = 0; wi < 4; wi++) {
            long bits = bm[wi];
            int c = Long.bitCount(bits);
            if (rem < c) {
                while (rem-- > 0) bits &= bits - 1L;
                return (wi << 6) | Long.numberOfTrailingZeros(bits);
            }
            rem -= c;
        }
        throw new IllegalStateException("slotIdx out of range: " + slotIdx);
    }

    private static int rangeEndByte(long[] bm, int slotIdx, int count) {
        return (slotIdx + 1 == count) ? 255 : (rangeStartByte(bm, slotIdx + 1) - 1);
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
        if (freeWhCount > 0) {
            id = freeWhNodes[--freeWhCount];
        } else {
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

    private static int makeRef(int kind, int id) {
        return (kind << TAG_SHIFT) | id;
    }
}

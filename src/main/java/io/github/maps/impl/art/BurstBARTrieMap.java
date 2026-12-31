package io.github.maps.impl.art;

import jdk.incubator.vector.ByteVector;
import jdk.incubator.vector.VectorSpecies;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.util.Arrays;
import java.util.Objects;
import java.util.function.BiConsumer;

/**
 * **BurstBARTrie ({@code BurstBARTrieMap<V>})** — True hybrid combining **exact-byte PopART**
 * ({@code Node8} SWAR + {@code NodeP} 256-bit {@code POPCNT}) on top with **B-ARTrie virtual
 * Wormhole subtrees** ({@code NodePR} + {@code NodeWH} leaves) at the bottom:
 *
 * <ul>
 *   <li><b>Upper layers ({@code KIND_NODE8}, {@code KIND_NODEP})</b>: exact-byte radix nodes
 *       consuming {@code prefixLen + 1} bytes per hop ({@code Node8}: 1..8 keys in 1 {@code long}
 *       SWAR; {@code NodeP}: 9..256 keys in a 256-bit bitmap + {@code POPCNT}). Fast O(1) miss
 *       rejection and zero range-bitmap overhead on hot upper levels.</li>
 *   <li><b>Bottom virtual Wormhole ({@code KIND_NODEPR} + {@code KIND_NODEWH})</b>: when a
 *       {@code NodeWH} leaf overflows {@code B = 64}, instead of exploding immediately into
 *       16–56 tiny leaves, it splits into a {@code NodePR} range-bitmap virtual Wormhole that
 *       grows via 2-way median splits (~68% dynamic leaf fill).</li>
 *   <li><b>Virtual-Wormhole Burst ({@code NodePR -> Node8 / NodeP})</b>: once a {@code NodePR}
 *       reaches {@code burstThreshold} child ranges (default {@code 16}, ~650 keys), it bursts
 *       locally into an exact-byte {@code Node8} or {@code NodeP}, stripping the branch byte from
 *       all suffixes so child {@code NodeWH} leaves start well-filled and upper lookups become
 *       pure exact-byte PopART.</li>
 * </ul>
 */
public final class BurstBARTrieMap<V> {

    public static final int DEFAULT_LEAF_CAP = 64;
    public static final int DEFAULT_BURST_THRESHOLD = 12;
    public static final int DEFAULT_MIN_CHILD_FILL = 32;

    private static final VarHandle INT_LE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private static final long SWAR_ONES = 0x0101_0101_0101_0101L;
    private static final long SWAR_HIGH = 0x8080_8080_8080_8080L;
    private static final VectorSpecies<Byte> BYTE_256 = ByteVector.SPECIES_256;

    // 32-bit NodeRef encoding: [3-bit tag | 29-bit id]; REF_EMPTY == 0
    private static final int TAG_SHIFT = 29;
    private static final int ID_MASK = (1 << TAG_SHIFT) - 1;

    static final int REF_EMPTY   = 0;
    static final int KIND_NODE8  = 1; // exact-byte SWAR (1..8 children, consumes branch byte)
    static final int KIND_NODEP  = 2; // exact-byte 256-bit POPCNT (9..256 children, consumes branch byte)
    static final int KIND_NODEPR = 3; // virtual Wormhole range-bitmap (1..256 ranges, does NOT consume branch byte)
    static final int KIND_NODEWH = 4; // flat unsorted SWAR leaf bucket

    // Shared 4-byte-aligned internal node bump arena (64 KiB chunks = 16384 words/chunk)
    private static final int CHUNK_SHIFT = 14;
    private static final int CHUNK_WORDS = 1 << CHUNK_SHIFT;
    private static final int CHUNK_WORD_MASK = CHUNK_WORDS - 1;
    private static final int CHUNK_BYTES = CHUNK_WORDS << 2;

    // Layouts:
    // KIND_NODE8 : [0..3] hdr | [4..11] long keys (sorted bytes 0..count-1)         | [12..] ceil4(pLen) | count*4B children | opt 4B termId
    // KIND_NODEP : [0..3] hdr | [4..7] pcnt (4x8b prefix popcounts) | [8..39] bm    | [40..] ceil4(pLen) | count*4B children | opt 4B termId
    // KIND_NODEPR: [0..3] hdr | [4..7] pcnt (4x8b prefix popcounts) | [8..39] bm    | [40..] ceil4(pLen) | count*4B children | opt 4B termId
    private static final int N8_KEYS_OFF   = 4;
    private static final int N8_PREFIX_OFF = 12;
    private static final int BM_PCNT_OFF   = 4;
    private static final int BM_OFF        = 8;
    private static final int BM_PREFIX_OFF = 40;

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

        static int tagsSpan(int cap) { return (cap + 7) & ~7; }
        static int tagsBytes(int cap) { return tagsSpan(cap) << 1; } // dual-tag: tags1[span] + tags2[span]
        static int arenaBase(int cap) { return tagsBytes(cap) + (cap << 2); }
        boolean isSorted() { return (meta & WH_FLAG_SORTED) != 0; }
        void setSorted(boolean s) { if (s) meta |= WH_FLAG_SORTED; else meta &= ~WH_FLAG_SORTED; }

        void appendEntry(int dualTag, byte[] src, int off, int len, Object value, int maxCap) {
            ensureSpace(count + 1, len, maxCap);
            int slot = count;
            int span = tagsSpan(cap);
            int offBase = span << 1;
            int aBase = offBase + (cap << 2);
            int dstOff = arenaPos;
            if (len > 0) {
                System.arraycopy(src, off, buf, aBase + dstOff, len);
                arenaPos = dstOff + len;
            }
            buf[slot] = (byte) dualTag;
            buf[span + slot] = (byte) (dualTag >>> 8);
            INT_LE.set(buf, offBase + (slot << 2), (dstOff << WH_LEN_BITS) | len);
            vals[slot] = value;
            count = slot + 1;
            setSorted(false);
        }

        void ensureSpace(int needSlots, int needBytes, int maxCap) {
            int curCap = cap;
            int curSpan = tagsSpan(curCap);
            int curOffBase = curSpan << 1;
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
            int newSpan = tagsSpan(newCap);
            int newOffBase = newSpan << 1;
            int newABase = newOffBase + (newCap << 2);
            byte[] nb = new byte[newABase + newArenaCap];
            System.arraycopy(buf, 0, nb, 0, count);
            System.arraycopy(buf, curSpan, nb, newSpan, count);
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
            int span = tagsSpan(cap);
            int offBase = span << 1;
            int aBase = offBase + (cap << 2);
            byte[] b = this.buf;
            Object[] v = this.vals;
            for (int i = 1; i < n; i++) {
                byte tag1I = b[i];
                byte tag2I = b[span + i];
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
                    b[span + j + 1] = b[span + j];
                    INT_LE.set(b, offBase + ((j + 1) << 2), olJ);
                    v[j + 1] = v[j];
                    j--;
                }
                b[j + 1] = tag1I;
                b[span + j + 1] = tag2I;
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
            int nodePRCount,
            int nodeWHCount,
            int burstCount,
            double avgLeafFill,
            long liveInternalBytes,
            long deadInternalBytes
    ) {}

    private final int leafCap;
    private final int burstThreshold;
    private final int minChildFill;
    private int root = REF_EMPTY;
    private int size;
    private int burstCount;

    // Shared 4-byte-aligned internal node bump arena (Node8 + NodeP + NodePR)
    private byte[][] nodeChunks;
    private int chunkIdx;
    private int wordPos;
    private long liveInternalBytes;
    private long deadInternalBytes;

    // Terminal values referenced by 4B int id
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
        this(DEFAULT_LEAF_CAP, DEFAULT_BURST_THRESHOLD, DEFAULT_MIN_CHILD_FILL);
    }

    public BurstBARTrieMap(int leafCap) {
        this(leafCap, DEFAULT_BURST_THRESHOLD, Math.max(1, leafCap >>> 1));
    }

    public BurstBARTrieMap(int leafCap, int burstThreshold) {
        this(leafCap, burstThreshold, Math.max(1, leafCap >>> 1));
    }

    public BurstBARTrieMap(int leafCap, int burstThreshold, int minChildFill) {
        if (leafCap < 2 || leafCap > 256) {
            throw new IllegalArgumentException("leafCap must be in [2, 256]: " + leafCap);
        }
        if (burstThreshold < 2 || burstThreshold > 256) {
            throw new IllegalArgumentException("burstThreshold must be in [2, 256]: " + burstThreshold);
        }
        if (minChildFill < 0 || minChildFill > leafCap) {
            throw new IllegalArgumentException("minChildFill must be in [0, leafCap]: " + minChildFill);
        }
        this.leafCap = leafCap;
        this.burstThreshold = burstThreshold;
        this.minChildFill = minChildFill;
    }

    public int size() { return size; }
    public boolean isEmpty() { return size == 0; }
    public int leafCap() { return leafCap; }
    public int burstThreshold() { return burstThreshold; }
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
            int pLen = (hdr >>> 12) & 0xFF;
            if (tag == KIND_NODE8) {
                if (pLen > 0) {
                    if (depth + pLen > keyLen) return null;
                    if (!Arrays.equals(slab, base + N8_PREFIX_OFF, base + N8_PREFIX_OFF + pLen,
                            key, keyOff + depth, keyOff + depth + pLen)) return null;
                    depth += pLen;
                }
                int count = (hdr >>> 3) & 0x1FF;
                int chOff = base + N8_PREFIX_OFF + ceil4(pLen);
                if (depth == keyLen) {
                    if ((hdr & (1 << 20)) == 0) return null;
                    return (V) termVals[(int) INT_LE.get(slab, chOff + (count << 2))];
                }
                int idx = findKeyInNode8((long) LONG_LE.get(slab, base + N8_KEYS_OFF), count, key[keyOff + depth] & 0xFF);
                if (idx < 0) return null;
                depth++;
                ref = (int) INT_LE.get(slab, chOff + (idx << 2));
            } else if (tag == KIND_NODEP) {
                if (pLen > 0) {
                    if (depth + pLen > keyLen) return null;
                    if (!Arrays.equals(slab, base + BM_PREFIX_OFF, base + BM_PREFIX_OFF + pLen,
                            key, keyOff + depth, keyOff + depth + pLen)) return null;
                    depth += pLen;
                }
                int chOff = base + BM_PREFIX_OFF + ceil4(pLen);
                if (depth == keyLen) {
                    if ((hdr & (1 << 20)) == 0) return null;
                    int count = (hdr >>> 3) & 0x1FF;
                    return (V) termVals[(int) INT_LE.get(slab, chOff + (count << 2))];
                }
                int b = key[keyOff + depth] & 0xFF;
                int wordIdx = b >>> 6;
                int bmOff = base + BM_OFF;
                long w = (long) LONG_LE.get(slab, bmOff + (wordIdx << 3));
                long bit = 1L << b;
                if ((w & bit) == 0L) return null;
                int pcnt = (int) INT_LE.get(slab, base + BM_PCNT_OFF);
                int idx = ((pcnt >>> (wordIdx << 3)) & 0xFF) + Long.bitCount(w & (bit - 1L));
                depth++;
                ref = (int) INT_LE.get(slab, chOff + (idx << 2));
            } else { // KIND_NODEPR (virtual Wormhole: does NOT consume branch byte)
                if (pLen > 0) {
                    if (depth + pLen > keyLen) return null;
                    if (!Arrays.equals(slab, base + BM_PREFIX_OFF, base + BM_PREFIX_OFF + pLen,
                            key, keyOff + depth, keyOff + depth + pLen)) return null;
                    depth += pLen;
                }
                int chOff = base + BM_PREFIX_OFF + ceil4(pLen);
                if (depth == keyLen) {
                    if ((hdr & (1 << 20)) == 0) return null;
                    int count = (hdr >>> 3) & 0x1FF;
                    return (V) termVals[(int) INT_LE.get(slab, chOff + (count << 2))];
                }
                int b = key[keyOff + depth] & 0xFF;
                int wordIdx = b >>> 6;
                int bitIdx = b & 63;
                int bmOff = base + BM_OFF;
                long w = (long) LONG_LE.get(slab, bmOff + (wordIdx << 3));
                long mask = (bitIdx == 63) ? -1L : ((1L << (bitIdx + 1)) - 1L);
                int idx = ((((int) INT_LE.get(slab, base + BM_PCNT_OFF)) >>> (wordIdx << 3)) & 0xFF) + Long.bitCount(w & mask) - 1;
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
            if (tag == KIND_NODE8) {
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
                    if ((hdr & (1 << 20)) == 0) return null;
                    return (V) termVals[(int) INT_LE.get(slab, chOff + (count << 2))];
                }
                int idx = findKeyInNode8((long) LONG_LE.get(slab, base + N8_KEYS_OFF), count, key.charAt(depth));
                if (idx < 0) return null;
                depth++;
                ref = (int) INT_LE.get(slab, chOff + (idx << 2));
            } else if (tag == KIND_NODEP) {
                if (pLen > 0) {
                    if (depth + pLen > slen) return null;
                    int pOff = base + BM_PREFIX_OFF;
                    for (int i = 0; i < pLen; i++) {
                        if ((slab[pOff + i] & 0xFF) != key.charAt(depth + i)) return null;
                    }
                    depth += pLen;
                }
                int chOff = base + BM_PREFIX_OFF + ceil4(pLen);
                if (depth == slen) {
                    if ((hdr & (1 << 20)) == 0) return null;
                    int count = (hdr >>> 3) & 0x1FF;
                    return (V) termVals[(int) INT_LE.get(slab, chOff + (count << 2))];
                }
                int b = key.charAt(depth);
                int wordIdx = b >>> 6;
                int bmOff = base + BM_OFF;
                long w = (long) LONG_LE.get(slab, bmOff + (wordIdx << 3));
                long bit = 1L << b;
                if ((w & bit) == 0L) return null;
                int pcnt = (int) INT_LE.get(slab, base + BM_PCNT_OFF);
                int idx = ((pcnt >>> (wordIdx << 3)) & 0xFF) + Long.bitCount(w & (bit - 1L));
                depth++;
                ref = (int) INT_LE.get(slab, chOff + (idx << 2));
            } else { // KIND_NODEPR
                if (pLen > 0) {
                    if (depth + pLen > slen) return null;
                    int pOff = base + BM_PREFIX_OFF;
                    for (int i = 0; i < pLen; i++) {
                        if ((slab[pOff + i] & 0xFF) != key.charAt(depth + i)) return null;
                    }
                    depth += pLen;
                }
                int chOff = base + BM_PREFIX_OFF + ceil4(pLen);
                if (depth == slen) {
                    if ((hdr & (1 << 20)) == 0) return null;
                    int count = (hdr >>> 3) & 0x1FF;
                    return (V) termVals[(int) INT_LE.get(slab, chOff + (count << 2))];
                }
                int b = key.charAt(depth);
                int wordIdx = b >>> 6;
                int bitIdx = b & 63;
                int bmOff = base + BM_OFF;
                long w = (long) LONG_LE.get(slab, bmOff + (wordIdx << 3));
                long mask = (bitIdx == 63) ? -1L : ((1L << (bitIdx + 1)) - 1L);
                int idx = ((((int) INT_LE.get(slab, base + BM_PCNT_OFF)) >>> (wordIdx << 3)) & 0xFF) + Long.bitCount(w & mask) - 1;
                ref = (int) INT_LE.get(slab, chOff + (idx << 2));
            }
        }
        return null;
    }

    /** Exact-byte 8-lane SWAR lookup in {@code Node8} (returns index in {@code 0..count-1} or {@code -1}). */
    private static int findKeyInNode8(long keys, int count, int b) {
        long diff = keys ^ ((b & 0xFFL) * SWAR_ONES);
        long eq = (diff - SWAR_ONES) & ~diff & SWAR_HIGH;
        if (eq == 0L) return -1;
        int idx = Long.numberOfTrailingZeros(eq) >>> 3;
        return idx < count ? idx : -1;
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

    /* ===================== Put / Prefix Split / Virtual-Wormhole Burst ===================== */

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
            int kt = tagOfBytes(key, depth, rem);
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
            // Standalone NodeWH overflow (root or exact child of Node8/NodeP) -> becomes a virtual Wormhole (NodePR)
            return splitStandaloneWh(id, key, value, depth);
        }

        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int hdr = (int) INT_LE.get(slab, base);
        int count = (hdr >>> 3) & 0x1FF;
        int pLen = (hdr >>> 12) & 0xFF;
        boolean hasTerm = (hdr & (1 << 20)) != 0;
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : BM_PREFIX_OFF;

        // 1. Check prefix mismatch
        if (pLen > 0) {
            int max = Math.min(pLen, key.length - depth);
            int c = 0;
            int pOff = base + pOffRel;
            while (c < max && slab[pOff + c] == key[depth + c]) c++;
            if (c < pLen) {
                if (tag == KIND_NODEPR) {
                    return splitNodePRPrefix(id, c, key, value, depth);
                }
                return splitArtPrefix(tag, id, c, key, value, depth);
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
            return addTerminalToNode(tag, id, value);
        }

        int b = key[depth] & 0xFF;

        // 3. Exact-byte ART node (Node8 or NodeP): consumes branch byte b!
        if (tag == KIND_NODE8 || tag == KIND_NODEP) {
            int idx;
            if (tag == KIND_NODE8) {
                idx = findKeyInNode8((long) LONG_LE.get(slab, base + N8_KEYS_OFF), count, b);
            } else {
                int wi = b >>> 6;
                int bmOff = base + BM_OFF;
                long w = (long) LONG_LE.get(slab, bmOff + (wi << 3));
                long bit = 1L << b;
                idx = ((w & bit) == 0L) ? -1 : (((((int) INT_LE.get(slab, base + BM_PCNT_OFF)) >>> (wi << 3)) & 0xFF) + Long.bitCount(w & (bit - 1L)));
            }
            if (idx < 0) {
                // Missing exact child b -> allocate single-entry NodeWH (suffix starts at depth + 1) and insert into Node8/NodeP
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

        // 4. Virtual Wormhole NodePR: inclusive-rank routing (does NOT consume branch byte!)
        int wordIdx = b >>> 6;
        int bitIdx = b & 63;
        int bmOff = base + BM_OFF;
        long w = (long) LONG_LE.get(slab, bmOff + (wordIdx << 3));
        long mask = (bitIdx == 63) ? -1L : ((1L << (bitIdx + 1)) - 1L);
        int idx = ((((int) INT_LE.get(slab, base + BM_PCNT_OFF)) >>> (wordIdx << 3)) & 0xFF) + Long.bitCount(w & mask) - 1;
        int childRef = (int) INT_LE.get(slab, childrenOff + (idx << 2));

        if (childRef == REF_EMPTY) {
            int rem = key.length - depth;
            int whId = allocWh(4, Math.max(16, rem + 12), false);
            whNodes[whId].appendEntry(tagOfBytes(key, depth, rem), key, depth, rem, value, leafCap);
            INT_LE.set(slab, childrenOff + (idx << 2), makeRef(KIND_NODEWH, whId));
            return ref;
        }

        if ((childRef >>> TAG_SHIFT) == KIND_NODEWH) {
            int whId = childRef & ID_MASK;
            NodeWH wh = whNodes[whId];
            int rem = key.length - depth;
            int kt = tagOfBytes(key, depth, rem);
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
            return splitChildWhInNodePR(id, idx, whId, key, value, depth);
        }

        // Width-1 internal child inside NodePR -> recurse (depth unchanged; child prefix[0] == lo)
        int nextChild = insert(childRef, key, value, depth);
        if (nextChild != childRef) {
            byte[] curSlab = nodeChunks[id >>> CHUNK_SHIFT];
            int curBase = (id & CHUNK_WORD_MASK) << 2;
            INT_LE.set(curSlab, curBase + BM_PREFIX_OFF + ceil4(pLen) + (idx << 2), nextChild);
        }
        return ref;
    }

    /** Exact-byte ART prefix split (creates a 2-child Node8 parent with topPrefix, or 1-child + terminal). */
    private int splitArtPrefix(int oldTag, int oldId, int c, byte[] key, V value, int depth) {
        byte[] oldSlab = nodeChunks[oldId >>> CHUNK_SHIFT];
        int oldBase = (oldId & CHUNK_WORD_MASK) << 2;
        int oldHdr = (int) INT_LE.get(oldSlab, oldBase);
        int oldCount = (oldHdr >>> 3) & 0x1FF;
        int oldPLen = (oldHdr >>> 12) & 0xFF;
        boolean oldHasTerm = (oldHdr & (1 << 20)) != 0;
        int oldPOffRel = (oldTag == KIND_NODE8) ? N8_PREFIX_OFF : BM_PREFIX_OFF;

        byte[] topPrefix = c > 0 ? Arrays.copyOfRange(oldSlab, oldBase + oldPOffRel, oldBase + oldPOffRel + c) : EMPTY_BYTES;
        int oldByte = oldSlab[oldBase + oldPOffRel + c] & 0xFF;
        // Branch byte oldByte is consumed by the new exact Node8 parent -> trim c + 1 bytes from old!
        byte[] remOldPrefix = (c + 1 < oldPLen)
                ? Arrays.copyOfRange(oldSlab, oldBase + oldPOffRel + c + 1, oldBase + oldPOffRel + oldPLen)
                : EMPTY_BYTES;

        int trimmedOldRef = reallocateWithPrefix(oldTag, oldId, oldCount, oldPLen, oldHasTerm, remOldPrefix);

        if (depth + c == key.length) {
            int termId = allocTermVal(value);
            return allocNode8(new int[]{oldByte}, topPrefix, new int[]{trimmedOldRef}, 1, true, termId);
        }
        int newByte = key[depth + c] & 0xFF;
        int remNew = key.length - (depth + c + 1);
        int whId = allocWh(4, Math.max(16, remNew + 12), false);
        whNodes[whId].appendEntry(tagOfBytes(key, depth + c + 1, remNew), key, depth + c + 1, remNew, value, leafCap);
        int newWhRef = makeRef(KIND_NODEWH, whId);
        if (oldByte < newByte) {
            return allocNode8(new int[]{oldByte, newByte}, topPrefix, new int[]{trimmedOldRef, newWhRef}, 2, false, -1);
        } else {
            return allocNode8(new int[]{newByte, oldByte}, topPrefix, new int[]{newWhRef, trimmedOldRef}, 2, false, -1);
        }
    }

    /**
     * Prefix split of a {@code NodePR} at mismatch index {@code c} ({@code 0 <= c < pLen}).
     * Preserves B-ARTrie's width-1 invariant when the parent might be a {@code NodePR}
     * (if {@code c >= 1}, {@code topPrefix[0] == oldPrefix[0]} is preserved!).
     */
    private int splitNodePRPrefix(int oldId, int c, byte[] key, V value, int depth) {
        byte[] oldSlab = nodeChunks[oldId >>> CHUNK_SHIFT];
        int oldBase = (oldId & CHUNK_WORD_MASK) << 2;
        int oldHdr = (int) INT_LE.get(oldSlab, oldBase);
        int oldCount = (oldHdr >>> 3) & 0x1FF;
        int oldPLen = (oldHdr >>> 12) & 0xFF;
        boolean oldHasTerm = (oldHdr & (1 << 20)) != 0;

        byte[] topPrefix = c > 0 ? Arrays.copyOfRange(oldSlab, oldBase + BM_PREFIX_OFF, oldBase + BM_PREFIX_OFF + c) : EMPTY_BYTES;
        byte[] remOldPrefix = Arrays.copyOfRange(oldSlab, oldBase + BM_PREFIX_OFF + c, oldBase + BM_PREFIX_OFF + oldPLen);
        int oldByte = remOldPrefix[0] & 0xFF;

        long[] oldBm = readBitmap(oldSlab, oldBase + BM_OFF);
        int oldChOff = oldBase + BM_PREFIX_OFF + ceil4(oldPLen);
        int[] oldChildren = new int[oldCount];
        for (int i = 0; i < oldCount; i++) oldChildren[i] = (int) INT_LE.get(oldSlab, oldChOff + (i << 2));
        int oldTermId = oldHasTerm ? (int) INT_LE.get(oldSlab, oldChOff + (oldCount << 2)) : -1;

        int oldSize = bmNodeByteSize(oldPLen, oldCount, oldHasTerm);
        deadInternalBytes += oldSize;
        liveInternalBytes -= oldSize;
        int trimmedOldRef = allocNodePR(oldBm, remOldPrefix, oldChildren, oldCount, oldHasTerm, oldTermId);

        long[] pBm = new long[4];
        pBm[0] |= 1L;
        pBm[oldByte >>> 6] |= (1L << oldByte);
        if (oldByte < 255) {
            int nextB = oldByte + 1;
            pBm[nextB >>> 6] |= (1L << nextB);
        }
        int pCount = popcount256(pBm);
        int[] pChildren = new int[pCount];
        pChildren[routeIdx(pBm, oldByte)] = trimmedOldRef;

        if (depth + c == key.length) {
            int termId = allocTermVal(value);
            return allocNodePR(pBm, topPrefix, pChildren, pCount, true, termId);
        }
        int newByte = key[depth + c] & 0xFF;
        int newSlot = routeIdx(pBm, newByte);
        int remNew = key.length - (depth + c);
        int whId = allocWh(4, Math.max(16, remNew + 12), false);
        whNodes[whId].appendEntry(tagOfBytes(key, depth + c, remNew), key, depth + c, remNew, value, leafCap);
        pChildren[newSlot] = makeRef(KIND_NODEWH, whId);
        return allocNodePR(pBm, topPrefix, pChildren, pCount, false, -1);
    }

    private int addChildToArtNode(int tag, int oldId, int newByte, int newChildRef) {
        byte[] oldSlab = nodeChunks[oldId >>> CHUNK_SHIFT];
        int oldBase = (oldId & CHUNK_WORD_MASK) << 2;
        int oldHdr = (int) INT_LE.get(oldSlab, oldBase);
        int count = (oldHdr >>> 3) & 0x1FF;
        int pLen = (oldHdr >>> 12) & 0xFF;
        boolean hasTerm = (oldHdr & (1 << 20)) != 0;
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : BM_PREFIX_OFF;
        byte[] pfx = pLen > 0 ? Arrays.copyOfRange(oldSlab, oldBase + pOffRel, oldBase + pOffRel + pLen) : EMPTY_BYTES;
        int chOff = oldBase + pOffRel + ceil4(pLen);
        int termId = hasTerm ? (int) INT_LE.get(oldSlab, chOff + (count << 2)) : -1;

        int oldSize = (tag == KIND_NODE8) ? n8ByteSize(pLen, count, hasTerm) : bmNodeByteSize(pLen, count, hasTerm);
        deadInternalBytes += oldSize;
        liveInternalBytes -= oldSize;

        if (tag == KIND_NODE8) {
            long oldKeys = (long) LONG_LE.get(oldSlab, oldBase + N8_KEYS_OFF);
            if (count < 8) {
                int[] ks = new int[count + 1];
                int[] chs = new int[count + 1];
                int out = 0;
                boolean inserted = false;
                for (int i = 0; i < count; i++) {
                    int kb = (int) ((oldKeys >>> (i << 3)) & 0xFFL);
                    if (!inserted && newByte < kb) {
                        ks[out] = newByte;
                        chs[out] = newChildRef;
                        out++;
                        inserted = true;
                    }
                    ks[out] = kb;
                    chs[out] = (int) INT_LE.get(oldSlab, chOff + (i << 2));
                    out++;
                }
                if (!inserted) {
                    ks[out] = newByte;
                    chs[out] = newChildRef;
                }
                return allocNode8(ks, pfx, chs, count + 1, hasTerm, termId);
            }
            // Promote Node8 (count == 8) -> NodeP (count == 9)!
            long[] bm = new long[4];
            int[] chs = new int[9];
            int out = 0;
            boolean inserted = false;
            for (int i = 0; i < 8; i++) {
                int kb = (int) ((oldKeys >>> (i << 3)) & 0xFFL);
                if (!inserted && newByte < kb) {
                    bm[newByte >>> 6] |= (1L << newByte);
                    chs[out++] = newChildRef;
                    inserted = true;
                }
                bm[kb >>> 6] |= (1L << kb);
                chs[out++] = (int) INT_LE.get(oldSlab, chOff + (i << 2));
            }
            if (!inserted) {
                bm[newByte >>> 6] |= (1L << newByte);
                chs[out] = newChildRef;
            }
            return allocNodeP(bm, pfx, chs, 9, hasTerm, termId);
        }

        // KIND_NODEP -> add bit newByte
        long[] bm = readBitmap(oldSlab, oldBase + BM_OFF);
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

    private int addTerminalToNode(int tag, int oldId, V value) {
        byte[] oldSlab = nodeChunks[oldId >>> CHUNK_SHIFT];
        int oldBase = (oldId & CHUNK_WORD_MASK) << 2;
        int oldHdr = (int) INT_LE.get(oldSlab, oldBase);
        int count = (oldHdr >>> 3) & 0x1FF;
        int pLen = (oldHdr >>> 12) & 0xFF;
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : BM_PREFIX_OFF;
        byte[] pfx = pLen > 0 ? Arrays.copyOfRange(oldSlab, oldBase + pOffRel, oldBase + pOffRel + pLen) : EMPTY_BYTES;
        int chOff = oldBase + pOffRel + ceil4(pLen);
        int[] children = new int[count];
        for (int i = 0; i < count; i++) children[i] = (int) INT_LE.get(oldSlab, chOff + (i << 2));

        int termId = allocTermVal(value);
        if (tag == KIND_NODE8) {
            long oldKeys = (long) LONG_LE.get(oldSlab, oldBase + N8_KEYS_OFF);
            int[] ks = new int[count];
            for (int i = 0; i < count; i++) ks[i] = (int) ((oldKeys >>> (i << 3)) & 0xFFL);
            int oldSize = n8ByteSize(pLen, count, false);
            deadInternalBytes += oldSize;
            liveInternalBytes -= oldSize;
            return allocNode8(ks, pfx, children, count, true, termId);
        }
        long[] bm = readBitmap(oldSlab, oldBase + BM_OFF);
        int oldSize = bmNodeByteSize(pLen, count, false);
        deadInternalBytes += oldSize;
        liveInternalBytes -= oldSize;
        return (tag == KIND_NODEP)
                ? allocNodeP(bm, pfx, children, count, true, termId)
                : allocNodePR(bm, pfx, children, count, true, termId);
    }

    private int reallocateWithPrefix(int tag, int oldId, int count, int oldPLen, boolean hasTerm, byte[] newPrefix) {
        byte[] oldSlab = nodeChunks[oldId >>> CHUNK_SHIFT];
        int oldBase = (oldId & CHUNK_WORD_MASK) << 2;
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : BM_PREFIX_OFF;
        int chOff = oldBase + pOffRel + ceil4(oldPLen);
        int[] children = new int[count];
        for (int i = 0; i < count; i++) children[i] = (int) INT_LE.get(oldSlab, chOff + (i << 2));
        int termId = hasTerm ? (int) INT_LE.get(oldSlab, chOff + (count << 2)) : -1;

        if (tag == KIND_NODE8) {
            long oldKeys = (long) LONG_LE.get(oldSlab, oldBase + N8_KEYS_OFF);
            int[] ks = new int[count];
            for (int i = 0; i < count; i++) ks[i] = (int) ((oldKeys >>> (i << 3)) & 0xFFL);
            int oldSize = n8ByteSize(oldPLen, count, hasTerm);
            deadInternalBytes += oldSize;
            liveInternalBytes -= oldSize;
            return allocNode8(ks, newPrefix, children, count, hasTerm, termId);
        }
        long[] bm = readBitmap(oldSlab, oldBase + BM_OFF);
        int oldSize = bmNodeByteSize(oldPLen, count, hasTerm);
        deadInternalBytes += oldSize;
        liveInternalBytes -= oldSize;
        return (tag == KIND_NODEP)
                ? allocNodeP(bm, newPrefix, children, count, hasTerm, termId)
                : allocNodePR(bm, newPrefix, children, count, hasTerm, termId);
    }

    /** Standalone NodeWH overflow (root or exact child of Node8/NodeP) -> virtual Wormhole NodePR. */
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
        return buildNodePRFromKeys(keys, vals, n);
    }

    /**
     * Splits an overflowing {@code NodeWH} inside a virtual Wormhole {@code NodePR}.
     * When {@code NodePR} reaches {@code burstThreshold} ranges, bursts the entire virtual
     * Wormhole locally into an exact-byte {@code Node8} or {@code NodeP}!
     */
    private int splitChildWhInNodePR(int parentId, int slotIdx, int whId, byte[] newKey, V newVal, int depth) {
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
        long[] pBm = readBitmap(pSlab, pBase + BM_OFF);
        byte[] pPfx = pLen > 0 ? Arrays.copyOfRange(pSlab, pBase + BM_PREFIX_OFF, pBase + BM_PREFIX_OFF + pLen) : EMPTY_BYTES;
        int pChOff = pBase + BM_PREFIX_OFF + ceil4(pLen);
        int[] pChildren = new int[pCount];
        for (int i = 0; i < pCount; i++) pChildren[i] = (int) INT_LE.get(pSlab, pChOff + (i << 2));
        int pTermId = pHasTerm ? (int) INT_LE.get(pSlab, pChOff + (pCount << 2)) : -1;

        int lo = rangeStartByte(pBm, slotIdx);
        int hi = rangeEndByte(pBm, slotIdx, pCount);

        // Case A: all B + 1 keys share byte h = dominantByte -> carve width-1 [h, h]
        if (dominantByte >= 0) {
            int h = dominantByte;
            int childNodePR = buildNodePRFromKeys(sufs, vals, n);
            if (lo == h && hi == h) {
                byte[] curSlab = nodeChunks[parentId >>> CHUNK_SHIFT];
                int curBase = (parentId & CHUNK_WORD_MASK) << 2;
                INT_LE.set(curSlab, curBase + BM_PREFIX_OFF + ceil4(pLen) + (slotIdx << 2), childNodePR);
                return makeRef(KIND_NODEPR, parentId);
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
            newChildren[out++] = childNodePR;
            if (h < hi) newChildren[out++] = REF_EMPTY;
            if (slotIdx + 1 < pCount) {
                System.arraycopy(pChildren, slotIdx + 1, newChildren, out, pCount - slotIdx - 1);
            }
            int oldBytes = bmNodeByteSize(pLen, pCount, pHasTerm);
            deadInternalBytes += oldBytes;
            liveInternalBytes -= oldBytes;
            if (newCount >= burstThreshold && shouldBurstNodePR(newChildren, newCount)) {
                return burstNodePRToArt(newBm, pPfx, newChildren, newCount, pHasTerm, pTermId);
            }
            return allocNodePR(newBm, pPfx, newChildren, newCount, pHasTerm, pTermId);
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
        int oldBytes = bmNodeByteSize(pLen, pCount, pHasTerm);
        deadInternalBytes += oldBytes;
        liveInternalBytes -= oldBytes;

        // Burst virtual Wormhole -> exact-byte PopART (Node8 / NodeP) when reaching burstThreshold!
        // Note: if pPfx.length > 0, check if this NodePR could be a width-1 child of a parent NodePR:
        // Wait: bursting into Node8/NodeP keeps the EXACT same pPfx (so pPfx[0] == expectedLo STILL holds!).
        if (newCount >= burstThreshold && shouldBurstNodePR(newChildren, newCount)) {
            return burstNodePRToArt(newBm, pPfx, newChildren, newCount, pHasTerm, pTermId);
        }
        return allocNodePR(newBm, pPfx, newChildren, newCount, pHasTerm, pTermId);
    }

    /**
     * Adaptive {@code N_distinct * E} burst guard: only bursts a virtual Wormhole {@code NodePR}
     * into an exact-byte {@code Node8}/{@code NodeP} when {@code totalKeys >= distinctBytes * minChildFill},
     * guaranteeing every post-burst child starts near target fill even on 64–256-symbol alphabets.
     */
    private boolean shouldBurstNodePR(int[] prChildren, int prCount) {
        if (minChildFill <= 0) return true;
        long s0 = 0L, s1 = 0L, s2 = 0L, s3 = 0L;
        int totalKeys = 0;
        for (int i = 0; i < prCount; i++) {
            int ch = prChildren[i];
            if (ch == REF_EMPTY) continue;
            int tag = ch >>> TAG_SHIFT;
            int id = ch & ID_MASK;
            if (tag == KIND_NODEWH) {
                NodeWH wh = whNodes[id];
                int cnt = wh.count;
                totalKeys += cnt;
                int offBase = NodeWH.tagsBytes(wh.cap);
                int aBase = offBase + (wh.cap << 2);
                byte[] buf = wh.buf;
                for (int j = 0; j < cnt; j++) {
                    int ol = (int) INT_LE.get(buf, offBase + (j << 2));
                    int b = buf[aBase + (ol >>> WH_LEN_BITS)] & 0xFF;
                    switch (b >>> 6) {
                        case 0 -> s0 |= (1L << b);
                        case 1 -> s1 |= (1L << b);
                        case 2 -> s2 |= (1L << b);
                        default -> s3 |= (1L << b);
                    }
                }
            } else {
                byte[] cSlab = nodeChunks[id >>> CHUNK_SHIFT];
                int cBase = (id & CHUNK_WORD_MASK) << 2;
                int cPOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : BM_PREFIX_OFF;
                int b = cSlab[cBase + cPOffRel] & 0xFF;
                switch (b >>> 6) {
                    case 0 -> s0 |= (1L << b);
                    case 1 -> s1 |= (1L << b);
                    case 2 -> s2 |= (1L << b);
                    default -> s3 |= (1L << b);
                }
                totalKeys += leafCap;
            }
        }
        int distinct = Long.bitCount(s0) + Long.bitCount(s1) + Long.bitCount(s2) + Long.bitCount(s3);
        return totalKeys >= distinct * minChildFill;
    }

    /**
     * Bursts a virtual Wormhole {@code NodePR} (which has accumulated {@code >= burstThreshold}
     * range children) into an exact-byte {@code Node8} or {@code NodeP}:
     * <ul>
     *   <li>Width-1 internal children at {@code [h, h]} are reused in-place with {@code prefix[0]} stripped.</li>
     *   <li>All {@code NodeWH} children are partitioned by exact first byte {@code b} (stripping {@code b}),
     *       creating a {@code NodeWH} per byte (or a child {@code NodePR} if a byte has {@code > B} keys).</li>
     * </ul>
     */
    private int burstNodePRToArt(long[] bm, byte[] pfx, int[] prChildren, int prCount,
                                 boolean hasTerm, int termId) {
        burstCount++;
        // Reusable exact-byte child table [0..255]
        int[] exactChild = new int[256];
        // Collect NodeWH entries grouped by first byte b
        int[] bucketCounts = new int[256];
        int totalWhEntries = 0;
        for (int i = 0; i < prCount; i++) {
            int ch = prChildren[i];
            if (ch == REF_EMPTY) continue;
            int tag = ch >>> TAG_SHIFT;
            if (tag == KIND_NODEWH) {
                NodeWH wh = whNodes[ch & ID_MASK];
                totalWhEntries += wh.count;
            }
        }
        byte[][] allSufs = new byte[totalWhEntries][];
        Object[] allVals = new Object[totalWhEntries];
        int[] allFirstByte = new int[totalWhEntries];
        int pos = 0;

        for (int i = 0; i < prCount; i++) {
            int ch = prChildren[i];
            if (ch == REF_EMPTY) continue;
            int tag = ch >>> TAG_SHIFT;
            int id = ch & ID_MASK;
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
                    allFirstByte[pos] = fb;
                    allSufs[pos] = (len > 1) ? Arrays.copyOfRange(buf, aBase + off + 1, aBase + off + len) : EMPTY_BYTES;
                    allVals[pos] = wh.vals[j];
                    bucketCounts[fb]++;
                    pos++;
                }
                freeWh(id);
            } else {
                // Width-1 internal child at [h, h] -> strip prefix[0] (= h) and place at exactChild[h]
                byte[] cSlab = nodeChunks[id >>> CHUNK_SHIFT];
                int cBase = (id & CHUNK_WORD_MASK) << 2;
                int cHdr = (int) INT_LE.get(cSlab, cBase);
                int cCount = (cHdr >>> 3) & 0x1FF;
                int cPLen = (cHdr >>> 12) & 0xFF;
                boolean cHasTerm = (cHdr & (1 << 20)) != 0;
                int cPOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : BM_PREFIX_OFF;
                int h = cSlab[cBase + cPOffRel] & 0xFF;
                byte[] remPfx = (cPLen > 1)
                        ? Arrays.copyOfRange(cSlab, cBase + cPOffRel + 1, cBase + cPOffRel + cPLen)
                        : EMPTY_BYTES;
                exactChild[h] = reallocateWithPrefix(tag, id, cCount, cPLen, cHasTerm, remPfx);
            }
        }

        // Partition collected NodeWH entries by first byte via counting sort
        int[] starts = new int[256];
        int sum = 0;
        for (int b = 0; b < 256; b++) {
            starts[b] = sum;
            sum += bucketCounts[b];
        }
        int[] writePos = starts.clone();
        byte[][] sortedSufs = new byte[totalWhEntries][];
        Object[] sortedVals = new Object[totalWhEntries];
        for (int i = 0; i < totalWhEntries; i++) {
            int wp = writePos[allFirstByte[i]]++;
            sortedSufs[wp] = allSufs[i];
            sortedVals[wp] = allVals[i];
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
                byte[][] bKeys = Arrays.copyOfRange(sortedSufs, s, s + cnt);
                Object[] bVals = Arrays.copyOfRange(sortedVals, s, s + cnt);
                exactChild[b] = buildNodePRFromKeys(bKeys, bVals, cnt);
            }
        }

        // Count distinct exact children and allocate Node8 or NodeP
        int distinct = 0;
        for (int b = 0; b < 256; b++) if (exactChild[b] != REF_EMPTY) distinct++;

        if (distinct <= 8) {
            int[] ks = new int[distinct];
            int[] chs = new int[distinct];
            int k = 0;
            for (int b = 0; b < 256; b++) {
                if (exactChild[b] != REF_EMPTY) {
                    ks[k] = b;
                    chs[k] = exactChild[b];
                    k++;
                }
            }
            return allocNode8(ks, pfx, chs, distinct, hasTerm, termId);
        }
        long[] exactBm = new long[4];
        int[] chs = new int[distinct];
        int k = 0;
        for (int b = 0; b < 256; b++) {
            if (exactChild[b] != REF_EMPTY) {
                exactBm[b >>> 6] |= (1L << b);
                chs[k++] = exactChild[b];
            }
        }
        return allocNodeP(exactBm, pfx, chs, distinct, hasTerm, termId);
    }

    private int buildNodePRFromKeys(byte[][] keys, Object[] vals, int n) {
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
            return allocNodePR(bm, prefix, new int[]{REF_EMPTY}, 1, hasTerm, termId);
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
            return allocNodePR(bm, prefix, new int[]{makeRef(KIND_NODEWH, whId)}, 1, hasTerm, termId);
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
            children[routeIdx(bm, h)] = buildNodePRFromKeys(remKeys, remVals, remCount);
            return allocNodePR(bm, prefix, children, cnt, hasTerm, termId);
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
        return allocNodePR(bm, prefix, new int[]{makeRef(KIND_NODEWH, lWhId), makeRef(KIND_NODEWH, rWhId)}, 2, hasTerm, termId);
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
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : BM_PREFIX_OFF;

        boolean childCheckBound = checkBound;
        if (pLen > 0) {
            ensurePathCap(pathHolder, depth + pLen);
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
        boolean emitAll = !childCheckBound || start.length <= depth;

        if (emitAll && hasTerm && emitted[0] < limit) {
            int termId = (int) INT_LE.get(slab, childrenOff + (count << 2));
            consumer.accept(depth > 0 ? Arrays.copyOf(pathHolder[0], depth) : EMPTY_BYTES, (V) termVals[termId]);
            emitted[0]++;
        }
        if (emitted[0] >= limit) return;

        if (tag == KIND_NODE8) {
            ensurePathCap(pathHolder, depth + 1);
            long keys = (long) LONG_LE.get(slab, base + N8_KEYS_OFF);
            int targetB = emitAll ? 0 : (start[depth] & 0xFF);
            for (int i = 0; i < count && emitted[0] < limit; i++) {
                int kb = (int) ((keys >>> (i << 3)) & 0xFFL);
                if (!emitAll && kb < targetB) continue;
                pathHolder[0][depth] = (byte) kb;
                int ch = (int) INT_LE.get(slab, childrenOff + (i << 2));
                rangeScanDfs(ch, pathHolder, depth + 1, start, !emitAll && kb == targetB, limit, emitted, consumer);
            }
            return;
        }

        if (tag == KIND_NODEP) {
            ensurePathCap(pathHolder, depth + 1);
            int targetB = emitAll ? 0 : (start[depth] & 0xFF);
            int bmOff = base + BM_OFF;
            int slot = 0;
            for (int wi = 0; wi < 4 && emitted[0] < limit; wi++) {
                long bits = (long) LONG_LE.get(slab, bmOff + (wi << 3));
                int wEnd = (wi << 6) + 63;
                if (!emitAll && wEnd < targetB) {
                    slot += Long.bitCount(bits);
                    continue;
                }
                while (bits != 0L && emitted[0] < limit) {
                    int b = (wi << 6) | Long.numberOfTrailingZeros(bits);
                    bits &= bits - 1L;
                    if (!emitAll && b < targetB) {
                        slot++;
                        continue;
                    }
                    pathHolder[0][depth] = (byte) b;
                    int ch = (int) INT_LE.get(slab, childrenOff + (slot << 2));
                    rangeScanDfs(ch, pathHolder, depth + 1, start, !emitAll && b == targetB, limit, emitted, consumer);
                    slot++;
                }
            }
            return;
        }

        // KIND_NODEPR
        int startSlot = 0;
        if (!emitAll) {
            int b = start[depth] & 0xFF;
            int wordIdx = b >>> 6;
            int bitIdx = b & 63;
            int bmOff = base + BM_OFF;
            long w = (long) LONG_LE.get(slab, bmOff + (wordIdx << 3));
            long mask = (bitIdx == 63) ? -1L : ((1L << (bitIdx + 1)) - 1L);
            startSlot = ((((int) INT_LE.get(slab, base + BM_PCNT_OFF)) >>> (wordIdx << 3)) & 0xFF) + Long.bitCount(w & mask) - 1;
        }
        for (int i = startSlot; i < count && emitted[0] < limit; i++) {
            int ch = (int) INT_LE.get(slab, childrenOff + (i << 2));
            if (ch != REF_EMPTY) {
                rangeScanDfs(ch, pathHolder, depth, start, !emitAll && i == startSlot, limit, emitted, consumer);
            }
        }
    }

    private static void ensurePathCap(byte[][] holder, int need) {
        if (need > holder[0].length) {
            holder[0] = Arrays.copyOf(holder[0], Math.max(need, holder[0].length << 1));
        }
    }

    /* ===================== Structural validate() & Stats ===================== */

    public Stats validate() {
        int[] counters = new int[5]; // [totalKeys, node8s, nodePs, nodePRs, nodeWHs]
        if (root != REF_EMPTY) {
            validateDfs(root, -1, -1, 0, true, counters);
        }
        if (counters[0] != this.size) {
            throw new AssertionError("Total key count mismatch: walked=" + counters[0] + ", size=" + this.size);
        }
        double avgFill = counters[4] > 0 ? (double) counters[0] / counters[4] : 0.0;
        return new Stats(this.size, counters[1], counters[2], counters[3], counters[4],
                burstCount, avgFill, liveInternalBytes, deadInternalBytes);
    }

    /** {@code expectedLo >= 0} iff parent is a {@code NodePR} (enforcing range / width-1 invariants). */
    private void validateDfs(int ref, int expectedLo, int expectedHi, int depth, boolean isRoot, int[] counters) {
        if (ref == REF_EMPTY) return;
        int tag = ref >>> TAG_SHIFT;
        int id = ref & ID_MASK;
        if (tag == KIND_NODEWH) {
            NodeWH wh = whNodes[id];
            if (wh == null) throw new AssertionError("Null NodeWH at id=" + id);
            if (wh.count <= 0 || wh.count > leafCap) {
                throw new AssertionError("Leaf size out of range [1, " + leafCap + "]: " + wh.count);
            }
            counters[4]++;
            counters[0] += wh.count;
            if (expectedLo >= 0) {
                int offBase = NodeWH.tagsBytes(wh.cap);
                int aBase = offBase + (wh.cap << 2);
                byte[] buf = wh.buf;
                for (int i = 0; i < wh.count; i++) {
                    int ol = (int) INT_LE.get(buf, offBase + (i << 2));
                    int pos = aBase + (ol >>> WH_LEN_BITS);
                    int len = ol & WH_LEN_MASK;
                    if (len == 0) throw new AssertionError("NodeWH under NodePR has empty suffix at depth=" + depth);
                    int b = buf[pos] & 0xFF;
                    if (b < expectedLo || b > expectedHi) {
                        throw new AssertionError("Key byte " + b + " outside [" + expectedLo + ", " + expectedHi + "]");
                    }
                }
            }
            return;
        }
        if (id == 0) throw new AssertionError("Internal node at reserved offset 0");
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int hdr = (int) INT_LE.get(slab, base);
        int hdrKind = hdr & 0x7;
        int count = (hdr >>> 3) & 0x1FF;
        int pLen = (hdr >>> 12) & 0xFF;
        boolean hasTerm = (hdr & (1 << 20)) != 0;
        if (hdrKind != tag) throw new AssertionError("Header kind mismatch: " + hdrKind + " vs " + tag);
        int pOffRel = (tag == KIND_NODE8) ? N8_PREFIX_OFF : BM_PREFIX_OFF;

        if (expectedLo >= 0) {
            if (expectedLo != expectedHi) throw new AssertionError("Non-width-1 internal child of NodePR");
            if (pLen < 1 || (slab[base + pOffRel] & 0xFF) != expectedLo) {
                throw new AssertionError("Width-1 child under NodePR must have prefix[0] == expectedLo");
            }
        }
        if (hasTerm) counters[0]++;
        int dOut = depth + pLen;
        int childrenOff = base + pOffRel + ceil4(pLen);

        if (tag == KIND_NODE8) {
            if (count < 1 || count > 8) throw new AssertionError("Node8 count out of [1,8]: " + count);
            counters[1]++;
            long keys = (long) LONG_LE.get(slab, base + N8_KEYS_OFF);
            int prev = -1;
            for (int i = 0; i < count; i++) {
                int kb = (int) ((keys >>> (i << 3)) & 0xFFL);
                if (kb <= prev) throw new AssertionError("Node8 keys not strictly increasing");
                prev = kb;
                int ch = (int) INT_LE.get(slab, childrenOff + (i << 2));
                if (ch == REF_EMPTY) throw new AssertionError("Node8 has REF_EMPTY child");
                validateDfs(ch, -1, -1, dOut + 1, false, counters);
            }
            return;
        }
        if (tag == KIND_NODEP) {
            long[] bm = readBitmap(slab, base + BM_OFF);
            int pop = popcount256(bm);
            if (count < 9 || count > 256 || count != pop) {
                throw new AssertionError("NodeP count=" + count + " != pop=" + pop);
            }
            counters[2]++;
            for (int i = 0; i < count; i++) {
                int ch = (int) INT_LE.get(slab, childrenOff + (i << 2));
                if (ch == REF_EMPTY) throw new AssertionError("NodeP has REF_EMPTY child");
                validateDfs(ch, -1, -1, dOut + 1, false, counters);
            }
            return;
        }
        if (tag != KIND_NODEPR) throw new AssertionError("Unknown tag: " + tag);

        long[] bm = readBitmap(slab, base + BM_OFF);
        if ((bm[0] & 1L) == 0L) throw new AssertionError("NodePR bit 0 not set");
        int pop = popcount256(bm);
        if (count < 1 || count > 256 || count != pop) {
            throw new AssertionError("NodePR count=" + count + " != pop=" + pop);
        }
        counters[3]++;
        int slot = 0;
        int prevBit = -1;
        for (int wi = 0; wi < 4; wi++) {
            long bits = bm[wi];
            while (bits != 0L) {
                int b = (wi << 6) | Long.numberOfTrailingZeros(bits);
                if (prevBit >= 0) {
                    int ch = (int) INT_LE.get(slab, childrenOff + ((slot - 1) << 2));
                    validateDfs(ch, prevBit, b - 1, dOut, false, counters);
                }
                prevBit = b;
                slot++;
                bits &= bits - 1L;
            }
        }
        int lastCh = (int) INT_LE.get(slab, childrenOff + ((count - 1) << 2));
        validateDfs(lastCh, prevBit, 255, dOut, false, counters);
    }

    /* ===================== Arena & Bitmap Helpers ===================== */

    private static int ceil4(int n) { return (n + 3) & ~3; }

    private static int n8ByteSize(int pLen, int count, boolean hasTerm) {
        return N8_PREFIX_OFF + ceil4(pLen) + (count << 2) + (hasTerm ? 4 : 0);
    }

    private static int bmNodeByteSize(int pLen, int count, boolean hasTerm) {
        return BM_PREFIX_OFF + ceil4(pLen) + (count << 2) + (hasTerm ? 4 : 0);
    }

    private int allocWords(int words) {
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
        int off = wordPos;
        wordPos += words;
        return (chunkIdx << CHUNK_SHIFT) | off;
    }

    private int allocNode8(int[] keys, byte[] prefix, int[] children, int count, boolean hasTerm, int termValId) {
        int pLen = prefix.length;
        int totalBytes = n8ByteSize(pLen, count, hasTerm);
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
        liveInternalBytes += totalBytes;
        return makeRef(KIND_NODE8, id);
    }

    private int allocNodeP(long[] bm, byte[] prefix, int[] children, int count, boolean hasTerm, int termValId) {
        return allocBmNode(KIND_NODEP, bm, prefix, children, count, hasTerm, termValId);
    }

    private int allocNodePR(long[] bm, byte[] prefix, int[] children, int count, boolean hasTerm, int termValId) {
        return allocBmNode(KIND_NODEPR, bm, prefix, children, count, hasTerm, termValId);
    }

    private int allocBmNode(int kind, long[] bm, byte[] prefix, int[] children, int count, boolean hasTerm, int termValId) {
        int pLen = prefix.length;
        int totalBytes = bmNodeByteSize(pLen, count, hasTerm);
        int id = allocWords(totalBytes >>> 2);
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;

        int hdr = kind | (count << 3) | (pLen << 12) | (hasTerm ? (1 << 20) : 0);
        INT_LE.set(slab, base, hdr);
        int c0 = Long.bitCount(bm[0]);
        int c1 = c0 + Long.bitCount(bm[1]);
        int c2 = c1 + Long.bitCount(bm[2]);
        INT_LE.set(slab, base + BM_PCNT_OFF, (c0 << 8) | (c1 << 16) | (c2 << 24));
        LONG_LE.set(slab, base + BM_OFF, bm[0]);
        LONG_LE.set(slab, base + BM_OFF + 8, bm[1]);
        LONG_LE.set(slab, base + BM_OFF + 16, bm[2]);
        LONG_LE.set(slab, base + BM_OFF + 24, bm[3]);
        if (pLen > 0) System.arraycopy(prefix, 0, slab, base + BM_PREFIX_OFF, pLen);
        int chOff = base + BM_PREFIX_OFF + ceil4(pLen);
        for (int i = 0; i < count; i++) INT_LE.set(slab, chOff + (i << 2), children[i]);
        if (hasTerm) INT_LE.set(slab, chOff + (count << 2), termValId);
        liveInternalBytes += totalBytes;
        return makeRef(kind, id);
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

    private static int findSlotInWhBytes(NodeWH wh, int dualTag, byte[] target, int targetOff, int targetLen) {
        int count = wh.count;
        if (count == 0) return -1;
        byte t1 = (byte) dualTag;
        byte t2 = (byte) (dualTag >>> 8);
        byte[] buf = wh.buf;
        int span = NodeWH.tagsSpan(wh.cap);
        int offBase = span << 1;
        int aBase = offBase + (wh.cap << 2);

        int base = 0;
        if (count > 16 && span >= 32) {
            for (; base + 32 <= span && base < count; base += 32) {
                ByteVector v1 = ByteVector.fromArray(BYTE_256, buf, base);
                ByteVector v2 = ByteVector.fromArray(BYTE_256, buf, span + base);
                long m = v1.eq(t1).and(v2.eq(t2)).toLong();
                while (m != 0L) {
                    int slot = base + Long.numberOfTrailingZeros(m);
                    m &= m - 1L;
                    if (slot >= count) break;
                    int ol = (int) INT_LE.get(buf, offBase + (slot << 2));
                    if ((ol & WH_LEN_MASK) == targetLen) {
                        int pos = aBase + (ol >>> WH_LEN_BITS);
                        if (Arrays.equals(buf, pos, pos + targetLen, target, targetOff, targetOff + targetLen)) return slot;
                    }
                }
            }
        }
        long pat1 = (t1 & 0xFFL) * SWAR_ONES;
        long pat2 = (t2 & 0xFFL) * SWAR_ONES;
        for (; base < count; base += 8) {
            long d1 = ((long) LONG_LE.get(buf, base)) ^ pat1;
            long d2 = ((long) LONG_LE.get(buf, span + base)) ^ pat2;
            long mask = ((d1 - SWAR_ONES) & ~d1) & ((d2 - SWAR_ONES) & ~d2) & SWAR_HIGH;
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
        int dualTag = tagOfAscii(s, off, len);
        long pat1 = (dualTag & 0xFFL) * SWAR_ONES;
        long pat2 = ((dualTag >>> 8) & 0xFFL) * SWAR_ONES;
        byte[] buf = wh.buf;
        int span = NodeWH.tagsSpan(wh.cap);
        int offBase = span << 1;
        int aBase = offBase + (wh.cap << 2);
        for (int base = 0; base < count; base += 8) {
            long d1 = ((long) LONG_LE.get(buf, base)) ^ pat1;
            long d2 = ((long) LONG_LE.get(buf, span + base)) ^ pat2;
            long mask = ((d1 - SWAR_ONES) & ~d1) & ((d2 - SWAR_ONES) & ~d2) & SWAR_HIGH;
            while (mask != 0L) {
                int slot = base + (Long.numberOfTrailingZeros(mask) >>> 3);
                mask &= mask - 1L;
                if (slot >= count) break;
                int ol = (int) INT_LE.get(buf, offBase + (slot << 2));
                if ((ol & WH_LEN_MASK) == len && equalsAscii(buf, aBase + (ol >>> WH_LEN_BITS), s, off, len)) {
                    return wh.vals[slot];
                }
            }
        }
        return null;
    }

    private static boolean equalsAscii(byte[] buf, int pos, String s, int off, int len) {
        for (int i = 0; i < len; i++) {
            if ((buf[pos + i] & 0xFF) != s.charAt(off + i)) return false;
        }
        return true;
    }

    private static int tagOfBytes(byte[] src, int off, int len) {
        long h = (long) len * 0x9E37_79B9_7F4A_7C15L;
        if (len > 0) {
            long b0 = src[off] & 0xFFL;
            long b1 = src[off + (len >>> 2)] & 0xFFL;
            long b2 = src[off + (len >>> 1)] & 0xFFL;
            long b3 = src[off + len - 1] & 0xFFL;
            long packed = b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
            h ^= packed * 0xBF58_476D_1CE4_E5B9L;
        }
        h = (h ^ (h >>> 33)) * 0xFF51_AFD7_ED55_8CCDL;
        h ^= (h >>> 33);
        int t1 = (int) (h & 0xFFL);
        if (t1 == 0) t1 = 1;
        int t2 = (int) ((h >>> 8) & 0xFFL);
        return (t2 << 8) | t1;
    }

    private static int tagOfAscii(String s, int off, int len) {
        long h = (long) len * 0x9E37_79B9_7F4A_7C15L;
        if (len > 0) {
            long b0 = s.charAt(off) & 0xFFL;
            long b1 = s.charAt(off + (len >>> 2)) & 0xFFL;
            long b2 = s.charAt(off + (len >>> 1)) & 0xFFL;
            long b3 = s.charAt(off + len - 1) & 0xFFL;
            long packed = b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
            h ^= packed * 0xBF58_476D_1CE4_E5B9L;
        }
        h = (h ^ (h >>> 33)) * 0xFF51_AFD7_ED55_8CCDL;
        h ^= (h >>> 33);
        int t1 = (int) (h & 0xFFL);
        if (t1 == 0) t1 = 1;
        int t2 = (int) ((h >>> 8) & 0xFFL);
        return (t2 << 8) | t1;
    }

    private static int makeRef(int kind, int id) {
        return (kind << TAG_SHIFT) | id;
    }
}

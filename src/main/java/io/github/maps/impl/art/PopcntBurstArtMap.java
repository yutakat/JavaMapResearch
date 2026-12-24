package io.github.maps.impl.art;

import io.github.maps.impl.art.BurstArtMap.SuffixMode;
import io.github.maps.impl.hope.HopeEncoder;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.util.AbstractMap;
import java.util.AbstractSet;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.Set;
import java.util.function.BiConsumer;

/**
 * **Variable-POPCNT Burst-ART ({@code PopcntBurstArtMap<V>})**: replaces fixed-width
 * {@code Node32}/{@code Node48}/{@code Node128P} with a single 4-byte-aligned variable-capacity
 * 256-bit Bitmap+{@code POPCNT} node ({@code TAG_NODEP}, {@code 40 + cap * 4} bytes, exact-sized
 * on {@link #compact()}).
 *
 * <p>Because {@code findChild(TAG_NODEP, id, b)} never reads {@code cap}, one tag handles any
 * fanout up to 256 with identical 5-instruction scalar lookup, freeing 1–2 top-level 3-bit tags:
 * <ul>
 *   <li>{@link TierMode#SWAR8_VARP}: {@code Node8 (SWAR) -> NodeP (9..256) + NodeWH} — zero SIMD,
 *       uses only 6 of 8 tags, 2-branch {@code findChild}.</li>
 *   <li>{@link TierMode#N4_N16_VARP}: {@code Node4 -> Node16 (1x128b SIMD) -> NodeP (17..256) + NodeWH}
 *       — uses 7 of 8 tags, exact-sized {@code NodeP} for all fanouts {@code >= 17}.</li>
 *   <li>{@link TierMode#N4_N16_VARP_256}: {@code Node4 -> Node16 -> NodeP (17..64) -> Node256 + NodeWH}
 *       — uses all 8 tags, keeping 1-load {@code Node256} for dense {@code > 64}-child nodes.</li>
 * </ul>
 */
public final class PopcntBurstArtMap<V> extends AbstractMap<String, V> {

    public enum TierMode {
        /** Zero-SIMD: Node8 (64-bit SWAR) -> Variable NodeP (9..256) + NodeWH (6 of 8 tags). */
        SWAR8_VARP,
        /** Node4 -> Node16 (1x128b SIMD) -> Variable NodeP (17..256) + NodeWH (7 of 8 tags). */
        N4_N16_VARP,
        /** Node4 -> Node16 (1x128b SIMD) -> Variable NodeP (17..64) -> Node256 + NodeWH (8 of 8 tags). */
        N4_N16_VARP_256
    }

    public static final int DEFAULT_BURST_LIMIT = 64;
    public static final int MIN_BURST_LIMIT = 4;
    public static final int MAX_BURST_LIMIT = 64;

    private static final VarHandle INT_LE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private static final long SWAR_ONES = 0x0101_0101_0101_0101L;
    private static final long SWAR_HIGH = 0x8080_8080_8080_8080L;

    // 3-bit node tags (0..7)
    private static final int TAG_SHIFT = 29;
    private static final int ID_MASK = (1 << TAG_SHIFT) - 1;

    private static final int TAG_EMPTY   = 0;
    private static final int TAG_LEAF    = 1;
    private static final int TAG_NODE1   = 2;
    private static final int TAG_NODE4   = 3; // N4_N16_* modes
    private static final int TAG_NODE8   = 3; // SWAR8_VARP mode (shares tag 3 cleanly, never mixed!)
    private static final int TAG_NODE16  = 4;
    private static final int TAG_NODEP   = 5; // Variable-capacity 256-bit Bitmap + POPCNT (40 + cap*4 B)
    private static final int TAG_NODE256 = 6; // N4_N16_VARP_256 mode
    private static final int TAG_NODEWH  = 7;

    private static final int WH_LEN_BITS = 13;
    private static final int WH_LEN_MASK = (1 << WH_LEN_BITS) - 1;
    private static final int WH_MAX_OFF = (1 << (31 - WH_LEN_BITS)) - 1;
    private static final int WH_FLAG_SORTED = 1 << 30;
    private static final int WH_FLAG_HOPE = 1 << 31;
    private static final int WH_DEAD_MASK = (1 << 30) - 1;

    private static final int LEAF_SHIFT = 11;
    private static final int LEAF_CHUNK = 1 << LEAF_SHIFT;
    private static final int LEAF_MASK = LEAF_CHUNK - 1;

    private static final int SUF_SHIFT = 16;
    private static final int SUF_CHUNK = 1 << SUF_SHIFT;
    private static final int SUF_MASK = SUF_CHUNK - 1;
    private static final int SUFFIX_EMPTY = -1;
    private static final int SUFFIX_FREED = -2;

    private static final int N1_STRIDE = 24;
    private static final int N1_SHIFT = 9;
    private static final int N1_CHUNK = 1 << N1_SHIFT;
    private static final int N1_MASK = N1_CHUNK - 1;

    private static final int N4_STRIDE = 20;
    private static final int N4_SHIFT = 10;
    private static final int N4_CHUNK = 1 << N4_SHIFT;
    private static final int N4_MASK = N4_CHUNK - 1;

    private static final int N8_STRIDE = 40;
    private static final int N8_SHIFT = 9;
    private static final int N8_CHUNK = 1 << N8_SHIFT;
    private static final int N8_MASK = N8_CHUNK - 1;

    private static final int N16_STRIDE = 80;
    private static final int N16_SHIFT = 8;
    private static final int N16_CHUNK = 1 << N16_SHIFT;
    private static final int N16_MASK = N16_CHUNK - 1;

    // 4-byte-aligned variable NodeP arena: 64 KiB chunks = 16384 words/chunk
    private static final int NODEP_SHIFT = 14;
    private static final int NODEP_WORDS = 1 << NODEP_SHIFT;
    private static final int NODEP_WORD_MASK = NODEP_WORDS - 1;
    private static final int NODEP_CHUNK_BYTES = NODEP_WORDS << 2;
    private static final int NODEP_HDR = 40; // [4B prefixCnt | 2B cnt | 2B cap | 32B bitmap]

    private static final int N256_STRIDE = 1028;
    private static final int N256_SHIFT = 5;
    private static final int N256_CHUNK = 1 << N256_SHIFT;
    private static final int N256_MASK = N256_CHUNK - 1;

    private static final int NODE256_THRESHOLD = 64;
    private static final byte[] EMPTY_BYTES = new byte[0];

    private static final class NodeWH {
        int count;
        int cap;
        int arenaPos;
        int meta;
        Object[] vals;
        byte[] buf;

        NodeWH(int initCap, int initArenaCap, boolean sorted, boolean hope) {
            int c = Math.max(2, Math.min(MAX_BURST_LIMIT, initCap));
            this.cap = c;
            this.meta = (sorted ? WH_FLAG_SORTED : 0) | (hope ? WH_FLAG_HOPE : 0);
            this.vals = new Object[c];
            this.buf = new byte[arenaBase(c) + Math.max(0, initArenaCap)];
        }

        static int tagsBytes(int cap) { return (cap + 7) & ~7; }
        static int arenaBase(int cap) { return tagsBytes(cap) + (cap << 2); }
        boolean isSorted() { return (meta & WH_FLAG_SORTED) != 0; }
        boolean isHope() { return (meta & WH_FLAG_HOPE) != 0; }
        int deadBytes() { return meta & WH_DEAD_MASK; }
        void setSorted(boolean s) { if (s) meta |= WH_FLAG_SORTED; else meta &= ~WH_FLAG_SORTED; }
        void addDeadBytes(int n) { meta = (meta & ~WH_DEAD_MASK) | (((meta & WH_DEAD_MASK) + n) & WH_DEAD_MASK); }
        void clearDeadBytes() { meta &= ~WH_DEAD_MASK; }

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

        void appendEntryAscii(byte tag, String s, int off, int len, Object value, int maxCap) {
            ensureSpace(count + 1, len, maxCap);
            int slot = count;
            int offBase = tagsBytes(cap);
            int aBase = offBase + (cap << 2);
            int dstOff = arenaPos;
            for (int i = 0; i < len; i++) {
                buf[aBase + dstOff + i] = (byte) s.charAt(off + i);
            }
            arenaPos = dstOff + len;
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

            if (!growSlots && deadBytes() > (arenaPos >>> 2)) {
                compactBufInPlace(curCap, Math.max(curArenaCap, arenaPos - deadBytes() + needBytes));
                return;
            }
            int newCap = growSlots ? Math.min(maxCap, Math.max(needSlots, curCap + Math.max(4, curCap >>> 2))) : curCap;
            int liveBytes = arenaPos - deadBytes();
            int newArenaCap = growArena
                    ? Math.min(WH_MAX_OFF, Math.max(liveBytes + needBytes, curArenaCap + Math.max(24, curArenaCap >>> 2)))
                    : Math.max(curArenaCap, arenaPos);
            if (growSlots) vals = Arrays.copyOf(vals, newCap);
            if (deadBytes() > 0 && (growArena || growSlots)) {
                compactBufInPlace(newCap, Math.max(liveBytes + needBytes, newArenaCap));
            } else {
                int newOffBase = tagsBytes(newCap);
                int newABase = newOffBase + (newCap << 2);
                byte[] nb = new byte[newABase + newArenaCap];
                System.arraycopy(buf, 0, nb, 0, count);
                System.arraycopy(buf, curOffBase, nb, newOffBase, count << 2);
                if (arenaPos > 0) System.arraycopy(buf, curABase, nb, newABase, arenaPos);
                this.cap = newCap;
                this.buf = nb;
            }
        }

        void compactBufInPlace(int targetCap, int targetArenaCap) {
            int oldOffBase = tagsBytes(cap);
            int oldABase = oldOffBase + (cap << 2);
            int newOffBase = tagsBytes(targetCap);
            int newABase = newOffBase + (targetCap << 2);
            byte[] oldBuf = this.buf;
            byte[] nb = new byte[newABase + Math.max(0, targetArenaCap)];
            int pos = 0;
            for (int i = 0; i < count; i++) {
                nb[i] = oldBuf[i];
                int ol = (int) INT_LE.get(oldBuf, oldOffBase + (i << 2));
                int len = ol & WH_LEN_MASK;
                int off = ol >>> WH_LEN_BITS;
                if (len > 0) {
                    System.arraycopy(oldBuf, oldABase + off, nb, newABase + pos, len);
                }
                INT_LE.set(nb, newOffBase + (i << 2), (pos << WH_LEN_BITS) | len);
                pos += len;
            }
            this.cap = targetCap;
            this.arenaPos = pos;
            this.buf = nb;
            clearDeadBytes();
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

    private final TierMode tierMode;
    private final boolean useSwar8;
    private final boolean useNode256;
    private final int burstLimit;
    private boolean deferredFold;
    private int root;
    private int size;
    private boolean allFastAscii = true;

    private SuffixMode suffixMode = SuffixMode.RAW;
    private HopeEncoder hopeEncoder;
    private byte[] probeRawBuf = new byte[256];
    private byte[] probeEncBuf = new byte[512];

    private Object[][] leafVals;
    private int[][] leafOff;
    private int leafNext;
    private int[] freeLeaves;
    private int freeLeafCount;

    private byte[][] suffixChunks;
    private int sufChunkIdx;
    private int sufChunkPos;

    private NodeWH[] whNodes;
    private int whNext;
    private int[] freeWhNodes;
    private int freeWhCount;

    private byte[][] node1s;   private int n1Next;   private int n1Free = -1;
    private byte[][] node4s;   private int n4Next;   private int n4Free = -1;
    private byte[][] node8s;   private int n8Next;   private int n8Free = -1;
    private byte[][] node16s;  private int n16Next;  private int n16Free = -1;
    private byte[][] node256s; private int n256Next; private int n256Free = -1;

    // 4-byte-aligned variable NodeP bump arena
    private byte[][] nodePChunks;
    private int nodePChunkIdx;
    private int nodePWordPos;

    private Object oldValue;
    private boolean found;

    public PopcntBurstArtMap(TierMode tierMode) {
        this(tierMode, DEFAULT_BURST_LIMIT, false);
    }

    public PopcntBurstArtMap(TierMode tierMode, int burstLimit) {
        this(tierMode, burstLimit, false);
    }

    public PopcntBurstArtMap(TierMode tierMode, int burstLimit, boolean deferredFold) {
        this.tierMode = Objects.requireNonNull(tierMode, "tierMode");
        this.useSwar8 = (tierMode == TierMode.SWAR8_VARP);
        this.useNode256 = (tierMode == TierMode.N4_N16_VARP_256);
        if (burstLimit < MIN_BURST_LIMIT || burstLimit > MAX_BURST_LIMIT) {
            throw new IllegalArgumentException("burstLimit out of range: " + burstLimit);
        }
        this.burstLimit = burstLimit;
        this.deferredFold = deferredFold;
    }

    public TierMode tierMode() { return tierMode; }
    public SuffixMode suffixMode() { return suffixMode; }
    public boolean isDeferredFold() { return deferredFold; }
    public void setDeferredFold(boolean deferredFold) { this.deferredFold = deferredFold; }

    @SuppressWarnings("unchecked")
    public static <V> PopcntBurstArtMap<V> fromObjectArrays(
            Object[] keys, Object[] values, TierMode tierMode, int burstLimit, boolean deferredFold) {
        PopcntBurstArtMap<V> map = new PopcntBurstArtMap<>(tierMode, burstLimit, deferredFold);
        for (int i = 0; i < keys.length; i++) {
            map.put((String) keys[i], (V) values[i]);
        }
        return map;
    }

    public static <V> PopcntBurstArtMap<V> fromStringArenaArt(
            StringArenaArtMap<V> art, TierMode tierMode, int burstLimit, SuffixMode mode) {
        PopcntBurstArtMap<V> map = new PopcntBurstArtMap<>(tierMode, burstLimit, false);
        if (art.isEmpty()) return map;
        int n = art.size();
        byte[][] rawKeys = new byte[n][];
        Object[] vals = new Object[n];
        int[] cursor = new int[1];
        boolean[] fast = {true};
        art.forEachRawBytesWithBranchDepth((buf, len, branchDepth, val) -> {
            byte[] copy = Arrays.copyOf(buf, len);
            if (fast[0]) {
                for (int i = 0; i < len; i++) {
                    int b = copy[i] & 0xFF;
                    if (b < 2 || b > 0x7F) { fast[0] = false; break; }
                }
            }
            int idx = cursor[0]++;
            rawKeys[idx] = copy;
            vals[idx] = val;
        });
        map.allFastAscii = fast[0];
        map.size = n;
        map.root = map.buildSortedSubtree(rawKeys, vals, 0, n, 0);
        map.trimLastNodePChunk();
        if (mode != SuffixMode.RAW) {
            map.applySuffixHope(mode);
        }
        return map;
    }

    @Override public int size() { return size; }
    @Override public boolean isEmpty() { return size == 0; }

    /* ===================== Hot-Path Lookup (0 B/op) ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public V get(Object key) {
        int cur = this.root;
        if (cur == TAG_EMPTY || !(key instanceof String s)) return null;
        if (!this.allFastAscii) return getSlow(cur, s);
        int slen = s.length();
        int depth = 0;
        while (true) {
            int tag = cur >>> TAG_SHIFT;
            int id = cur & ID_MASK;
            if (tag == TAG_NODEWH) return (V) getFromWhFastAscii(whNodes[id], s, slen, depth);
            if (tag == TAG_LEAF) {
                return matchLeafFast(id, s, slen, depth)
                        ? (V) leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK]
                        : null;
            }
            if (tag == TAG_NODE1) {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = matchNode1Fast(slab, base, s, slen, depth);
                if (len < 0) return null;
                depth += len;
                cur = (int) INT_LE.get(slab, base);
            } else {
                int b;
                if (depth < slen) {
                    char ch = s.charAt(depth);
                    if (ch < 2 || ch > 0x7F) return null;
                    b = ch;
                } else if (depth == slen) {
                    b = 0;
                } else {
                    return null;
                }
                cur = findChild(tag, id, b);
                if (cur == TAG_EMPTY) return null;
                depth++;
            }
        }
    }

    @Override
    public boolean containsKey(Object key) {
        int cur = this.root;
        if (cur == TAG_EMPTY || !(key instanceof String s)) return false;
        if (!this.allFastAscii) return containsSlow(cur, s);
        int slen = s.length();
        int depth = 0;
        while (true) {
            int tag = cur >>> TAG_SHIFT;
            int id = cur & ID_MASK;
            if (tag == TAG_NODEWH) return findSlotInWhFastAscii(whNodes[id], s, slen, depth) >= 0;
            if (tag == TAG_LEAF) return matchLeafFast(id, s, slen, depth);
            if (tag == TAG_NODE1) {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = matchNode1Fast(slab, base, s, slen, depth);
                if (len < 0) return false;
                depth += len;
                cur = (int) INT_LE.get(slab, base);
            } else {
                int b;
                if (depth < slen) {
                    char ch = s.charAt(depth);
                    if (ch < 2 || ch > 0x7F) return false;
                    b = ch;
                } else if (depth == slen) {
                    b = 0;
                } else {
                    return false;
                }
                cur = findChild(tag, id, b);
                if (cur == TAG_EMPTY) return false;
                depth++;
            }
        }
    }

    /** Ultra-compact branch lookup (~185 B bytecode, well under C2's 325 B FreqInlineSize). */
    private int findChild(int tag, int id, int b) {
        if (tag == TAG_NODEP) {
            byte[] slab = nodePChunks[id >>> NODEP_SHIFT];
            int base = (id & NODEP_WORD_MASK) << 2;
            int word = b >>> 6;
            long w = (long) LONG_LE.get(slab, base + 8 + (word << 3));
            if (((w >>> b) & 1L) == 0L) return TAG_EMPTY;
            int rank = (slab[base + word] & 0xFF) + Long.bitCount(w & ((1L << b) - 1L));
            return (int) INT_LE.get(slab, base + NODEP_HDR + (rank << 2));
        }
        if (tag == TAG_NODE4) { // also TAG_NODE8 in SWAR8_VARP mode
            if (useSwar8) {
                byte[] slab = node8s[id >>> N8_SHIFT];
                int base = (id & N8_MASK) * N8_STRIDE;
                long w = (long) LONG_LE.get(slab, base);
                long eq = w ^ ((b & 0xFFL) * SWAR_ONES);
                long m = (eq - SWAR_ONES) & ~eq & SWAR_HIGH;
                return m != 0L
                        ? (int) INT_LE.get(slab, base + 8 + ((Long.numberOfTrailingZeros(m) >>> 3) << 2))
                        : TAG_EMPTY;
            }
            byte[] slab = node4s[id >>> N4_SHIFT];
            int base = (id & N4_MASK) * N4_STRIDE;
            int k = (int) INT_LE.get(slab, base);
            if ((k & 0xFF) == b) return (int) INT_LE.get(slab, base + 4);
            if (((k >>> 8) & 0xFF) == b) return (int) INT_LE.get(slab, base + 8);
            if (((k >>> 16) & 0xFF) == b) return (int) INT_LE.get(slab, base + 12);
            if ((k >>> 24) == b) return (int) INT_LE.get(slab, base + 16);
            return TAG_EMPTY;
        }
        if (tag == TAG_NODE16) {
            byte[] slab = node16s[id >>> N16_SHIFT];
            int base = (id & N16_MASK) * N16_STRIDE;
            return ArenaArtMap.VECTOR_NODE16_ENABLED
                    ? VectorNode16Helper.findChildNode16(slab, base, b)
                    : findChildNode16Swar(slab, base, b);
        }
        byte[] slab = node256s[id >>> N256_SHIFT];
        int base = (id & N256_MASK) * N256_STRIDE;
        return (int) INT_LE.get(slab, base + 4 + (b << 2));
    }

    private static int findChildNode16Swar(byte[] slab, int base, int b) {
        long pat = (b & 0xFFL) * SWAR_ONES;
        long w0 = (long) LONG_LE.get(slab, base);
        long eq0 = w0 ^ pat;
        long m0 = (eq0 - SWAR_ONES) & ~eq0 & SWAR_HIGH;
        if (m0 != 0L) {
            int ch = (int) INT_LE.get(slab, base + 16 + ((Long.numberOfTrailingZeros(m0) >>> 3) << 2));
            if (ch != TAG_EMPTY) return ch;
        }
        long w1 = (long) LONG_LE.get(slab, base + 8);
        long eq1 = w1 ^ pat;
        long m1 = (eq1 - SWAR_ONES) & ~eq1 & SWAR_HIGH;
        if (m1 != 0L) {
            int ch = (int) INT_LE.get(slab, base + 48 + ((Long.numberOfTrailingZeros(m1) >>> 3) << 2));
            if (ch != TAG_EMPTY) return ch;
        }
        return TAG_EMPTY;
    }

    /* ===================== NodeWH SWAR Lookup (0 B/op) ===================== */

    private Object getFromWhFastAscii(NodeWH wh, String s, int slen, int depth) {
        if (depth > slen) return null;
        int rem = slen - depth;
        if (wh.isHope()) {
            int slot = findSlotInWhHopeAscii(wh, s, depth, rem);
            return slot >= 0 ? wh.vals[slot] : null;
        }
        int slot = findSlotInWhRawAscii(wh, s, depth, rem);
        return slot >= 0 ? wh.vals[slot] : null;
    }

    private int findSlotInWhFastAscii(NodeWH wh, String s, int slen, int depth) {
        if (depth > slen) return -1;
        int rem = slen - depth;
        return wh.isHope() ? findSlotInWhHopeAscii(wh, s, depth, rem) : findSlotInWhRawAscii(wh, s, depth, rem);
    }

    private int findSlotInWhRawAscii(NodeWH wh, String s, int depth, int rem) {
        int count = wh.count;
        if (count == 0) return -1;
        byte targetTag = tagOfAscii(s, depth, rem);
        long pattern = (targetTag & 0xFFL) * SWAR_ONES;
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
                if ((ol & WH_LEN_MASK) == rem && equalsAsciiBytes(buf, aBase + (ol >>> WH_LEN_BITS), s, depth, rem)) {
                    return slot;
                }
            }
        }
        return -1;
    }

    private int findSlotInWhHopeAscii(NodeWH wh, String s, int depth, int rem) {
        int count = wh.count;
        if (count == 0) return -1;
        byte targetTag = tagOfAscii(s, depth, rem);
        long pattern = (targetTag & 0xFFL) * SWAR_ONES;
        byte[] buf = wh.buf;
        int offBase = NodeWH.tagsBytes(wh.cap);
        int aBase = offBase + (wh.cap << 2);
        int encLen = -2;
        for (int base = 0; base < count; base += 8) {
            long word = (long) LONG_LE.get(buf, base);
            long diff = word ^ pattern;
            long mask = (diff - SWAR_ONES) & ~diff & SWAR_HIGH;
            while (mask != 0L) {
                int slot = base + (Long.numberOfTrailingZeros(mask) >>> 3);
                mask &= mask - 1L;
                if (slot >= count) break;
                if (encLen == -2) {
                    ensureProbeRaw(rem);
                    for (int i = 0; i < rem; i++) {
                        char ch = s.charAt(depth + i);
                        if (ch < 2 || ch > 0x7F) return -1;
                        probeRawBuf[i] = (byte) ch;
                    }
                    encLen = encodeToProbeBuf(probeRawBuf, 0, rem);
                    if (encLen < 0) return -1;
                }
                int ol = (int) INT_LE.get(buf, offBase + (slot << 2));
                if ((ol & WH_LEN_MASK) == encLen) {
                    int pos = aBase + (ol >>> WH_LEN_BITS);
                    if (Arrays.equals(buf, pos, pos + encLen, probeEncBuf, 0, encLen)) return slot;
                }
            }
        }
        return -1;
    }

    private int findSlotInWhBytes(NodeWH wh, byte tag, byte[] target, int targetOff, int targetLen) {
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

    private int findSlotInWhRawBytes(NodeWH wh, byte[] enc, int depth, int elen) {
        if (depth > elen) return -1;
        int rem = elen - depth;
        byte rawTag = tagOfBytes(enc, depth, rem);
        if (wh.isHope()) {
            int encLen = encodeToProbeBuf(enc, depth, rem);
            return encLen < 0 ? -1 : findSlotInWhBytes(wh, rawTag, probeEncBuf, 0, encLen);
        }
        return findSlotInWhBytes(wh, rawTag, enc, depth, rem);
    }

    private static boolean equalsAsciiBytes(byte[] buf, int pos, String s, int sOff, int len) {
        for (int i = 0; i < len; i++) {
            if ((buf[pos + i] & 0xFF) != s.charAt(sOff + i)) return false;
        }
        return true;
    }

    @SuppressWarnings("unchecked")
    private V getSlow(int cur, String s) {
        byte[] enc = encodeKey(s);
        int elen = enc.length;
        int depth = 0;
        while (true) {
            int tag = cur >>> TAG_SHIFT;
            int id = cur & ID_MASK;
            if (tag == TAG_NODEWH) {
                NodeWH wh = whNodes[id];
                int slot = findSlotInWhRawBytes(wh, enc, depth, elen);
                return slot >= 0 ? (V) wh.vals[slot] : null;
            }
            if (tag == TAG_LEAF) {
                return matchLeafBytes(id, enc, elen, depth)
                        ? (V) leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK]
                        : null;
            }
            if (tag == TAG_NODE1) {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = matchNode1Bytes(slab, base, enc, elen, depth);
                if (len < 0) return null;
                depth += len;
                cur = (int) INT_LE.get(slab, base);
            } else {
                int b = (depth < elen) ? (enc[depth] & 0xFF) : (depth == elen ? 0 : -1);
                if (b < 0) return null;
                cur = findChild(tag, id, b);
                if (cur == TAG_EMPTY) return null;
                depth++;
            }
        }
    }

    private boolean containsSlow(int cur, String s) {
        byte[] enc = encodeKey(s);
        int elen = enc.length;
        int depth = 0;
        while (true) {
            int tag = cur >>> TAG_SHIFT;
            int id = cur & ID_MASK;
            if (tag == TAG_NODEWH) return findSlotInWhRawBytes(whNodes[id], enc, depth, elen) >= 0;
            if (tag == TAG_LEAF) return matchLeafBytes(id, enc, elen, depth);
            if (tag == TAG_NODE1) {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = matchNode1Bytes(slab, base, enc, elen, depth);
                if (len < 0) return false;
                depth += len;
                cur = (int) INT_LE.get(slab, base);
            } else {
                int b = (depth < elen) ? (enc[depth] & 0xFF) : (depth == elen ? 0 : -1);
                if (b < 0) return false;
                cur = findChild(tag, id, b);
                if (cur == TAG_EMPTY) return false;
                depth++;
            }
        }
    }

    /* ===================== Put / Remove / Clear ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public V put(String key, V value) {
        Objects.requireNonNull(key, "null keys are not supported");
        found = false;
        oldValue = null;
        if (allFastAscii && !isFastAscii(key)) {
            if (hopeEncoder != null) downgradeAllWhToRaw();
            allFastAscii = false;
        }
        if (allFastAscii) {
            int slen = key.length();
            if (root == TAG_EMPTY) {
                int off = slen > 0 ? allocSuffixFromAscii(key, 0, slen) : SUFFIX_EMPTY;
                root = allocLeaf(value, off);
                size = 1;
                return null;
            }
            root = insertAscii(root, key, slen, value, 0);
        } else {
            byte[] enc = encodeKey(key);
            int elen = enc.length;
            if (root == TAG_EMPTY) {
                int off = elen > 0 ? allocSuffixFromBytes(enc, 0, elen) : SUFFIX_EMPTY;
                root = allocLeaf(value, off);
                size = 1;
                return null;
            }
            root = insertBytes(root, enc, elen, value, 0);
        }
        if (!found) size++;
        return (V) oldValue;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V remove(Object key) {
        if (root == TAG_EMPTY || !(key instanceof String s)) return null;
        found = false;
        oldValue = null;
        if (allFastAscii) {
            if (!isFastAscii(s)) return null;
            root = removeAscii(root, s, s.length(), 0);
        } else {
            byte[] enc = encodeKey(s);
            root = removeBytes(root, enc, enc.length, 0);
        }
        if (found) {
            size--;
            return (V) oldValue;
        }
        return null;
    }

    @Override
    public void clear() {
        root = TAG_EMPTY;
        size = 0;
        allFastAscii = true;
        suffixMode = SuffixMode.RAW;
        hopeEncoder = null;
        leafVals = null; leafOff = null; leafNext = 0; freeLeaves = null; freeLeafCount = 0;
        suffixChunks = null; sufChunkIdx = 0; sufChunkPos = 0;
        whNodes = null; whNext = 0; freeWhNodes = null; freeWhCount = 0;
        node1s = null; n1Next = 0; n1Free = -1;
        node4s = null; n4Next = 0; n4Free = -1;
        node8s = null; n8Next = 0; n8Free = -1;
        node16s = null; n16Next = 0; n16Free = -1;
        node256s = null; n256Next = 0; n256Free = -1;
        nodePChunks = null; nodePChunkIdx = 0; nodePWordPos = 0;
    }

    /* ===================== Insert & Radix Burst ===================== */

    private int insertAscii(int cur, String s, int slen, V value, int depth) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_NODEWH) return insertIntoWhAscii(cur, id, s, slen, value, depth);
        if (tag == TAG_LEAF) return promoteOrUpdateLeafAscii(cur, id, s, slen, value, depth);
        if (tag == TAG_NODE1) {
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int len = (int) INT_LE.get(slab, base + 4);
            long pfx0 = (long) LONG_LE.get(slab, base + 8);
            long pfx1 = len > 8 ? (long) LONG_LE.get(slab, base + 16) : 0L;
            int mismatch = firstMismatchNode1Ascii(s, slen, depth, len, pfx0, pfx1);
            if (mismatch < len) return splitNode1Ascii(id, slab, base, len, pfx0, pfx1, mismatch, s, slen, value, depth);
            int child = (int) INT_LE.get(slab, base);
            int nextChild = insertAscii(child, s, slen, value, depth + len);
            if (nextChild != child) INT_LE.set(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE, nextChild);
            return cur;
        }
        int b = (depth < slen) ? s.charAt(depth) : 0;
        int child = findChild(tag, id, b);
        if (child != TAG_EMPTY) {
            int nextChild = insertAscii(child, s, slen, value, depth + 1);
            if (nextChild != child) replaceChild(tag, id, b, nextChild);
            return cur;
        }
        int off = (depth + 1 < slen) ? allocSuffixFromAscii(s, depth + 1, slen - depth - 1) : SUFFIX_EMPTY;
        int newLeaf = allocLeaf(value, off);
        return addChild(tag, id, b, newLeaf);
    }

    private int promoteOrUpdateLeafAscii(int leafHandle, int leafId, String s, int slen, V value, int depth) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (depth > slen) {
            oldValue = leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
            leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = value;
            found = true;
            return leafHandle;
        }
        int remNew = slen - depth;
        int sufLen = 0; byte[] chunk = null; int dataPos = 0;
        if (off != SUFFIX_EMPTY) {
            chunk = suffixChunks[off >>> SUF_SHIFT];
            int pos = off & SUF_MASK;
            int b0 = chunk[pos] & 0xFF;
            sufLen = ((b0 & 0x80) == 0) ? b0 : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
            dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
        }
        int minLen = Math.min(sufLen, remNew);
        int lcp = 0;
        while (lcp < minLen && (chunk[dataPos + lcp] & 0xFF) == s.charAt(depth + lcp)) lcp++;
        if (lcp == sufLen && lcp == remNew) {
            oldValue = leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
            leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = value;
            found = true;
            return leafHandle;
        }
        int oldRemLen = sufLen - lcp;
        int newRemLen = remNew - lcp;
        if (deferredFold || oldRemLen > WH_LEN_MASK || newRemLen > WH_LEN_MASK) {
            int bOld = (lcp < sufLen) ? (chunk[dataPos + lcp] & 0xFF) : 0;
            int bNew = (lcp < remNew) ? s.charAt(depth + lcp) : 0;
            if (sufLen > 0) trimLeafSuffix(leafId, off, sufLen, (bOld == 0) ? sufLen : (lcp + 1));
            int newOff = (depth + lcp + 1 < slen) ? allocSuffixFromAscii(s, depth + lcp + 1, slen - depth - lcp - 1) : SUFFIX_EMPTY;
            int newLeaf = allocLeaf(value, newOff);
            int branch = allocSmallPair(bOld, leafHandle, bNew, newLeaf);
            return wrapNode1ChainAscii(branch, s, depth, lcp);
        }
        Object existingVal = leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        byte[] oldRem = oldRemLen > 0 ? Arrays.copyOfRange(chunk, dataPos + lcp, dataPos + sufLen) : EMPTY_BYTES;
        freeLeaf(leafId);
        int whHandle = createPairWhAscii(oldRem, existingVal, s, depth + lcp, newRemLen, value);
        return wrapNode1ChainAscii(whHandle, s, depth, lcp);
    }

    private int insertBytes(int cur, byte[] enc, int elen, V value, int depth) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_NODEWH) return insertIntoWhBytes(cur, id, enc, depth, elen - depth, value);
        if (tag == TAG_LEAF) return promoteOrUpdateLeafBytes(cur, id, enc, elen, value, depth);
        if (tag == TAG_NODE1) {
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int len = (int) INT_LE.get(slab, base + 4);
            long pfx0 = (long) LONG_LE.get(slab, base + 8);
            long pfx1 = len > 8 ? (long) LONG_LE.get(slab, base + 16) : 0L;
            int mismatch = firstMismatchNode1Bytes(enc, elen, depth, len, pfx0, pfx1);
            if (mismatch < len) return splitNode1Bytes(id, slab, base, len, pfx0, pfx1, mismatch, enc, elen, value, depth);
            int child = (int) INT_LE.get(slab, base);
            int nextChild = insertBytes(child, enc, elen, value, depth + len);
            if (nextChild != child) INT_LE.set(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE, nextChild);
            return cur;
        }
        int b = (depth < elen) ? (enc[depth] & 0xFF) : 0;
        int child = findChild(tag, id, b);
        if (child != TAG_EMPTY) {
            int nextChild = insertBytes(child, enc, elen, value, depth + 1);
            if (nextChild != child) replaceChild(tag, id, b, nextChild);
            return cur;
        }
        int off = (depth + 1 < elen) ? allocSuffixFromBytes(enc, depth + 1, elen - depth - 1) : SUFFIX_EMPTY;
        int newLeaf = allocLeaf(value, off);
        return addChild(tag, id, b, newLeaf);
    }

    private int promoteOrUpdateLeafBytes(int leafHandle, int leafId, byte[] enc, int elen, V value, int depth) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (depth > elen) {
            oldValue = leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
            leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = value;
            found = true;
            return leafHandle;
        }
        int remNew = elen - depth;
        int sufLen = 0; byte[] chunk = null; int dataPos = 0;
        if (off != SUFFIX_EMPTY) {
            chunk = suffixChunks[off >>> SUF_SHIFT];
            int pos = off & SUF_MASK;
            int b0 = chunk[pos] & 0xFF;
            sufLen = ((b0 & 0x80) == 0) ? b0 : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
            dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
        }
        int minLen = Math.min(sufLen, remNew);
        int lcp = 0;
        while (lcp < minLen && chunk[dataPos + lcp] == enc[depth + lcp]) lcp++;
        if (lcp == sufLen && lcp == remNew) {
            oldValue = leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
            leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = value;
            found = true;
            return leafHandle;
        }
        int oldRemLen = sufLen - lcp;
        int newRemLen = remNew - lcp;
        if (deferredFold || oldRemLen > WH_LEN_MASK || newRemLen > WH_LEN_MASK) {
            int bOld = (lcp < sufLen) ? (chunk[dataPos + lcp] & 0xFF) : 0;
            int bNew = (lcp < remNew) ? (enc[depth + lcp] & 0xFF) : 0;
            if (sufLen > 0) trimLeafSuffix(leafId, off, sufLen, (bOld == 0) ? sufLen : (lcp + 1));
            int newOff = (depth + lcp + 1 < elen) ? allocSuffixFromBytes(enc, depth + lcp + 1, elen - depth - lcp - 1) : SUFFIX_EMPTY;
            int newLeaf = allocLeaf(value, newOff);
            int branch = allocSmallPair(bOld, leafHandle, bNew, newLeaf);
            return wrapNode1ChainBytes(branch, enc, depth, lcp);
        }
        Object existingVal = leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        byte[] oldRem = oldRemLen > 0 ? Arrays.copyOfRange(chunk, dataPos + lcp, dataPos + sufLen) : EMPTY_BYTES;
        freeLeaf(leafId);
        int whHandle = createPairWhBytes(oldRem, existingVal, enc, depth + lcp, newRemLen, value);
        return wrapNode1ChainBytes(whHandle, enc, depth, lcp);
    }

    private int createPairWhAscii(byte[] s1, Object v1, String s2, int off2, int len2, Object v2) {
        if (hopeEncoder != null) {
            byte[] b2 = new byte[len2];
            for (int i = 0; i < len2; i++) b2[i] = (byte) s2.charAt(off2 + i);
            return createPairWhBytes(s1, v1, b2, 0, len2, v2);
        }
        int whId = allocWh(4, Math.max(16, s1.length + len2 + 12), false, false);
        NodeWH wh = whNodes[whId];
        wh.appendEntry(tagOfBytes(s1, 0, s1.length), s1, 0, s1.length, v1, burstLimit);
        wh.appendEntryAscii(tagOfAscii(s2, off2, len2), s2, off2, len2, v2, burstLimit);
        return makeHandle(TAG_NODEWH, whId);
    }

    private int createPairWhBytes(byte[] s1, Object v1, byte[] s2, int off2, int len2, Object v2) {
        byte t1 = tagOfBytes(s1, 0, s1.length);
        byte t2 = tagOfBytes(s2, off2, len2);
        if (hopeEncoder != null) {
            int e1Len = encodeToProbeBuf(s1, 0, s1.length);
            byte[] e1 = e1Len >= 0 ? Arrays.copyOf(probeEncBuf, e1Len) : null;
            int e2Len = e1 != null ? encodeToProbeBuf(s2, off2, len2) : -1;
            if (e1 != null && e2Len >= 0 && e1Len <= WH_LEN_MASK && e2Len <= WH_LEN_MASK) {
                int whId = allocWh(4, Math.max(16, e1Len + e2Len + 12), false, true);
                NodeWH wh = whNodes[whId];
                wh.appendEntry(t1, e1, 0, e1Len, v1, burstLimit);
                wh.appendEntry(t2, probeEncBuf, 0, e2Len, v2, burstLimit);
                return makeHandle(TAG_NODEWH, whId);
            }
            downgradeAllWhToRaw();
        }
        int whId = allocWh(4, Math.max(16, s1.length + len2 + 12), false, false);
        NodeWH wh = whNodes[whId];
        wh.appendEntry(t1, s1, 0, s1.length, v1, burstLimit);
        wh.appendEntry(t2, s2, off2, len2, v2, burstLimit);
        return makeHandle(TAG_NODEWH, whId);
    }

    private int insertIntoWhAscii(int whHandle, int whId, String s, int slen, V value, int depth) {
        NodeWH wh = whNodes[whId];
        int rem = slen - depth;
        if (wh.isHope()) {
            ensureProbeRaw(rem);
            for (int i = 0; i < rem; i++) probeRawBuf[i] = (byte) s.charAt(depth + i);
            return insertIntoWhBytes(whHandle, whId, probeRawBuf, 0, rem, value);
        }
        int existingSlot = findSlotInWhFastAscii(wh, s, slen, depth);
        if (existingSlot >= 0) {
            oldValue = wh.vals[existingSlot];
            wh.vals[existingSlot] = value;
            found = true;
            return whHandle;
        }
        if (wh.count < burstLimit && rem <= WH_LEN_MASK) {
            wh.appendEntryAscii(tagOfAscii(s, depth, rem), s, depth, rem, value, burstLimit);
            return whHandle;
        }
        byte[] newRaw = new byte[rem];
        for (int i = 0; i < rem; i++) newRaw[i] = (byte) s.charAt(depth + i);
        return burstNodeWh(whId, newRaw, value);
    }

    private int insertIntoWhBytes(int whHandle, int whId, byte[] raw, int rawOff, int rawLen, V value) {
        NodeWH wh = whNodes[whId];
        byte rawTag = tagOfBytes(raw, rawOff, rawLen);
        if (wh.isHope()) {
            int encLen = encodeToProbeBuf(raw, rawOff, rawLen);
            if (encLen < 0 || encLen > WH_LEN_MASK) {
                downgradeAllWhToRaw();
                wh = whNodes[whId];
            } else {
                int existingSlot = findSlotInWhBytes(wh, rawTag, probeEncBuf, 0, encLen);
                if (existingSlot >= 0) {
                    oldValue = wh.vals[existingSlot];
                    wh.vals[existingSlot] = value;
                    found = true;
                    return whHandle;
                }
                if (wh.count < burstLimit) {
                    wh.appendEntry(rawTag, probeEncBuf, 0, encLen, value, burstLimit);
                    return whHandle;
                }
                byte[] newRaw = rawLen > 0 ? Arrays.copyOfRange(raw, rawOff, rawOff + rawLen) : EMPTY_BYTES;
                return burstNodeWh(whId, newRaw, value);
            }
        }
        int existingSlot = findSlotInWhBytes(wh, rawTag, raw, rawOff, rawLen);
        if (existingSlot >= 0) {
            oldValue = wh.vals[existingSlot];
            wh.vals[existingSlot] = value;
            found = true;
            return whHandle;
        }
        if (wh.count < burstLimit && rawLen <= WH_LEN_MASK) {
            wh.appendEntry(rawTag, raw, rawOff, rawLen, value, burstLimit);
            return whHandle;
        }
        byte[] newRaw = rawLen > 0 ? Arrays.copyOfRange(raw, rawOff, rawOff + rawLen) : EMPTY_BYTES;
        return burstNodeWh(whId, newRaw, value);
    }

    private int burstNodeWh(int whId, byte[] newRaw, Object newVal) {
        NodeWH wh = whNodes[whId];
        int oldCount = wh.count;
        int n = oldCount + 1;
        byte[][] rawSufs = new byte[n][];
        Object[] vals = new Object[n];
        extractWhRawEntries(wh, rawSufs, vals);
        rawSufs[oldCount] = newRaw;
        vals[oldCount] = newVal;
        freeWh(whId);
        return burstEntries(rawSufs, vals, 0, n);
    }

    private int burstEntries(byte[][] rawSufs, Object[] vals, int startDepth, int n) {
        byte[] first = rawSufs[0];
        int common = first.length - startDepth;
        for (int i = 1; i < n && common > 0; i++) {
            byte[] s = rawSufs[i];
            int max = Math.min(common, s.length - startDepth);
            int k = 0;
            while (k < max && first[startDepth + k] == s[startDepth + k]) k++;
            common = k;
        }
        int branchDepth = startDepth + common;
        int[] bucketCounts = new int[256];
        int[] bucketHeads = new int[256];
        Arrays.fill(bucketHeads, -1);
        int[] nextInBucket = new int[n];
        int distinctBytes = 0;
        for (int i = 0; i < n; i++) {
            byte[] s = rawSufs[i];
            int b = (s.length == branchDepth) ? 0 : (s[branchDepth] & 0xFF);
            if (bucketCounts[b] == 0) distinctBytes++;
            bucketCounts[b]++;
            nextInBucket[i] = bucketHeads[b];
            bucketHeads[b] = i;
        }

        int[] childBytes = new int[distinctBytes];
        int[] childHandles = new int[distinctBytes];
        int ci = 0;
        for (int b = 0; b < 256; b++) {
            int cnt = bucketCounts[b];
            if (cnt == 0) continue;
            childBytes[ci] = b;
            if (cnt == 1) {
                int idx = bucketHeads[b];
                byte[] s = rawSufs[idx];
                int remOff = (b == 0) ? branchDepth : (branchDepth + 1);
                int remLen = s.length - remOff;
                int sufOff = remLen > 0 ? allocSuffixFromBytes(s, remOff, remLen) : SUFFIX_EMPTY;
                childHandles[ci] = allocLeaf(vals[idx], sufOff);
            } else {
                byte[][] bSufs = new byte[cnt][];
                Object[] bVals = new Object[cnt];
                int k = 0;
                for (int idx = bucketHeads[b]; idx != -1; idx = nextInBucket[idx]) {
                    bSufs[k] = rawSufs[idx]; bVals[k] = vals[idx]; k++;
                }
                int childStart = branchDepth + 1;
                byte[] bf = bSufs[0];
                int blcp = bf.length - childStart;
                for (int i = 1; i < cnt && blcp > 0; i++) {
                    byte[] bs = bSufs[i];
                    int max = Math.min(blcp, bs.length - childStart);
                    int m = 0;
                    while (m < max && bf[childStart + m] == bs[childStart + m]) m++;
                    blcp = m;
                }
                int leafStart = childStart + blcp;
                boolean oversized = false;
                int totalBytes = 0;
                for (int i = 0; i < cnt; i++) {
                    int rlen = bSufs[i].length - leafStart;
                    if (rlen > WH_LEN_MASK) { oversized = true; break; }
                    totalBytes += rlen;
                }
                int childHandle = oversized
                        ? burstEntries(bSufs, bVals, leafStart, cnt)
                        : buildWhFromRaw(bSufs, bVals, cnt, leafStart, totalBytes, false);
                childHandles[ci] = wrapNode1ChainBytes(childHandle, bf, childStart, blcp);
            }
            ci++;
        }
        int branch = allocBranchFromSorted(childBytes, childHandles, distinctBytes, false);
        return wrapNode1ChainBytes(branch, first, startDepth, common);
    }

    private int buildWhFromRaw(byte[][] rawSufs, Object[] vals, int cnt, int startOff,
                               int totalRawBytes, boolean exactCompact) {
        if (hopeEncoder != null) {
            byte[][] encSufs = new byte[cnt][];
            byte[] rawTags = new byte[cnt];
            int totalEnc = 0;
            boolean ok = true;
            for (int i = 0; i < cnt; i++) {
                byte[] s = rawSufs[i];
                int rlen = s.length - startOff;
                rawTags[i] = tagOfBytes(s, startOff, rlen);
                int elen = encodeToProbeBuf(s, startOff, rlen);
                if (elen < 0 || elen > WH_LEN_MASK) { ok = false; break; }
                encSufs[i] = Arrays.copyOf(probeEncBuf, elen);
                totalEnc += elen;
            }
            if (ok) {
                int initCap = exactCompact ? cnt : Math.min(burstLimit, cnt + Math.max(2, cnt >>> 2));
                int initArena = exactCompact ? totalEnc : (totalEnc + Math.max(16, totalEnc >>> 2));
                int whId = allocWh(initCap, initArena, exactCompact, true);
                NodeWH wh = whNodes[whId];
                for (int i = 0; i < cnt; i++) {
                    byte[] e = encSufs[i];
                    wh.appendEntry(rawTags[i], e, 0, e.length, vals[i], burstLimit);
                }
                wh.setSorted(exactCompact);
                return makeHandle(TAG_NODEWH, whId);
            }
            downgradeAllWhToRaw();
        }
        int initCap = exactCompact ? cnt : Math.min(burstLimit, cnt + Math.max(2, cnt >>> 2));
        int initArena = exactCompact ? totalRawBytes : (totalRawBytes + Math.max(16, totalRawBytes >>> 2));
        int whId = allocWh(initCap, initArena, exactCompact, false);
        NodeWH wh = whNodes[whId];
        for (int i = 0; i < cnt; i++) {
            byte[] s = rawSufs[i];
            int rlen = s.length - startOff;
            wh.appendEntry(tagOfBytes(s, startOff, rlen), s, startOff, rlen, vals[i], burstLimit);
        }
        wh.setSorted(exactCompact);
        return makeHandle(TAG_NODEWH, whId);
    }

    private void extractWhRawEntries(NodeWH wh, byte[][] outRaw, Object[] outVals) {
        int count = wh.count;
        int offBase = NodeWH.tagsBytes(wh.cap);
        int aBase = offBase + (wh.cap << 2);
        byte[] buf = wh.buf;
        HopeEncoder enc = wh.isHope() ? this.hopeEncoder : null;
        byte[] decScratch = (enc != null) ? new byte[1024] : null;
        for (int i = 0; i < count; i++) {
            int ol = (int) INT_LE.get(buf, offBase + (i << 2));
            int off = ol >>> WH_LEN_BITS;
            int len = ol & WH_LEN_MASK;
            if (enc != null) {
                int need = Math.max(32, len * 4 + 32);
                if (decScratch.length < need) decScratch = new byte[need];
                int rawLen = enc.decodeBytesInto(buf, aBase + off, len, decScratch, 0);
                outRaw[i] = rawLen > 0 ? Arrays.copyOf(decScratch, rawLen) : EMPTY_BYTES;
            } else {
                outRaw[i] = len > 0 ? Arrays.copyOfRange(buf, aBase + off, aBase + off + len) : EMPTY_BYTES;
            }
            outVals[i] = wh.vals[i];
        }
    }

    /* ===================== Remove ===================== */

    private int removeAscii(int cur, String s, int slen, int depth) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_NODEWH) {
            NodeWH wh = whNodes[id];
            int slot = findSlotInWhFastAscii(wh, s, slen, depth);
            return slot < 0 ? cur : removeSlotFromWh(cur, id, wh, slot);
        }
        if (tag == TAG_LEAF) {
            if (!matchLeafFast(id, s, slen, depth)) return cur;
            oldValue = leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK];
            found = true;
            freeLeaf(id);
            return TAG_EMPTY;
        }
        if (tag == TAG_NODE1) {
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int len = matchNode1Fast(slab, base, s, slen, depth);
            if (len < 0) return cur;
            int child = (int) INT_LE.get(slab, base);
            int nextChild = removeAscii(child, s, slen, depth + len);
            if (!found) return cur;
            return fixNode1AfterRemove(id, nextChild);
        }
        int b = (depth < slen) ? s.charAt(depth) : (depth == slen ? 0 : -1);
        if (b < 0) return cur;
        int child = findChild(tag, id, b);
        if (child == TAG_EMPTY) return cur;
        int nextChild = removeAscii(child, s, slen, depth + 1);
        if (!found) return cur;
        if (nextChild == TAG_EMPTY) return removeChild(tag, id, b);
        if (nextChild != child) replaceChild(tag, id, b, nextChild);
        return cur;
    }

    private int removeBytes(int cur, byte[] enc, int elen, int depth) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_NODEWH) {
            NodeWH wh = whNodes[id];
            int slot = findSlotInWhRawBytes(wh, enc, depth, elen);
            return slot < 0 ? cur : removeSlotFromWh(cur, id, wh, slot);
        }
        if (tag == TAG_LEAF) {
            if (!matchLeafBytes(id, enc, elen, depth)) return cur;
            oldValue = leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK];
            found = true;
            freeLeaf(id);
            return TAG_EMPTY;
        }
        if (tag == TAG_NODE1) {
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int len = matchNode1Bytes(slab, base, enc, elen, depth);
            if (len < 0) return cur;
            int child = (int) INT_LE.get(slab, base);
            int nextChild = removeBytes(child, enc, elen, depth + len);
            if (!found) return cur;
            return fixNode1AfterRemove(id, nextChild);
        }
        int b = (depth < elen) ? (enc[depth] & 0xFF) : (depth == elen ? 0 : -1);
        if (b < 0) return cur;
        int child = findChild(tag, id, b);
        if (child == TAG_EMPTY) return cur;
        int nextChild = removeBytes(child, enc, elen, depth + 1);
        if (!found) return cur;
        if (nextChild == TAG_EMPTY) return removeChild(tag, id, b);
        if (nextChild != child) replaceChild(tag, id, b, nextChild);
        return cur;
    }

    private int removeSlotFromWh(int whHandle, int whId, NodeWH wh, int slot) {
        oldValue = wh.vals[slot];
        found = true;
        int last = wh.count - 1;
        int offBase = NodeWH.tagsBytes(wh.cap);
        int removedOl = (int) INT_LE.get(wh.buf, offBase + (slot << 2));
        wh.addDeadBytes(removedOl & WH_LEN_MASK);
        if (slot < last) {
            wh.buf[slot] = wh.buf[last];
            INT_LE.set(wh.buf, offBase + (slot << 2), (int) INT_LE.get(wh.buf, offBase + (last << 2)));
            wh.vals[slot] = wh.vals[last];
            wh.setSorted(false);
        }
        wh.buf[last] = 0;
        wh.vals[last] = null;
        wh.count = last;
        if (last == 0) { freeWh(whId); return TAG_EMPTY; }
        if (last == 1) {
            int remOl = (int) INT_LE.get(wh.buf, offBase);
            int remOff = remOl >>> WH_LEN_BITS;
            int remLen = remOl & WH_LEN_MASK;
            int aBase = offBase + (wh.cap << 2);
            Object remVal = wh.vals[0];
            int leafSufOff;
            if (wh.isHope() && hopeEncoder != null) {
                byte[] dec = new byte[Math.max(32, remLen * 4 + 32)];
                int rawLen = hopeEncoder.decodeBytesInto(wh.buf, aBase + remOff, remLen, dec, 0);
                leafSufOff = rawLen > 0 ? allocSuffixFromBytes(dec, 0, rawLen) : SUFFIX_EMPTY;
            } else {
                leafSufOff = remLen > 0 ? allocSuffixFromBytes(wh.buf, aBase + remOff, remLen) : SUFFIX_EMPTY;
            }
            freeWh(whId);
            return allocLeaf(remVal, leafSufOff);
        }
        if (wh.deadBytes() > (wh.arenaPos >>> 1)) {
            wh.compactBufInPlace(wh.cap, Math.max(16, wh.arenaPos - wh.deadBytes()));
        }
        return whHandle;
    }

    /* ===================== Compact & Optional Suffix-HOPE ===================== */

    public void compact() {
        compact(this.suffixMode);
    }

    public void compact(SuffixMode mode) {
        Objects.requireNonNull(mode, "mode");
        if (root == TAG_EMPTY) {
            this.deferredFold = false;
            this.suffixMode = mode;
            this.hopeEncoder = null;
            return;
        }
        int n = this.size;
        byte[][] rawKeys = new byte[n][];
        Object[] vals = new Object[n];
        int[] cursor = new int[1];
        collectAllRawSorted(root, new byte[256], 0, rawKeys, vals, cursor);
        boolean savedFast = this.allFastAscii;
        clear();
        this.deferredFold = false;
        this.allFastAscii = savedFast;
        this.size = n;
        this.root = buildSortedSubtree(rawKeys, vals, 0, n, 0);
        trimLastNodePChunk();
        if (mode != SuffixMode.RAW) {
            applySuffixHope(mode);
        }
    }

    private int buildSortedSubtree(byte[][] rawKeys, Object[] vals, int lo, int hi, int depth) {
        int count = hi - lo;
        if (count == 0) return TAG_EMPTY;
        if (count == 1) {
            byte[] k = rawKeys[lo];
            int rem = k.length - depth;
            int off = rem > 0 ? allocSuffixFromBytes(k, depth, rem) : SUFFIX_EMPTY;
            return allocLeaf(vals[lo], off);
        }
        byte[] first = rawKeys[lo];
        byte[] last = rawKeys[hi - 1];
        int maxLcp = Math.min(first.length, last.length) - depth;
        int lcp = 0;
        while (lcp < maxLcp && first[depth + lcp] == last[depth + lcp]) lcp++;
        int nextDepth = depth + lcp;

        if (count <= burstLimit) {
            boolean oversized = false;
            int totalBytes = 0;
            for (int i = lo; i < hi; i++) {
                int rlen = rawKeys[i].length - nextDepth;
                if (rlen > WH_LEN_MASK) { oversized = true; break; }
                totalBytes += rlen;
            }
            if (!oversized) {
                int whId = allocWh(count, totalBytes, true, false);
                NodeWH wh = whNodes[whId];
                for (int i = lo; i < hi; i++) {
                    byte[] k = rawKeys[i];
                    int rlen = k.length - nextDepth;
                    wh.appendEntry(tagOfBytes(k, nextDepth, rlen), k, nextDepth, rlen, vals[i], burstLimit);
                }
                wh.setSorted(true);
                return wrapNode1ChainBytes(makeHandle(TAG_NODEWH, whId), first, depth, lcp);
            }
        }

        int[] childBytes = new int[256];
        int[] childHandles = new int[256];
        int nc = 0;
        int i = lo;
        while (i < hi) {
            byte[] k = rawKeys[i];
            int b = (k.length == nextDepth) ? 0 : (k[nextDepth] & 0xFF);
            int j = i + 1;
            if (b != 0) {
                while (j < hi && rawKeys[j].length > nextDepth && (rawKeys[j][nextDepth] & 0xFF) == b) j++;
            }
            childBytes[nc] = b;
            childHandles[nc] = (b == 0) ? allocLeaf(vals[i], SUFFIX_EMPTY) : buildSortedSubtree(rawKeys, vals, i, j, nextDepth + 1);
            nc++;
            i = j;
        }
        int branch = allocBranchFromSorted(childBytes, childHandles, nc, true);
        return wrapNode1ChainBytes(branch, first, depth, lcp);
    }

    private void applySuffixHope(SuffixMode mode) {
        long[] freq = new long[256];
        int totalEntries = 0;
        for (int id = 0; id < whNext; id++) {
            NodeWH wh = whNodes[id];
            if (wh == null || wh.count == 0) continue;
            int offBase = NodeWH.tagsBytes(wh.cap);
            int aBase = offBase + (wh.cap << 2);
            byte[] buf = wh.buf;
            for (int i = 0; i < wh.count; i++) {
                int ol = (int) INT_LE.get(buf, offBase + (i << 2));
                int pos = aBase + (ol >>> WH_LEN_BITS);
                int len = ol & WH_LEN_MASK;
                for (int j = 0; j < len; j++) freq[buf[pos + j] & 0xFF]++;
                totalEntries++;
            }
        }
        if (totalEntries == 0) {
            this.suffixMode = mode;
            this.hopeEncoder = null;
            return;
        }
        HopeEncoder enc;
        if (mode == SuffixMode.SUFFIX_HOPE_SC) {
            enc = HopeEncoder.trainSingleCharFromHistogram(freq, allFastAscii);
        } else {
            int maxSampleBytes = (mode == SuffixMode.SUFFIX_ONPAIR16_HOPE) ? (256 * 1024)
                    : (mode == SuffixMode.SUFFIX_OPT_HOPE ? (128 * 1024) : (64 * 1024));
            int targetSamples = (mode == SuffixMode.SUFFIX_ONPAIR16_HOPE) ? 4096 : 2048;
            int step = Math.max(1, totalEntries / targetSamples);
            byte[][] samples = new byte[Math.min(totalEntries, 4096)][];
            int sc = 0, sBytes = 0, cursor = 0;
            for (int id = 0; id < whNext && sc < samples.length && sBytes < maxSampleBytes; id++) {
                NodeWH wh = whNodes[id];
                if (wh == null || wh.count == 0) continue;
                int offBase = NodeWH.tagsBytes(wh.cap);
                int aBase = offBase + (wh.cap << 2);
                byte[] buf = wh.buf;
                for (int i = 0; i < wh.count && sc < samples.length && sBytes < maxSampleBytes; i++) {
                    if ((cursor++ % step) == 0) {
                        int ol = (int) INT_LE.get(buf, offBase + (i << 2));
                        int pos = aBase + (ol >>> WH_LEN_BITS);
                        int len = ol & WH_LEN_MASK;
                        samples[sc++] = Arrays.copyOfRange(buf, pos, pos + len);
                        sBytes += len;
                    }
                }
            }
            enc = switch (mode) {
                case SUFFIX_HOPE_ALM -> HopeEncoder.trainAlmFromArtSeeds(freq, null, samples, sc, totalEntries, allFastAscii);
                case SUFFIX_OPT_HOPE -> HopeEncoder.trainOptHopeFromSamples(samples, sc, freq, allFastAscii, HopeEncoder.Mode.OPT_HOPE_12);
                case SUFFIX_ONPAIR16_HOPE -> HopeEncoder.trainOnPair16HopeFromSamples(samples, sc, freq, allFastAscii);
                default -> throw new AssertionError();
            };
        }
        this.hopeEncoder = enc;
        this.suffixMode = mode;

        for (int id = 0; id < whNext; id++) {
            NodeWH wh = whNodes[id];
            if (wh == null || wh.count == 0) continue;
            int cnt = wh.count;
            int offBase = NodeWH.tagsBytes(wh.cap);
            int aBase = offBase + (wh.cap << 2);
            byte[] oldBuf = wh.buf;
            byte[][] encSufs = new byte[cnt][];
            int totalEnc = 0;
            boolean ok = true;
            for (int i = 0; i < cnt; i++) {
                int ol = (int) INT_LE.get(oldBuf, offBase + (i << 2));
                int pos = aBase + (ol >>> WH_LEN_BITS);
                int len = ol & WH_LEN_MASK;
                int elen = encodeToProbeBuf(oldBuf, pos, len);
                if (elen < 0 || elen > WH_LEN_MASK) { ok = false; break; }
                encSufs[i] = Arrays.copyOf(probeEncBuf, elen);
                totalEnc += elen;
            }
            if (!ok) { downgradeAllWhToRaw(); return; }
            boolean wasSorted = wh.isSorted();
            NodeWH packed = new NodeWH(cnt, totalEnc, wasSorted, true);
            for (int i = 0; i < cnt; i++) {
                byte[] e = encSufs[i];
                packed.appendEntry(oldBuf[i], e, 0, e.length, wh.vals[i], burstLimit);
            }
            packed.setSorted(wasSorted);
            whNodes[id] = packed;
        }
    }

    private void downgradeAllWhToRaw() {
        HopeEncoder enc = this.hopeEncoder;
        if (enc == null) { this.suffixMode = SuffixMode.RAW; return; }
        byte[] decScratch = new byte[1024];
        for (int id = 0; id < whNext; id++) {
            NodeWH wh = whNodes[id];
            if (wh == null || !wh.isHope()) continue;
            int cnt = wh.count;
            int offBase = NodeWH.tagsBytes(wh.cap);
            int aBase = offBase + (wh.cap << 2);
            byte[] oldBuf = wh.buf;
            byte[][] rawSufs = new byte[cnt][];
            int totalRaw = 0;
            for (int i = 0; i < cnt; i++) {
                int ol = (int) INT_LE.get(oldBuf, offBase + (i << 2));
                int pos = aBase + (ol >>> WH_LEN_BITS);
                int len = ol & WH_LEN_MASK;
                int need = Math.max(32, len * 4 + 32);
                if (decScratch.length < need) decScratch = new byte[need];
                int rlen = enc.decodeBytesInto(oldBuf, pos, len, decScratch, 0);
                rawSufs[i] = rlen > 0 ? Arrays.copyOf(decScratch, rlen) : EMPTY_BYTES;
                totalRaw += rlen;
            }
            NodeWH rawWh = new NodeWH(cnt, totalRaw, wh.isSorted(), false);
            for (int i = 0; i < cnt; i++) {
                byte[] r = rawSufs[i];
                rawWh.appendEntry(tagOfBytes(r, 0, r.length), r, 0, r.length, wh.vals[i], burstLimit);
            }
            rawWh.setSorted(wh.isSorted());
            whNodes[id] = rawWh;
        }
        this.hopeEncoder = null;
        this.suffixMode = SuffixMode.RAW;
    }

    /* ===================== Node4 / Node8 / Node16 / Variable NodeP / Node256 Ops ===================== */

    private int allocSmallPair(int b1, int h1, int b2, int h2) {
        if (useSwar8) {
            int id = allocNode8Id();
            byte[] slab = node8s[id >>> N8_SHIFT];
            int base = (id & N8_MASK) * N8_STRIDE;
            Arrays.fill(slab, base, base + N8_STRIDE, (byte) 0);
            slab[base] = (byte) b1;
            slab[base + 1] = (byte) b2;
            INT_LE.set(slab, base + 8, h1);
            INT_LE.set(slab, base + 12, h2);
            return makeHandle(TAG_NODE8, id);
        }
        int id = allocNode4Id();
        byte[] slab = node4s[id >>> N4_SHIFT];
        int base = (id & N4_MASK) * N4_STRIDE;
        Arrays.fill(slab, base, base + N4_STRIDE, (byte) 0);
        slab[base] = (byte) b1;
        slab[base + 1] = (byte) b2;
        INT_LE.set(slab, base + 4, h1);
        INT_LE.set(slab, base + 8, h2);
        return makeHandle(TAG_NODE4, id);
    }

    private static int readNodePCount(byte[] slab, int base) {
        return (slab[base + 4] & 0xFF) | ((slab[base + 5] & 0xFF) << 8);
    }

    private static int readNodePCap(byte[] slab, int base) {
        return (slab[base + 6] & 0xFF) | ((slab[base + 7] & 0xFF) << 8);
    }

    private static void writeNodePHeader(byte[] slab, int base, int cnt, int cap, long[] bm) {
        int c0 = Long.bitCount(bm[0]);
        int c1 = c0 + Long.bitCount(bm[1]);
        int c2 = c1 + Long.bitCount(bm[2]);
        slab[base] = 0;
        slab[base + 1] = (byte) c0;
        slab[base + 2] = (byte) c1;
        slab[base + 3] = (byte) c2;
        slab[base + 4] = (byte) cnt;
        slab[base + 5] = (byte) (cnt >>> 8);
        slab[base + 6] = (byte) cap;
        slab[base + 7] = (byte) (cap >>> 8);
        LONG_LE.set(slab, base + 8, bm[0]);
        LONG_LE.set(slab, base + 16, bm[1]);
        LONG_LE.set(slab, base + 24, bm[2]);
        LONG_LE.set(slab, base + 32, bm[3]);
    }

    private static int nextNodePCap(int need) {
        if (need <= 16) return 16;
        if (need <= 24) return 24;
        if (need <= 32) return 32;
        if (need <= 48) return 48;
        if (need <= 64) return 64;
        if (need <= 96) return 96;
        if (need <= 128) return 128;
        if (need <= 192) return 192;
        return 256;
    }

    private int allocNodeP(int cap) {
        int words = (NODEP_HDR >>> 2) + cap;
        if (nodePChunks == null) {
            nodePChunks = new byte[8][];
            nodePChunks[0] = new byte[NODEP_CHUNK_BYTES];
            nodePChunkIdx = 0;
            nodePWordPos = 0;
        }
        if (nodePWordPos + words > (nodePChunks[nodePChunkIdx].length >>> 2)) {
            nodePChunkIdx++;
            if (nodePChunkIdx >= nodePChunks.length) {
                nodePChunks = Arrays.copyOf(nodePChunks, nodePChunks.length << 1);
            }
            nodePChunks[nodePChunkIdx] = new byte[NODEP_CHUNK_BYTES];
            nodePWordPos = 0;
        }
        int wordOff = nodePWordPos;
        nodePWordPos += words;
        return (nodePChunkIdx << NODEP_SHIFT) | wordOff;
    }

    private void trimLastNodePChunk() {
        if (nodePChunks != null && nodePWordPos > 0) {
            byte[] last = nodePChunks[nodePChunkIdx];
            int exactBytes = nodePWordPos << 2;
            if (last.length > exactBytes) {
                nodePChunks[nodePChunkIdx] = Arrays.copyOf(last, exactBytes);
            }
        }
    }

    private int allocBranchFromSorted(int[] childBytes, int[] childHandles, int count, boolean exactCompact) {
        if (useSwar8) {
            if (count <= 8) {
                int id = allocNode8Id();
                byte[] slab = node8s[id >>> N8_SHIFT];
                int base = (id & N8_MASK) * N8_STRIDE;
                Arrays.fill(slab, base, base + N8_STRIDE, (byte) 0);
                for (int i = 0; i < count; i++) {
                    slab[base + i] = (byte) childBytes[i];
                    INT_LE.set(slab, base + 8 + (i << 2), childHandles[i]);
                }
                return makeHandle(TAG_NODE8, id);
            }
            int cap = exactCompact ? count : nextNodePCap(count);
            return buildNodePFromSorted(childBytes, childHandles, count, cap);
        }
        if (count <= 4) {
            int id = allocNode4Id();
            byte[] slab = node4s[id >>> N4_SHIFT];
            int base = (id & N4_MASK) * N4_STRIDE;
            Arrays.fill(slab, base, base + N4_STRIDE, (byte) 0);
            for (int i = 0; i < count; i++) {
                slab[base + i] = (byte) childBytes[i];
                INT_LE.set(slab, base + 4 + (i << 2), childHandles[i]);
            }
            return makeHandle(TAG_NODE4, id);
        }
        if (count <= 16) {
            int id = allocNode16Id();
            byte[] slab = node16s[id >>> N16_SHIFT];
            int base = (id & N16_MASK) * N16_STRIDE;
            Arrays.fill(slab, base, base + N16_STRIDE, (byte) 0);
            for (int i = 0; i < count; i++) {
                slab[base + i] = (byte) childBytes[i];
                INT_LE.set(slab, base + 16 + (i << 2), childHandles[i]);
            }
            return makeHandle(TAG_NODE16, id);
        }
        if (useNode256 && count > NODE256_THRESHOLD) {
            int id = allocNode256Id();
            byte[] slab = node256s[id >>> N256_SHIFT];
            int base = (id & N256_MASK) * N256_STRIDE;
            Arrays.fill(slab, base, base + N256_STRIDE, (byte) 0);
            INT_LE.set(slab, base, count);
            for (int i = 0; i < count; i++) {
                INT_LE.set(slab, base + 4 + (childBytes[i] << 2), childHandles[i]);
            }
            return makeHandle(TAG_NODE256, id);
        }
        int cap = exactCompact ? count : nextNodePCap(count);
        return buildNodePFromSorted(childBytes, childHandles, count, cap);
    }

    private int buildNodePFromSorted(int[] childBytes, int[] childHandles, int count, int cap) {
        int id = allocNodeP(cap);
        byte[] slab = nodePChunks[id >>> NODEP_SHIFT];
        int base = (id & NODEP_WORD_MASK) << 2;
        long[] bm = new long[4];
        for (int i = 0; i < count; i++) {
            int k = childBytes[i];
            bm[k >>> 6] |= (1L << k);
            INT_LE.set(slab, base + NODEP_HDR + (i << 2), childHandles[i]);
        }
        writeNodePHeader(slab, base, count, cap, bm);
        return makeHandle(TAG_NODEP, id);
    }

    private void replaceChild(int tag, int id, int b, int nextChild) {
        if (tag == TAG_NODEP) {
            byte[] slab = nodePChunks[id >>> NODEP_SHIFT];
            int base = (id & NODEP_WORD_MASK) << 2;
            int word = b >>> 6;
            long w = (long) LONG_LE.get(slab, base + 8 + (word << 3));
            if (((w >>> b) & 1L) == 0L) return;
            int rank = (slab[base + word] & 0xFF) + Long.bitCount(w & ((1L << b) - 1L));
            INT_LE.set(slab, base + NODEP_HDR + (rank << 2), nextChild);
            return;
        }
        if (tag == TAG_NODE4) {
            if (useSwar8) {
                byte[] slab = node8s[id >>> N8_SHIFT];
                int base = (id & N8_MASK) * N8_STRIDE;
                for (int i = 0; i < 8; i++) {
                    if ((slab[base + i] & 0xFF) == b && (int) INT_LE.get(slab, base + 8 + (i << 2)) != TAG_EMPTY) {
                        INT_LE.set(slab, base + 8 + (i << 2), nextChild);
                        return;
                    }
                }
                return;
            }
            byte[] slab = node4s[id >>> N4_SHIFT];
            int base = (id & N4_MASK) * N4_STRIDE;
            for (int i = 0; i < 4; i++) {
                if ((slab[base + i] & 0xFF) == b && (int) INT_LE.get(slab, base + 4 + (i << 2)) != TAG_EMPTY) {
                    INT_LE.set(slab, base + 4 + (i << 2), nextChild);
                    return;
                }
            }
        } else if (tag == TAG_NODE16) {
            byte[] slab = node16s[id >>> N16_SHIFT];
            int base = (id & N16_MASK) * N16_STRIDE;
            for (int i = 0; i < 16; i++) {
                if ((slab[base + i] & 0xFF) == b && (int) INT_LE.get(slab, base + 16 + (i << 2)) != TAG_EMPTY) {
                    INT_LE.set(slab, base + 16 + (i << 2), nextChild);
                    return;
                }
            }
        } else {
            byte[] slab = node256s[id >>> N256_SHIFT];
            int base = (id & N256_MASK) * N256_STRIDE;
            INT_LE.set(slab, base + 4 + (b << 2), nextChild);
        }
    }

    private int addChild(int tag, int id, int b, int newChild) {
        if (tag == TAG_NODE4) {
            if (useSwar8) {
                byte[] slab = node8s[id >>> N8_SHIFT];
                int base = (id & N8_MASK) * N8_STRIDE;
                for (int i = 0; i < 8; i++) {
                    if ((int) INT_LE.get(slab, base + 8 + (i << 2)) == TAG_EMPTY) {
                        slab[base + i] = (byte) b;
                        INT_LE.set(slab, base + 8 + (i << 2), newChild);
                        return makeHandle(TAG_NODE8, id);
                    }
                }
                // Promote Node8 -> NodeP(cap=16)
                int[] keys = new int[9];
                int[] chs = new int[9];
                for (int i = 0; i < 8; i++) {
                    keys[i] = slab[base + i] & 0xFF;
                    chs[i] = (int) INT_LE.get(slab, base + 8 + (i << 2));
                }
                keys[8] = b; chs[8] = newChild;
                sortSmall(keys, chs, 9);
                freeNode8Id(id);
                return buildNodePFromSorted(keys, chs, 9, 16);
            }
            byte[] slab = node4s[id >>> N4_SHIFT];
            int base = (id & N4_MASK) * N4_STRIDE;
            for (int i = 0; i < 4; i++) {
                if ((int) INT_LE.get(slab, base + 4 + (i << 2)) == TAG_EMPTY) {
                    slab[base + i] = (byte) b;
                    INT_LE.set(slab, base + 4 + (i << 2), newChild);
                    return makeHandle(TAG_NODE4, id);
                }
            }
            // Promote Node4 -> Node16
            int nId = allocNode16Id();
            byte[] dst = node16s[nId >>> N16_SHIFT];
            int dstBase = (nId & N16_MASK) * N16_STRIDE;
            Arrays.fill(dst, dstBase, dstBase + N16_STRIDE, (byte) 0);
            for (int i = 0; i < 4; i++) {
                dst[dstBase + i] = slab[base + i];
                INT_LE.set(dst, dstBase + 16 + (i << 2), (int) INT_LE.get(slab, base + 4 + (i << 2)));
            }
            dst[dstBase + 4] = (byte) b;
            INT_LE.set(dst, dstBase + 32, newChild);
            freeNode4Id(id);
            return makeHandle(TAG_NODE16, nId);
        }
        if (tag == TAG_NODE16) {
            byte[] slab = node16s[id >>> N16_SHIFT];
            int base = (id & N16_MASK) * N16_STRIDE;
            for (int i = 0; i < 16; i++) {
                if ((int) INT_LE.get(slab, base + 16 + (i << 2)) == TAG_EMPTY) {
                    slab[base + i] = (byte) b;
                    INT_LE.set(slab, base + 16 + (i << 2), newChild);
                    return makeHandle(TAG_NODE16, id);
                }
            }
            // Promote Node16 -> NodeP(cap=24)
            int[] keys = new int[17];
            int[] chs = new int[17];
            for (int i = 0; i < 16; i++) {
                keys[i] = slab[base + i] & 0xFF;
                chs[i] = (int) INT_LE.get(slab, base + 16 + (i << 2));
            }
            keys[16] = b; chs[16] = newChild;
            sortSmall(keys, chs, 17);
            freeNode16Id(id);
            return buildNodePFromSorted(keys, chs, 17, 24);
        }
        if (tag == TAG_NODEP) {
            byte[] slab = nodePChunks[id >>> NODEP_SHIFT];
            int base = (id & NODEP_WORD_MASK) << 2;
            int cnt = readNodePCount(slab, base);
            int cap = readNodePCap(slab, base);
            int word = b >>> 6;
            long w = (long) LONG_LE.get(slab, base + 8 + (word << 3));
            int rank = (slab[base + word] & 0xFF) + Long.bitCount(w & ((1L << b) - 1L));
            if (cnt < cap) {
                for (int i = cnt; i > rank; i--) {
                    INT_LE.set(slab, base + NODEP_HDR + (i << 2), (int) INT_LE.get(slab, base + NODEP_HDR + ((i - 1) << 2)));
                }
                INT_LE.set(slab, base + NODEP_HDR + (rank << 2), newChild);
                LONG_LE.set(slab, base + 8 + (word << 3), w | (1L << b));
                for (int j = word + 1; j < 4; j++) slab[base + j] = (byte) ((slab[base + j] & 0xFF) + 1);
                int nCnt = cnt + 1;
                slab[base + 4] = (byte) nCnt;
                slab[base + 5] = (byte) (nCnt >>> 8);
                return makeHandle(TAG_NODEP, id);
            }
            if (useNode256 && cnt >= NODE256_THRESHOLD) {
                // Promote NodeP -> Node256
                int nId = allocNode256Id();
                byte[] dst = node256s[nId >>> N256_SHIFT];
                int dstBase = (nId & N256_MASK) * N256_STRIDE;
                Arrays.fill(dst, dstBase, dstBase + N256_STRIDE, (byte) 0);
                INT_LE.set(dst, dstBase, cnt + 1);
                int r = 0;
                for (int wi = 0; wi < 4; wi++) {
                    long bits = (long) LONG_LE.get(slab, base + 8 + (wi << 3));
                    while (bits != 0L) {
                        int k = (wi << 6) + Long.numberOfTrailingZeros(bits);
                        INT_LE.set(dst, dstBase + 4 + (k << 2), (int) INT_LE.get(slab, base + NODEP_HDR + (r << 2)));
                        bits &= bits - 1L;
                        r++;
                    }
                }
                INT_LE.set(dst, dstBase + 4 + (b << 2), newChild);
                return makeHandle(TAG_NODE256, nId);
            }
            // Grow NodeP in variable bump arena
            int newCap = nextNodePCap(cnt + 1);
            int nId = allocNodeP(newCap);
            byte[] dst = nodePChunks[nId >>> NODEP_SHIFT];
            int dstBase = (nId & NODEP_WORD_MASK) << 2;
            System.arraycopy(slab, base, dst, dstBase, NODEP_HDR);
            if (rank > 0) System.arraycopy(slab, base + NODEP_HDR, dst, dstBase + NODEP_HDR, rank << 2);
            INT_LE.set(dst, dstBase + NODEP_HDR + (rank << 2), newChild);
            if (cnt > rank) {
                System.arraycopy(slab, base + NODEP_HDR + (rank << 2),
                        dst, dstBase + NODEP_HDR + ((rank + 1) << 2), (cnt - rank) << 2);
            }
            LONG_LE.set(dst, dstBase + 8 + (word << 3), w | (1L << b));
            for (int j = word + 1; j < 4; j++) dst[dstBase + j] = (byte) ((dst[dstBase + j] & 0xFF) + 1);
            int nCnt = cnt + 1;
            dst[dstBase + 4] = (byte) nCnt;
            dst[dstBase + 5] = (byte) (nCnt >>> 8);
            dst[dstBase + 6] = (byte) newCap;
            dst[dstBase + 7] = (byte) (newCap >>> 8);
            return makeHandle(TAG_NODEP, nId);
        }
        byte[] slab = node256s[id >>> N256_SHIFT];
        int base = (id & N256_MASK) * N256_STRIDE;
        INT_LE.set(slab, base, (int) INT_LE.get(slab, base) + 1);
        INT_LE.set(slab, base + 4 + (b << 2), newChild);
        return makeHandle(TAG_NODE256, id);
    }

    private int removeChild(int tag, int id, int b) {
        if (tag == TAG_NODE4) {
            if (useSwar8) {
                byte[] slab = node8s[id >>> N8_SHIFT];
                int base = (id & N8_MASK) * N8_STRIDE;
                int remCount = 0, lastKey = 0, lastChild = TAG_EMPTY;
                for (int i = 0; i < 8; i++) {
                    int ch = (int) INT_LE.get(slab, base + 8 + (i << 2));
                    if (ch == TAG_EMPTY) continue;
                    int k = slab[base + i] & 0xFF;
                    if (k == b) {
                        slab[base + i] = 0;
                        INT_LE.set(slab, base + 8 + (i << 2), TAG_EMPTY);
                    } else {
                        remCount++; lastKey = k; lastChild = ch;
                    }
                }
                if (remCount == 0) { freeNode8Id(id); return TAG_EMPTY; }
                if (remCount == 1) { freeNode8Id(id); return collapseSingleChild(lastKey, lastChild); }
                return makeHandle(TAG_NODE8, id);
            }
            byte[] slab = node4s[id >>> N4_SHIFT];
            int base = (id & N4_MASK) * N4_STRIDE;
            int remCount = 0, lastKey = 0, lastChild = TAG_EMPTY;
            for (int i = 0; i < 4; i++) {
                int ch = (int) INT_LE.get(slab, base + 4 + (i << 2));
                if (ch == TAG_EMPTY) continue;
                int k = slab[base + i] & 0xFF;
                if (k == b) {
                    slab[base + i] = 0;
                    INT_LE.set(slab, base + 4 + (i << 2), TAG_EMPTY);
                } else {
                    remCount++; lastKey = k; lastChild = ch;
                }
            }
            if (remCount == 0) { freeNode4Id(id); return TAG_EMPTY; }
            if (remCount == 1) { freeNode4Id(id); return collapseSingleChild(lastKey, lastChild); }
            return makeHandle(TAG_NODE4, id);
        }
        if (tag == TAG_NODE16) {
            byte[] slab = node16s[id >>> N16_SHIFT];
            int base = (id & N16_MASK) * N16_STRIDE;
            int remCount = 0;
            for (int i = 0; i < 16; i++) {
                int ch = (int) INT_LE.get(slab, base + 16 + (i << 2));
                if (ch == TAG_EMPTY) continue;
                if ((slab[base + i] & 0xFF) == b) {
                    slab[base + i] = 0;
                    INT_LE.set(slab, base + 16 + (i << 2), TAG_EMPTY);
                } else {
                    remCount++;
                }
            }
            if (remCount <= 3) {
                int nId = allocNode4Id();
                byte[] dst = node4s[nId >>> N4_SHIFT];
                int dstBase = (nId & N4_MASK) * N4_STRIDE;
                Arrays.fill(dst, dstBase, dstBase + N4_STRIDE, (byte) 0);
                int out = 0;
                for (int i = 0; i < 16; i++) {
                    int ch = (int) INT_LE.get(slab, base + 16 + (i << 2));
                    if (ch != TAG_EMPTY) {
                        dst[dstBase + out] = slab[base + i];
                        INT_LE.set(dst, dstBase + 4 + (out << 2), ch);
                        out++;
                    }
                }
                freeNode16Id(id);
                return makeHandle(TAG_NODE4, nId);
            }
            return makeHandle(TAG_NODE16, id);
        }
        if (tag == TAG_NODEP) {
            byte[] slab = nodePChunks[id >>> NODEP_SHIFT];
            int base = (id & NODEP_WORD_MASK) << 2;
            int word = b >>> 6;
            long w = (long) LONG_LE.get(slab, base + 8 + (word << 3));
            if (((w >>> b) & 1L) == 0L) return makeHandle(TAG_NODEP, id);
            int rank = (slab[base + word] & 0xFF) + Long.bitCount(w & ((1L << b) - 1L));
            int cnt = readNodePCount(slab, base) - 1;
            for (int i = rank; i < cnt; i++) {
                INT_LE.set(slab, base + NODEP_HDR + (i << 2), (int) INT_LE.get(slab, base + NODEP_HDR + ((i + 1) << 2)));
            }
            INT_LE.set(slab, base + NODEP_HDR + (cnt << 2), TAG_EMPTY);
            LONG_LE.set(slab, base + 8 + (word << 3), w & ~(1L << b));
            for (int j = word + 1; j < 4; j++) slab[base + j] = (byte) ((slab[base + j] & 0xFF) - 1);
            slab[base + 4] = (byte) cnt;
            slab[base + 5] = (byte) (cnt >>> 8);
            if (cnt == 0) return TAG_EMPTY;
            if (cnt == 1) {
                for (int wi = 0; wi < 4; wi++) {
                    long bits = (long) LONG_LE.get(slab, base + 8 + (wi << 3));
                    if (bits != 0L) {
                        int k = (wi << 6) + Long.numberOfTrailingZeros(bits);
                        return collapseSingleChild(k, (int) INT_LE.get(slab, base + NODEP_HDR));
                    }
                }
            }
            return makeHandle(TAG_NODEP, id);
        }
        byte[] slab = node256s[id >>> N256_SHIFT];
        int base = (id & N256_MASK) * N256_STRIDE;
        INT_LE.set(slab, base + 4 + (b << 2), TAG_EMPTY);
        int cnt = (int) INT_LE.get(slab, base) - 1;
        INT_LE.set(slab, base, cnt);
        if (cnt <= 48) {
            int[] keys = new int[cnt];
            int[] chs = new int[cnt];
            int out = 0;
            for (int k = 0; k < 256; k++) {
                int ch = (int) INT_LE.get(slab, base + 4 + (k << 2));
                if (ch != TAG_EMPTY) { keys[out] = k; chs[out] = ch; out++; }
            }
            freeNode256Id(id);
            return buildNodePFromSorted(keys, chs, cnt, 64);
        }
        return makeHandle(TAG_NODE256, id);
    }

    private int collapseSingleChild(int keyByte, int child) {
        if (keyByte == 0) return child;
        int cTag = child >>> TAG_SHIFT;
        int cId = child & ID_MASK;
        if (cTag == TAG_LEAF) {
            prependToLeafSuffix(cId, new byte[]{(byte) keyByte}, 0, 1);
            return child;
        }
        if (cTag == TAG_NODE1) {
            byte[] cSlab = node1s[cId >>> N1_SHIFT];
            int cBase = (cId & N1_MASK) * N1_STRIDE;
            int cLen = (int) INT_LE.get(cSlab, cBase + 4);
            if (cLen < 16) {
                long cPfx0 = (long) LONG_LE.get(cSlab, cBase + 8);
                long cPfx1 = cLen > 8 ? (long) LONG_LE.get(cSlab, cBase + 16) : 0L;
                byte[] merged = new byte[cLen + 1];
                merged[0] = (byte) keyByte;
                for (int i = 0; i < cLen; i++) merged[i + 1] = (byte) node1ByteAt(cPfx0, cPfx1, i);
                INT_LE.set(cSlab, cBase + 4, merged.length);
                LONG_LE.set(cSlab, cBase + 8, packPrefixBE64(merged, 0, Math.min(merged.length, 8)));
                LONG_LE.set(cSlab, cBase + 16, merged.length > 8 ? packPrefixBE64(merged, 8, merged.length - 8) : 0L);
                return child;
            }
        }
        return allocNode1(child, new byte[]{(byte) keyByte}, 0, 1);
    }

    private int fixNode1AfterRemove(int n1Id, int nextChild) {
        if (nextChild == TAG_EMPTY) { freeNode1Id(n1Id); return TAG_EMPTY; }
        byte[] slab = node1s[n1Id >>> N1_SHIFT];
        int base = (n1Id & N1_MASK) * N1_STRIDE;
        int len = (int) INT_LE.get(slab, base + 4);
        long pfx0 = (long) LONG_LE.get(slab, base + 8);
        long pfx1 = len > 8 ? (long) LONG_LE.get(slab, base + 16) : 0L;
        int childTag = nextChild >>> TAG_SHIFT;
        int childId = nextChild & ID_MASK;
        if (childTag == TAG_LEAF) {
            byte[] pfxBytes = new byte[len];
            for (int i = 0; i < len; i++) pfxBytes[i] = (byte) node1ByteAt(pfx0, pfx1, i);
            prependToLeafSuffix(childId, pfxBytes, 0, len);
            freeNode1Id(n1Id);
            return nextChild;
        }
        if (childTag == TAG_NODE1) {
            byte[] cSlab = node1s[childId >>> N1_SHIFT];
            int cBase = (childId & N1_MASK) * N1_STRIDE;
            int cLen = (int) INT_LE.get(cSlab, cBase + 4);
            if (len + cLen <= 16) {
                int grandChild = (int) INT_LE.get(cSlab, cBase);
                long cPfx0 = (long) LONG_LE.get(cSlab, cBase + 8);
                long cPfx1 = cLen > 8 ? (long) LONG_LE.get(cSlab, cBase + 16) : 0L;
                byte[] merged = new byte[len + cLen];
                for (int i = 0; i < len; i++) merged[i] = (byte) node1ByteAt(pfx0, pfx1, i);
                for (int i = 0; i < cLen; i++) merged[len + i] = (byte) node1ByteAt(cPfx0, cPfx1, i);
                freeNode1Id(childId);
                INT_LE.set(slab, base, grandChild);
                INT_LE.set(slab, base + 4, merged.length);
                LONG_LE.set(slab, base + 8, packPrefixBE64(merged, 0, Math.min(merged.length, 8)));
                LONG_LE.set(slab, base + 16, merged.length > 8 ? packPrefixBE64(merged, 8, merged.length - 8) : 0L);
                return makeHandle(TAG_NODE1, n1Id);
            }
        }
        INT_LE.set(slab, base, nextChild);
        return makeHandle(TAG_NODE1, n1Id);
    }

    /* ===================== Ordered Iteration & Stats ===================== */

    @Override
    public void forEach(BiConsumer<? super String, ? super V> action) {
        Objects.requireNonNull(action);
        if (root == TAG_EMPTY) return;
        byte[] pathBuf = new byte[256];
        byte[] decScratch = (hopeEncoder != null) ? new byte[1024] : null;
        forEachDfs(root, pathBuf, 0, decScratch, action);
    }

    @SuppressWarnings("unchecked")
    private byte[] forEachDfs(int cur, byte[] pathBuf, int depth, byte[] decScratch,
                              BiConsumer<? super String, ? super V> action) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_NODEWH) {
            NodeWH wh = whNodes[id];
            wh.ensureSorted();
            int count = wh.count;
            int offBase = NodeWH.tagsBytes(wh.cap);
            int aBase = offBase + (wh.cap << 2);
            byte[] buf = wh.buf;
            HopeEncoder enc = wh.isHope() ? this.hopeEncoder : null;
            for (int i = 0; i < count; i++) {
                int ol = (int) INT_LE.get(buf, offBase + (i << 2));
                int pos = aBase + (ol >>> WH_LEN_BITS);
                int len = ol & WH_LEN_MASK;
                int totalLen;
                if (enc != null) {
                    int need = Math.max(32, len * 4 + 32);
                    if (decScratch == null || decScratch.length < need) decScratch = new byte[need];
                    int rawLen = enc.decodeBytesInto(buf, pos, len, decScratch, 0);
                    totalLen = depth + rawLen;
                    if (totalLen > pathBuf.length) pathBuf = Arrays.copyOf(pathBuf, Math.max(totalLen, pathBuf.length << 1));
                    if (rawLen > 0) System.arraycopy(decScratch, 0, pathBuf, depth, rawLen);
                } else {
                    totalLen = depth + len;
                    if (totalLen > pathBuf.length) pathBuf = Arrays.copyOf(pathBuf, Math.max(totalLen, pathBuf.length << 1));
                    if (len > 0) System.arraycopy(buf, pos, pathBuf, depth, len);
                }
                action.accept(decodeKeyBytes(pathBuf, totalLen), (V) wh.vals[i]);
            }
            return pathBuf;
        }
        if (tag == TAG_LEAF) {
            int off = leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK];
            int totalLen = depth;
            if (off != SUFFIX_EMPTY) {
                byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
                int pos = off & SUF_MASK;
                int b0 = chunk[pos] & 0xFF;
                int sufLen = ((b0 & 0x80) == 0) ? b0 : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
                int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
                totalLen = depth + sufLen;
                if (totalLen > pathBuf.length) pathBuf = Arrays.copyOf(pathBuf, Math.max(totalLen, pathBuf.length << 1));
                System.arraycopy(chunk, dataPos, pathBuf, depth, sufLen);
            }
            action.accept(decodeKeyBytes(pathBuf, totalLen), (V) leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK]);
            return pathBuf;
        }
        if (tag == TAG_NODE1) {
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int len = (int) INT_LE.get(slab, base + 4);
            long pfx0 = (long) LONG_LE.get(slab, base + 8);
            long pfx1 = len > 8 ? (long) LONG_LE.get(slab, base + 16) : 0L;
            if (depth + len > pathBuf.length) pathBuf = Arrays.copyOf(pathBuf, Math.max(depth + len, pathBuf.length << 1));
            for (int i = 0; i < len; i++) pathBuf[depth + i] = (byte) node1ByteAt(pfx0, pfx1, i);
            return forEachDfs((int) INT_LE.get(slab, base), pathBuf, depth + len, decScratch, action);
        }
        if (depth + 1 > pathBuf.length) pathBuf = Arrays.copyOf(pathBuf, pathBuf.length << 1);
        if (tag == TAG_NODEP) {
            byte[] slab = nodePChunks[id >>> NODEP_SHIFT];
            int base = (id & NODEP_WORD_MASK) << 2;
            int rank = 0;
            for (int w = 0; w < 4; w++) {
                long bits = (long) LONG_LE.get(slab, base + 8 + (w << 3));
                while (bits != 0L) {
                    int b = (w << 6) + Long.numberOfTrailingZeros(bits);
                    int child = (int) INT_LE.get(slab, base + NODEP_HDR + (rank << 2));
                    if (b == 0) pathBuf = forEachDfs(child, pathBuf, depth, decScratch, action);
                    else { pathBuf[depth] = (byte) b; pathBuf = forEachDfs(child, pathBuf, depth + 1, decScratch, action); }
                    bits &= bits - 1L;
                    rank++;
                }
            }
            return pathBuf;
        }
        if (tag == TAG_NODE4) {
            int max = useSwar8 ? 8 : 4;
            byte[] slab = useSwar8 ? node8s[id >>> N8_SHIFT] : node4s[id >>> N4_SHIFT];
            int base = useSwar8 ? ((id & N8_MASK) * N8_STRIDE) : ((id & N4_MASK) * N4_STRIDE);
            int chOff = useSwar8 ? 8 : 4;
            int[] ks = new int[max]; int[] chs = new int[max]; int n = 0;
            for (int i = 0; i < max; i++) {
                int ch = (int) INT_LE.get(slab, base + chOff + (i << 2));
                if (ch != TAG_EMPTY) { ks[n] = slab[base + i] & 0xFF; chs[n] = ch; n++; }
            }
            sortSmall(ks, chs, n);
            for (int i = 0; i < n; i++) {
                if (ks[i] == 0) pathBuf = forEachDfs(chs[i], pathBuf, depth, decScratch, action);
                else { pathBuf[depth] = (byte) ks[i]; pathBuf = forEachDfs(chs[i], pathBuf, depth + 1, decScratch, action); }
            }
        } else if (tag == TAG_NODE16) {
            byte[] slab = node16s[id >>> N16_SHIFT];
            int base = (id & N16_MASK) * N16_STRIDE;
            int[] ks = new int[16]; int[] chs = new int[16]; int n = 0;
            for (int i = 0; i < 16; i++) {
                int ch = (int) INT_LE.get(slab, base + 16 + (i << 2));
                if (ch != TAG_EMPTY) { ks[n] = slab[base + i] & 0xFF; chs[n] = ch; n++; }
            }
            sortSmall(ks, chs, n);
            for (int i = 0; i < n; i++) {
                if (ks[i] == 0) pathBuf = forEachDfs(chs[i], pathBuf, depth, decScratch, action);
                else { pathBuf[depth] = (byte) ks[i]; pathBuf = forEachDfs(chs[i], pathBuf, depth + 1, decScratch, action); }
            }
        } else {
            byte[] slab = node256s[id >>> N256_SHIFT];
            int base = (id & N256_MASK) * N256_STRIDE;
            for (int b = 0; b < 256; b++) {
                int ch = (int) INT_LE.get(slab, base + 4 + (b << 2));
                if (ch != TAG_EMPTY) {
                    if (b == 0) pathBuf = forEachDfs(ch, pathBuf, depth, decScratch, action);
                    else { pathBuf[depth] = (byte) b; pathBuf = forEachDfs(ch, pathBuf, depth + 1, decScratch, action); }
                }
            }
        }
        return pathBuf;
    }

    private byte[] collectAllRawSorted(int cur, byte[] pathBuf, int depth,
                                       byte[][] outKeys, Object[] outVals, int[] cursor) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_NODEWH) {
            NodeWH wh = whNodes[id];
            wh.ensureSorted();
            int count = wh.count;
            int offBase = NodeWH.tagsBytes(wh.cap);
            int aBase = offBase + (wh.cap << 2);
            byte[] buf = wh.buf;
            HopeEncoder enc = wh.isHope() ? this.hopeEncoder : null;
            byte[] decScratch = (enc != null) ? new byte[512] : null;
            for (int i = 0; i < count; i++) {
                int ol = (int) INT_LE.get(buf, offBase + (i << 2));
                int pos = aBase + (ol >>> WH_LEN_BITS);
                int len = ol & WH_LEN_MASK;
                byte[] full;
                if (enc != null) {
                    int need = Math.max(32, len * 4 + 32);
                    if (decScratch.length < need) decScratch = new byte[need];
                    int rlen = enc.decodeBytesInto(buf, pos, len, decScratch, 0);
                    full = new byte[depth + rlen];
                    if (depth > 0) System.arraycopy(pathBuf, 0, full, 0, depth);
                    if (rlen > 0) System.arraycopy(decScratch, 0, full, depth, rlen);
                } else {
                    full = new byte[depth + len];
                    if (depth > 0) System.arraycopy(pathBuf, 0, full, 0, depth);
                    if (len > 0) System.arraycopy(buf, pos, full, depth, len);
                }
                int idx = cursor[0]++;
                outKeys[idx] = full;
                outVals[idx] = wh.vals[i];
            }
            return pathBuf;
        }
        if (tag == TAG_LEAF) {
            int off = leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK];
            byte[] full;
            if (off == SUFFIX_EMPTY) {
                full = depth > 0 ? Arrays.copyOf(pathBuf, depth) : EMPTY_BYTES;
            } else {
                byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
                int pos = off & SUF_MASK;
                int b0 = chunk[pos] & 0xFF;
                int sufLen = ((b0 & 0x80) == 0) ? b0 : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
                int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
                full = new byte[depth + sufLen];
                if (depth > 0) System.arraycopy(pathBuf, 0, full, 0, depth);
                System.arraycopy(chunk, dataPos, full, depth, sufLen);
            }
            int idx = cursor[0]++;
            outKeys[idx] = full;
            outVals[idx] = leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK];
            return pathBuf;
        }
        if (tag == TAG_NODE1) {
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int len = (int) INT_LE.get(slab, base + 4);
            long pfx0 = (long) LONG_LE.get(slab, base + 8);
            long pfx1 = len > 8 ? (long) LONG_LE.get(slab, base + 16) : 0L;
            if (depth + len > pathBuf.length) pathBuf = Arrays.copyOf(pathBuf, Math.max(depth + len, pathBuf.length << 1));
            for (int i = 0; i < len; i++) pathBuf[depth + i] = (byte) node1ByteAt(pfx0, pfx1, i);
            return collectAllRawSorted((int) INT_LE.get(slab, base), pathBuf, depth + len, outKeys, outVals, cursor);
        }
        if (depth + 1 > pathBuf.length) pathBuf = Arrays.copyOf(pathBuf, pathBuf.length << 1);
        if (tag == TAG_NODEP) {
            byte[] slab = nodePChunks[id >>> NODEP_SHIFT];
            int base = (id & NODEP_WORD_MASK) << 2;
            int rank = 0;
            for (int w = 0; w < 4; w++) {
                long bits = (long) LONG_LE.get(slab, base + 8 + (w << 3));
                while (bits != 0L) {
                    int b = (w << 6) + Long.numberOfTrailingZeros(bits);
                    int child = (int) INT_LE.get(slab, base + NODEP_HDR + (rank << 2));
                    if (b == 0) pathBuf = collectAllRawSorted(child, pathBuf, depth, outKeys, outVals, cursor);
                    else { pathBuf[depth] = (byte) b; pathBuf = collectAllRawSorted(child, pathBuf, depth + 1, outKeys, outVals, cursor); }
                    bits &= bits - 1L;
                    rank++;
                }
            }
            return pathBuf;
        }
        if (tag == TAG_NODE4) {
            int max = useSwar8 ? 8 : 4;
            byte[] slab = useSwar8 ? node8s[id >>> N8_SHIFT] : node4s[id >>> N4_SHIFT];
            int base = useSwar8 ? ((id & N8_MASK) * N8_STRIDE) : ((id & N4_MASK) * N4_STRIDE);
            int chOff = useSwar8 ? 8 : 4;
            int[] ks = new int[max]; int[] chs = new int[max]; int n = 0;
            for (int i = 0; i < max; i++) {
                int ch = (int) INT_LE.get(slab, base + chOff + (i << 2));
                if (ch != TAG_EMPTY) { ks[n] = slab[base + i] & 0xFF; chs[n] = ch; n++; }
            }
            sortSmall(ks, chs, n);
            for (int i = 0; i < n; i++) {
                if (ks[i] == 0) pathBuf = collectAllRawSorted(chs[i], pathBuf, depth, outKeys, outVals, cursor);
                else { pathBuf[depth] = (byte) ks[i]; pathBuf = collectAllRawSorted(chs[i], pathBuf, depth + 1, outKeys, outVals, cursor); }
            }
        } else if (tag == TAG_NODE16) {
            byte[] slab = node16s[id >>> N16_SHIFT];
            int base = (id & N16_MASK) * N16_STRIDE;
            int[] ks = new int[16]; int[] chs = new int[16]; int n = 0;
            for (int i = 0; i < 16; i++) {
                int ch = (int) INT_LE.get(slab, base + 16 + (i << 2));
                if (ch != TAG_EMPTY) { ks[n] = slab[base + i] & 0xFF; chs[n] = ch; n++; }
            }
            sortSmall(ks, chs, n);
            for (int i = 0; i < n; i++) {
                if (ks[i] == 0) pathBuf = collectAllRawSorted(chs[i], pathBuf, depth, outKeys, outVals, cursor);
                else { pathBuf[depth] = (byte) ks[i]; pathBuf = collectAllRawSorted(chs[i], pathBuf, depth + 1, outKeys, outVals, cursor); }
            }
        } else {
            byte[] slab = node256s[id >>> N256_SHIFT];
            int base = (id & N256_MASK) * N256_STRIDE;
            for (int b = 0; b < 256; b++) {
                int ch = (int) INT_LE.get(slab, base + 4 + (b << 2));
                if (ch != TAG_EMPTY) {
                    if (b == 0) pathBuf = collectAllRawSorted(ch, pathBuf, depth, outKeys, outVals, cursor);
                    else { pathBuf[depth] = (byte) b; pathBuf = collectAllRawSorted(ch, pathBuf, depth + 1, outKeys, outVals, cursor); }
                }
            }
        }
        return pathBuf;
    }

    /** Returns {@code [nodeWH, leaf, node1, node4Or8, node16, nodeP, node256]}. */
    public int[] nodeStats() {
        int[] stats = new int[7];
        if (root != TAG_EMPTY) countStatsDfs(root, stats);
        return stats;
    }

    private void countStatsDfs(int cur, int[] s) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        switch (tag) {
            case TAG_NODEWH -> s[0]++;
            case TAG_LEAF -> s[1]++;
            case TAG_NODE1 -> { s[2]++; countStatsDfs((int) INT_LE.get(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE), s); }
            case TAG_NODE4 -> {
                s[3]++;
                int max = useSwar8 ? 8 : 4;
                byte[] slab = useSwar8 ? node8s[id >>> N8_SHIFT] : node4s[id >>> N4_SHIFT];
                int base = useSwar8 ? ((id & N8_MASK) * N8_STRIDE) : ((id & N4_MASK) * N4_STRIDE);
                int chOff = useSwar8 ? 8 : 4;
                for (int i = 0; i < max; i++) {
                    int ch = (int) INT_LE.get(slab, base + chOff + (i << 2));
                    if (ch != TAG_EMPTY) countStatsDfs(ch, s);
                }
            }
            case TAG_NODE16 -> {
                s[4]++;
                byte[] slab = node16s[id >>> N16_SHIFT]; int base = (id & N16_MASK) * N16_STRIDE;
                for (int i = 0; i < 16; i++) { int ch = (int) INT_LE.get(slab, base + 16 + (i << 2)); if (ch != TAG_EMPTY) countStatsDfs(ch, s); }
            }
            case TAG_NODEP -> {
                s[5]++;
                byte[] slab = nodePChunks[id >>> NODEP_SHIFT]; int base = (id & NODEP_WORD_MASK) << 2;
                int cnt = readNodePCount(slab, base);
                for (int i = 0; i < cnt; i++) countStatsDfs((int) INT_LE.get(slab, base + NODEP_HDR + (i << 2)), s);
            }
            case TAG_NODE256 -> {
                s[6]++;
                byte[] slab = node256s[id >>> N256_SHIFT]; int base = (id & N256_MASK) * N256_STRIDE;
                for (int b = 0; b < 256; b++) { int ch = (int) INT_LE.get(slab, base + 4 + (b << 2)); if (ch != TAG_EMPTY) countStatsDfs(ch, s); }
            }
            default -> throw new AssertionError();
        }
    }

    @Override
    public Set<Entry<String, V>> entrySet() {
        return new AbstractSet<>() {
            @Override public int size() { return PopcntBurstArtMap.this.size; }
            @Override public Iterator<Entry<String, V>> iterator() {
                List<Entry<String, V>> list = new ArrayList<>(PopcntBurstArtMap.this.size);
                PopcntBurstArtMap.this.forEach((k, v) -> list.add(new AbstractMap.SimpleImmutableEntry<>(k, v)));
                Iterator<Entry<String, V>> it = list.iterator();
                return new Iterator<>() {
                    private Entry<String, V> last;
                    @Override public boolean hasNext() { return it.hasNext(); }
                    @Override public Entry<String, V> next() {
                        if (!it.hasNext()) throw new NoSuchElementException();
                        last = it.next();
                        return last;
                    }
                    @Override public void remove() {
                        if (last == null) throw new IllegalStateException();
                        PopcntBurstArtMap.this.remove(last.getKey());
                        last = null;
                    }
                };
            }
        };
    }

    /* ===================== Shared Helpers (Node1, Leaf, Suffixes, Allocators) ===================== */

    private int splitNode1Ascii(int n1Id, byte[] slab, int base, int len, long pfx0, long pfx1,
                                int mismatch, String s, int slen, V value, int depth) {
        int child = (int) INT_LE.get(slab, base);
        int bOld = node1ByteAt(pfx0, pfx1, mismatch);
        int bNew = (depth + mismatch < slen) ? s.charAt(depth + mismatch) : 0;
        int remOld = len - mismatch - 1;
        int oldBranchChild;
        if (remOld > 0) {
            byte[] remBytes = new byte[remOld];
            for (int i = 0; i < remOld; i++) remBytes[i] = (byte) node1ByteAt(pfx0, pfx1, mismatch + 1 + i);
            oldBranchChild = allocNode1(child, remBytes, 0, remOld);
        } else {
            oldBranchChild = child;
        }
        int newOff = (depth + mismatch + 1 < slen)
                ? allocSuffixFromAscii(s, depth + mismatch + 1, slen - depth - mismatch - 1)
                : SUFFIX_EMPTY;
        int newLeaf = allocLeaf(value, newOff);
        int branch = allocSmallPair(bOld, oldBranchChild, bNew, newLeaf);
        if (mismatch == 0) { freeNode1Id(n1Id); return branch; }
        byte[] topPfx = new byte[mismatch];
        for (int i = 0; i < mismatch; i++) topPfx[i] = (byte) node1ByteAt(pfx0, pfx1, i);
        byte[] curSlab = node1s[n1Id >>> N1_SHIFT];
        int curBase = (n1Id & N1_MASK) * N1_STRIDE;
        INT_LE.set(curSlab, curBase, branch);
        INT_LE.set(curSlab, curBase + 4, mismatch);
        LONG_LE.set(curSlab, curBase + 8, packPrefixBE64(topPfx, 0, Math.min(mismatch, 8)));
        LONG_LE.set(curSlab, curBase + 16, mismatch > 8 ? packPrefixBE64(topPfx, 8, mismatch - 8) : 0L);
        return makeHandle(TAG_NODE1, n1Id);
    }

    private int splitNode1Bytes(int n1Id, byte[] slab, int base, int len, long pfx0, long pfx1,
                                int mismatch, byte[] enc, int elen, V value, int depth) {
        int child = (int) INT_LE.get(slab, base);
        int bOld = node1ByteAt(pfx0, pfx1, mismatch);
        int bNew = (depth + mismatch < elen) ? (enc[depth + mismatch] & 0xFF) : 0;
        int remOld = len - mismatch - 1;
        int oldBranchChild;
        if (remOld > 0) {
            byte[] remBytes = new byte[remOld];
            for (int i = 0; i < remOld; i++) remBytes[i] = (byte) node1ByteAt(pfx0, pfx1, mismatch + 1 + i);
            oldBranchChild = allocNode1(child, remBytes, 0, remOld);
        } else {
            oldBranchChild = child;
        }
        int newOff = (depth + mismatch + 1 < elen)
                ? allocSuffixFromBytes(enc, depth + mismatch + 1, elen - depth - mismatch - 1)
                : SUFFIX_EMPTY;
        int newLeaf = allocLeaf(value, newOff);
        int branch = allocSmallPair(bOld, oldBranchChild, bNew, newLeaf);
        if (mismatch == 0) { freeNode1Id(n1Id); return branch; }
        byte[] topPfx = new byte[mismatch];
        for (int i = 0; i < mismatch; i++) topPfx[i] = (byte) node1ByteAt(pfx0, pfx1, i);
        byte[] curSlab = node1s[n1Id >>> N1_SHIFT];
        int curBase = (n1Id & N1_MASK) * N1_STRIDE;
        INT_LE.set(curSlab, curBase, branch);
        INT_LE.set(curSlab, curBase + 4, mismatch);
        LONG_LE.set(curSlab, curBase + 8, packPrefixBE64(topPfx, 0, Math.min(mismatch, 8)));
        LONG_LE.set(curSlab, curBase + 16, mismatch > 8 ? packPrefixBE64(topPfx, 8, mismatch - 8) : 0L);
        return makeHandle(TAG_NODE1, n1Id);
    }

    private int wrapNode1ChainAscii(int child, String s, int off, int len) {
        int cur = child, pos = off + len;
        while (pos > off) {
            int seg = Math.min(16, pos - off);
            pos -= seg;
            cur = allocNode1Ascii(cur, s, pos, seg);
        }
        return cur;
    }

    private int wrapNode1ChainBytes(int child, byte[] src, int off, int len) {
        int cur = child, pos = off + len;
        while (pos > off) {
            int seg = Math.min(16, pos - off);
            pos -= seg;
            cur = allocNode1(cur, src, pos, seg);
        }
        return cur;
    }

    private static int matchNode1Fast(byte[] slab, int base, String s, int slen, int depth) {
        int len = (int) INT_LE.get(slab, base + 4);
        if (depth + len > slen) return -1;
        long pfx0 = (long) LONG_LE.get(slab, base + 8);
        int n0 = Math.min(len, 8);
        for (int i = 0; i < n0; i++) {
            if (s.charAt(depth + i) != ((pfx0 >>> (56 - (i << 3))) & 0xFFL)) return -1;
        }
        if (len > 8) {
            long pfx1 = (long) LONG_LE.get(slab, base + 16);
            for (int i = 8; i < len; i++) {
                if (s.charAt(depth + i) != ((pfx1 >>> (56 - ((i - 8) << 3))) & 0xFFL)) return -1;
            }
        }
        return len;
    }

    private static int matchNode1Bytes(byte[] slab, int base, byte[] enc, int elen, int depth) {
        int len = (int) INT_LE.get(slab, base + 4);
        if (depth + len > elen) return -1;
        long pfx0 = (long) LONG_LE.get(slab, base + 8);
        int n0 = Math.min(len, 8);
        for (int i = 0; i < n0; i++) {
            if ((enc[depth + i] & 0xFF) != ((pfx0 >>> (56 - (i << 3))) & 0xFFL)) return -1;
        }
        if (len > 8) {
            long pfx1 = (long) LONG_LE.get(slab, base + 16);
            for (int i = 8; i < len; i++) {
                if ((enc[depth + i] & 0xFF) != ((pfx1 >>> (56 - ((i - 8) << 3))) & 0xFFL)) return -1;
            }
        }
        return len;
    }

    private static int firstMismatchNode1Ascii(String s, int slen, int depth, int len, long pfx0, long pfx1) {
        int n = Math.min(len, slen - depth);
        for (int i = 0; i < n; i++) {
            if (s.charAt(depth + i) != node1ByteAt(pfx0, pfx1, i)) return i;
        }
        return n;
    }

    private static int firstMismatchNode1Bytes(byte[] enc, int elen, int depth, int len, long pfx0, long pfx1) {
        int n = Math.min(len, elen - depth);
        for (int i = 0; i < n; i++) {
            if ((enc[depth + i] & 0xFF) != node1ByteAt(pfx0, pfx1, i)) return i;
        }
        return n;
    }

    private static int node1ByteAt(long pfx0, long pfx1, int i) {
        return i < 8 ? (int) ((pfx0 >>> (56 - (i << 3))) & 0xFFL)
                     : (int) ((pfx1 >>> (56 - ((i - 8) << 3))) & 0xFFL);
    }

    private static long packPrefixBE64(byte[] src, int off, int len) {
        long w = 0L;
        for (int i = 0; i < len; i++) w |= ((long) (src[off + i] & 0xFF)) << (56 - (i << 3));
        return w;
    }

    private static long packPrefixBE64Ascii(String s, int off, int len) {
        long w = 0L;
        for (int i = 0; i < len; i++) w |= ((long) (s.charAt(off + i) & 0xFF)) << (56 - (i << 3));
        return w;
    }

    private boolean matchLeafFast(int leafId, String s, int slen, int depth) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (off == SUFFIX_EMPTY) return depth == slen;
        int rem = slen - depth;
        if (rem <= 0) return false;
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int pos = off & SUF_MASK;
        int b0 = chunk[pos] & 0xFF;
        int sufLen = ((b0 & 0x80) == 0) ? b0 : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
        int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
        if (sufLen != rem) return false;
        for (int i = 0; i < sufLen; i++) {
            if ((chunk[dataPos + i] & 0xFF) != s.charAt(depth + i)) return false;
        }
        return true;
    }

    private boolean matchLeafBytes(int leafId, byte[] enc, int elen, int depth) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (off == SUFFIX_EMPTY) return depth == elen;
        int rem = elen - depth;
        if (rem <= 0) return false;
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int pos = off & SUF_MASK;
        int b0 = chunk[pos] & 0xFF;
        int sufLen = ((b0 & 0x80) == 0) ? b0 : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
        int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
        return sufLen == rem && Arrays.equals(chunk, dataPos, dataPos + sufLen, enc, depth, depth + sufLen);
    }

    private int allocSuffixFromAscii(String s, int off, int len) {
        int hdr = len < 128 ? 1 : 3;
        int need = hdr + len;
        ensureSuffixSpace(need);
        byte[] chunk = suffixChunks[sufChunkIdx];
        int pos = sufChunkPos;
        if (hdr == 1) chunk[pos] = (byte) len;
        else { chunk[pos] = (byte) (0x80 | (len & 0x7F)); chunk[pos + 1] = (byte) ((len >>> 7) & 0xFF); chunk[pos + 2] = (byte) ((len >>> 15) & 0xFF); }
        int d = pos + hdr;
        for (int i = 0; i < len; i++) chunk[d + i] = (byte) s.charAt(off + i);
        sufChunkPos = pos + need;
        return (sufChunkIdx << SUF_SHIFT) | pos;
    }

    private int allocSuffixFromBytes(byte[] src, int off, int len) {
        int hdr = len < 128 ? 1 : 3;
        int need = hdr + len;
        ensureSuffixSpace(need);
        byte[] chunk = suffixChunks[sufChunkIdx];
        int pos = sufChunkPos;
        if (hdr == 1) chunk[pos] = (byte) len;
        else { chunk[pos] = (byte) (0x80 | (len & 0x7F)); chunk[pos + 1] = (byte) ((len >>> 7) & 0xFF); chunk[pos + 2] = (byte) ((len >>> 15) & 0xFF); }
        System.arraycopy(src, off, chunk, pos + hdr, len);
        sufChunkPos = pos + need;
        return (sufChunkIdx << SUF_SHIFT) | pos;
    }

    private void ensureSuffixSpace(int need) {
        if (suffixChunks == null) {
            suffixChunks = new byte[8][];
            suffixChunks[0] = new byte[Math.max(SUF_CHUNK, need)];
            sufChunkIdx = 0; sufChunkPos = 0;
            return;
        }
        if (sufChunkPos + need > suffixChunks[sufChunkIdx].length) {
            sufChunkIdx++;
            if (sufChunkIdx >= suffixChunks.length) suffixChunks = Arrays.copyOf(suffixChunks, suffixChunks.length << 1);
            suffixChunks[sufChunkIdx] = new byte[Math.max(SUF_CHUNK, need)];
            sufChunkPos = 0;
        }
    }

    private void trimLeafSuffix(int leafId, int oldOff, int oldLen, int trimCount) {
        int newLen = oldLen - trimCount;
        if (newLen <= 0) {
            leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = SUFFIX_EMPTY;
            return;
        }
        byte[] chunk = suffixChunks[oldOff >>> SUF_SHIFT];
        int oldPos = oldOff & SUF_MASK;
        int oldHdr = oldLen < 128 ? 1 : 3;
        int newHdr = newLen < 128 ? 1 : 3;
        int newDataPos = oldPos + oldHdr + trimCount;
        int newPos = newDataPos - newHdr;
        if (newHdr == 1) chunk[newPos] = (byte) newLen;
        else {
            chunk[newPos] = (byte) (0x80 | (newLen & 0x7F));
            chunk[newPos + 1] = (byte) ((newLen >>> 7) & 0xFF);
            chunk[newPos + 2] = (byte) ((newLen >>> 15) & 0xFF);
        }
        leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = (oldOff & ~SUF_MASK) | newPos;
    }

    private void prependToLeafSuffix(int leafId, byte[] prefix, int pOff, int pLen) {
        int oldOff = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (oldOff == SUFFIX_EMPTY) {
            leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = allocSuffixFromBytes(prefix, pOff, pLen);
            return;
        }
        byte[] chunk = suffixChunks[oldOff >>> SUF_SHIFT];
        int pos = oldOff & SUF_MASK;
        int b0 = chunk[pos] & 0xFF;
        int oldLen = ((b0 & 0x80) == 0) ? b0 : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
        int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
        byte[] merged = new byte[pLen + oldLen];
        System.arraycopy(prefix, pOff, merged, 0, pLen);
        System.arraycopy(chunk, dataPos, merged, pLen, oldLen);
        leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = allocSuffixFromBytes(merged, 0, merged.length);
    }

    private int allocLeaf(Object value, int suffixOffset) {
        int id;
        if (freeLeafCount > 0) {
            id = freeLeaves[--freeLeafCount];
        } else {
            id = leafNext++;
            int c = id >>> LEAF_SHIFT;
            if (leafVals == null) { leafVals = new Object[8][]; leafOff = new int[8][]; }
            else if (c >= leafVals.length) {
                leafVals = Arrays.copyOf(leafVals, leafVals.length << 1);
                leafOff = Arrays.copyOf(leafOff, leafOff.length << 1);
            }
            if (leafVals[c] == null) { leafVals[c] = new Object[LEAF_CHUNK]; leafOff[c] = new int[LEAF_CHUNK]; }
        }
        leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK] = value;
        leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK] = suffixOffset;
        return makeHandle(TAG_LEAF, id);
    }

    private void freeLeaf(int id) {
        leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK] = null;
        leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK] = SUFFIX_FREED;
        if (freeLeaves == null) freeLeaves = new int[32];
        else if (freeLeafCount == freeLeaves.length) freeLeaves = Arrays.copyOf(freeLeaves, freeLeaves.length << 1);
        freeLeaves[freeLeafCount++] = id;
    }

    private int allocWh(int initCap, int initArenaCap, boolean sorted, boolean hope) {
        int id;
        if (freeWhCount > 0) {
            id = freeWhNodes[--freeWhCount];
        } else {
            id = whNext++;
            if (whNodes == null) whNodes = new NodeWH[16];
            else if (id >= whNodes.length) whNodes = Arrays.copyOf(whNodes, whNodes.length << 1);
        }
        whNodes[id] = new NodeWH(initCap, initArenaCap, sorted, hope);
        return id;
    }

    private void freeWh(int id) {
        whNodes[id] = null;
        if (freeWhNodes == null) freeWhNodes = new int[16];
        else if (freeWhCount == freeWhNodes.length) freeWhNodes = Arrays.copyOf(freeWhNodes, freeWhNodes.length << 1);
        freeWhNodes[freeWhCount++] = id;
    }

    private int allocNode1(int child, byte[] src, int off, int len) {
        int id = allocNode1Id();
        byte[] slab = node1s[id >>> N1_SHIFT];
        int base = (id & N1_MASK) * N1_STRIDE;
        INT_LE.set(slab, base, child);
        INT_LE.set(slab, base + 4, len);
        LONG_LE.set(slab, base + 8, packPrefixBE64(src, off, Math.min(len, 8)));
        LONG_LE.set(slab, base + 16, len > 8 ? packPrefixBE64(src, off + 8, len - 8) : 0L);
        return makeHandle(TAG_NODE1, id);
    }

    private int allocNode1Ascii(int child, String s, int off, int len) {
        int id = allocNode1Id();
        byte[] slab = node1s[id >>> N1_SHIFT];
        int base = (id & N1_MASK) * N1_STRIDE;
        INT_LE.set(slab, base, child);
        INT_LE.set(slab, base + 4, len);
        LONG_LE.set(slab, base + 8, packPrefixBE64Ascii(s, off, Math.min(len, 8)));
        LONG_LE.set(slab, base + 16, len > 8 ? packPrefixBE64Ascii(s, off + 8, len - 8) : 0L);
        return makeHandle(TAG_NODE1, id);
    }

    private int allocNode1Id() {
        if (n1Free >= 0) { int id = n1Free; n1Free = (int) INT_LE.get(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE); return id; }
        int id = n1Next++; int c = id >>> N1_SHIFT;
        if (node1s == null) node1s = new byte[4][]; else if (c >= node1s.length) node1s = Arrays.copyOf(node1s, node1s.length << 1);
        if (node1s[c] == null) node1s[c] = new byte[N1_CHUNK * N1_STRIDE];
        return id;
    }
    private void freeNode1Id(int id) { INT_LE.set(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE, n1Free); n1Free = id; }

    private int allocNode4Id() {
        if (n4Free >= 0) { int id = n4Free; n4Free = (int) INT_LE.get(node4s[id >>> N4_SHIFT], (id & N4_MASK) * N4_STRIDE + 4); return id; }
        int id = n4Next++; int c = id >>> N4_SHIFT;
        if (node4s == null) node4s = new byte[4][]; else if (c >= node4s.length) node4s = Arrays.copyOf(node4s, node4s.length << 1);
        if (node4s[c] == null) node4s[c] = new byte[N4_CHUNK * N4_STRIDE];
        return id;
    }
    private void freeNode4Id(int id) { INT_LE.set(node4s[id >>> N4_SHIFT], (id & N4_MASK) * N4_STRIDE + 4, n4Free); n4Free = id; }

    private int allocNode8Id() {
        if (n8Free >= 0) { int id = n8Free; n8Free = (int) INT_LE.get(node8s[id >>> N8_SHIFT], (id & N8_MASK) * N8_STRIDE + 8); return id; }
        int id = n8Next++; int c = id >>> N8_SHIFT;
        if (node8s == null) node8s = new byte[4][]; else if (c >= node8s.length) node8s = Arrays.copyOf(node8s, node8s.length << 1);
        if (node8s[c] == null) node8s[c] = new byte[N8_CHUNK * N8_STRIDE];
        return id;
    }
    private void freeNode8Id(int id) { INT_LE.set(node8s[id >>> N8_SHIFT], (id & N8_MASK) * N8_STRIDE + 8, n8Free); n8Free = id; }

    private int allocNode16Id() {
        if (n16Free >= 0) { int id = n16Free; n16Free = (int) INT_LE.get(node16s[id >>> N16_SHIFT], (id & N16_MASK) * N16_STRIDE + 16); return id; }
        int id = n16Next++; int c = id >>> N16_SHIFT;
        if (node16s == null) node16s = new byte[4][]; else if (c >= node16s.length) node16s = Arrays.copyOf(node16s, node16s.length << 1);
        if (node16s[c] == null) node16s[c] = new byte[N16_CHUNK * N16_STRIDE];
        return id;
    }
    private void freeNode16Id(int id) { INT_LE.set(node16s[id >>> N16_SHIFT], (id & N16_MASK) * N16_STRIDE + 16, n16Free); n16Free = id; }

    private int allocNode256Id() {
        if (n256Free >= 0) { int id = n256Free; n256Free = (int) INT_LE.get(node256s[id >>> N256_SHIFT], (id & N256_MASK) * N256_STRIDE); return id; }
        int id = n256Next++; int c = id >>> N256_SHIFT;
        if (node256s == null) node256s = new byte[4][]; else if (c >= node256s.length) node256s = Arrays.copyOf(node256s, node256s.length << 1);
        if (node256s[c] == null) node256s[c] = new byte[N256_CHUNK * N256_STRIDE];
        return id;
    }
    private void freeNode256Id(int id) { INT_LE.set(node256s[id >>> N256_SHIFT], (id & N256_MASK) * N256_STRIDE, n256Free); n256Free = id; }

    private static int makeHandle(int tag, int id) { return (tag << TAG_SHIFT) | id; }

    private static void sortSmall(int[] ks, int[] chs, int n) {
        for (int i = 1; i < n; i++) {
            int k = ks[i], c = chs[i], j = i - 1;
            while (j >= 0 && ks[j] > k) { ks[j + 1] = ks[j]; chs[j + 1] = chs[j]; j--; }
            ks[j + 1] = k; chs[j + 1] = c;
        }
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

    private void ensureProbeRaw(int need) {
        if (probeRawBuf.length < need) probeRawBuf = new byte[Math.max(need, probeRawBuf.length << 1)];
    }

    private int encodeToProbeBuf(byte[] src, int off, int len) {
        HopeEncoder enc = this.hopeEncoder;
        if (enc == null) return -1;
        int maxOut = Math.max(32, len * 4 + 32);
        if (probeEncBuf.length < maxOut) probeEncBuf = new byte[Math.max(maxOut, probeEncBuf.length << 1)];
        return enc.encodeBytes(src, off, len, probeEncBuf);
    }

    private static boolean isFastAscii(String s) {
        int n = s.length();
        for (int i = 0; i < n; i++) {
            char c = s.charAt(i);
            if (c < 2 || c > 0x7F) return false;
        }
        return true;
    }

    private static byte[] encodeKey(String s) {
        byte[] utf8 = s.getBytes(StandardCharsets.UTF_8);
        int zeros = 0;
        for (byte b : utf8) if (b == 0 || b == 1) zeros++;
        if (zeros == 0) return utf8;
        byte[] out = new byte[utf8.length + zeros];
        int j = 0;
        for (byte b : utf8) {
            if (b == 0) { out[j++] = 1; out[j++] = 1; }
            else if (b == 1) { out[j++] = 1; out[j++] = 2; }
            else out[j++] = b;
        }
        return out;
    }

    private String decodeKeyBytes(byte[] buf, int len) {
        if (allFastAscii) return new String(buf, 0, len, StandardCharsets.ISO_8859_1);
        int esc = 0;
        for (int i = 0; i < len; i++) if (buf[i] == 1) { esc++; i++; }
        if (esc == 0) return new String(buf, 0, len, StandardCharsets.UTF_8);
        byte[] out = new byte[len - esc];
        int j = 0;
        for (int i = 0; i < len; i++) {
            if (buf[i] == 1) out[j++] = (byte) (buf[++i] - 1);
            else out[j++] = buf[i];
        }
        return new String(out, StandardCharsets.UTF_8);
    }
}

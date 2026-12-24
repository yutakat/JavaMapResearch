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
import java.util.Objects;
import java.util.Set;
import java.util.function.BiConsumer;

/**
 * **Wide Adaptive Burst-ART ({@code WideBurstArtMap<V>})**: combines {@link BurstArtMap}'s
 * compact 2-array SWAR burst leaf ({@code TAG_NODEWH = 7}) with the wide 4-tier upper ART
 * node ladder ({@code Node8 (40 B, 64b SWAR)} &rarr; {@code Node32 (160 B, 2×128b SIMD)} &rarr;
 * {@code Node128P (552 B, 256b bitmap + 1 POPCNT)} &rarr; {@code Node256 (1028 B)}), fitting all
 * 8 node kinds cleanly inside the 3-bit tag space ({@code 0..7}).
 *
 * <p>Backed by the Lean 4 formal proofs in {@code formal/burstart/BurstArt/Model.lean} (6/6 jobs)
 * and {@code formal/art/Art/WideNodes.lean} (12/12 jobs).
 */
public final class WideBurstArtMap<V> extends AbstractMap<String, V> {

    public static final int DEFAULT_BURST_LIMIT = 64;
    public static final int MIN_BURST_LIMIT = 4;
    public static final int MAX_BURST_LIMIT = 64;

    private static final VarHandle INT_LE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private static final long SWAR_ONES = 0x0101_0101_0101_0101L;
    private static final long SWAR_HIGH = 0x8080_8080_8080_8080L;

    // 3-bit node tags (all 8 tags 0..7 cleanly utilized!)
    private static final int TAG_SHIFT = 29;
    private static final int ID_MASK = (1 << TAG_SHIFT) - 1;

    private static final int TAG_EMPTY = 0;
    private static final int TAG_LEAF = 1;
    private static final int TAG_NODE1 = 2;
    private static final int TAG_NODE8 = 3;
    private static final int TAG_NODE32 = 4;
    private static final int TAG_NODE128P = 5;
    private static final int TAG_NODE256 = 6;
    private static final int TAG_NODEWH = 7;

    // Packed (off << 13) | len inside NodeWH
    private static final int WH_LEN_BITS = 13;
    private static final int WH_LEN_MASK = (1 << WH_LEN_BITS) - 1;
    private static final int WH_MAX_OFF = (1 << (31 - WH_LEN_BITS)) - 1;
    private static final int WH_FLAG_SORTED = 1 << 30;
    private static final int WH_FLAG_HOPE = 1 << 31;
    private static final int WH_DEAD_MASK = (1 << 30) - 1;

    // Chunk geometries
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

    private static final int N8_STRIDE = 40;
    private static final int N8_SHIFT = 9;
    private static final int N8_CHUNK = 1 << N8_SHIFT;
    private static final int N8_MASK = N8_CHUNK - 1;

    private static final int N32_STRIDE = 160;
    private static final int N32_SHIFT = 7;
    private static final int N32_CHUNK = 1 << N32_SHIFT;
    private static final int N32_MASK = N32_CHUNK - 1;

    private static final int N128P_STRIDE = 552;
    private static final int N128P_SHIFT = 5;
    private static final int N128P_CHUNK = 1 << N128P_SHIFT;
    private static final int N128P_MASK = N128P_CHUNK - 1;

    private static final int N256_STRIDE = 1028;
    private static final int N256_SHIFT = 5;
    private static final int N256_CHUNK = 1 << N256_SHIFT;
    private static final int N256_MASK = N256_CHUNK - 1;

    private static final byte[] EMPTY_BYTES = new byte[0];

    /** Compact 2-array Wormhole-style burst container (~64 B fixed overhead). */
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
            int aBase = arenaBase(c);
            this.buf = new byte[aBase + Math.max(0, initArenaCap)];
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
                if (len > 0) System.arraycopy(oldBuf, oldABase + off, nb, newABase + pos, len);
                INT_LE.set(nb, newOffBase + (i << 2), (pos << WH_LEN_BITS) | len);
                pos += len;
            }
            if (vals.length != targetCap) vals = Arrays.copyOf(vals, targetCap);
            this.cap = targetCap;
            this.buf = nb;
            this.arenaPos = pos;
            clearDeadBytes();
        }

        void ensureSorted() {
            if (isSorted() || count <= 1) {
                setSorted(true);
                return;
            }
            int offBase = tagsBytes(cap);
            int aBase = offBase + (cap << 2);
            byte[] b = this.buf;
            Object[] v = this.vals;
            for (int i = 1; i < count; i++) {
                byte keyTag = b[i];
                int keyOl = (int) INT_LE.get(b, offBase + (i << 2));
                Object keyVal = v[i];
                int kOff = aBase + (keyOl >>> WH_LEN_BITS);
                int kLen = keyOl & WH_LEN_MASK;
                int j = i - 1;
                while (j >= 0) {
                    int jOl = (int) INT_LE.get(b, offBase + (j << 2));
                    int jOff = aBase + (jOl >>> WH_LEN_BITS);
                    int jLen = jOl & WH_LEN_MASK;
                    if (Arrays.compareUnsigned(b, jOff, jOff + jLen, b, kOff, kOff + kLen) <= 0) break;
                    b[j + 1] = b[j];
                    INT_LE.set(b, offBase + ((j + 1) << 2), jOl);
                    v[j + 1] = v[j];
                    j--;
                }
                b[j + 1] = keyTag;
                INT_LE.set(b, offBase + ((j + 1) << 2), keyOl);
                v[j + 1] = keyVal;
            }
            setSorted(true);
        }
    }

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

    private byte[][] node1s;    private int n1Next;    private int n1Free = -1;
    private byte[][] node8s;    private int n8Next;    private int n8Free = -1;
    private byte[][] node32s;   private int n32Next;   private int n32Free = -1;
    private byte[][] node128ps; private int n128pNext; private int n128pFree = -1;
    private byte[][] node256s;  private int n256Next;  private int n256Free = -1;

    private Object oldValue;
    private boolean found;

    public WideBurstArtMap() {
        this(DEFAULT_BURST_LIMIT);
    }

    public WideBurstArtMap(int burstLimit) {
        this(burstLimit, false);
    }

    public WideBurstArtMap(int burstLimit, boolean deferredFold) {
        if (burstLimit < MIN_BURST_LIMIT || burstLimit > MAX_BURST_LIMIT) {
            throw new IllegalArgumentException("burstLimit out of range: " + burstLimit);
        }
        this.burstLimit = burstLimit;
        this.deferredFold = deferredFold;
    }

    public boolean isDeferredFold() {
        return deferredFold;
    }

    public void setDeferredFold(boolean deferredFold) {
        this.deferredFold = deferredFold;
    }

    public SuffixMode suffixMode() {
        return suffixMode;
    }

    @SuppressWarnings("unchecked")
    public static <V> WideBurstArtMap<V> fromObjectArrays(Object[] keys, Object[] values, int burstLimit) {
        return fromObjectArrays(keys, values, burstLimit, false);
    }

    @SuppressWarnings("unchecked")
    public static <V> WideBurstArtMap<V> fromObjectArrays(
            Object[] keys, Object[] values, int burstLimit, boolean deferredFold) {
        WideBurstArtMap<V> map = new WideBurstArtMap<>(burstLimit, deferredFold);
        for (int i = 0; i < keys.length; i++) {
            map.put((String) keys[i], (V) values[i]);
        }
        return map;
    }

    public static <V> WideBurstArtMap<V> fromStringArenaArt(
            StringArenaArtMap<V> art, int burstLimit, SuffixMode mode) {
        WideBurstArtMap<V> map = new WideBurstArtMap<>(burstLimit);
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
        if (mode != SuffixMode.RAW) {
            map.applySuffixHope(mode);
        }
        return map;
    }

    @Override public int size() { return size; }
    @Override public boolean isEmpty() { return size == 0; }

    /* ===================== Hot-Path Lookup (0 B/op, C2-Inlined) ===================== */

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
            if (tag == TAG_NODEWH) {
                return (V) getFromWhFastAscii(whNodes[id], s, slen, depth);
            }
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

    /** Clean 4-tier branch lookup (~180 B bytecode, well under C2's 325 B FreqInlineSize!). */
    private int findChild(int tag, int id, int b) {
        if (tag == TAG_NODE8) {
            byte[] slab = node8s[id >>> N8_SHIFT];
            int base = (id & N8_MASK) * N8_STRIDE;
            long w = (long) LONG_LE.get(slab, base);
            long eq = w ^ ((b & 0xFFL) * SWAR_ONES);
            long m = (eq - SWAR_ONES) & ~eq & SWAR_HIGH;
            return m != 0L
                    ? (int) INT_LE.get(slab, base + 8 + ((Long.numberOfTrailingZeros(m) >>> 3) << 2))
                    : TAG_EMPTY;
        }
        if (tag == TAG_NODE32) {
            byte[] slab = node32s[id >>> N32_SHIFT];
            int base = (id & N32_MASK) * N32_STRIDE;
            return WideArenaArtMap.VECTOR_WIDE_ENABLED
                    ? VectorWideNodeHelper.findChildNode32(slab, base, b)
                    : findChildNode32Swar(slab, base, b);
        }
        if (tag == TAG_NODE128P) {
            byte[] slab = node128ps[id >>> N128P_SHIFT];
            int base = (id & N128P_MASK) * N128P_STRIDE;
            int word = b >>> 6;
            long w = (long) LONG_LE.get(slab, base + 8 + (word << 3));
            if (((w >>> b) & 1L) == 0L) return TAG_EMPTY;
            int rank = (slab[base + word] & 0xFF) + Long.bitCount(w & ((1L << b) - 1L));
            return (int) INT_LE.get(slab, base + 40 + (rank << 2));
        }
        byte[] slab = node256s[id >>> N256_SHIFT];
        int base = (id & N256_MASK) * N256_STRIDE;
        return (int) INT_LE.get(slab, base + 4 + (b << 2));
    }

    private static int findChildNode32Swar(byte[] slab, int base, int b) {
        long pat = (b & 0xFFL) * SWAR_ONES;
        for (int off = 0; off < 32; off += 8) {
            long eq = ((long) LONG_LE.get(slab, base + off)) ^ pat;
            long m = (eq - SWAR_ONES) & ~eq & SWAR_HIGH;
            if (m != 0L) {
                int lane = off + (Long.numberOfTrailingZeros(m) >>> 3);
                return (int) INT_LE.get(slab, base + 32 + (lane << 2));
            }
        }
        return TAG_EMPTY;
    }

    private Object getFromWhFastAscii(NodeWH wh, String s, int slen, int depth) {
        if (depth > slen) return null;
        int rem = slen - depth;
        if (wh.isHope()) {
            int slot = findSlotInWhHopeAscii(wh, s, depth, rem);
            return slot >= 0 ? wh.vals[slot] : null;
        }
        int count = wh.count;
        int cap = wh.cap;
        byte[] buf = wh.buf;
        int offBase = NodeWH.tagsBytes(cap);
        int arenaBase = offBase + (cap << 2);
        byte targetTag = tagOfAscii(s, depth, rem);
        long pattern = (targetTag & 0xFFL) * SWAR_ONES;
        for (int base = 0; base < count; base += 8) {
            long word = (long) LONG_LE.get(buf, base);
            long eq = word ^ pattern;
            long mask = (eq - SWAR_ONES) & ~eq & SWAR_HIGH;
            while (mask != 0L) {
                int slot = base + (Long.numberOfTrailingZeros(mask) >>> 3);
                mask &= mask - 1L;
                if (slot >= count) break;
                int offLen = (int) INT_LE.get(buf, offBase + (slot << 2));
                if ((offLen & WH_LEN_MASK) == rem) {
                    int pos = arenaBase + (offLen >>> WH_LEN_BITS);
                    if (equalsAscii(buf, pos, s, depth, rem)) {
                        return wh.vals[slot];
                    }
                }
            }
        }
        return null;
    }

    private int findSlotInWhFastAscii(NodeWH wh, String s, int slen, int depth) {
        if (depth > slen) return -1;
        int rem = slen - depth;
        if (wh.isHope()) return findSlotInWhHopeAscii(wh, s, depth, rem);
        int count = wh.count;
        int cap = wh.cap;
        byte[] buf = wh.buf;
        int offBase = NodeWH.tagsBytes(cap);
        int arenaBase = offBase + (cap << 2);
        byte targetTag = tagOfAscii(s, depth, rem);
        long pattern = (targetTag & 0xFFL) * SWAR_ONES;
        for (int base = 0; base < count; base += 8) {
            long word = (long) LONG_LE.get(buf, base);
            long eq = word ^ pattern;
            long mask = (eq - SWAR_ONES) & ~eq & SWAR_HIGH;
            while (mask != 0L) {
                int slot = base + (Long.numberOfTrailingZeros(mask) >>> 3);
                mask &= mask - 1L;
                if (slot >= count) break;
                int offLen = (int) INT_LE.get(buf, offBase + (slot << 2));
                if ((offLen & WH_LEN_MASK) == rem) {
                    int pos = arenaBase + (offLen >>> WH_LEN_BITS);
                    if (equalsAscii(buf, pos, s, depth, rem)) return slot;
                }
            }
        }
        return -1;
    }

    private int findSlotInWhHopeAscii(NodeWH wh, String s, int depth, int rem) {
        int count = wh.count;
        int cap = wh.cap;
        byte[] buf = wh.buf;
        byte targetTag = tagOfAscii(s, depth, rem);
        long pattern = (targetTag & 0xFFL) * SWAR_ONES;
        int offBase = NodeWH.tagsBytes(cap);
        int arenaBase = offBase + (cap << 2);
        int encLen = -2;
        for (int base = 0; base < count; base += 8) {
            long word = (long) LONG_LE.get(buf, base);
            long eq = word ^ pattern;
            long mask = (eq - SWAR_ONES) & ~eq & SWAR_HIGH;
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
                int offLen = (int) INT_LE.get(buf, offBase + (slot << 2));
                if ((offLen & WH_LEN_MASK) == encLen) {
                    int pos = arenaBase + (offLen >>> WH_LEN_BITS);
                    if (Arrays.equals(buf, pos, pos + encLen, probeEncBuf, 0, encLen)) return slot;
                }
            }
        }
        return -1;
    }

    private int findSlotInWhBytes(NodeWH wh, byte targetTag, byte[] target, int off, int len) {
        int count = wh.count;
        int cap = wh.cap;
        byte[] buf = wh.buf;
        int offBase = NodeWH.tagsBytes(cap);
        int arenaBase = offBase + (cap << 2);
        long pattern = (targetTag & 0xFFL) * SWAR_ONES;
        for (int base = 0; base < count; base += 8) {
            long word = (long) LONG_LE.get(buf, base);
            long eq = word ^ pattern;
            long mask = (eq - SWAR_ONES) & ~eq & SWAR_HIGH;
            while (mask != 0L) {
                int slot = base + (Long.numberOfTrailingZeros(mask) >>> 3);
                mask &= mask - 1L;
                if (slot >= count) break;
                int offLen = (int) INT_LE.get(buf, offBase + (slot << 2));
                if ((offLen & WH_LEN_MASK) == len) {
                    int pos = arenaBase + (offLen >>> WH_LEN_BITS);
                    if (Arrays.equals(buf, pos, pos + len, target, off, off + len)) return slot;
                }
            }
        }
        return -1;
    }

    private int findSlotInWhHopeRawBytes(NodeWH wh, byte[] raw, int rawOff, int rawLen) {
        int count = wh.count;
        int cap = wh.cap;
        byte[] buf = wh.buf;
        byte targetTag = tagOfBytes(raw, rawOff, rawLen);
        long pattern = (targetTag & 0xFFL) * SWAR_ONES;
        int offBase = NodeWH.tagsBytes(cap);
        int arenaBase = offBase + (cap << 2);
        int encLen = -2;
        for (int base = 0; base < count; base += 8) {
            long word = (long) LONG_LE.get(buf, base);
            long eq = word ^ pattern;
            long mask = (eq - SWAR_ONES) & ~eq & SWAR_HIGH;
            while (mask != 0L) {
                int slot = base + (Long.numberOfTrailingZeros(mask) >>> 3);
                mask &= mask - 1L;
                if (slot >= count) break;
                if (encLen == -2) {
                    encLen = encodeToProbeBuf(raw, rawOff, rawLen);
                    if (encLen < 0) return -1;
                }
                int offLen = (int) INT_LE.get(buf, offBase + (slot << 2));
                if ((offLen & WH_LEN_MASK) == encLen) {
                    int pos = arenaBase + (offLen >>> WH_LEN_BITS);
                    if (Arrays.equals(buf, pos, pos + encLen, probeEncBuf, 0, encLen)) return slot;
                }
            }
        }
        return -1;
    }

    private int findSlotInWhRawBytes(NodeWH wh, byte[] enc, int depth, int elen) {
        if (depth > elen) return -1;
        int rem = elen - depth;
        if (wh.isHope()) return findSlotInWhHopeRawBytes(wh, enc, depth, rem);
        return findSlotInWhBytes(wh, tagOfBytes(enc, depth, rem), enc, depth, rem);
    }

    @SuppressWarnings("unchecked")
    private V getSlow(int cur, String s) {
        byte[] enc = HopeEncoder.encodeCanonicalUtf8(s);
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
                return matchLeafBytes(id, enc, elen, depth) ? (V) leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK] : null;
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
        byte[] enc = HopeEncoder.encodeCanonicalUtf8(s);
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
            byte[] enc = HopeEncoder.encodeCanonicalUtf8(key);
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
            byte[] enc = HopeEncoder.encodeCanonicalUtf8(s);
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
        root = TAG_EMPTY; size = 0; allFastAscii = true;
        suffixMode = SuffixMode.RAW; hopeEncoder = null;
        leafVals = null; leafOff = null; leafNext = 0; freeLeaves = null; freeLeafCount = 0;
        suffixChunks = null; sufChunkIdx = 0; sufChunkPos = 0;
        whNodes = null; whNext = 0; freeWhNodes = null; freeWhCount = 0;
        node1s = null; n1Next = 0; n1Free = -1;
        node8s = null; n8Next = 0; n8Free = -1;
        node32s = null; n32Next = 0; n32Free = -1;
        node128ps = null; n128pNext = 0; n128pFree = -1;
        node256s = null; n256Next = 0; n256Free = -1;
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
            int branch = allocNode8Pair(bOld, leafHandle, bNew, newLeaf);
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
            int branch = allocNode8Pair(bOld, leafHandle, bNew, newLeaf);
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
                return burstNodeWh(whId, Arrays.copyOfRange(raw, rawOff, rawOff + rawLen), value);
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
        return burstNodeWh(whId, Arrays.copyOfRange(raw, rawOff, rawOff + rawLen), value);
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
        int branch = allocBranchFromSorted(childBytes, childHandles, distinctBytes);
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
            return allocLeaf(vals[lo], rem > 0 ? allocSuffixFromBytes(k, depth, rem) : SUFFIX_EMPTY);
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
        int branch = allocBranchFromSorted(childBytes, childHandles, nc);
        return wrapNode1ChainBytes(branch, first, depth, lcp);
    }

    private void applySuffixHope(SuffixMode mode) {
        if (mode == SuffixMode.RAW || whNext == 0) {
            this.suffixMode = mode;
            this.hopeEncoder = null;
            return;
        }
        long[] freq = new long[256];
        int totalEntries = 0;
        for (int id = 0; id < whNext; id++) {
            NodeWH wh = whNodes[id];
            if (wh == null || wh.count == 0) continue;
            totalEntries += wh.count;
            int offBase = NodeWH.tagsBytes(wh.cap);
            int aBase = offBase + (wh.cap << 2);
            byte[] buf = wh.buf;
            for (int i = 0; i < wh.count; i++) {
                int ol = (int) INT_LE.get(buf, offBase + (i << 2));
                int pos = aBase + (ol >>> WH_LEN_BITS);
                int len = ol & WH_LEN_MASK;
                for (int p = 0; p < len; p++) freq[buf[pos + p] & 0xFF]++;
            }
        }
        if (totalEntries == 0) { this.suffixMode = SuffixMode.RAW; this.hopeEncoder = null; return; }
        freq[0] = Math.max(1L, totalEntries);
        for (int b = 1; b < 128; b++) if (freq[b] == 0) freq[b] = 1L;
        if (!allFastAscii) for (int b = 128; b < 256; b++) if (freq[b] == 0) freq[b] = 1L;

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
                int elen = encodeToProbeBuf(oldBuf, aBase + (ol >>> WH_LEN_BITS), ol & WH_LEN_MASK);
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
                int len = ol & WH_LEN_MASK;
                int need = Math.max(32, len * 4 + 32);
                if (decScratch.length < need) decScratch = new byte[need];
                int rlen = enc.decodeBytesInto(oldBuf, aBase + (ol >>> WH_LEN_BITS), len, decScratch, 0);
                rawSufs[i] = rlen > 0 ? Arrays.copyOf(decScratch, rlen) : EMPTY_BYTES;
                totalRaw += rlen;
            }
            boolean wasSorted = wh.isSorted();
            NodeWH rawWh = new NodeWH(Math.max(2, cnt), Math.max(0, totalRaw), wasSorted, false);
            for (int i = 0; i < cnt; i++) {
                byte[] r = rawSufs[i];
                rawWh.appendEntry(oldBuf[i], r, 0, r.length, wh.vals[i], burstLimit);
            }
            rawWh.setSorted(wasSorted);
            whNodes[id] = rawWh;
        }
        this.hopeEncoder = null;
        this.suffixMode = SuffixMode.RAW;
    }

    /* ===================== Node8 / Node32 / Node128P / Node256 Mutations ===================== */

    private int allocNode8Pair(int b1, int c1, int b2, int c2) {
        int id = allocNode8Id();
        byte[] slab = node8s[id >>> N8_SHIFT];
        int base = (id & N8_MASK) * N8_STRIDE;
        Arrays.fill(slab, base, base + N8_STRIDE, (byte) 0);
        if (b1 < b2) {
            slab[base] = (byte) b1; slab[base + 1] = (byte) b2;
            INT_LE.set(slab, base + 8, c1); INT_LE.set(slab, base + 12, c2);
        } else {
            slab[base] = (byte) b2; slab[base + 1] = (byte) b1;
            INT_LE.set(slab, base + 8, c2); INT_LE.set(slab, base + 12, c1);
        }
        return makeHandle(TAG_NODE8, id);
    }

    private int allocBranchFromSorted(int[] childBytes, int[] childHandles, int count) {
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
        if (count <= 32) {
            int id = allocNode32Id();
            byte[] slab = node32s[id >>> N32_SHIFT];
            int base = (id & N32_MASK) * N32_STRIDE;
            Arrays.fill(slab, base, base + N32_STRIDE, (byte) 0);
            for (int i = 0; i < count; i++) {
                slab[base + i] = (byte) childBytes[i];
                INT_LE.set(slab, base + 32 + (i << 2), childHandles[i]);
            }
            return makeHandle(TAG_NODE32, id);
        }
        if (count <= 128) {
            int id = allocNode128PId();
            byte[] slab = node128ps[id >>> N128P_SHIFT];
            int base = (id & N128P_MASK) * N128P_STRIDE;
            Arrays.fill(slab, base, base + N128P_STRIDE, (byte) 0);
            long[] bm = new long[4];
            for (int i = 0; i < count; i++) {
                int k = childBytes[i];
                bm[k >>> 6] |= (1L << k);
                INT_LE.set(slab, base + 40 + (i << 2), childHandles[i]);
            }
            int c0 = Long.bitCount(bm[0]);
            int c1 = c0 + Long.bitCount(bm[1]);
            int c2 = c1 + Long.bitCount(bm[2]);
            slab[base] = 0;
            slab[base + 1] = (byte) c0;
            slab[base + 2] = (byte) c1;
            slab[base + 3] = (byte) c2;
            INT_LE.set(slab, base + 4, count);
            for (int w = 0; w < 4; w++) LONG_LE.set(slab, base + 8 + (w << 3), bm[w]);
            return makeHandle(TAG_NODE128P, id);
        }
        int id = allocNode256Id();
        byte[] slab = node256s[id >>> N256_SHIFT];
        int base = (id & N256_MASK) * N256_STRIDE;
        Arrays.fill(slab, base + 4, base + N256_STRIDE, (byte) 0);
        for (int i = 0; i < count; i++) {
            INT_LE.set(slab, base + 4 + (childBytes[i] << 2), childHandles[i]);
        }
        INT_LE.set(slab, base, count);
        return makeHandle(TAG_NODE256, id);
    }

    private void replaceChild(int tag, int id, int b, int nextChild) {
        if (tag == TAG_NODE8) {
            byte[] slab = node8s[id >>> N8_SHIFT];
            int base = (id & N8_MASK) * N8_STRIDE;
            for (int i = 0; i < 8; i++) {
                if ((int) INT_LE.get(slab, base + 8 + (i << 2)) == TAG_EMPTY) return;
                if ((slab[base + i] & 0xFF) == b) { INT_LE.set(slab, base + 8 + (i << 2), nextChild); return; }
            }
        } else if (tag == TAG_NODE32) {
            byte[] slab = node32s[id >>> N32_SHIFT];
            int base = (id & N32_MASK) * N32_STRIDE;
            for (int i = 0; i < 32; i++) {
                if ((int) INT_LE.get(slab, base + 32 + (i << 2)) == TAG_EMPTY) return;
                if ((slab[base + i] & 0xFF) == b) { INT_LE.set(slab, base + 32 + (i << 2), nextChild); return; }
            }
        } else if (tag == TAG_NODE128P) {
            byte[] slab = node128ps[id >>> N128P_SHIFT];
            int base = (id & N128P_MASK) * N128P_STRIDE;
            int word = b >>> 6;
            long w = (long) LONG_LE.get(slab, base + 8 + (word << 3));
            if (((w >>> b) & 1L) == 0L) return;
            int rank = (slab[base + word] & 0xFF) + Long.bitCount(w & ((1L << b) - 1L));
            INT_LE.set(slab, base + 40 + (rank << 2), nextChild);
        } else {
            byte[] slab = node256s[id >>> N256_SHIFT];
            INT_LE.set(slab, (id & N256_MASK) * N256_STRIDE + 4 + (b << 2), nextChild);
        }
    }

    private int addChild(int tag, int id, int b, int childHandle) {
        if (tag == TAG_NODE8) {
            byte[] slab = node8s[id >>> N8_SHIFT];
            int base = (id & N8_MASK) * N8_STRIDE;
            int cnt = 0;
            while (cnt < 8 && (int) INT_LE.get(slab, base + 8 + (cnt << 2)) != TAG_EMPTY) cnt++;
            if (cnt < 8) {
                int pos = cnt;
                while (pos > 0 && (slab[base + pos - 1] & 0xFF) > b) {
                    slab[base + pos] = slab[base + pos - 1];
                    INT_LE.set(slab, base + 8 + (pos << 2), (int) INT_LE.get(slab, base + 8 + ((pos - 1) << 2)));
                    pos--;
                }
                slab[base + pos] = (byte) b;
                INT_LE.set(slab, base + 8 + (pos << 2), childHandle);
                return makeHandle(TAG_NODE8, id);
            }
            int n32Id = allocNode32Id();
            byte[] s32 = node32s[n32Id >>> N32_SHIFT];
            int b32 = (n32Id & N32_MASK) * N32_STRIDE;
            Arrays.fill(s32, b32, b32 + N32_STRIDE, (byte) 0);
            int pos = 0;
            while (pos < 8 && (slab[base + pos] & 0xFF) < b) {
                s32[b32 + pos] = slab[base + pos];
                INT_LE.set(s32, b32 + 32 + (pos << 2), (int) INT_LE.get(slab, base + 8 + (pos << 2)));
                pos++;
            }
            s32[b32 + pos] = (byte) b;
            INT_LE.set(s32, b32 + 32 + (pos << 2), childHandle);
            for (int i = pos; i < 8; i++) {
                s32[b32 + i + 1] = slab[base + i];
                INT_LE.set(s32, b32 + 32 + ((i + 1) << 2), (int) INT_LE.get(slab, base + 8 + (i << 2)));
            }
            freeNode8Id(id);
            return makeHandle(TAG_NODE32, n32Id);
        }
        if (tag == TAG_NODE32) {
            byte[] slab = node32s[id >>> N32_SHIFT];
            int base = (id & N32_MASK) * N32_STRIDE;
            int cnt = 0;
            while (cnt < 32 && (int) INT_LE.get(slab, base + 32 + (cnt << 2)) != TAG_EMPTY) cnt++;
            if (cnt < 32) {
                int pos = cnt;
                while (pos > 0 && (slab[base + pos - 1] & 0xFF) > b) {
                    slab[base + pos] = slab[base + pos - 1];
                    INT_LE.set(slab, base + 32 + (pos << 2), (int) INT_LE.get(slab, base + 32 + ((pos - 1) << 2)));
                    pos--;
                }
                slab[base + pos] = (byte) b;
                INT_LE.set(slab, base + 32 + (pos << 2), childHandle);
                return makeHandle(TAG_NODE32, id);
            }
            int nId = allocNode128PId();
            byte[] dst = node128ps[nId >>> N128P_SHIFT];
            int dstBase = (nId & N128P_MASK) * N128P_STRIDE;
            Arrays.fill(dst, dstBase, dstBase + N128P_STRIDE, (byte) 0);
            long[] bm = new long[4];
            int pos = 0, out = 0;
            while (pos < 32 && (slab[base + pos] & 0xFF) < b) {
                int k = slab[base + pos] & 0xFF;
                bm[k >>> 6] |= (1L << k);
                INT_LE.set(dst, dstBase + 40 + (out++ << 2), (int) INT_LE.get(slab, base + 32 + (pos++ << 2)));
            }
            bm[b >>> 6] |= (1L << b);
            INT_LE.set(dst, dstBase + 40 + (out++ << 2), childHandle);
            while (pos < 32) {
                int k = slab[base + pos] & 0xFF;
                bm[k >>> 6] |= (1L << k);
                INT_LE.set(dst, dstBase + 40 + (out++ << 2), (int) INT_LE.get(slab, base + 32 + (pos++ << 2)));
            }
            int c0 = Long.bitCount(bm[0]), c1 = c0 + Long.bitCount(bm[1]), c2 = c1 + Long.bitCount(bm[2]);
            dst[dstBase] = 0; dst[dstBase + 1] = (byte) c0; dst[dstBase + 2] = (byte) c1; dst[dstBase + 3] = (byte) c2;
            INT_LE.set(dst, dstBase + 4, out);
            for (int w = 0; w < 4; w++) LONG_LE.set(dst, dstBase + 8 + (w << 3), bm[w]);
            freeNode32Id(id);
            return makeHandle(TAG_NODE128P, nId);
        }
        if (tag == TAG_NODE128P) {
            byte[] slab = node128ps[id >>> N128P_SHIFT];
            int base = (id & N128P_MASK) * N128P_STRIDE;
            int cnt = (int) INT_LE.get(slab, base + 4);
            if (cnt < 128) {
                int word = b >>> 6;
                long w = (long) LONG_LE.get(slab, base + 8 + (word << 3));
                int rank = (slab[base + word] & 0xFF) + Long.bitCount(w & ((1L << b) - 1L));
                for (int i = cnt; i > rank; i--) {
                    INT_LE.set(slab, base + 40 + (i << 2), (int) INT_LE.get(slab, base + 40 + ((i - 1) << 2)));
                }
                INT_LE.set(slab, base + 40 + (rank << 2), childHandle);
                LONG_LE.set(slab, base + 8 + (word << 3), w | (1L << b));
                for (int j = word + 1; j < 4; j++) slab[base + j]++;
                INT_LE.set(slab, base + 4, cnt + 1);
                return makeHandle(TAG_NODE128P, id);
            }
            int n256Id = allocNode256Id();
            byte[] s256 = node256s[n256Id >>> N256_SHIFT];
            int b256 = (n256Id & N256_MASK) * N256_STRIDE;
            Arrays.fill(s256, b256 + 4, b256 + N256_STRIDE, (byte) 0);
            int rank = 0;
            for (int w = 0; w < 4; w++) {
                long bits = (long) LONG_LE.get(slab, base + 8 + (w << 3));
                while (bits != 0L) {
                    int bit = Long.numberOfTrailingZeros(bits);
                    bits &= bits - 1L;
                    int k = (w << 6) | bit;
                    INT_LE.set(s256, b256 + 4 + (k << 2), (int) INT_LE.get(slab, base + 40 + (rank++ << 2)));
                }
            }
            INT_LE.set(s256, b256 + 4 + (b << 2), childHandle);
            INT_LE.set(s256, b256, rank + 1);
            freeNode128PId(id);
            return makeHandle(TAG_NODE256, n256Id);
        }
        byte[] slab = node256s[id >>> N256_SHIFT];
        int base = (id & N256_MASK) * N256_STRIDE;
        INT_LE.set(slab, base + 4 + (b << 2), childHandle);
        INT_LE.set(slab, base, ((int) INT_LE.get(slab, base)) + 1);
        return makeHandle(TAG_NODE256, id);
    }

    private int removeChild(int tag, int id, int b) {
        if (tag == TAG_NODE8) {
            byte[] slab = node8s[id >>> N8_SHIFT];
            int base = (id & N8_MASK) * N8_STRIDE;
            int cnt = 0;
            while (cnt < 8 && (int) INT_LE.get(slab, base + 8 + (cnt << 2)) != TAG_EMPTY) cnt++;
            int idx = -1;
            for (int i = 0; i < cnt; i++) if ((slab[base + i] & 0xFF) == b) { idx = i; break; }
            if (idx >= 0) {
                for (int i = idx; i < cnt - 1; i++) {
                    slab[base + i] = slab[base + i + 1];
                    INT_LE.set(slab, base + 8 + (i << 2), (int) INT_LE.get(slab, base + 8 + ((i + 1) << 2)));
                }
                cnt--;
                slab[base + cnt] = 0;
                INT_LE.set(slab, base + 8 + (cnt << 2), TAG_EMPTY);
            }
            if (cnt == 1) {
                int remByte = slab[base] & 0xFF;
                int remChild = (int) INT_LE.get(slab, base + 8);
                freeNode8Id(id);
                return collapseSingleEdge(remByte, remChild);
            }
            if (cnt == 0) { freeNode8Id(id); return TAG_EMPTY; }
            return makeHandle(TAG_NODE8, id);
        }
        if (tag == TAG_NODE32) {
            byte[] slab = node32s[id >>> N32_SHIFT];
            int base = (id & N32_MASK) * N32_STRIDE;
            int cnt = 0;
            while (cnt < 32 && (int) INT_LE.get(slab, base + 32 + (cnt << 2)) != TAG_EMPTY) cnt++;
            int idx = -1;
            for (int i = 0; i < cnt; i++) if ((slab[base + i] & 0xFF) == b) { idx = i; break; }
            if (idx >= 0) {
                for (int i = idx; i < cnt - 1; i++) {
                    slab[base + i] = slab[base + i + 1];
                    INT_LE.set(slab, base + 32 + (i << 2), (int) INT_LE.get(slab, base + 32 + ((i + 1) << 2)));
                }
                cnt--;
                slab[base + cnt] = 0;
                INT_LE.set(slab, base + 32 + (cnt << 2), TAG_EMPTY);
            }
            if (cnt <= 6) {
                int n8Id = allocNode8Id();
                byte[] s8 = node8s[n8Id >>> N8_SHIFT];
                int b8 = (n8Id & N8_MASK) * N8_STRIDE;
                Arrays.fill(s8, b8, b8 + N8_STRIDE, (byte) 0);
                for (int i = 0; i < cnt; i++) {
                    s8[b8 + i] = slab[base + i];
                    INT_LE.set(s8, b8 + 8 + (i << 2), (int) INT_LE.get(slab, base + 32 + (i << 2)));
                }
                freeNode32Id(id);
                return makeHandle(TAG_NODE8, n8Id);
            }
            return makeHandle(TAG_NODE32, id);
        }
        if (tag == TAG_NODE128P) {
            byte[] slab = node128ps[id >>> N128P_SHIFT];
            int base = (id & N128P_MASK) * N128P_STRIDE;
            int word = b >>> 6;
            long w = (long) LONG_LE.get(slab, base + 8 + (word << 3));
            if (((w >>> b) & 1L) == 0L) return makeHandle(TAG_NODE128P, id);
            int cnt = (int) INT_LE.get(slab, base + 4);
            int rank = (slab[base + word] & 0xFF) + Long.bitCount(w & ((1L << b) - 1L));
            for (int i = rank; i < cnt - 1; i++) {
                INT_LE.set(slab, base + 40 + (i << 2), (int) INT_LE.get(slab, base + 40 + ((i + 1) << 2)));
            }
            cnt--;
            INT_LE.set(slab, base + 40 + (cnt << 2), TAG_EMPTY);
            LONG_LE.set(slab, base + 8 + (word << 3), w & ~(1L << b));
            for (int j = word + 1; j < 4; j++) slab[base + j]--;
            INT_LE.set(slab, base + 4, cnt);
            if (cnt <= 24) {
                int n32Id = allocNode32Id();
                byte[] s32 = node32s[n32Id >>> N32_SHIFT];
                int b32 = (n32Id & N32_MASK) * N32_STRIDE;
                Arrays.fill(s32, b32, b32 + N32_STRIDE, (byte) 0);
                int r = 0;
                for (int ww = 0; ww < 4; ww++) {
                    long bits = (long) LONG_LE.get(slab, base + 8 + (ww << 3));
                    while (bits != 0L) {
                        int bit = Long.numberOfTrailingZeros(bits);
                        bits &= bits - 1L;
                        s32[b32 + r] = (byte) ((ww << 6) | bit);
                        INT_LE.set(s32, b32 + 32 + (r << 2), (int) INT_LE.get(slab, base + 40 + (r << 2)));
                        r++;
                    }
                }
                freeNode128PId(id);
                return makeHandle(TAG_NODE32, n32Id);
            }
            return makeHandle(TAG_NODE128P, id);
        }
        byte[] slab = node256s[id >>> N256_SHIFT];
        int base = (id & N256_MASK) * N256_STRIDE;
        INT_LE.set(slab, base + 4 + (b << 2), TAG_EMPTY);
        int cnt = ((int) INT_LE.get(slab, base)) - 1;
        INT_LE.set(slab, base, cnt);
        if (cnt <= 96) {
            int nId = allocNode128PId();
            byte[] dst = node128ps[nId >>> N128P_SHIFT];
            int dstBase = (nId & N128P_MASK) * N128P_STRIDE;
            Arrays.fill(dst, dstBase, dstBase + N128P_STRIDE, (byte) 0);
            long[] bm = new long[4];
            int out = 0;
            for (int k = 0; k < 256; k++) {
                int c = (int) INT_LE.get(slab, base + 4 + (k << 2));
                if (c != TAG_EMPTY) {
                    bm[k >>> 6] |= (1L << k);
                    INT_LE.set(dst, dstBase + 40 + (out++ << 2), c);
                }
            }
            int c0 = Long.bitCount(bm[0]), c1 = c0 + Long.bitCount(bm[1]), c2 = c1 + Long.bitCount(bm[2]);
            dst[dstBase] = 0; dst[dstBase + 1] = (byte) c0; dst[dstBase + 2] = (byte) c1; dst[dstBase + 3] = (byte) c2;
            INT_LE.set(dst, dstBase + 4, out);
            for (int w = 0; w < 4; w++) LONG_LE.set(dst, dstBase + 8 + (w << 3), bm[w]);
            freeNode256Id(id);
            return makeHandle(TAG_NODE128P, nId);
        }
        return makeHandle(TAG_NODE256, id);
    }

    /* ===================== Ordered Iteration & Diagnostics ===================== */

    @Override
    public void forEach(BiConsumer<? super String, ? super V> action) {
        Objects.requireNonNull(action);
        if (root == TAG_EMPTY) return;
        forEachDfs(root, new byte[256], 0, (hopeEncoder != null) ? new byte[512] : null, action);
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
            Object[] vals = wh.vals;
            if (wh.isHope() && hopeEncoder != null) {
                HopeEncoder enc = this.hopeEncoder;
                for (int i = 0; i < count; i++) {
                    int ol = (int) INT_LE.get(buf, offBase + (i << 2));
                    action.accept(enc.decodeWithPrefix(pathBuf, 0, depth, buf, aBase + (ol >>> WH_LEN_BITS), ol & WH_LEN_MASK, decScratch), (V) vals[i]);
                }
            } else {
                for (int i = 0; i < count; i++) {
                    int ol = (int) INT_LE.get(buf, offBase + (i << 2));
                    int pos = aBase + (ol >>> WH_LEN_BITS);
                    int len = ol & WH_LEN_MASK;
                    int total = depth + len;
                    if (total > pathBuf.length) pathBuf = Arrays.copyOf(pathBuf, Math.max(total, pathBuf.length << 1));
                    if (len > 0) System.arraycopy(buf, pos, pathBuf, depth, len);
                    String k = allFastAscii
                            ? new String(pathBuf, 0, total, StandardCharsets.ISO_8859_1)
                            : HopeEncoder.decodeRawBytesToString(pathBuf, 0, total, false);
                    action.accept(k, (V) vals[i]);
                }
            }
            return pathBuf;
        }
        if (tag == TAG_LEAF) {
            int off = leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK];
            int total = depth;
            if (off != SUFFIX_EMPTY) {
                byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
                int pos = off & SUF_MASK;
                int b0 = chunk[pos] & 0xFF;
                int sufLen = ((b0 & 0x80) == 0) ? b0 : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
                int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
                total = depth + sufLen;
                if (total > pathBuf.length) pathBuf = Arrays.copyOf(pathBuf, Math.max(total, pathBuf.length << 1));
                System.arraycopy(chunk, dataPos, pathBuf, depth, sufLen);
            }
            String k = allFastAscii
                    ? new String(pathBuf, 0, total, StandardCharsets.ISO_8859_1)
                    : HopeEncoder.decodeRawBytesToString(pathBuf, 0, total, false);
            action.accept(k, (V) leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK]);
            return pathBuf;
        }
        if (tag == TAG_NODE1) {
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int child = (int) INT_LE.get(slab, base);
            int len = (int) INT_LE.get(slab, base + 4);
            long pfx0 = (long) LONG_LE.get(slab, base + 8);
            long pfx1 = len > 8 ? (long) LONG_LE.get(slab, base + 16) : 0L;
            if (depth + len > pathBuf.length) pathBuf = Arrays.copyOf(pathBuf, Math.max(depth + len, pathBuf.length << 1));
            for (int i = 0; i < len; i++) pathBuf[depth + i] = (byte) node1ByteAt(pfx0, pfx1, i);
            return forEachDfs(child, pathBuf, depth + len, decScratch, action);
        }
        if (depth + 1 > pathBuf.length) pathBuf = Arrays.copyOf(pathBuf, pathBuf.length << 1);
        if (tag == TAG_NODE8) {
            byte[] slab = node8s[id >>> N8_SHIFT];
            int base = (id & N8_MASK) * N8_STRIDE;
            for (int i = 0; i < 8; i++) {
                int ch = (int) INT_LE.get(slab, base + 8 + (i << 2));
                if (ch == TAG_EMPTY) break;
                int b = slab[base + i] & 0xFF;
                if (b == 0) pathBuf = forEachDfs(ch, pathBuf, depth, decScratch, action);
                else { pathBuf[depth] = (byte) b; pathBuf = forEachDfs(ch, pathBuf, depth + 1, decScratch, action); }
            }
        } else if (tag == TAG_NODE32) {
            byte[] slab = node32s[id >>> N32_SHIFT];
            int base = (id & N32_MASK) * N32_STRIDE;
            for (int i = 0; i < 32; i++) {
                int ch = (int) INT_LE.get(slab, base + 32 + (i << 2));
                if (ch == TAG_EMPTY) break;
                int b = slab[base + i] & 0xFF;
                if (b == 0) pathBuf = forEachDfs(ch, pathBuf, depth, decScratch, action);
                else { pathBuf[depth] = (byte) b; pathBuf = forEachDfs(ch, pathBuf, depth + 1, decScratch, action); }
            }
        } else if (tag == TAG_NODE128P) {
            byte[] slab = node128ps[id >>> N128P_SHIFT];
            int base = (id & N128P_MASK) * N128P_STRIDE;
            int rank = 0;
            for (int w = 0; w < 4; w++) {
                long bits = (long) LONG_LE.get(slab, base + 8 + (w << 3));
                while (bits != 0L) {
                    int bit = Long.numberOfTrailingZeros(bits);
                    bits &= bits - 1L;
                    int b = (w << 6) | bit;
                    int ch = (int) INT_LE.get(slab, base + 40 + (rank++ << 2));
                    if (b == 0) pathBuf = forEachDfs(ch, pathBuf, depth, decScratch, action);
                    else { pathBuf[depth] = (byte) b; pathBuf = forEachDfs(ch, pathBuf, depth + 1, decScratch, action); }
                }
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
            int child = (int) INT_LE.get(slab, base);
            int len = (int) INT_LE.get(slab, base + 4);
            long pfx0 = (long) LONG_LE.get(slab, base + 8);
            long pfx1 = len > 8 ? (long) LONG_LE.get(slab, base + 16) : 0L;
            if (depth + len > pathBuf.length) pathBuf = Arrays.copyOf(pathBuf, Math.max(depth + len, pathBuf.length << 1));
            for (int i = 0; i < len; i++) pathBuf[depth + i] = (byte) node1ByteAt(pfx0, pfx1, i);
            return collectAllRawSorted(child, pathBuf, depth + len, outKeys, outVals, cursor);
        }
        if (depth + 1 > pathBuf.length) pathBuf = Arrays.copyOf(pathBuf, pathBuf.length << 1);
        if (tag == TAG_NODE8) {
            byte[] slab = node8s[id >>> N8_SHIFT];
            int base = (id & N8_MASK) * N8_STRIDE;
            for (int i = 0; i < 8; i++) {
                int ch = (int) INT_LE.get(slab, base + 8 + (i << 2));
                if (ch == TAG_EMPTY) break;
                int b = slab[base + i] & 0xFF;
                if (b == 0) pathBuf = collectAllRawSorted(ch, pathBuf, depth, outKeys, outVals, cursor);
                else { pathBuf[depth] = (byte) b; pathBuf = collectAllRawSorted(ch, pathBuf, depth + 1, outKeys, outVals, cursor); }
            }
        } else if (tag == TAG_NODE32) {
            byte[] slab = node32s[id >>> N32_SHIFT];
            int base = (id & N32_MASK) * N32_STRIDE;
            for (int i = 0; i < 32; i++) {
                int ch = (int) INT_LE.get(slab, base + 32 + (i << 2));
                if (ch == TAG_EMPTY) break;
                int b = slab[base + i] & 0xFF;
                if (b == 0) pathBuf = collectAllRawSorted(ch, pathBuf, depth, outKeys, outVals, cursor);
                else { pathBuf[depth] = (byte) b; pathBuf = collectAllRawSorted(ch, pathBuf, depth + 1, outKeys, outVals, cursor); }
            }
        } else if (tag == TAG_NODE128P) {
            byte[] slab = node128ps[id >>> N128P_SHIFT];
            int base = (id & N128P_MASK) * N128P_STRIDE;
            int rank = 0;
            for (int w = 0; w < 4; w++) {
                long bits = (long) LONG_LE.get(slab, base + 8 + (w << 3));
                while (bits != 0L) {
                    int bit = Long.numberOfTrailingZeros(bits);
                    bits &= bits - 1L;
                    int b = (w << 6) | bit;
                    int ch = (int) INT_LE.get(slab, base + 40 + (rank++ << 2));
                    if (b == 0) pathBuf = collectAllRawSorted(ch, pathBuf, depth, outKeys, outVals, cursor);
                    else { pathBuf[depth] = (byte) b; pathBuf = collectAllRawSorted(ch, pathBuf, depth + 1, outKeys, outVals, cursor); }
                }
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

    @Override
    public Set<Entry<String, V>> entrySet() {
        return new AbstractSet<>() {
            @Override public int size() { return size; }
            @Override public Iterator<Entry<String, V>> iterator() {
                List<Entry<String, V>> list = new ArrayList<>(size);
                WideBurstArtMap.this.forEach((k, v) -> list.add(new SimpleImmutableEntry<>(k, v)));
                return list.iterator();
            }
            @Override public void clear() { WideBurstArtMap.this.clear(); }
        };
    }

    /** Diagnostics: {@code [wh, leaf, n1, n8, n32, n128P, n256]}. */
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
            case TAG_NODE8 -> {
                s[3]++;
                byte[] slab = node8s[id >>> N8_SHIFT]; int base = (id & N8_MASK) * N8_STRIDE;
                for (int i = 0; i < 8; i++) { int c = (int) INT_LE.get(slab, base + 8 + (i << 2)); if (c == TAG_EMPTY) break; countStatsDfs(c, s); }
            }
            case TAG_NODE32 -> {
                s[4]++;
                byte[] slab = node32s[id >>> N32_SHIFT]; int base = (id & N32_MASK) * N32_STRIDE;
                for (int i = 0; i < 32; i++) { int c = (int) INT_LE.get(slab, base + 32 + (i << 2)); if (c == TAG_EMPTY) break; countStatsDfs(c, s); }
            }
            case TAG_NODE128P -> {
                s[5]++;
                byte[] slab = node128ps[id >>> N128P_SHIFT]; int base = (id & N128P_MASK) * N128P_STRIDE;
                int cnt = (int) INT_LE.get(slab, base + 4);
                for (int i = 0; i < cnt; i++) countStatsDfs((int) INT_LE.get(slab, base + 40 + (i << 2)), s);
            }
            case TAG_NODE256 -> {
                s[6]++;
                byte[] slab = node256s[id >>> N256_SHIFT]; int base = (id & N256_MASK) * N256_STRIDE;
                for (int b = 0; b < 256; b++) { int c = (int) INT_LE.get(slab, base + 4 + (b << 2)); if (c != TAG_EMPTY) countStatsDfs(c, s); }
            }
            default -> {}
        }
    }

    /* ===================== Shared Helpers & Allocators ===================== */

    private static int makeHandle(int tag, int id) { return (tag << TAG_SHIFT) | id; }
    private static boolean isFastAscii(String s) {
        for (int i = 0, len = s.length(); i < len; i++) { char c = s.charAt(i); if (c < 2 || c > 0x7F) return false; }
        return true;
    }

    private int allocWh(int initCap, int initArenaCap, boolean sorted, boolean hope) {
        int id;
        if (freeWhCount > 0) id = freeWhNodes[--freeWhCount];
        else {
            id = whNext++;
            if (whNodes == null) whNodes = new NodeWH[8];
            else if (id >= whNodes.length) whNodes = Arrays.copyOf(whNodes, whNodes.length << 1);
        }
        whNodes[id] = new NodeWH(initCap, initArenaCap, sorted, hope);
        return id;
    }

    private void freeWh(int id) {
        whNodes[id] = null;
        if (freeWhNodes == null) freeWhNodes = new int[8];
        else if (freeWhCount == freeWhNodes.length) freeWhNodes = Arrays.copyOf(freeWhNodes, freeWhNodes.length << 1);
        freeWhNodes[freeWhCount++] = id;
    }

    private void ensureProbeRaw(int len) { if (probeRawBuf.length < len) probeRawBuf = new byte[Math.max(len, probeRawBuf.length << 1)]; }
    private int encodeToProbeBuf(byte[] raw, int off, int len) {
        int need = len * 4 + 32;
        if (probeEncBuf.length < need) probeEncBuf = new byte[Math.max(need, probeEncBuf.length << 1)];
        return hopeEncoder.encodeBytes(raw, off, len, probeEncBuf);
    }

    private static byte tagOfAscii(String s, int off, int len) {
        int h = len * 0x9E3779B1;
        if (len > 0) {
            h ^= (s.charAt(off) & 0xFF) * 31;
            h ^= (s.charAt(off + (len >>> 1)) & 0xFF) * 131;
            h ^= (s.charAt(off + len - 1) & 0xFF) * 17;
        }
        h ^= (h >>> 16); h ^= (h >>> 8);
        int t = h & 0x7F;
        return (byte) (t == 0 ? 1 : t);
    }

    private static byte tagOfBytes(byte[] b, int off, int len) {
        int h = len * 0x9E3779B1;
        if (len > 0) {
            h ^= (b[off] & 0xFF) * 31;
            h ^= (b[off + (len >>> 1)] & 0xFF) * 131;
            h ^= (b[off + len - 1] & 0xFF) * 17;
        }
        h ^= (h >>> 16); h ^= (h >>> 8);
        int t = h & 0x7F;
        return (byte) (t == 0 ? 1 : t);
    }

    private static boolean equalsAscii(byte[] buf, int pos, String s, int sOff, int len) {
        for (int i = 0; i < len; i++) if ((buf[pos + i] & 0xFF) != s.charAt(sOff + i)) return false;
        return true;
    }

    private boolean matchLeafFast(int leafId, String s, int slen, int depth) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (depth > slen) return off == SUFFIX_EMPTY;
        int rem = slen - depth;
        if (off == SUFFIX_EMPTY) return rem == 0;
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int pos = off & SUF_MASK;
        int b0 = chunk[pos] & 0xFF;
        int sufLen = ((b0 & 0x80) == 0) ? b0 : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
        int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
        if (rem != sufLen) return false;
        for (int i = 0; i < sufLen; i++) if (s.charAt(depth + i) != (chunk[dataPos + i] & 0xFF)) return false;
        return true;
    }

    private boolean matchLeafBytes(int leafId, byte[] enc, int elen, int depth) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (depth > elen) return off == SUFFIX_EMPTY;
        int rem = elen - depth;
        if (off == SUFFIX_EMPTY) return rem == 0;
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int pos = off & SUF_MASK;
        int b0 = chunk[pos] & 0xFF;
        int sufLen = ((b0 & 0x80) == 0) ? b0 : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
        int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
        if (rem != sufLen) return false;
        return Arrays.equals(chunk, dataPos, dataPos + sufLen, enc, depth, depth + sufLen);
    }

    private static int matchNode1Fast(byte[] slab, int base, String s, int slen, int depth) {
        int len = (int) INT_LE.get(slab, base + 4);
        if (depth + len > slen) return -1;
        long pfx0 = (long) LONG_LE.get(slab, base + 8);
        for (int i = 0, c0 = Math.min(len, 8); i < c0; i++)
            if (s.charAt(depth + i) != (int) ((pfx0 >>> ((7 - i) << 3)) & 0xFFL)) return -1;
        if (len > 8) {
            long pfx1 = (long) LONG_LE.get(slab, base + 16);
            for (int i = 0, c1 = len - 8; i < c1; i++)
                if (s.charAt(depth + 8 + i) != (int) ((pfx1 >>> ((7 - i) << 3)) & 0xFFL)) return -1;
        }
        return len;
    }

    private static int matchNode1Bytes(byte[] slab, int base, byte[] enc, int elen, int depth) {
        int len = (int) INT_LE.get(slab, base + 4);
        if (depth + len > elen) return -1;
        long pfx0 = (long) LONG_LE.get(slab, base + 8);
        for (int i = 0, c0 = Math.min(len, 8); i < c0; i++)
            if ((enc[depth + i] & 0xFF) != (int) ((pfx0 >>> ((7 - i) << 3)) & 0xFFL)) return -1;
        if (len > 8) {
            long pfx1 = (long) LONG_LE.get(slab, base + 16);
            for (int i = 0, c1 = len - 8; i < c1; i++)
                if ((enc[depth + 8 + i] & 0xFF) != (int) ((pfx1 >>> ((7 - i) << 3)) & 0xFFL)) return -1;
        }
        return len;
    }

    private static int firstMismatchNode1Ascii(String s, int slen, int depth, int len, long pfx0, long pfx1) {
        for (int i = 0, c0 = Math.min(len, 8); i < c0; i++)
            if (depth + i >= slen || s.charAt(depth + i) != (int) ((pfx0 >>> ((7 - i) << 3)) & 0xFFL)) return i;
        if (len > 8) {
            for (int i = 0, c1 = len - 8; i < c1; i++)
                if (depth + 8 + i >= slen || s.charAt(depth + 8 + i) != (int) ((pfx1 >>> ((7 - i) << 3)) & 0xFFL)) return 8 + i;
        }
        return len;
    }

    private static int firstMismatchNode1Bytes(byte[] enc, int elen, int depth, int len, long pfx0, long pfx1) {
        for (int i = 0, c0 = Math.min(len, 8); i < c0; i++)
            if (depth + i >= elen || (enc[depth + i] & 0xFF) != (int) ((pfx0 >>> ((7 - i) << 3)) & 0xFFL)) return i;
        if (len > 8) {
            for (int i = 0, c1 = len - 8; i < c1; i++)
                if (depth + 8 + i >= elen || (enc[depth + 8 + i] & 0xFF) != (int) ((pfx1 >>> ((7 - i) << 3)) & 0xFFL)) return 8 + i;
        }
        return len;
    }

    private int splitNode1Ascii(int n1Id, byte[] slab, int base, int len, long pfx0, long pfx1,
                                int mismatch, String s, int slen, V value, int depth) {
        int existingChild = (int) INT_LE.get(slab, base);
        int bOld = node1ByteAt(pfx0, pfx1, mismatch);
        int bNew = (depth + mismatch < slen) ? s.charAt(depth + mismatch) : 0;
        int remOld = len - mismatch - 1;
        int oldBranchChild = remOld > 0
                ? allocNode1(existingChild, remOld,
                        extractNode1Slice(pfx0, pfx1, mismatch + 1, Math.min(remOld, 8)),
                        remOld > 8 ? extractNode1Slice(pfx0, pfx1, mismatch + 9, remOld - 8) : 0L)
                : existingChild;
        int newOff = (depth + mismatch + 1 < slen) ? allocSuffixFromAscii(s, depth + mismatch + 1, slen - depth - mismatch - 1) : SUFFIX_EMPTY;
        int branch = allocNode8Pair(bOld, oldBranchChild, bNew, allocLeaf(value, newOff));
        if (mismatch == 0) { freeNode1Id(n1Id); return branch; }
        byte[] s1 = node1s[n1Id >>> N1_SHIFT]; int b1 = (n1Id & N1_MASK) * N1_STRIDE;
        INT_LE.set(s1, b1, branch);
        INT_LE.set(s1, b1 + 4, mismatch);
        LONG_LE.set(s1, b1 + 8, maskPrefixBE64(pfx0, Math.min(mismatch, 8)));
        LONG_LE.set(s1, b1 + 16, mismatch > 8 ? maskPrefixBE64(pfx1, mismatch - 8) : 0L);
        return makeHandle(TAG_NODE1, n1Id);
    }

    private int splitNode1Bytes(int n1Id, byte[] slab, int base, int len, long pfx0, long pfx1,
                                int mismatch, byte[] enc, int elen, V value, int depth) {
        int existingChild = (int) INT_LE.get(slab, base);
        int bOld = node1ByteAt(pfx0, pfx1, mismatch);
        int bNew = (depth + mismatch < elen) ? (enc[depth + mismatch] & 0xFF) : 0;
        int remOld = len - mismatch - 1;
        int oldBranchChild = remOld > 0
                ? allocNode1(existingChild, remOld,
                        extractNode1Slice(pfx0, pfx1, mismatch + 1, Math.min(remOld, 8)),
                        remOld > 8 ? extractNode1Slice(pfx0, pfx1, mismatch + 9, remOld - 8) : 0L)
                : existingChild;
        int newOff = (depth + mismatch + 1 < elen) ? allocSuffixFromBytes(enc, depth + mismatch + 1, elen - depth - mismatch - 1) : SUFFIX_EMPTY;
        int branch = allocNode8Pair(bOld, oldBranchChild, bNew, allocLeaf(value, newOff));
        if (mismatch == 0) { freeNode1Id(n1Id); return branch; }
        byte[] s1 = node1s[n1Id >>> N1_SHIFT]; int b1 = (n1Id & N1_MASK) * N1_STRIDE;
        INT_LE.set(s1, b1, branch);
        INT_LE.set(s1, b1 + 4, mismatch);
        LONG_LE.set(s1, b1 + 8, maskPrefixBE64(pfx0, Math.min(mismatch, 8)));
        LONG_LE.set(s1, b1 + 16, mismatch > 8 ? maskPrefixBE64(pfx1, mismatch - 8) : 0L);
        return makeHandle(TAG_NODE1, n1Id);
    }

    private int fixNode1AfterRemove(int n1Id, int nextChild) {
        if (nextChild == TAG_EMPTY) { freeNode1Id(n1Id); return TAG_EMPTY; }
        byte[] slab = node1s[n1Id >>> N1_SHIFT]; int base = (n1Id & N1_MASK) * N1_STRIDE;
        int len = (int) INT_LE.get(slab, base + 4);
        long pfx0 = (long) LONG_LE.get(slab, base + 8);
        long pfx1 = len > 8 ? (long) LONG_LE.get(slab, base + 16) : 0L;
        int childTag = nextChild >>> TAG_SHIFT, childId = nextChild & ID_MASK;
        if (childTag == TAG_LEAF) {
            byte[] pfxBytes = new byte[len];
            for (int i = 0; i < len; i++) pfxBytes[i] = (byte) node1ByteAt(pfx0, pfx1, i);
            prependToLeafSuffix(childId, pfxBytes, 0, len);
            freeNode1Id(n1Id);
            return nextChild;
        }
        if (childTag == TAG_NODE1) {
            byte[] cSlab = node1s[childId >>> N1_SHIFT]; int cBase = (childId & N1_MASK) * N1_STRIDE;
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

    private int collapseSingleEdge(int b, int child) {
        if (b == 0) return child;
        int cTag = child >>> TAG_SHIFT, cId = child & ID_MASK;
        if (cTag == TAG_LEAF) { prependToLeafSuffix(cId, new byte[]{(byte) b}, 0, 1); return child; }
        if (cTag == TAG_NODE1) {
            byte[] slab = node1s[cId >>> N1_SHIFT]; int base = (cId & N1_MASK) * N1_STRIDE;
            int len = (int) INT_LE.get(slab, base + 4);
            if (len < 16) {
                long pfx0 = (long) LONG_LE.get(slab, base + 8);
                long pfx1 = len > 8 ? (long) LONG_LE.get(slab, base + 16) : 0L;
                byte[] merged = new byte[len + 1]; merged[0] = (byte) b;
                for (int i = 0; i < len; i++) merged[i + 1] = (byte) node1ByteAt(pfx0, pfx1, i);
                INT_LE.set(slab, base + 4, merged.length);
                LONG_LE.set(slab, base + 8, packPrefixBE64(merged, 0, Math.min(merged.length, 8)));
                LONG_LE.set(slab, base + 16, merged.length > 8 ? packPrefixBE64(merged, 8, merged.length - 8) : 0L);
                return child;
            }
        }
        return allocNode1(child, 1, ((long) b) << 56, 0L);
    }

    private int wrapNode1ChainAscii(int child, String s, int off, int len) {
        int cur = child, rem = len;
        while (rem > 0) {
            int chunk = Math.min(rem, 16); int start = off + rem - chunk;
            cur = allocNode1(cur, chunk, packPrefixAsciiBE64(s, start, Math.min(chunk, 8)),
                    chunk > 8 ? packPrefixAsciiBE64(s, start + 8, chunk - 8) : 0L);
            rem -= chunk;
        }
        return cur;
    }

    private int wrapNode1ChainBytes(int child, byte[] src, int off, int len) {
        int cur = child, rem = len;
        while (rem > 0) {
            int chunk = Math.min(rem, 16); int start = off + rem - chunk;
            cur = allocNode1(cur, chunk, packPrefixBE64(src, start, Math.min(chunk, 8)),
                    chunk > 8 ? packPrefixBE64(src, start + 8, chunk - 8) : 0L);
            rem -= chunk;
        }
        return cur;
    }

    private static int node1ByteAt(long pfx0, long pfx1, int idx) {
        return idx < 8 ? (int) ((pfx0 >>> ((7 - idx) << 3)) & 0xFFL) : (int) ((pfx1 >>> ((15 - idx) << 3)) & 0xFFL);
    }
    private static long extractNode1Slice(long pfx0, long pfx1, int start, int count) {
        long res = 0L;
        for (int i = 0; i < count; i++) res |= ((long) node1ByteAt(pfx0, pfx1, start + i)) << ((7 - i) << 3);
        return res;
    }
    private static long maskPrefixBE64(long pfx, int len) { return len <= 0 ? 0L : (len >= 8 ? pfx : (pfx & (~0L << ((8 - len) << 3)))); }
    private static long packPrefixAsciiBE64(String s, int off, int len) {
        long res = 0L; for (int i = 0; i < len; i++) res |= ((long) (s.charAt(off + i) & 0xFF)) << ((7 - i) << 3); return res;
    }
    private static long packPrefixBE64(byte[] src, int off, int len) {
        long res = 0L; for (int i = 0; i < len; i++) res |= ((long) (src[off + i] & 0xFF)) << ((7 - i) << 3); return res;
    }

    private int allocLeaf(Object val, int sufOff) {
        int id;
        if (freeLeafCount > 0) id = freeLeaves[--freeLeafCount];
        else {
            id = leafNext++; int c = id >>> LEAF_SHIFT;
            if (leafVals == null) { leafVals = new Object[4][]; leafOff = new int[4][]; }
            else if (c >= leafVals.length) { int nl = leafVals.length << 1; leafVals = Arrays.copyOf(leafVals, nl); leafOff = Arrays.copyOf(leafOff, nl); }
            if (leafVals[c] == null) { leafVals[c] = new Object[LEAF_CHUNK]; leafOff[c] = new int[LEAF_CHUNK]; }
        }
        leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK] = val;
        leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK] = sufOff;
        return makeHandle(TAG_LEAF, id);
    }
    private void freeLeaf(int id) {
        leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK] = null;
        leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK] = SUFFIX_FREED;
        if (freeLeaves == null) freeLeaves = new int[16];
        else if (freeLeafCount == freeLeaves.length) freeLeaves = Arrays.copyOf(freeLeaves, freeLeaves.length << 1);
        freeLeaves[freeLeafCount++] = id;
    }
    private void trimLeafSuffix(int leafId, int off, int oldLen, int strip) {
        int newLen = oldLen - strip;
        if (newLen <= 0) { leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = SUFFIX_EMPTY; return; }
        if (oldLen < 128) {
            int chunkIdx = off >>> SUF_SHIFT; int newPos = (off & SUF_MASK) + strip;
            suffixChunks[chunkIdx][newPos] = (byte) newLen;
            leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = (chunkIdx << SUF_SHIFT) | newPos;
            return;
        }
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = allocSuffixFromBytes(chunk, (off & SUF_MASK) + 3 + strip, newLen);
    }
    private void prependToLeafSuffix(int leafId, byte[] prefix, int pOff, int pLen) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (off == SUFFIX_EMPTY) { leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = allocSuffixFromBytes(prefix, pOff, pLen); return; }
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT]; int pos = off & SUF_MASK; int b0 = chunk[pos] & 0xFF;
        int oldLen = ((b0 & 0x80) == 0) ? b0 : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
        int oldHdr = (b0 & 0x80) == 0 ? 1 : 3;
        byte[] merged = new byte[pLen + oldLen];
        System.arraycopy(prefix, pOff, merged, 0, pLen);
        System.arraycopy(chunk, pos + oldHdr, merged, pLen, oldLen);
        leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = allocSuffixFromBytes(merged, 0, merged.length);
    }
    private int allocSuffixSpace(int len) {
        int hdr = (len < 128) ? 1 : 3; int need = hdr + len;
        if (suffixChunks == null) { suffixChunks = new byte[4][]; suffixChunks[0] = new byte[SUF_CHUNK]; sufChunkIdx = 0; sufChunkPos = 0; }
        else if (sufChunkPos + need > SUF_CHUNK) {
            sufChunkIdx++;
            if (sufChunkIdx >= suffixChunks.length) suffixChunks = Arrays.copyOf(suffixChunks, suffixChunks.length << 1);
            suffixChunks[sufChunkIdx] = new byte[SUF_CHUNK]; sufChunkPos = 0;
        }
        int off = (sufChunkIdx << SUF_SHIFT) | sufChunkPos;
        byte[] chunk = suffixChunks[sufChunkIdx];
        if (hdr == 1) chunk[sufChunkPos] = (byte) len;
        else { chunk[sufChunkPos] = (byte) ((len & 0x7F) | 0x80); chunk[sufChunkPos + 1] = (byte) ((len >>> 7) & 0xFF); chunk[sufChunkPos + 2] = (byte) ((len >>> 15) & 0xFF); }
        sufChunkPos += need;
        return off;
    }
    private int allocSuffixFromAscii(String s, int sOff, int len) {
        int off = allocSuffixSpace(len); byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int dataPos = (off & SUF_MASK) + (len < 128 ? 1 : 3);
        for (int i = 0; i < len; i++) chunk[dataPos + i] = (byte) s.charAt(sOff + i);
        return off;
    }
    private int allocSuffixFromBytes(byte[] src, int sOff, int len) {
        int off = allocSuffixSpace(len); byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int dataPos = (off & SUF_MASK) + (len < 128 ? 1 : 3);
        System.arraycopy(src, sOff, chunk, dataPos, len);
        return off;
    }

    private int allocNode1(int child, int len, long pfx0, long pfx1) {
        int id;
        if (n1Free >= 0) { id = n1Free; n1Free = (int) INT_LE.get(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE); }
        else {
            id = n1Next++; int c = id >>> N1_SHIFT;
            if (node1s == null) node1s = new byte[4][]; else if (c >= node1s.length) node1s = Arrays.copyOf(node1s, node1s.length << 1);
            if (node1s[c] == null) node1s[c] = new byte[N1_CHUNK * N1_STRIDE];
        }
        byte[] slab = node1s[id >>> N1_SHIFT]; int base = (id & N1_MASK) * N1_STRIDE;
        INT_LE.set(slab, base, child); INT_LE.set(slab, base + 4, len); LONG_LE.set(slab, base + 8, pfx0); LONG_LE.set(slab, base + 16, pfx1);
        return makeHandle(TAG_NODE1, id);
    }
    private void freeNode1Id(int id) { INT_LE.set(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE, n1Free); n1Free = id; }

    private int allocNode8Id() {
        if (n8Free >= 0) { int id = n8Free; n8Free = (int) INT_LE.get(node8s[id >>> N8_SHIFT], (id & N8_MASK) * N8_STRIDE + 8); return id; }
        int id = n8Next++; int c = id >>> N8_SHIFT;
        if (node8s == null) node8s = new byte[4][]; else if (c >= node8s.length) node8s = Arrays.copyOf(node8s, node8s.length << 1);
        if (node8s[c] == null) node8s[c] = new byte[N8_CHUNK * N8_STRIDE];
        return id;
    }
    private void freeNode8Id(int id) { INT_LE.set(node8s[id >>> N8_SHIFT], (id & N8_MASK) * N8_STRIDE + 8, n8Free); n8Free = id; }

    private int allocNode32Id() {
        if (n32Free >= 0) { int id = n32Free; n32Free = (int) INT_LE.get(node32s[id >>> N32_SHIFT], (id & N32_MASK) * N32_STRIDE + 32); return id; }
        int id = n32Next++; int c = id >>> N32_SHIFT;
        if (node32s == null) node32s = new byte[4][]; else if (c >= node32s.length) node32s = Arrays.copyOf(node32s, node32s.length << 1);
        if (node32s[c] == null) node32s[c] = new byte[N32_CHUNK * N32_STRIDE];
        return id;
    }
    private void freeNode32Id(int id) { INT_LE.set(node32s[id >>> N32_SHIFT], (id & N32_MASK) * N32_STRIDE + 32, n32Free); n32Free = id; }

    private int allocNode128PId() {
        if (n128pFree >= 0) { int id = n128pFree; n128pFree = (int) INT_LE.get(node128ps[id >>> N128P_SHIFT], (id & N128P_MASK) * N128P_STRIDE + 4); return id; }
        int id = n128pNext++; int c = id >>> N128P_SHIFT;
        if (node128ps == null) node128ps = new byte[4][]; else if (c >= node128ps.length) node128ps = Arrays.copyOf(node128ps, node128ps.length << 1);
        if (node128ps[c] == null) node128ps[c] = new byte[N128P_CHUNK * N128P_STRIDE];
        return id;
    }
    private void freeNode128PId(int id) { INT_LE.set(node128ps[id >>> N128P_SHIFT], (id & N128P_MASK) * N128P_STRIDE + 4, n128pFree); n128pFree = id; }

    private int allocNode256Id() {
        if (n256Free >= 0) { int id = n256Free; n256Free = (int) INT_LE.get(node256s[id >>> N256_SHIFT], (id & N256_MASK) * N256_STRIDE); return id; }
        int id = n256Next++; int c = id >>> N256_SHIFT;
        if (node256s == null) node256s = new byte[4][]; else if (c >= node256s.length) node256s = Arrays.copyOf(node256s, node256s.length << 1);
        if (node256s[c] == null) node256s[c] = new byte[N256_CHUNK * N256_STRIDE];
        return id;
    }
    private void freeNode256Id(int id) { INT_LE.set(node256s[id >>> N256_SHIFT], (id & N256_MASK) * N256_STRIDE, n256Free); n256Free = id; }
}

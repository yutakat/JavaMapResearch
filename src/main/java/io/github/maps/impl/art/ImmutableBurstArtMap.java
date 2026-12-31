package io.github.maps.impl.art;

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
import java.util.Objects;
import java.util.Set;
import java.util.function.BiConsumer;

/**
 * **Immutable Burst-ART ({@code ImmutableBurstArtMap<V>})** — Exact-fit, zero-slack, flat-arena
 * immutable ordered {@code Map<String, V>} combining **exact-fit PopART** ({@code Node8} SWAR +
 * {@code NodeP} 256-bit {@code POPCNT}) with **arena-packed flat {@code NodeWH} leaves** across
 * only **4 structural heap objects total** ({@code this} + {@code byte[] nodeArena} +
 * {@code byte[] leafArena} + {@code Object[] vals}):
 *
 * <h3>Exact-Fit Flat {@code NodeWH} Layout inside {@code leafArena} (4-byte aligned)</h3>
 * <pre>{@code
 * [0..3]               hdr: count (8b: 1..255) | wideOffFlag (bit 8) | pLen (8b: 0..255, leaf LCP!)
 * [4..7]               valBase (4B): contiguous start index in Object[] vals[valBase .. valBase + count - 1]
 * [8 .. 8+ceil4(pLen)] optional leaf LCP prefix bytes
 * [...]                tags: ceil8(count) bytes (zero-padded trailing lanes for branchless 8-way SWAR)
 * [...]                offsets: (count + 1) * 2B unsigned short CSR offsets (or 4B int if suffix bytes > 65535)
 * [...]                suffixes: exact packed suffix bytes (already in ascending sorted order!)
 * }</pre>
 *
 * <p>Eliminates every per-leaf Java object header (~64 B/leaf saved vs. mutable {@code BurstArtMap} /
 * {@code PopcntBurstArtMap}), cuts per-entry leaf metadata to {@code 3 B/entry} ({@code 1 B} SWAR tag
 * + {@code 2 B} CSR offset), strips per-leaf LCP once per bucket, and requires zero sorting during
 * {@link #forEach} scans.
 */
public final class ImmutableBurstArtMap<V> extends AbstractMap<String, V> {

    public static final int DEFAULT_LEAF_CAP = 64;

    private static final VarHandle SHORT_LE =
            MethodHandles.byteArrayViewVarHandle(short[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle INT_LE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private static final long SWAR_ONES = 0x0101_0101_0101_0101L;
    private static final long SWAR_HIGH = 0x8080_8080_8080_8080L;

    private static final int TAG_SHIFT = 29;
    private static final int ID_MASK = (1 << TAG_SHIFT) - 1;

    private static final int TAG_EMPTY  = 0;
    private static final int TAG_NODE8  = 1;
    private static final int TAG_NODEP  = 2;
    private static final int TAG_NODEWH = 3;
    private static final int TAG_LEAF   = 4;

    private static final int N8_KEYS_OFF   = 4;
    private static final int N8_PREFIX_OFF = 12;
    private static final int NP_PCNT_OFF   = 4;
    private static final int NP_BM_OFF     = 8;
    private static final int NP_PREFIX_OFF = 40;
    private static final int WH_PREFIX_OFF = 8;
    private static final byte[] EMPTY_BYTES = new byte[0];

    private final int root;
    private final int size;
    private final int leafCap;
    private final boolean allFastAscii;
    private final byte[] nodeArena;
    private final byte[] leafArena;
    private final Object[] vals;
    private final int node8Count;
    private final int nodePCount;
    private final int nodeWHCount;

    private ImmutableBurstArtMap(int root, int size, int leafCap, boolean allFastAscii,
                                 byte[] nodeArena, byte[] leafArena, Object[] vals,
                                 int node8Count, int nodePCount, int nodeWHCount) {
        this.root = root;
        this.size = size;
        this.leafCap = leafCap;
        this.allFastAscii = allFastAscii;
        this.nodeArena = nodeArena;
        this.leafArena = leafArena;
        this.vals = vals;
        this.node8Count = node8Count;
        this.nodePCount = nodePCount;
        this.nodeWHCount = nodeWHCount;
    }

    public static <V> ImmutableBurstArtMap<V> fromObjectArrays(Object[] keys, Object[] values) {
        return fromObjectArrays(keys, values, DEFAULT_LEAF_CAP);
    }

    public static <V> ImmutableBurstArtMap<V> fromObjectArrays(Object[] keys, Object[] values, int leafCap) {
        int n = keys.length;
        if (n == 0) {
            return new ImmutableBurstArtMap<>(TAG_EMPTY, 0, leafCap, true, EMPTY_BYTES, EMPTY_BYTES, new Object[0], 0, 0, 0);
        }
        boolean ascii = true;
        byte[][] bKeys = new byte[n][];
        Integer[] order = new Integer[n];
        for (int i = 0; i < n; i++) {
            String s = (String) keys[i];
            if (ascii) {
                for (int j = 0, len = s.length(); j < len; j++) {
                    if (s.charAt(j) > 0x7F) { ascii = false; break; }
                }
            }
            bKeys[i] = s.getBytes(StandardCharsets.UTF_8);
            order[i] = i;
        }
        Arrays.sort(order, (a, b) -> Arrays.compareUnsigned(bKeys[a], bKeys[b]));
        byte[][] sortedKeys = new byte[n][];
        Object[] sortedVals = new Object[n];
        int unique = 0;
        for (int i = 0; i < n; i++) {
            int idx = order[i];
            if (unique > 0 && Arrays.equals(sortedKeys[unique - 1], bKeys[idx])) {
                sortedVals[unique - 1] = values[idx];
            } else {
                sortedKeys[unique] = bKeys[idx];
                sortedVals[unique] = values[idx];
                unique++;
            }
        }
        return buildFromSorted(sortedKeys, sortedVals, unique, leafCap, ascii);
    }

    /** Zero-sort freeze directly from an existing {@link StringArenaArtMap}. */
    public static <V> ImmutableBurstArtMap<V> fromStringArenaArt(StringArenaArtMap<V> art, int leafCap) {
        int n = art.size();
        if (n == 0) {
            return new ImmutableBurstArtMap<>(TAG_EMPTY, 0, leafCap, true, EMPTY_BYTES, EMPTY_BYTES, new Object[0], 0, 0, 0);
        }
        byte[][] sortedKeys = new byte[n][];
        Object[] sortedVals = new Object[n];
        int[] idx = {0};
        boolean[] ascii = {true};
        art.forEachRawBytes((buf, len, v) -> {
            byte[] copy = Arrays.copyOf(buf, len);
            if (ascii[0]) {
                for (int i = 0; i < len; i++) {
                    if ((copy[i] & 0x80) != 0) { ascii[0] = false; break; }
                }
            }
            int p = idx[0]++;
            sortedKeys[p] = copy;
            sortedVals[p] = v;
        });
        return buildFromSorted(sortedKeys, sortedVals, idx[0], leafCap, ascii[0]);
    }

    static <V> ImmutableBurstArtMap<V> empty(int leafCap) {
        return new ImmutableBurstArtMap<>(TAG_EMPTY, 0, leafCap, true, EMPTY_BYTES, EMPTY_BYTES, new Object[0], 0, 0, 0);
    }

    static <V> ImmutableBurstArtMap<V> buildFromSorted(byte[][] keys, Object[] vals, int n, int leafCap, boolean ascii) {
        if (n == 0) return empty(leafCap);
        Builder b = new Builder(keys, leafCap);
        int root = b.build(0, n, 0);
        return new ImmutableBurstArtMap<>(
                root, n, leafCap, ascii,
                Arrays.copyOf(b.nodeBuf, b.nodeWordPos << 2),
                Arrays.copyOf(b.leafBuf, b.leafWordPos << 2),
                Arrays.copyOf(vals, n),
                b.node8Count, b.nodePCount, b.nodeWHCount
        );
    }

    private static final class Builder {
        final byte[][] keys;
        final int leafCap;
        byte[] nodeBuf = new byte[4096];
        int nodeWordPos = 0;
        byte[] leafBuf = new byte[8192];
        int leafWordPos = 0;
        int node8Count = 0;
        int nodePCount = 0;
        int nodeWHCount = 0;

        Builder(byte[][] keys, int leafCap) {
            this.keys = keys;
            this.leafCap = leafCap;
        }

        int build(int lo, int hi, int depth) {
            int count = hi - lo;
            if (count == 1) {
                return allocSingleLeaf(lo, depth);
            }
            if (count <= leafCap) {
                return allocNodeWH(lo, hi, depth);
            }

            byte[] first = keys[lo];
            byte[] last = keys[hi - 1];
            int maxCp = Math.min(255, Math.min(first.length - depth, last.length - depth));
            int cp = 0;
            while (cp < maxCp && first[depth + cp] == last[depth + cp]) cp++;

            int dOut = depth + cp;
            boolean hasTerm = false;
            int termValIdx = -1;
            int start = lo;
            if (keys[lo].length == dOut) {
                hasTerm = true;
                termValIdx = lo;
                start = lo + 1;
            }

            int[] childBytes = new int[256];
            int[] childRefs = new int[256];
            int cCount = 0;
            int i = start;
            while (i < hi) {
                int b = keys[i][dOut] & 0xFF;
                int j = i + 1;
                while (j < hi && (keys[j][dOut] & 0xFF) == b) j++;
                childBytes[cCount] = b;
                childRefs[cCount] = build(i, j, dOut + 1);
                cCount++;
                i = j;
            }

            if (cCount <= 8) {
                return allocNode8(first, depth, cp, childBytes, childRefs, cCount, hasTerm, termValIdx);
            }
            return allocNodeP(first, depth, cp, childBytes, childRefs, cCount, hasTerm, termValIdx);
        }

        private int allocSingleLeaf(int valIdx, int depth) {
            nodeWHCount++;
            byte[] k = keys[valIdx];
            int slen = k.length - depth;
            int totalBytes = ceil4(8 + slen);
            int words = totalBytes >>> 2;
            int needBytes = (leafWordPos + words) << 2;
            if (needBytes > leafBuf.length) {
                leafBuf = Arrays.copyOf(leafBuf, Math.max(needBytes, leafBuf.length << 1));
            }
            int wordOff = leafWordPos;
            leafWordPos += words;
            int base = wordOff << 2;
            INT_LE.set(leafBuf, base, valIdx);
            INT_LE.set(leafBuf, base + 4, slen);
            if (slen > 0) System.arraycopy(k, depth, leafBuf, base + 8, slen);
            return makeRef(TAG_LEAF, wordOff);
        }

        private int allocNodeWH(int lo, int hi, int depth) {
            nodeWHCount++;
            int count = hi - lo;
            // Compute per-leaf LCP (capped at 255) across sorted [lo, hi)
            byte[] first = keys[lo];
            byte[] last = keys[hi - 1];
            int maxCp = Math.min(255, Math.min(first.length - depth, last.length - depth));
            int pLen = 0;
            while (pLen < maxCp && first[depth + pLen] == last[depth + pLen]) pLen++;
            int dLeaf = depth + pLen;

            int totalSufBytes = 0;
            for (int i = lo; i < hi; i++) totalSufBytes += (keys[i].length - dLeaf);
            boolean wideOff = totalSufBytes > 0xFFFF;
            int tagBytes = ceil8(count);
            int offBytes = wideOff ? ((count + 1) << 2) : ceil4((count + 1) << 1);
            int totalBytes = ceil4(WH_PREFIX_OFF + ceil4(pLen) + tagBytes + offBytes + totalSufBytes);
            int words = totalBytes >>> 2;

            int needBytes = (leafWordPos + words) << 2;
            if (needBytes > leafBuf.length) {
                leafBuf = Arrays.copyOf(leafBuf, Math.max(needBytes, leafBuf.length << 1));
            }
            int wordOff = leafWordPos;
            leafWordPos += words;
            int base = wordOff << 2;

            int hdr = count | (wideOff ? (1 << 8) : 0) | (pLen << 9);
            INT_LE.set(leafBuf, base, hdr);
            INT_LE.set(leafBuf, base + 4, lo); // valBase
            if (pLen > 0) System.arraycopy(first, depth, leafBuf, base + WH_PREFIX_OFF, pLen);

            int tagsOff = base + WH_PREFIX_OFF + ceil4(pLen);
            int offsOff = tagsOff + tagBytes;
            int sufBase = offsOff + offBytes;
            // Zero-pad tag tail so 8-way SWAR never matches unused lanes (tags are always in [1..255])
            Arrays.fill(leafBuf, tagsOff + count, tagsOff + tagBytes, (byte) 0);

            int curSuf = 0;
            for (int i = 0; i < count; i++) {
                byte[] k = keys[lo + i];
                int slen = k.length - dLeaf;
                leafBuf[tagsOff + i] = tagOfBytes(k, dLeaf, slen);
                if (wideOff) INT_LE.set(leafBuf, offsOff + (i << 2), curSuf);
                else SHORT_LE.set(leafBuf, offsOff + (i << 1), (short) curSuf);
                if (slen > 0) {
                    System.arraycopy(k, dLeaf, leafBuf, sufBase + curSuf, slen);
                    curSuf += slen;
                }
            }
            if (wideOff) INT_LE.set(leafBuf, offsOff + (count << 2), curSuf);
            else SHORT_LE.set(leafBuf, offsOff + (count << 1), (short) curSuf);

            return makeRef(TAG_NODEWH, wordOff);
        }

        private int ensureNodeWords(int words) {
            int needBytes = (nodeWordPos + words) << 2;
            if (needBytes > nodeBuf.length) {
                nodeBuf = Arrays.copyOf(nodeBuf, Math.max(needBytes, nodeBuf.length << 1));
            }
            int off = nodeWordPos;
            nodeWordPos += words;
            return off;
        }

        private int allocNode8(byte[] pfxSrc, int pfxOff, int pLen,
                               int[] childBytes, int[] childRefs, int cCount,
                               boolean hasTerm, int termValIdx) {
            node8Count++;
            int totalBytes = N8_PREFIX_OFF + ceil4(pLen) + (cCount << 2) + (hasTerm ? 4 : 0);
            int wordOff = ensureNodeWords(totalBytes >>> 2);
            int base = wordOff << 2;
            int hdr = TAG_NODE8 | (cCount << 3) | (pLen << 12) | (hasTerm ? (1 << 20) : 0);
            INT_LE.set(nodeBuf, base, hdr);
            long packed = 0L;
            for (int i = 0; i < cCount; i++) packed |= ((long) childBytes[i]) << (i << 3);
            LONG_LE.set(nodeBuf, base + N8_KEYS_OFF, packed);
            if (pLen > 0) System.arraycopy(pfxSrc, pfxOff, nodeBuf, base + N8_PREFIX_OFF, pLen);
            int chOff = base + N8_PREFIX_OFF + ceil4(pLen);
            for (int i = 0; i < cCount; i++) INT_LE.set(nodeBuf, chOff + (i << 2), childRefs[i]);
            if (hasTerm) INT_LE.set(nodeBuf, chOff + (cCount << 2), termValIdx);
            return makeRef(TAG_NODE8, wordOff);
        }

        private int allocNodeP(byte[] pfxSrc, int pfxOff, int pLen,
                               int[] childBytes, int[] childRefs, int cCount,
                               boolean hasTerm, int termValIdx) {
            nodePCount++;
            int totalBytes = NP_PREFIX_OFF + ceil4(pLen) + (cCount << 2) + (hasTerm ? 4 : 0);
            int wordOff = ensureNodeWords(totalBytes >>> 2);
            int base = wordOff << 2;
            int hdr = TAG_NODEP | (cCount << 3) | (pLen << 12) | (hasTerm ? (1 << 20) : 0);
            INT_LE.set(nodeBuf, base, hdr);
            long w0 = 0L, w1 = 0L, w2 = 0L, w3 = 0L;
            for (int i = 0; i < cCount; i++) {
                int b = childBytes[i];
                switch (b >>> 6) {
                    case 0 -> w0 |= (1L << b);
                    case 1 -> w1 |= (1L << b);
                    case 2 -> w2 |= (1L << b);
                    default -> w3 |= (1L << b);
                }
            }
            int c0 = Long.bitCount(w0);
            int c1 = c0 + Long.bitCount(w1);
            int c2 = c1 + Long.bitCount(w2);
            INT_LE.set(nodeBuf, base + NP_PCNT_OFF, (c0 << 8) | (c1 << 16) | (c2 << 24));
            LONG_LE.set(nodeBuf, base + NP_BM_OFF, w0);
            LONG_LE.set(nodeBuf, base + NP_BM_OFF + 8, w1);
            LONG_LE.set(nodeBuf, base + NP_BM_OFF + 16, w2);
            LONG_LE.set(nodeBuf, base + NP_BM_OFF + 24, w3);
            if (pLen > 0) System.arraycopy(pfxSrc, pfxOff, nodeBuf, base + NP_PREFIX_OFF, pLen);
            int chOff = base + NP_PREFIX_OFF + ceil4(pLen);
            for (int i = 0; i < cCount; i++) INT_LE.set(nodeBuf, chOff + (i << 2), childRefs[i]);
            if (hasTerm) INT_LE.set(nodeBuf, chOff + (cCount << 2), termValIdx);
            return makeRef(TAG_NODEP, wordOff);
        }
    }

    @Override public int size() { return size; }
    @Override public boolean isEmpty() { return size == 0; }
    public int[] nodeStats() { return new int[]{nodeWHCount, node8Count, nodePCount, nodeArena.length, leafArena.length}; }

    /* ===================== Hot-Path Lookup (0 B/op for ASCII) ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public V get(Object key) {
        if (!(key instanceof String s) || size == 0) return null;
        if (allFastAscii) {
            int slen = s.length();
            for (int i = 0; i < slen; i++) {
                if (s.charAt(i) > 0x7F) return null;
            }
            return (V) getAscii(s, slen);
        }
        byte[] kb = s.getBytes(StandardCharsets.UTF_8);
        return (V) getBytes(kb, 0, kb.length);
    }

    private Object getAscii(String s, int slen) {
        int ref = this.root;
        int depth = 0;
        byte[] na = this.nodeArena;
        while (ref != TAG_EMPTY) {
            int tag = ref >>> TAG_SHIFT;
            int id = ref & ID_MASK;
            if (tag == TAG_LEAF) {
                int base = id << 2;
                byte[] la = this.leafArena;
                int sLen = (int) INT_LE.get(la, base + 4);
                if (slen - depth != sLen) return null;
                int pos = base + 8;
                for (int i = 0; i < sLen; i++) {
                    if ((la[pos + i] & 0xFF) != s.charAt(depth + i)) return null;
                }
                return vals[(int) INT_LE.get(la, base)];
            }
            if (tag == TAG_NODEWH) {
                return getFromWhAscii(id << 2, s, depth, slen);
            }
            int base = id << 2;
            int hdr = (int) INT_LE.get(na, base);
            int pLen = (hdr >>> 12) & 0xFF;
            if (tag == TAG_NODE8) {
                if (pLen > 0) {
                    if (depth + pLen > slen) return null;
                    int pOff = base + N8_PREFIX_OFF;
                    for (int i = 0; i < pLen; i++) {
                        if ((na[pOff + i] & 0xFF) != s.charAt(depth + i)) return null;
                    }
                    depth += pLen;
                }
                int count = (hdr >>> 3) & 0x1FF;
                int chOff = base + N8_PREFIX_OFF + ceil4(pLen);
                if (depth == slen) {
                    return (hdr & (1 << 20)) != 0 ? vals[(int) INT_LE.get(na, chOff + (count << 2))] : null;
                }
                int idx = findKeyInNode8((long) LONG_LE.get(na, base + N8_KEYS_OFF), count, s.charAt(depth));
                if (idx < 0) return null;
                depth++;
                ref = (int) INT_LE.get(na, chOff + (idx << 2));
            } else { // TAG_NODEP
                if (pLen > 0) {
                    if (depth + pLen > slen) return null;
                    int pOff = base + NP_PREFIX_OFF;
                    for (int i = 0; i < pLen; i++) {
                        if ((na[pOff + i] & 0xFF) != s.charAt(depth + i)) return null;
                    }
                    depth += pLen;
                }
                int chOff = base + NP_PREFIX_OFF + ceil4(pLen);
                if (depth == slen) {
                    if ((hdr & (1 << 20)) == 0) return null;
                    int count = (hdr >>> 3) & 0x1FF;
                    return vals[(int) INT_LE.get(na, chOff + (count << 2))];
                }
                int b = s.charAt(depth);
                int wi = b >>> 6;
                int bmOff = base + NP_BM_OFF;
                long w = (long) LONG_LE.get(na, bmOff + (wi << 3));
                long bit = 1L << b;
                if ((w & bit) == 0L) return null;
                int pcnt = (int) INT_LE.get(na, base + NP_PCNT_OFF);
                int idx = ((pcnt >>> (wi << 3)) & 0xFF) + Long.bitCount(w & (bit - 1L));
                depth++;
                ref = (int) INT_LE.get(na, chOff + (idx << 2));
            }
        }
        return null;
    }

    private Object getFromWhAscii(int base, String s, int depth, int slen) {
        byte[] la = this.leafArena;
        int hdr = (int) INT_LE.get(la, base);
        int count = hdr & 0xFF;
        boolean wideOff = (hdr & (1 << 8)) != 0;
        int pLen = (hdr >>> 9) & 0xFF;
        if (pLen > 0) {
            if (depth + pLen > slen) return null;
            int pOff = base + WH_PREFIX_OFF;
            for (int i = 0; i < pLen; i++) {
                if ((la[pOff + i] & 0xFF) != s.charAt(depth + i)) return null;
            }
            depth += pLen;
        }
        int rem = slen - depth;
        byte kt = tagOfAscii(s, depth, rem);
        long pattern = (kt & 0xFFL) * SWAR_ONES;
        int tagsOff = base + WH_PREFIX_OFF + ceil4(pLen);
        int tagBytes = ceil8(count);
        int offsOff = tagsOff + tagBytes;
        int sufBase = offsOff + (wideOff ? ((count + 1) << 2) : ceil4((count + 1) << 1));
        for (int off = 0; off < tagBytes; off += 8) {
            long word = (long) LONG_LE.get(la, tagsOff + off);
            long diff = word ^ pattern;
            long mask = (diff - SWAR_ONES) & ~diff & SWAR_HIGH;
            while (mask != 0L) {
                int slot = off + (Long.numberOfTrailingZeros(mask) >>> 3);
                mask &= mask - 1L;
                int sStart = wideOff ? (int) INT_LE.get(la, offsOff + (slot << 2))
                        : ((short) SHORT_LE.get(la, offsOff + (slot << 1)) & 0xFFFF);
                int sEnd = wideOff ? (int) INT_LE.get(la, offsOff + ((slot + 1) << 2))
                        : ((short) SHORT_LE.get(la, offsOff + ((slot + 1) << 1)) & 0xFFFF);
                if (sEnd - sStart == rem) {
                    int pos = sufBase + sStart;
                    boolean match = true;
                    for (int i = 0; i < rem; i++) {
                        if ((la[pos + i] & 0xFF) != s.charAt(depth + i)) { match = false; break; }
                    }
                    if (match) {
                        int valBase = (int) INT_LE.get(la, base + 4);
                        return vals[valBase + slot];
                    }
                }
            }
        }
        return null;
    }

    @SuppressWarnings("unchecked")
    public V getBytes(byte[] key, int off, int len) {
        int ref = this.root;
        int depth = 0;
        byte[] na = this.nodeArena;
        while (ref != TAG_EMPTY) {
            int tag = ref >>> TAG_SHIFT;
            int id = ref & ID_MASK;
            if (tag == TAG_LEAF) {
                int base = id << 2;
                byte[] la = this.leafArena;
                int sLen = (int) INT_LE.get(la, base + 4);
                if (len - depth != sLen) return null;
                return Arrays.equals(la, base + 8, base + 8 + sLen, key, off + depth, off + len)
                        ? (V) vals[(int) INT_LE.get(la, base)] : null;
            }
            if (tag == TAG_NODEWH) {
                return (V) getFromWhBytes(id << 2, key, off + depth, len - depth);
            }
            int base = id << 2;
            int hdr = (int) INT_LE.get(na, base);
            int pLen = (hdr >>> 12) & 0xFF;
            if (tag == TAG_NODE8) {
                if (pLen > 0) {
                    if (depth + pLen > len) return null;
                    if (!Arrays.equals(na, base + N8_PREFIX_OFF, base + N8_PREFIX_OFF + pLen,
                            key, off + depth, off + depth + pLen)) return null;
                    depth += pLen;
                }
                int count = (hdr >>> 3) & 0x1FF;
                int chOff = base + N8_PREFIX_OFF + ceil4(pLen);
                if (depth == len) {
                    return (hdr & (1 << 20)) != 0 ? (V) vals[(int) INT_LE.get(na, chOff + (count << 2))] : null;
                }
                int idx = findKeyInNode8((long) LONG_LE.get(na, base + N8_KEYS_OFF), count, key[off + depth] & 0xFF);
                if (idx < 0) return null;
                depth++;
                ref = (int) INT_LE.get(na, chOff + (idx << 2));
            } else {
                if (pLen > 0) {
                    if (depth + pLen > len) return null;
                    if (!Arrays.equals(na, base + NP_PREFIX_OFF, base + NP_PREFIX_OFF + pLen,
                            key, off + depth, off + depth + pLen)) return null;
                    depth += pLen;
                }
                int chOff = base + NP_PREFIX_OFF + ceil4(pLen);
                if (depth == len) {
                    if ((hdr & (1 << 20)) == 0) return null;
                    int count = (hdr >>> 3) & 0x1FF;
                    return (V) vals[(int) INT_LE.get(na, chOff + (count << 2))];
                }
                int b = key[off + depth] & 0xFF;
                int wi = b >>> 6;
                int bmOff = base + NP_BM_OFF;
                long w = (long) LONG_LE.get(na, bmOff + (wi << 3));
                long bit = 1L << b;
                if ((w & bit) == 0L) return null;
                int pcnt = (int) INT_LE.get(na, base + NP_PCNT_OFF);
                int idx = ((pcnt >>> (wi << 3)) & 0xFF) + Long.bitCount(w & (bit - 1L));
                depth++;
                ref = (int) INT_LE.get(na, chOff + (idx << 2));
            }
        }
        return null;
    }

    private Object getFromWhBytes(int base, byte[] key, int keyOff, int keyRem) {
        byte[] la = this.leafArena;
        int hdr = (int) INT_LE.get(la, base);
        int count = hdr & 0xFF;
        boolean wideOff = (hdr & (1 << 8)) != 0;
        int pLen = (hdr >>> 9) & 0xFF;
        if (pLen > 0) {
            if (pLen > keyRem) return null;
            if (!Arrays.equals(la, base + WH_PREFIX_OFF, base + WH_PREFIX_OFF + pLen,
                    key, keyOff, keyOff + pLen)) return null;
            keyOff += pLen;
            keyRem -= pLen;
        }
        byte kt = tagOfBytes(key, keyOff, keyRem);
        long pattern = (kt & 0xFFL) * SWAR_ONES;
        int tagsOff = base + WH_PREFIX_OFF + ceil4(pLen);
        int tagBytes = ceil8(count);
        int offsOff = tagsOff + tagBytes;
        int sufBase = offsOff + (wideOff ? ((count + 1) << 2) : ceil4((count + 1) << 1));
        for (int off = 0; off < tagBytes; off += 8) {
            long word = (long) LONG_LE.get(la, tagsOff + off);
            long diff = word ^ pattern;
            long mask = (diff - SWAR_ONES) & ~diff & SWAR_HIGH;
            while (mask != 0L) {
                int slot = off + (Long.numberOfTrailingZeros(mask) >>> 3);
                mask &= mask - 1L;
                int sStart = wideOff ? (int) INT_LE.get(la, offsOff + (slot << 2))
                        : ((short) SHORT_LE.get(la, offsOff + (slot << 1)) & 0xFFFF);
                int sEnd = wideOff ? (int) INT_LE.get(la, offsOff + ((slot + 1) << 2))
                        : ((short) SHORT_LE.get(la, offsOff + ((slot + 1) << 1)) & 0xFFFF);
                if (sEnd - sStart == keyRem &&
                        Arrays.equals(la, sufBase + sStart, sufBase + sEnd, key, keyOff, keyOff + keyRem)) {
                    int valBase = (int) INT_LE.get(la, base + 4);
                    return vals[valBase + slot];
                }
            }
        }
        return null;
    }

    /* ===================== Zero-Sort Ordered Iteration ===================== */

    @FunctionalInterface
    public interface RawConsumer<V> {
        void accept(byte[] keyBuf, int keyLen, V value);
    }

    public void forEachRawBytes(RawConsumer<V> action) {
        Objects.requireNonNull(action);
        if (size == 0) return;
        byte[][] path = {new byte[256]};
        forEachRawDfs(root, path, 0, action);
    }

    @SuppressWarnings("unchecked")
    private void forEachRawDfs(int ref, byte[][] path, int depth, RawConsumer<V> action) {
        int tag = ref >>> TAG_SHIFT;
        int id = ref & ID_MASK;
        if (tag == TAG_LEAF) {
            byte[] la = this.leafArena;
            int base = id << 2;
            int valIdx = (int) INT_LE.get(la, base);
            int slen = (int) INT_LE.get(la, base + 4);
            ensurePath(path, depth + slen);
            if (slen > 0) System.arraycopy(la, base + 8, path[0], depth, slen);
            action.accept(path[0], depth + slen, (V) vals[valIdx]);
            return;
        }
        if (tag == TAG_NODEWH) {
            byte[] la = this.leafArena;
            int base = id << 2;
            int hdr = (int) INT_LE.get(la, base);
            int count = hdr & 0xFF;
            boolean wideOff = (hdr & (1 << 8)) != 0;
            int pLen = (hdr >>> 9) & 0xFF;
            int valBase = (int) INT_LE.get(la, base + 4);
            if (pLen > 0) {
                ensurePath(path, depth + pLen);
                System.arraycopy(la, base + WH_PREFIX_OFF, path[0], depth, pLen);
                depth += pLen;
            }
            int tagsOff = base + WH_PREFIX_OFF + ceil4(pLen);
            int offsOff = tagsOff + ceil8(count);
            int sufBase = offsOff + (wideOff ? ((count + 1) << 2) : ceil4((count + 1) << 1));
            for (int i = 0; i < count; i++) {
                int sStart = wideOff ? (int) INT_LE.get(la, offsOff + (i << 2))
                        : ((short) SHORT_LE.get(la, offsOff + (i << 1)) & 0xFFFF);
                int sEnd = wideOff ? (int) INT_LE.get(la, offsOff + ((i + 1) << 2))
                        : ((short) SHORT_LE.get(la, offsOff + ((i + 1) << 1)) & 0xFFFF);
                int slen = sEnd - sStart;
                ensurePath(path, depth + slen);
                if (slen > 0) System.arraycopy(la, sufBase + sStart, path[0], depth, slen);
                action.accept(path[0], depth + slen, (V) vals[valBase + i]);
            }
            return;
        }
        byte[] na = this.nodeArena;
        int base = id << 2;
        int hdr = (int) INT_LE.get(na, base);
        int count = (hdr >>> 3) & 0x1FF;
        int pLen = (hdr >>> 12) & 0xFF;
        boolean hasTerm = (hdr & (1 << 20)) != 0;
        int pOffRel = (tag == TAG_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;
        if (pLen > 0) {
            ensurePath(path, depth + pLen);
            System.arraycopy(na, base + pOffRel, path[0], depth, pLen);
            depth += pLen;
        }
        int chOff = base + pOffRel + ceil4(pLen);
        if (hasTerm) {
            int termIdx = (int) INT_LE.get(na, chOff + (count << 2));
            action.accept(path[0], depth, (V) vals[termIdx]);
        }
        ensurePath(path, depth + 1);
        if (tag == TAG_NODE8) {
            long keys = (long) LONG_LE.get(na, base + N8_KEYS_OFF);
            for (int i = 0; i < count; i++) {
                path[0][depth] = (byte) ((keys >>> (i << 3)) & 0xFFL);
                forEachRawDfs((int) INT_LE.get(na, chOff + (i << 2)), path, depth + 1, action);
            }
        } else {
            int bmOff = base + NP_BM_OFF;
            int slot = 0;
            for (int wi = 0; wi < 4; wi++) {
                long bits = (long) LONG_LE.get(na, bmOff + (wi << 3));
                while (bits != 0L) {
                    int b = (wi << 6) | Long.numberOfTrailingZeros(bits);
                    bits &= bits - 1L;
                    path[0][depth] = (byte) b;
                    forEachRawDfs((int) INT_LE.get(na, chOff + (slot << 2)), path, depth + 1, action);
                    slot++;
                }
            }
        }
    }

    @Override
    public void forEach(BiConsumer<? super String, ? super V> action) {
        Objects.requireNonNull(action);
        if (size == 0) return;
        byte[][] path = {new byte[256]};
        forEachDfs(root, path, 0, action);
    }

    @SuppressWarnings("unchecked")
    private void forEachDfs(int ref, byte[][] path, int depth, BiConsumer<? super String, ? super V> action) {
        int tag = ref >>> TAG_SHIFT;
        int id = ref & ID_MASK;
        if (tag == TAG_LEAF) {
            byte[] la = this.leafArena;
            int base = id << 2;
            int valIdx = (int) INT_LE.get(la, base);
            int slen = (int) INT_LE.get(la, base + 4);
            ensurePath(path, depth + slen);
            if (slen > 0) System.arraycopy(la, base + 8, path[0], depth, slen);
            action.accept(decodeKey(path[0], depth + slen), (V) vals[valIdx]);
            return;
        }
        if (tag == TAG_NODEWH) {
            byte[] la = this.leafArena;
            int base = id << 2;
            int hdr = (int) INT_LE.get(la, base);
            int count = hdr & 0xFF;
            boolean wideOff = (hdr & (1 << 8)) != 0;
            int pLen = (hdr >>> 9) & 0xFF;
            int valBase = (int) INT_LE.get(la, base + 4);
            if (pLen > 0) {
                ensurePath(path, depth + pLen);
                System.arraycopy(la, base + WH_PREFIX_OFF, path[0], depth, pLen);
                depth += pLen;
            }
            int tagsOff = base + WH_PREFIX_OFF + ceil4(pLen);
            int offsOff = tagsOff + ceil8(count);
            int sufBase = offsOff + (wideOff ? ((count + 1) << 2) : ceil4((count + 1) << 1));
            for (int i = 0; i < count; i++) {
                int sStart = wideOff ? (int) INT_LE.get(la, offsOff + (i << 2))
                        : ((short) SHORT_LE.get(la, offsOff + (i << 1)) & 0xFFFF);
                int sEnd = wideOff ? (int) INT_LE.get(la, offsOff + ((i + 1) << 2))
                        : ((short) SHORT_LE.get(la, offsOff + ((i + 1) << 1)) & 0xFFFF);
                int slen = sEnd - sStart;
                ensurePath(path, depth + slen);
                if (slen > 0) System.arraycopy(la, sufBase + sStart, path[0], depth, slen);
                action.accept(decodeKey(path[0], depth + slen), (V) vals[valBase + i]);
            }
            return;
        }
        byte[] na = this.nodeArena;
        int base = id << 2;
        int hdr = (int) INT_LE.get(na, base);
        int count = (hdr >>> 3) & 0x1FF;
        int pLen = (hdr >>> 12) & 0xFF;
        boolean hasTerm = (hdr & (1 << 20)) != 0;
        int pOffRel = (tag == TAG_NODE8) ? N8_PREFIX_OFF : NP_PREFIX_OFF;
        if (pLen > 0) {
            ensurePath(path, depth + pLen);
            System.arraycopy(na, base + pOffRel, path[0], depth, pLen);
            depth += pLen;
        }
        int chOff = base + pOffRel + ceil4(pLen);
        if (hasTerm) {
            int termIdx = (int) INT_LE.get(na, chOff + (count << 2));
            action.accept(decodeKey(path[0], depth), (V) vals[termIdx]);
        }
        ensurePath(path, depth + 1);
        if (tag == TAG_NODE8) {
            long keys = (long) LONG_LE.get(na, base + N8_KEYS_OFF);
            for (int i = 0; i < count; i++) {
                path[0][depth] = (byte) ((keys >>> (i << 3)) & 0xFFL);
                forEachDfs((int) INT_LE.get(na, chOff + (i << 2)), path, depth + 1, action);
            }
        } else {
            int bmOff = base + NP_BM_OFF;
            int slot = 0;
            for (int wi = 0; wi < 4; wi++) {
                long bits = (long) LONG_LE.get(na, bmOff + (wi << 3));
                while (bits != 0L) {
                    int b = (wi << 6) | Long.numberOfTrailingZeros(bits);
                    bits &= bits - 1L;
                    path[0][depth] = (byte) b;
                    forEachDfs((int) INT_LE.get(na, chOff + (slot << 2)), path, depth + 1, action);
                    slot++;
                }
            }
        }
    }

    @Override
    public Set<Entry<String, V>> entrySet() {
        return new AbstractSet<>() {
            @Override public int size() { return ImmutableBurstArtMap.this.size; }
            @Override public Iterator<Entry<String, V>> iterator() {
                List<Entry<String, V>> list = new ArrayList<>(ImmutableBurstArtMap.this.size);
                ImmutableBurstArtMap.this.forEach((k, v) -> list.add(new AbstractMap.SimpleImmutableEntry<>(k, v)));
                return list.iterator();
            }
        };
    }

    private String decodeKey(byte[] buf, int len) {
        return allFastAscii ? new String(buf, 0, len, StandardCharsets.ISO_8859_1)
                : new String(buf, 0, len, StandardCharsets.UTF_8);
    }

    private static void ensurePath(byte[][] holder, int need) {
        if (need > holder[0].length) {
            holder[0] = Arrays.copyOf(holder[0], Math.max(need, holder[0].length << 1));
        }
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

    private static int ceil4(int n) { return (n + 3) & ~3; }
    private static int ceil8(int n) { return (n + 7) & ~7; }
    private static int makeRef(int kind, int id) { return (kind << TAG_SHIFT) | id; }
}

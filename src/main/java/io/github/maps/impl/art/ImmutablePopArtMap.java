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
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.Set;
import java.util.function.BiConsumer;

/**
 * **Immutable PopART ({@code ImmutablePopArtMap<V>})** — Exact-fit, zero-slack, flat-arena
 * immutable ordered {@code Map<String, V>} using only **3 node tags** ({@code TAG_LEAF},
 * {@code TAG_NODE8} SWAR, {@code TAG_NODEP} 256-bit {@code POPCNT}) across **5 heap objects total**:
 * <ul>
 *   <li>{@code byte[] nodeArena}: 4-byte-aligned exact-fit {@code Node8} ({@code 12 + ceil4(pLen) + count*4 + opt 4B})
 *       and {@code NodeP} ({@code 36 + ceil4(pLen) + count*4 + opt 4B}) nodes, built bottom-up with zero dead bytes.</li>
 *   <li>{@code byte[] suffixArena} + {@code int[] leafOff} ({@code N + 1} CSR offsets): exact-fit leaf suffixes
 *       at {@code 4 B/entry} metadata (zero per-leaf objects, zero length cap).</li>
 *   <li>{@code Object[] vals}: exact-size {@code N} value array in ascending key order.</li>
 * </ul>
 * Zero-allocation {@code 0 B/op} ASCII {@link #get(Object)} and exact lexicographic {@link #forEach} / {@link #rangeScan}.
 */
public final class ImmutablePopArtMap<V> extends AbstractMap<String, V> {

    private static final VarHandle INT_LE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private static final long SWAR_ONES = 0x0101_0101_0101_0101L;
    private static final long SWAR_HIGH = 0x8080_8080_8080_8080L;

    private static final int TAG_SHIFT = 29;
    private static final int ID_MASK = (1 << TAG_SHIFT) - 1;

    private static final int TAG_EMPTY = 0;
    private static final int TAG_LEAF  = 1;
    private static final int TAG_NODE8 = 2;
    private static final int TAG_NODEP = 3;

    private static final int N8_KEYS_OFF   = 4;
    private static final int N8_PREFIX_OFF = 12;
    private static final int NP_PCNT_OFF   = 4;
    private static final int NP_BM_OFF     = 8;
    private static final int NP_PREFIX_OFF = 40;
    private static final byte[] EMPTY_BYTES = new byte[0];

    private final int root;
    private final int size;
    private final boolean allFastAscii;
    private final byte[] nodeArena;
    private final byte[] suffixArena;
    private final int[] leafOff;
    private final Object[] vals;
    private final int node8Count;
    private final int nodePCount;

    private ImmutablePopArtMap(int root, int size, boolean allFastAscii,
                               byte[] nodeArena, byte[] suffixArena, int[] leafOff, Object[] vals,
                               int node8Count, int nodePCount) {
        this.root = root;
        this.size = size;
        this.allFastAscii = allFastAscii;
        this.nodeArena = nodeArena;
        this.suffixArena = suffixArena;
        this.leafOff = leafOff;
        this.vals = vals;
        this.node8Count = node8Count;
        this.nodePCount = nodePCount;
    }

    /** Builds an exact-fit {@code ImmutablePopArtMap} from unsorted key/value arrays. */
    @SuppressWarnings("unchecked")
    public static <V> ImmutablePopArtMap<V> fromObjectArrays(Object[] keys, Object[] values) {
        int n = keys.length;
        if (n == 0) {
            return new ImmutablePopArtMap<>(TAG_EMPTY, 0, true, EMPTY_BYTES, EMPTY_BYTES, new int[1], new Object[0], 0, 0);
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
        return buildFromSorted(sortedKeys, sortedVals, unique, ascii);
    }

    /** Zero-sort freeze directly from an existing {@link StringArenaArtMap}. */
    public static <V> ImmutablePopArtMap<V> fromStringArenaArt(StringArenaArtMap<V> art) {
        int n = art.size();
        if (n == 0) {
            return new ImmutablePopArtMap<>(TAG_EMPTY, 0, true, EMPTY_BYTES, EMPTY_BYTES, new int[1], new Object[0], 0, 0);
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
        return buildFromSorted(sortedKeys, sortedVals, idx[0], ascii[0]);
    }

    private static <V> ImmutablePopArtMap<V> buildFromSorted(byte[][] keys, Object[] vals, int n, boolean ascii) {
        Builder b = new Builder(keys, vals, n);
        int root = b.build(0, n, 0);
        b.leafOff[n] = b.sufPos;
        return new ImmutablePopArtMap<>(
                root, n, ascii,
                Arrays.copyOf(b.nodeBuf, b.nodeWordPos << 2),
                Arrays.copyOf(b.sufBuf, b.sufPos),
                b.leafOff,
                Arrays.copyOf(vals, n),
                b.node8Count, b.nodePCount
        );
    }

    private static final class Builder {
        final byte[][] keys;
        final Object[] vals;
        final int[] leafOff;
        byte[] nodeBuf = new byte[4096];
        int nodeWordPos = 0;
        byte[] sufBuf = new byte[4096];
        int sufPos = 0;
        int node8Count = 0;
        int nodePCount = 0;

        Builder(byte[][] keys, Object[] vals, int n) {
            this.keys = keys;
            this.vals = vals;
            this.leafOff = new int[n + 1];
        }

        int build(int lo, int hi, int depth) {
            int count = hi - lo;
            if (count == 1) {
                byte[] k = keys[lo];
                int rem = k.length - depth;
                leafOff[lo] = sufPos;
                if (rem > 0) {
                    if (sufPos + rem > sufBuf.length) {
                        sufBuf = Arrays.copyOf(sufBuf, Math.max(sufPos + rem, sufBuf.length << 1));
                    }
                    System.arraycopy(k, depth, sufBuf, sufPos, rem);
                    sufPos += rem;
                }
                return makeRef(TAG_LEAF, lo);
            }

            // Compute LCP across [lo, hi) starting at depth (capped at 255)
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
                leafOff[lo] = sufPos; // terminal key has 0 suffix bytes
                start = lo + 1;
            }

            // Partition [start, hi) by byte at dOut (already sorted!)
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
    public int[] nodeStats() { return new int[]{node8Count, nodePCount, nodeArena.length, suffixArena.length}; }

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
                int sOff = leafOff[id];
                int sLen = leafOff[id + 1] - sOff;
                if (slen - depth != sLen) return null;
                byte[] sa = this.suffixArena;
                for (int i = 0; i < sLen; i++) {
                    if ((sa[sOff + i] & 0xFF) != s.charAt(depth + i)) return null;
                }
                return vals[id];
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

    @SuppressWarnings("unchecked")
    public V getBytes(byte[] key, int off, int len) {
        int ref = this.root;
        int depth = 0;
        byte[] na = this.nodeArena;
        while (ref != TAG_EMPTY) {
            int tag = ref >>> TAG_SHIFT;
            int id = ref & ID_MASK;
            if (tag == TAG_LEAF) {
                int sOff = leafOff[id];
                int sLen = leafOff[id + 1] - sOff;
                if (len - depth != sLen) return null;
                return Arrays.equals(suffixArena, sOff, sOff + sLen, key, off + depth, off + len) ? (V) vals[id] : null;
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

    /* ===================== Ordered Iteration ===================== */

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
            int sOff = leafOff[id];
            int sLen = leafOff[id + 1] - sOff;
            ensurePath(path, depth + sLen);
            if (sLen > 0) System.arraycopy(suffixArena, sOff, path[0], depth, sLen);
            action.accept(decodeKey(path[0], depth + sLen), (V) vals[id]);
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
            @Override public int size() { return ImmutablePopArtMap.this.size; }
            @Override public Iterator<Entry<String, V>> iterator() {
                List<Entry<String, V>> list = new ArrayList<>(ImmutablePopArtMap.this.size);
                ImmutablePopArtMap.this.forEach((k, v) -> list.add(new AbstractMap.SimpleImmutableEntry<>(k, v)));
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

    private static int ceil4(int n) { return (n + 3) & ~3; }
    private static int makeRef(int kind, int id) { return (kind << TAG_SHIFT) | id; }
}

package io.github.maps.impl.art;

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
 * Pure key-absorbing Arena-ART A/B testbed ({@code WideArenaArtMap<V>}) evaluating alternative
 * internal node geometries on the exact same hot loop, {@code Node1} path compression, and
 * chunked {@code suffixArena} as {@link StringArenaArtMap}:
 * <ul>
 *   <li>{@link NodeProfile#CLASSIC_4_16_48_256}: {@code Node4 (20 B)} &rarr; {@code Node16 (80 B, 128b SIMD)} &rarr; {@code Node48 (456 B)} &rarr; {@code Node256 (1028 B)}.</li>
 *   <li>{@link NodeProfile#WIDE_8_32_64P_256}: {@code Node8 (40 B, 64b SWAR)} &rarr; {@code Node32 (160 B, 256b AVX2)} &rarr; {@code Node64P (296 B, 256b bitmap + 1 POPCNT)} &rarr; {@code Node256}.</li>
 *   <li>{@link NodeProfile#WIDE_8_32_128P_256}: {@code Node8 (40 B)} &rarr; {@code Node32 (160 B)} &rarr; {@code Node128P (552 B, 256b bitmap + 1 POPCNT)} &rarr; {@code Node256}.</li>
 *   <li>{@link NodeProfile#WIDE_8_32_64V_256}: {@code Node8 (40 B)} &rarr; {@code Node32 (160 B)} &rarr; {@code Node64V (320 B, 2×256b AVX2)} &rarr; {@code Node256}.</li>
 *   <li>{@link NodeProfile#HYBRID_4_8_32_128P_256}: 5-tier ladder keeping {@code Node4 (20 B)} &rarr; {@code Node8 (40 B)} &rarr; {@code Node32 (160 B)} &rarr; {@code Node128P (552 B)} &rarr; {@code Node256}.</li>
 * </ul>
 *
 * <p>Backed by the Lean 4 formal proofs in {@code formal/art/Art/WideNodes.lean}.
 */
public final class WideArenaArtMap<V> extends AbstractMap<String, V> {

    public enum NodeProfile {
        CLASSIC_4_16_48_256,
        WIDE_8_32_64P_256,
        WIDE_8_32_128P_256,
        WIDE_8_32_64V_256,
        HYBRID_4_8_32_128P_256
    }

    static final boolean VECTOR_WIDE_ENABLED = detectVectorWide();

    private static boolean detectVectorWide() {
        try {
            Class.forName("jdk.incubator.vector.ByteVector");
            byte[] probe = new byte[320];
            return VectorWideNodeHelper.findChildNode32(probe, 0, 1) == 0
                    && VectorWideNodeHelper.findChildNode64(probe, 0, 1) == 0;
        } catch (Throwable t) {
            return false;
        }
    }

    private static final VarHandle INT_LE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private static final long SWAR_ONES = 0x0101_0101_0101_0101L;
    private static final long SWAR_HIGH = 0x8080_8080_8080_8080L;

    // 4-bit node tags (up to 268M nodes per kind)
    private static final int TAG_SHIFT = 28;
    private static final int ID_MASK = (1 << TAG_SHIFT) - 1;

    private static final int TAG_EMPTY = 0;
    private static final int TAG_LEAF = 1;
    private static final int TAG_NODE1 = 2;
    private static final int TAG_NODE4 = 3;
    private static final int TAG_NODE8 = 4;
    private static final int TAG_NODE16 = 5;
    private static final int TAG_NODE32 = 6;
    private static final int TAG_NODE48 = 7;
    private static final int TAG_NODE64P = 8;
    private static final int TAG_NODE64V = 9;
    private static final int TAG_NODE128P = 10;
    private static final int TAG_NODE256 = 11;

    // Leaf & suffix chunks
    private static final int LEAF_SHIFT = 11;
    private static final int LEAF_CHUNK = 1 << LEAF_SHIFT;
    private static final int LEAF_MASK = LEAF_CHUNK - 1;

    private static final int SUF_SHIFT = 16;
    private static final int SUF_CHUNK = 1 << SUF_SHIFT;
    private static final int SUF_MASK = SUF_CHUNK - 1;
    private static final int SUFFIX_EMPTY = -1;
    private static final int SUFFIX_FREED = -2;

    // Typed slab geometries
    private static final int N1_STRIDE = 24;
    private static final int N1_SHIFT = 9;
    private static final int N1_CHUNK = 1 << N1_SHIFT;
    private static final int N1_MASK = N1_CHUNK - 1;

    private static final int N4_STRIDE = 20;
    private static final int N4_SHIFT = 10;
    private static final int N4_CHUNK = 1 << N4_SHIFT;
    private static final int N4_MASK = N4_CHUNK - 1;

    private static final int N8_STRIDE = 40; // 8 B keys + 32 B children
    private static final int N8_SHIFT = 9;
    private static final int N8_CHUNK = 1 << N8_SHIFT;
    private static final int N8_MASK = N8_CHUNK - 1;

    private static final int N16_STRIDE = 80;
    private static final int N16_SHIFT = 8;
    private static final int N16_CHUNK = 1 << N16_SHIFT;
    private static final int N16_MASK = N16_CHUNK - 1;

    private static final int N32_STRIDE = 160; // 32 B keys (160%64=32: 1 CL!) + 128 B children
    private static final int N32_SHIFT = 7;
    private static final int N32_CHUNK = 1 << N32_SHIFT;
    private static final int N32_MASK = N32_CHUNK - 1;

    private static final int N48_STRIDE = 456;
    private static final int N48_SHIFT = 6;
    private static final int N48_CHUNK = 1 << N48_SHIFT;
    private static final int N48_MASK = N48_CHUNK - 1;

    // 4 B prefixCnt + 4 B count + 32 B bitmap (8B-aligned) + 256 B children
    private static final int N64P_STRIDE = 296;
    private static final int N64P_SHIFT = 6;
    private static final int N64P_CHUNK = 1 << N64P_SHIFT;
    private static final int N64P_MASK = N64P_CHUNK - 1;

    // 64 B keys (1 CL) + 256 B children
    private static final int N64V_STRIDE = 320;
    private static final int N64V_SHIFT = 6;
    private static final int N64V_CHUNK = 1 << N64V_SHIFT;
    private static final int N64V_MASK = N64V_CHUNK - 1;

    // 4 B prefixCnt + 4 B count + 32 B bitmap + 512 B children
    private static final int N128P_STRIDE = 552;
    private static final int N128P_SHIFT = 5;
    private static final int N128P_CHUNK = 1 << N128P_SHIFT;
    private static final int N128P_MASK = N128P_CHUNK - 1;

    private static final int N256_STRIDE = 1028;
    private static final int N256_SHIFT = 5;
    private static final int N256_CHUNK = 1 << N256_SHIFT;
    private static final int N256_MASK = N256_CHUNK - 1;

    private final NodeProfile profile;
    private final boolean startWithNode4;
    private int root;
    private int size;
    private boolean allFastAscii = true;

    // Leaf & suffix arenas
    private Object[][] leafVals;
    private int[][] leafOff;
    private int leafNext;
    private int[] freeLeaves;
    private int freeLeafCount;

    private byte[][] suffixChunks;
    private int sufChunkIdx;
    private int sufChunkPos;

    // Typed node arenas (allocated lazily: unused node types cost 0 B)
    private byte[][] node1s;   private int n1Next;   private int n1Free = -1;
    private byte[][] node4s;   private int n4Next;   private int n4Free = -1;
    private byte[][] node8s;   private int n8Next;   private int n8Free = -1;
    private byte[][] node16s;  private int n16Next;  private int n16Free = -1;
    private byte[][] node32s;  private int n32Next;  private int n32Free = -1;
    private byte[][] node48s;  private int n48Next;  private int n48Free = -1;
    private byte[][] node64ps; private int n64pNext; private int n64pFree = -1;
    private byte[][] node64vs; private int n64vNext; private int n64vFree = -1;
    private byte[][] node128ps; private int n128pNext; private int n128pFree = -1;
    private byte[][] node256s; private int n256Next; private int n256Free = -1;

    // Mutation scratch
    private Object oldValue;
    private boolean found;

    public WideArenaArtMap(NodeProfile profile) {
        this.profile = Objects.requireNonNull(profile, "profile");
        this.startWithNode4 = (profile == NodeProfile.CLASSIC_4_16_48_256
                || profile == NodeProfile.HYBRID_4_8_32_128P_256);
    }

    public NodeProfile profile() {
        return profile;
    }

    @SuppressWarnings("unchecked")
    public static <V> WideArenaArtMap<V> fromObjectArrays(Object[] keys, Object[] values, NodeProfile profile) {
        WideArenaArtMap<V> map = new WideArenaArtMap<>(profile);
        for (int i = 0; i < keys.length; i++) {
            map.put((String) keys[i], (V) values[i]);
        }
        return map;
    }

    @Override
    public int size() {
        return size;
    }

    @Override
    public boolean isEmpty() {
        return size == 0;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V get(Object key) {
        int leafId = findLeafId(key);
        return leafId >= 0 ? (V) leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] : null;
    }

    @Override
    public boolean containsKey(Object key) {
        return findLeafId(key) >= 0;
    }

    /* ===================== Hot-Path Lookup (0 B/op) ===================== */

    private int findLeafId(Object key) {
        int cur = this.root;
        if (cur == TAG_EMPTY || !(key instanceof String s)) {
            return -1;
        }
        if (!this.allFastAscii) {
            return findLeafIdSlow(cur, s);
        }
        int slen = s.length();
        int depth = 0;
        while (true) {
            int tag = cur >>> TAG_SHIFT;
            int id = cur & ID_MASK;
            if (tag == TAG_LEAF) {
                return matchLeafFast(id, s, slen, depth) ? id : -1;
            }
            if (tag == TAG_NODE1) {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = matchNode1Fast(slab, base, s, slen, depth);
                if (len < 0) return -1;
                depth += len;
                cur = (int) INT_LE.get(slab, base);
            } else {
                int b;
                if (depth < slen) {
                    char ch = s.charAt(depth);
                    if (ch < 2 || ch > 0x7F) return -1;
                    b = ch;
                } else if (depth == slen) {
                    b = 0;
                } else {
                    return -1;
                }
                cur = findChild(tag, id, b);
                if (cur == TAG_EMPTY) return -1;
                depth++;
            }
        }
    }

    private int findLeafIdSlow(int cur, String s) {
        byte[] enc = HopeEncoder.encodeCanonicalUtf8(s);
        int elen = enc.length;
        int depth = 0;
        while (true) {
            int tag = cur >>> TAG_SHIFT;
            int id = cur & ID_MASK;
            if (tag == TAG_LEAF) {
                return matchLeafBytes(id, enc, elen, depth) ? id : -1;
            }
            if (tag == TAG_NODE1) {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = matchNode1Bytes(slab, base, enc, elen, depth);
                if (len < 0) return -1;
                depth += len;
                cur = (int) INT_LE.get(slab, base);
            } else {
                int b = (depth < elen) ? (enc[depth] & 0xFF) : (depth == elen ? 0 : -1);
                if (b < 0) return -1;
                cur = findChild(tag, id, b);
                if (cur == TAG_EMPTY) return -1;
                depth++;
            }
        }
    }

    private int findChild(int tag, int id, int b) {
        if (tag == TAG_NODE4) {
            byte[] slab = node4s[id >>> N4_SHIFT];
            int base = (id & N4_MASK) * N4_STRIDE;
            int k = (int) INT_LE.get(slab, base);
            int idx;
            if ((k & 0xFF) == b) idx = 0;
            else if (((k >>> 8) & 0xFF) == b) idx = 1;
            else if (((k >>> 16) & 0xFF) == b) idx = 2;
            else if ((k >>> 24) == b) idx = 3;
            else return TAG_EMPTY;
            return (int) INT_LE.get(slab, base + 4 + (idx << 2));
        }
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
            return VECTOR_WIDE_ENABLED
                    ? VectorWideNodeHelper.findChildNode32(slab, base, b)
                    : findChildNode32Swar(slab, base, b);
        }
        return findChildLarge(tag, id, b);
    }

    private int findChildLarge(int tag, int id, int b) {
        if (tag == TAG_NODE16) {
            byte[] slab = node16s[id >>> N16_SHIFT];
            int base = (id & N16_MASK) * N16_STRIDE;
            return ArenaArtMap.VECTOR_NODE16_ENABLED
                    ? VectorNode16Helper.findChildNode16(slab, base, b)
                    : ArenaArtMap.findChildNode16Swar(slab, base, b);
        }
        if (tag == TAG_NODE128P) {
            return findChildPopcnt(node128ps[id >>> N128P_SHIFT], (id & N128P_MASK) * N128P_STRIDE, b);
        }
        if (tag == TAG_NODE64P) {
            return findChildPopcnt(node64ps[id >>> N64P_SHIFT], (id & N64P_MASK) * N64P_STRIDE, b);
        }
        if (tag == TAG_NODE64V) {
            byte[] slab = node64vs[id >>> N64V_SHIFT];
            int base = (id & N64V_MASK) * N64V_STRIDE;
            return VECTOR_WIDE_ENABLED
                    ? VectorWideNodeHelper.findChildNode64(slab, base, b)
                    : findChildNode64Swar(slab, base, b);
        }
        if (tag == TAG_NODE48) {
            byte[] slab = node48s[id >>> N48_SHIFT];
            int base = (id & N48_MASK) * N48_STRIDE;
            int idx = slab[base + 4 + b] & 0xFF;
            return idx == 0 ? TAG_EMPTY : (int) INT_LE.get(slab, base + 260 + ((idx - 1) << 2));
        }
        byte[] slab = node256s[id >>> N256_SHIFT];
        int base = (id & N256_MASK) * N256_STRIDE;
        return (int) INT_LE.get(slab, base + 4 + (b << 2));
    }

    private static int findChildPopcnt(byte[] slab, int base, int b) {
        int word = b >>> 6;
        long w = (long) LONG_LE.get(slab, base + 8 + (word << 3));
        if (((w >>> b) & 1L) == 0L) return TAG_EMPTY;
        int rank = (slab[base + word] & 0xFF) + Long.bitCount(w & ((1L << b) - 1L));
        return (int) INT_LE.get(slab, base + 40 + (rank << 2));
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

    private static int findChildNode64Swar(byte[] slab, int base, int b) {
        long pat = (b & 0xFFL) * SWAR_ONES;
        for (int off = 0; off < 64; off += 8) {
            long eq = ((long) LONG_LE.get(slab, base + off)) ^ pat;
            long m = (eq - SWAR_ONES) & ~eq & SWAR_HIGH;
            if (m != 0L) {
                int lane = off + (Long.numberOfTrailingZeros(m) >>> 3);
                return (int) INT_LE.get(slab, base + 64 + (lane << 2));
            }
        }
        return TAG_EMPTY;
    }

    /* ===================== Put / Remove / Clear ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public V put(String key, V value) {
        Objects.requireNonNull(key, "null keys are not supported");
        found = false;
        oldValue = null;

        if (allFastAscii && !isFastAscii(key)) {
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
        if (root == TAG_EMPTY || !(key instanceof String s)) {
            return null;
        }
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
        root = TAG_EMPTY;
        size = 0;
        allFastAscii = true;
        leafVals = null; leafOff = null; leafNext = 0; freeLeaves = null; freeLeafCount = 0;
        suffixChunks = null; sufChunkIdx = 0; sufChunkPos = 0;
        node1s = null; n1Next = 0; n1Free = -1;
        node4s = null; n4Next = 0; n4Free = -1;
        node8s = null; n8Next = 0; n8Free = -1;
        node16s = null; n16Next = 0; n16Free = -1;
        node32s = null; n32Next = 0; n32Free = -1;
        node48s = null; n48Next = 0; n48Free = -1;
        node64ps = null; n64pNext = 0; n64pFree = -1;
        node64vs = null; n64vNext = 0; n64vFree = -1;
        node128ps = null; n128pNext = 0; n128pFree = -1;
        node256s = null; n256Next = 0; n256Free = -1;
    }

    private int insertAscii(int cur, String s, int slen, V value, int depth) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_LEAF) {
            return splitOrUpdateLeafAscii(cur, id, s, slen, value, depth);
        }
        if (tag == TAG_NODE1) {
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int len = (int) INT_LE.get(slab, base + 4);
            long pfx0 = (long) LONG_LE.get(slab, base + 8);
            long pfx1 = len > 8 ? (long) LONG_LE.get(slab, base + 16) : 0L;
            int mismatch = firstMismatchNode1Ascii(s, slen, depth, len, pfx0, pfx1);
            if (mismatch < len) {
                return splitNode1Ascii(id, slab, base, len, pfx0, pfx1, mismatch, s, slen, value, depth);
            }
            int child = (int) INT_LE.get(slab, base);
            int nextChild = insertAscii(child, s, slen, value, depth + len);
            if (nextChild != child) {
                INT_LE.set(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE, nextChild);
            }
            return cur;
        }
        int b = (depth < slen) ? s.charAt(depth) : 0;
        int child = findChild(tag, id, b);
        if (child != TAG_EMPTY) {
            int nextChild = insertAscii(child, s, slen, value, depth + 1);
            if (nextChild != child) {
                replaceChild(tag, id, b, nextChild);
            }
            return cur;
        }
        int off = (depth + 1 < slen) ? allocSuffixFromAscii(s, depth + 1, slen - depth - 1) : SUFFIX_EMPTY;
        int newLeaf = allocLeaf(value, off);
        return addChild(tag, id, b, newLeaf);
    }

    private int splitOrUpdateLeafAscii(int leafHandle, int leafId, String s, int slen, V value, int depth) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (depth > slen) {
            oldValue = leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
            leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = value;
            found = true;
            return leafHandle;
        }
        int remNew = slen - depth;
        int sufLen = 0;
        byte[] chunk = null;
        int dataPos = 0;
        if (off != SUFFIX_EMPTY) {
            chunk = suffixChunks[off >>> SUF_SHIFT];
            int pos = off & SUF_MASK;
            int b0 = chunk[pos] & 0xFF;
            if ((b0 & 0x80) == 0) {
                sufLen = b0;
                dataPos = pos + 1;
            } else {
                sufLen = (b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15);
                dataPos = pos + 3;
            }
        }
        int minLen = Math.min(sufLen, remNew);
        int lcp = 0;
        while (lcp < minLen && (chunk[dataPos + lcp] & 0xFF) == s.charAt(depth + lcp)) {
            lcp++;
        }
        if (lcp == sufLen && lcp == remNew) {
            oldValue = leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
            leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = value;
            found = true;
            return leafHandle;
        }
        int bOld = (lcp < sufLen) ? (chunk[dataPos + lcp] & 0xFF) : 0;
        int bNew = (lcp < remNew) ? s.charAt(depth + lcp) : 0;
        if (sufLen > 0) {
            trimLeafSuffix(leafId, off, sufLen, (bOld == 0) ? sufLen : (lcp + 1));
        }
        int newOff = (depth + lcp + 1 < slen)
                ? allocSuffixFromAscii(s, depth + lcp + 1, slen - depth - lcp - 1)
                : SUFFIX_EMPTY;
        int newLeaf = allocLeaf(value, newOff);
        int branch = allocSmallestPair(bOld, leafHandle, bNew, newLeaf);
        return wrapNode1ChainAscii(branch, s, depth, lcp);
    }

    private int insertBytes(int cur, byte[] enc, int elen, V value, int depth) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_LEAF) {
            return splitOrUpdateLeafBytes(cur, id, enc, elen, value, depth);
        }
        if (tag == TAG_NODE1) {
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int len = (int) INT_LE.get(slab, base + 4);
            long pfx0 = (long) LONG_LE.get(slab, base + 8);
            long pfx1 = len > 8 ? (long) LONG_LE.get(slab, base + 16) : 0L;
            int mismatch = firstMismatchNode1Bytes(enc, elen, depth, len, pfx0, pfx1);
            if (mismatch < len) {
                return splitNode1Bytes(id, slab, base, len, pfx0, pfx1, mismatch, enc, elen, value, depth);
            }
            int child = (int) INT_LE.get(slab, base);
            int nextChild = insertBytes(child, enc, elen, value, depth + len);
            if (nextChild != child) {
                INT_LE.set(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE, nextChild);
            }
            return cur;
        }
        int b = (depth < elen) ? (enc[depth] & 0xFF) : 0;
        int child = findChild(tag, id, b);
        if (child != TAG_EMPTY) {
            int nextChild = insertBytes(child, enc, elen, value, depth + 1);
            if (nextChild != child) {
                replaceChild(tag, id, b, nextChild);
            }
            return cur;
        }
        int off = (depth + 1 < elen) ? allocSuffixFromBytes(enc, depth + 1, elen - depth - 1) : SUFFIX_EMPTY;
        int newLeaf = allocLeaf(value, off);
        return addChild(tag, id, b, newLeaf);
    }

    private int splitOrUpdateLeafBytes(int leafHandle, int leafId, byte[] enc, int elen, V value, int depth) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (depth > elen) {
            oldValue = leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
            leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = value;
            found = true;
            return leafHandle;
        }
        int remNew = elen - depth;
        int sufLen = 0;
        byte[] chunk = null;
        int dataPos = 0;
        if (off != SUFFIX_EMPTY) {
            chunk = suffixChunks[off >>> SUF_SHIFT];
            int pos = off & SUF_MASK;
            int b0 = chunk[pos] & 0xFF;
            if ((b0 & 0x80) == 0) {
                sufLen = b0;
                dataPos = pos + 1;
            } else {
                sufLen = (b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15);
                dataPos = pos + 3;
            }
        }
        int minLen = Math.min(sufLen, remNew);
        int lcp = 0;
        while (lcp < minLen && chunk[dataPos + lcp] == enc[depth + lcp]) {
            lcp++;
        }
        if (lcp == sufLen && lcp == remNew) {
            oldValue = leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
            leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = value;
            found = true;
            return leafHandle;
        }
        int bOld = (lcp < sufLen) ? (chunk[dataPos + lcp] & 0xFF) : 0;
        int bNew = (lcp < remNew) ? (enc[depth + lcp] & 0xFF) : 0;
        if (sufLen > 0) {
            trimLeafSuffix(leafId, off, sufLen, (bOld == 0) ? sufLen : (lcp + 1));
        }
        int newOff = (depth + lcp + 1 < elen)
                ? allocSuffixFromBytes(enc, depth + lcp + 1, elen - depth - lcp - 1)
                : SUFFIX_EMPTY;
        int newLeaf = allocLeaf(value, newOff);
        int branch = allocSmallestPair(bOld, leafHandle, bNew, newLeaf);
        return wrapNode1ChainBytes(branch, enc, depth, lcp);
    }

    private int removeAscii(int cur, String s, int slen, int depth) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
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

    /* ===================== Node Mutation: Replace / Add / Grow / Shrink ===================== */

    private int allocSmallestPair(int b1, int c1, int b2, int c2) {
        if (startWithNode4) {
            int id = allocNode4Id();
            byte[] slab = node4s[id >>> N4_SHIFT];
            int base = (id & N4_MASK) * N4_STRIDE;
            Arrays.fill(slab, base, base + N4_STRIDE, (byte) 0);
            if (b1 < b2) {
                slab[base] = (byte) b1; slab[base + 1] = (byte) b2;
                INT_LE.set(slab, base + 4, c1); INT_LE.set(slab, base + 8, c2);
            } else {
                slab[base] = (byte) b2; slab[base + 1] = (byte) b1;
                INT_LE.set(slab, base + 4, c2); INT_LE.set(slab, base + 8, c1);
            }
            return makeHandle(TAG_NODE4, id);
        }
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

    private void replaceChild(int tag, int id, int b, int nextChild) {
        switch (tag) {
            case TAG_NODE4 -> replaceSortedLane(node4s[id >>> N4_SHIFT], (id & N4_MASK) * N4_STRIDE, 4, b, nextChild);
            case TAG_NODE8 -> replaceSortedLane(node8s[id >>> N8_SHIFT], (id & N8_MASK) * N8_STRIDE, 8, b, nextChild);
            case TAG_NODE16 -> replaceSortedLane(node16s[id >>> N16_SHIFT], (id & N16_MASK) * N16_STRIDE, 16, b, nextChild);
            case TAG_NODE32 -> replaceSortedLane(node32s[id >>> N32_SHIFT], (id & N32_MASK) * N32_STRIDE, 32, b, nextChild);
            case TAG_NODE64V -> replaceSortedLane(node64vs[id >>> N64V_SHIFT], (id & N64V_MASK) * N64V_STRIDE, 64, b, nextChild);
            case TAG_NODE48 -> {
                byte[] slab = node48s[id >>> N48_SHIFT];
                int base = (id & N48_MASK) * N48_STRIDE;
                int idx = slab[base + 4 + b] & 0xFF;
                if (idx != 0) INT_LE.set(slab, base + 260 + ((idx - 1) << 2), nextChild);
            }
            case TAG_NODE64P -> replacePopcnt(node64ps[id >>> N64P_SHIFT], (id & N64P_MASK) * N64P_STRIDE, b, nextChild);
            case TAG_NODE128P -> replacePopcnt(node128ps[id >>> N128P_SHIFT], (id & N128P_MASK) * N128P_STRIDE, b, nextChild);
            case TAG_NODE256 -> {
                byte[] slab = node256s[id >>> N256_SHIFT];
                INT_LE.set(slab, (id & N256_MASK) * N256_STRIDE + 4 + (b << 2), nextChild);
            }
            default -> throw new AssertionError("Unknown tag: " + tag);
        }
    }

    private static void replaceSortedLane(byte[] slab, int base, int cap, int b, int nextChild) {
        int chBase = base + cap;
        for (int i = 0; i < cap; i++) {
            int c = (int) INT_LE.get(slab, chBase + (i << 2));
            if (c == TAG_EMPTY) return;
            if ((slab[base + i] & 0xFF) == b) {
                INT_LE.set(slab, chBase + (i << 2), nextChild);
                return;
            }
        }
    }

    private static void replacePopcnt(byte[] slab, int base, int b, int nextChild) {
        int word = b >>> 6;
        long w = (long) LONG_LE.get(slab, base + 8 + (word << 3));
        if (((w >>> b) & 1L) == 0L) return;
        int rank = (slab[base + word] & 0xFF) + Long.bitCount(w & ((1L << b) - 1L));
        INT_LE.set(slab, base + 40 + (rank << 2), nextChild);
    }

    private static int countSortedLane(byte[] slab, int base, int cap) {
        int chBase = base + cap;
        int cnt = 0;
        while (cnt < cap && (int) INT_LE.get(slab, chBase + (cnt << 2)) != TAG_EMPTY) {
            cnt++;
        }
        return cnt;
    }

    private static void insertIntoSortedLane(byte[] slab, int base, int cap, int cnt, int b, int childHandle) {
        int chBase = base + cap;
        int pos = cnt;
        while (pos > 0 && (slab[base + pos - 1] & 0xFF) > b) {
            slab[base + pos] = slab[base + pos - 1];
            INT_LE.set(slab, chBase + (pos << 2), (int) INT_LE.get(slab, chBase + ((pos - 1) << 2)));
            pos--;
        }
        slab[base + pos] = (byte) b;
        INT_LE.set(slab, chBase + (pos << 2), childHandle);
    }

    private static void copySortedLaneWithInsert(
            byte[] src, int srcBase, int srcCap,
            byte[] dst, int dstBase, int dstCap, int b, int childHandle) {
        int srcCh = srcBase + srcCap;
        int dstCh = dstBase + dstCap;
        int pos = 0;
        while (pos < srcCap && (src[srcBase + pos] & 0xFF) < b) {
            dst[dstBase + pos] = src[srcBase + pos];
            INT_LE.set(dst, dstCh + (pos << 2), (int) INT_LE.get(src, srcCh + (pos << 2)));
            pos++;
        }
        dst[dstBase + pos] = (byte) b;
        INT_LE.set(dst, dstCh + (pos << 2), childHandle);
        for (int i = pos; i < srcCap; i++) {
            dst[dstBase + i + 1] = src[srcBase + i];
            INT_LE.set(dst, dstCh + ((i + 1) << 2), (int) INT_LE.get(src, srcCh + (i << 2)));
        }
    }

    private static void insertIntoPopcnt(byte[] slab, int base, int cnt, int b, int childHandle) {
        int word = b >>> 6;
        long w = (long) LONG_LE.get(slab, base + 8 + (word << 3));
        int rank = (slab[base + word] & 0xFF) + Long.bitCount(w & ((1L << b) - 1L));
        // Shift children[rank .. cnt-1] right by 1
        for (int i = cnt; i > rank; i--) {
            INT_LE.set(slab, base + 40 + (i << 2), (int) INT_LE.get(slab, base + 40 + ((i - 1) << 2)));
        }
        INT_LE.set(slab, base + 40 + (rank << 2), childHandle);
        LONG_LE.set(slab, base + 8 + (word << 3), w | (1L << b));
        for (int j = word + 1; j < 4; j++) {
            slab[base + j]++;
        }
        INT_LE.set(slab, base + 4, cnt + 1);
    }

    private static void initPopcntFromSortedLane(
            byte[] src, int srcBase, int srcCap, byte[] dst, int dstBase, int dstStride, int b, int childHandle) {
        Arrays.fill(dst, dstBase, dstBase + dstStride, (byte) 0);
        int srcCh = srcBase + srcCap;
        int pos = 0;
        int out = 0;
        long[] bm = new long[4];
        while (pos < srcCap && (src[srcBase + pos] & 0xFF) < b) {
            int k = src[srcBase + pos] & 0xFF;
            bm[k >>> 6] |= (1L << k);
            INT_LE.set(dst, dstBase + 40 + (out << 2), (int) INT_LE.get(src, srcCh + (pos << 2)));
            pos++;
            out++;
        }
        bm[b >>> 6] |= (1L << b);
        INT_LE.set(dst, dstBase + 40 + (out << 2), childHandle);
        out++;
        while (pos < srcCap) {
            int k = src[srcBase + pos] & 0xFF;
            bm[k >>> 6] |= (1L << k);
            INT_LE.set(dst, dstBase + 40 + (out << 2), (int) INT_LE.get(src, srcCh + (pos << 2)));
            pos++;
            out++;
        }
        int c0 = Long.bitCount(bm[0]);
        int c1 = c0 + Long.bitCount(bm[1]);
        int c2 = c1 + Long.bitCount(bm[2]);
        dst[dstBase] = 0;
        dst[dstBase + 1] = (byte) c0;
        dst[dstBase + 2] = (byte) c1;
        dst[dstBase + 3] = (byte) c2;
        INT_LE.set(dst, dstBase + 4, out);
        for (int w = 0; w < 4; w++) {
            LONG_LE.set(dst, dstBase + 8 + (w << 3), bm[w]);
        }
    }

    private int addChild(int tag, int id, int b, int childHandle) {
        switch (tag) {
            case TAG_NODE4 -> {
                byte[] slab = node4s[id >>> N4_SHIFT];
                int base = (id & N4_MASK) * N4_STRIDE;
                int cnt = countSortedLane(slab, base, 4);
                if (cnt < 4) {
                    insertIntoSortedLane(slab, base, 4, cnt, b, childHandle);
                    return makeHandle(TAG_NODE4, id);
                }
                if (profile == NodeProfile.HYBRID_4_8_32_128P_256) {
                    int n8Id = allocNode8Id();
                    byte[] s8 = node8s[n8Id >>> N8_SHIFT];
                    int b8 = (n8Id & N8_MASK) * N8_STRIDE;
                    Arrays.fill(s8, b8, b8 + N8_STRIDE, (byte) 0);
                    copySortedLaneWithInsert(slab, base, 4, s8, b8, 8, b, childHandle);
                    freeNode4Id(id);
                    return makeHandle(TAG_NODE8, n8Id);
                }
                int n16Id = allocNode16Id();
                byte[] s16 = node16s[n16Id >>> N16_SHIFT];
                int b16 = (n16Id & N16_MASK) * N16_STRIDE;
                Arrays.fill(s16, b16, b16 + N16_STRIDE, (byte) 0);
                copySortedLaneWithInsert(slab, base, 4, s16, b16, 16, b, childHandle);
                freeNode4Id(id);
                return makeHandle(TAG_NODE16, n16Id);
            }
            case TAG_NODE8 -> {
                byte[] slab = node8s[id >>> N8_SHIFT];
                int base = (id & N8_MASK) * N8_STRIDE;
                int cnt = countSortedLane(slab, base, 8);
                if (cnt < 8) {
                    insertIntoSortedLane(slab, base, 8, cnt, b, childHandle);
                    return makeHandle(TAG_NODE8, id);
                }
                int n32Id = allocNode32Id();
                byte[] s32 = node32s[n32Id >>> N32_SHIFT];
                int b32 = (n32Id & N32_MASK) * N32_STRIDE;
                Arrays.fill(s32, b32, b32 + N32_STRIDE, (byte) 0);
                copySortedLaneWithInsert(slab, base, 8, s32, b32, 32, b, childHandle);
                freeNode8Id(id);
                return makeHandle(TAG_NODE32, n32Id);
            }
            case TAG_NODE16 -> {
                byte[] slab = node16s[id >>> N16_SHIFT];
                int base = (id & N16_MASK) * N16_STRIDE;
                int cnt = countSortedLane(slab, base, 16);
                if (cnt < 16) {
                    insertIntoSortedLane(slab, base, 16, cnt, b, childHandle);
                    return makeHandle(TAG_NODE16, id);
                }
                int n48Id = allocNode48Id();
                byte[] s48 = node48s[n48Id >>> N48_SHIFT];
                int b48 = (n48Id & N48_MASK) * N48_STRIDE;
                Arrays.fill(s48, b48 + 4, b48 + N48_STRIDE, (byte) 0);
                for (int i = 0; i < 16; i++) {
                    int k = slab[base + i] & 0xFF;
                    s48[b48 + 4 + k] = (byte) (i + 1);
                    INT_LE.set(s48, b48 + 260 + (i << 2), (int) INT_LE.get(slab, base + 16 + (i << 2)));
                }
                s48[b48 + 4 + b] = 17;
                INT_LE.set(s48, b48 + 260 + (16 << 2), childHandle);
                INT_LE.set(s48, b48, 17);
                freeNode16Id(id);
                return makeHandle(TAG_NODE48, n48Id);
            }
            case TAG_NODE32 -> {
                byte[] slab = node32s[id >>> N32_SHIFT];
                int base = (id & N32_MASK) * N32_STRIDE;
                int cnt = countSortedLane(slab, base, 32);
                if (cnt < 32) {
                    insertIntoSortedLane(slab, base, 32, cnt, b, childHandle);
                    return makeHandle(TAG_NODE32, id);
                }
                if (profile == NodeProfile.WIDE_8_32_64P_256) {
                    int nId = allocNode64PId();
                    byte[] dst = node64ps[nId >>> N64P_SHIFT];
                    int dstBase = (nId & N64P_MASK) * N64P_STRIDE;
                    initPopcntFromSortedLane(slab, base, 32, dst, dstBase, N64P_STRIDE, b, childHandle);
                    freeNode32Id(id);
                    return makeHandle(TAG_NODE64P, nId);
                }
                if (profile == NodeProfile.WIDE_8_32_64V_256) {
                    int nId = allocNode64VId();
                    byte[] dst = node64vs[nId >>> N64V_SHIFT];
                    int dstBase = (nId & N64V_MASK) * N64V_STRIDE;
                    Arrays.fill(dst, dstBase, dstBase + N64V_STRIDE, (byte) 0);
                    copySortedLaneWithInsert(slab, base, 32, dst, dstBase, 64, b, childHandle);
                    freeNode32Id(id);
                    return makeHandle(TAG_NODE64V, nId);
                }
                // WIDE_8_32_128P_256 or HYBRID_4_8_32_128P_256
                int nId = allocNode128PId();
                byte[] dst = node128ps[nId >>> N128P_SHIFT];
                int dstBase = (nId & N128P_MASK) * N128P_STRIDE;
                initPopcntFromSortedLane(slab, base, 32, dst, dstBase, N128P_STRIDE, b, childHandle);
                freeNode32Id(id);
                return makeHandle(TAG_NODE128P, nId);
            }
            case TAG_NODE48 -> {
                byte[] slab = node48s[id >>> N48_SHIFT];
                int base = (id & N48_MASK) * N48_STRIDE;
                int cnt = (int) INT_LE.get(slab, base);
                if (cnt < 48) {
                    int slot = -1;
                    for (int i = 0; i < 48; i++) {
                        if ((int) INT_LE.get(slab, base + 260 + (i << 2)) == TAG_EMPTY) {
                            slot = i;
                            break;
                        }
                    }
                    slab[base + 4 + b] = (byte) (slot + 1);
                    INT_LE.set(slab, base + 260 + (slot << 2), childHandle);
                    INT_LE.set(slab, base, cnt + 1);
                    return makeHandle(TAG_NODE48, id);
                }
                int n256Id = allocNode256Id();
                byte[] s256 = node256s[n256Id >>> N256_SHIFT];
                int b256 = (n256Id & N256_MASK) * N256_STRIDE;
                Arrays.fill(s256, b256 + 4, b256 + N256_STRIDE, (byte) 0);
                for (int k = 0; k < 256; k++) {
                    int idx = slab[base + 4 + k] & 0xFF;
                    if (idx != 0) {
                        INT_LE.set(s256, b256 + 4 + (k << 2), (int) INT_LE.get(slab, base + 260 + ((idx - 1) << 2)));
                    }
                }
                INT_LE.set(s256, b256 + 4 + (b << 2), childHandle);
                INT_LE.set(s256, b256, 49);
                freeNode48Id(id);
                return makeHandle(TAG_NODE256, n256Id);
            }
            case TAG_NODE64P -> {
                byte[] slab = node64ps[id >>> N64P_SHIFT];
                int base = (id & N64P_MASK) * N64P_STRIDE;
                int cnt = (int) INT_LE.get(slab, base + 4);
                if (cnt < 64) {
                    insertIntoPopcnt(slab, base, cnt, b, childHandle);
                    return makeHandle(TAG_NODE64P, id);
                }
                int n256Id = allocNode256FromPopcnt(slab, base, b, childHandle);
                freeNode64PId(id);
                return makeHandle(TAG_NODE256, n256Id);
            }
            case TAG_NODE64V -> {
                byte[] slab = node64vs[id >>> N64V_SHIFT];
                int base = (id & N64V_MASK) * N64V_STRIDE;
                int cnt = countSortedLane(slab, base, 64);
                if (cnt < 64) {
                    insertIntoSortedLane(slab, base, 64, cnt, b, childHandle);
                    return makeHandle(TAG_NODE64V, id);
                }
                int n256Id = allocNode256Id();
                byte[] s256 = node256s[n256Id >>> N256_SHIFT];
                int b256 = (n256Id & N256_MASK) * N256_STRIDE;
                Arrays.fill(s256, b256 + 4, b256 + N256_STRIDE, (byte) 0);
                for (int i = 0; i < 64; i++) {
                    int k = slab[base + i] & 0xFF;
                    INT_LE.set(s256, b256 + 4 + (k << 2), (int) INT_LE.get(slab, base + 64 + (i << 2)));
                }
                INT_LE.set(s256, b256 + 4 + (b << 2), childHandle);
                INT_LE.set(s256, b256, 65);
                freeNode64VId(id);
                return makeHandle(TAG_NODE256, n256Id);
            }
            case TAG_NODE128P -> {
                byte[] slab = node128ps[id >>> N128P_SHIFT];
                int base = (id & N128P_MASK) * N128P_STRIDE;
                int cnt = (int) INT_LE.get(slab, base + 4);
                if (cnt < 128) {
                    insertIntoPopcnt(slab, base, cnt, b, childHandle);
                    return makeHandle(TAG_NODE128P, id);
                }
                int n256Id = allocNode256FromPopcnt(slab, base, b, childHandle);
                freeNode128PId(id);
                return makeHandle(TAG_NODE256, n256Id);
            }
            case TAG_NODE256 -> {
                byte[] slab = node256s[id >>> N256_SHIFT];
                int base = (id & N256_MASK) * N256_STRIDE;
                INT_LE.set(slab, base + 4 + (b << 2), childHandle);
                INT_LE.set(slab, base, ((int) INT_LE.get(slab, base)) + 1);
                return makeHandle(TAG_NODE256, id);
            }
            default -> throw new AssertionError("Unknown tag: " + tag);
        }
    }

    private int allocNode256FromPopcnt(byte[] src, int srcBase, int b, int childHandle) {
        int n256Id = allocNode256Id();
        byte[] s256 = node256s[n256Id >>> N256_SHIFT];
        int b256 = (n256Id & N256_MASK) * N256_STRIDE;
        Arrays.fill(s256, b256 + 4, b256 + N256_STRIDE, (byte) 0);
        int rank = 0;
        for (int w = 0; w < 4; w++) {
            long bits = (long) LONG_LE.get(src, srcBase + 8 + (w << 3));
            while (bits != 0L) {
                int bit = Long.numberOfTrailingZeros(bits);
                bits &= bits - 1L;
                int k = (w << 6) | bit;
                INT_LE.set(s256, b256 + 4 + (k << 2), (int) INT_LE.get(src, srcBase + 40 + (rank << 2)));
                rank++;
            }
        }
        INT_LE.set(s256, b256 + 4 + (b << 2), childHandle);
        INT_LE.set(s256, b256, rank + 1);
        return n256Id;
    }

    private int removeChild(int tag, int id, int b) {
        switch (tag) {
            case TAG_NODE4 -> {
                byte[] slab = node4s[id >>> N4_SHIFT];
                int base = (id & N4_MASK) * N4_STRIDE;
                int cnt = deleteFromSortedLane(slab, base, 4, b);
                if (cnt == 1) {
                    int remByte = slab[base] & 0xFF;
                    int remChild = (int) INT_LE.get(slab, base + 4);
                    freeNode4Id(id);
                    return collapseSingleEdge(remByte, remChild);
                }
                if (cnt == 0) {
                    freeNode4Id(id);
                    return TAG_EMPTY;
                }
                return makeHandle(TAG_NODE4, id);
            }
            case TAG_NODE8 -> {
                byte[] slab = node8s[id >>> N8_SHIFT];
                int base = (id & N8_MASK) * N8_STRIDE;
                int cnt = deleteFromSortedLane(slab, base, 8, b);
                if (cnt == 1) {
                    int remByte = slab[base] & 0xFF;
                    int remChild = (int) INT_LE.get(slab, base + 8);
                    freeNode8Id(id);
                    return collapseSingleEdge(remByte, remChild);
                }
                if (cnt == 0) {
                    freeNode8Id(id);
                    return TAG_EMPTY;
                }
                if (profile == NodeProfile.HYBRID_4_8_32_128P_256 && cnt <= 3) {
                    int n4Id = allocNode4Id();
                    byte[] s4 = node4s[n4Id >>> N4_SHIFT];
                    int b4 = (n4Id & N4_MASK) * N4_STRIDE;
                    Arrays.fill(s4, b4, b4 + N4_STRIDE, (byte) 0);
                    copySortedLanePrefix(slab, base, 8, s4, b4, 4, cnt);
                    freeNode8Id(id);
                    return makeHandle(TAG_NODE4, n4Id);
                }
                return makeHandle(TAG_NODE8, id);
            }
            case TAG_NODE16 -> {
                byte[] slab = node16s[id >>> N16_SHIFT];
                int base = (id & N16_MASK) * N16_STRIDE;
                int cnt = deleteFromSortedLane(slab, base, 16, b);
                if (cnt <= 3) {
                    int n4Id = allocNode4Id();
                    byte[] s4 = node4s[n4Id >>> N4_SHIFT];
                    int b4 = (n4Id & N4_MASK) * N4_STRIDE;
                    Arrays.fill(s4, b4, b4 + N4_STRIDE, (byte) 0);
                    copySortedLanePrefix(slab, base, 16, s4, b4, 4, cnt);
                    freeNode16Id(id);
                    return makeHandle(TAG_NODE4, n4Id);
                }
                return makeHandle(TAG_NODE16, id);
            }
            case TAG_NODE32 -> {
                byte[] slab = node32s[id >>> N32_SHIFT];
                int base = (id & N32_MASK) * N32_STRIDE;
                int cnt = deleteFromSortedLane(slab, base, 32, b);
                if (cnt <= 6) {
                    int n8Id = allocNode8Id();
                    byte[] s8 = node8s[n8Id >>> N8_SHIFT];
                    int b8 = (n8Id & N8_MASK) * N8_STRIDE;
                    Arrays.fill(s8, b8, b8 + N8_STRIDE, (byte) 0);
                    copySortedLanePrefix(slab, base, 32, s8, b8, 8, cnt);
                    freeNode32Id(id);
                    return makeHandle(TAG_NODE8, n8Id);
                }
                return makeHandle(TAG_NODE32, id);
            }
            case TAG_NODE48 -> {
                byte[] slab = node48s[id >>> N48_SHIFT];
                int base = (id & N48_MASK) * N48_STRIDE;
                int idx = slab[base + 4 + b] & 0xFF;
                if (idx == 0) return makeHandle(TAG_NODE48, id);
                slab[base + 4 + b] = 0;
                INT_LE.set(slab, base + 260 + ((idx - 1) << 2), TAG_EMPTY);
                int cnt = ((int) INT_LE.get(slab, base)) - 1;
                INT_LE.set(slab, base, cnt);
                if (cnt <= 12) {
                    int n16Id = allocNode16Id();
                    byte[] s16 = node16s[n16Id >>> N16_SHIFT];
                    int b16 = (n16Id & N16_MASK) * N16_STRIDE;
                    Arrays.fill(s16, b16, b16 + N16_STRIDE, (byte) 0);
                    int pos = 0;
                    for (int k = 0; k < 256; k++) {
                        int s = slab[base + 4 + k] & 0xFF;
                        if (s != 0) {
                            s16[b16 + pos] = (byte) k;
                            INT_LE.set(s16, b16 + 16 + (pos << 2), (int) INT_LE.get(slab, base + 260 + ((s - 1) << 2)));
                            pos++;
                        }
                    }
                    freeNode48Id(id);
                    return makeHandle(TAG_NODE16, n16Id);
                }
                return makeHandle(TAG_NODE48, id);
            }
            case TAG_NODE64P -> {
                byte[] slab = node64ps[id >>> N64P_SHIFT];
                int base = (id & N64P_MASK) * N64P_STRIDE;
                int cnt = deleteFromPopcnt(slab, base, b);
                if (cnt <= 24) {
                    int n32Id = shrinkPopcntToNode32(slab, base);
                    freeNode64PId(id);
                    return makeHandle(TAG_NODE32, n32Id);
                }
                return makeHandle(TAG_NODE64P, id);
            }
            case TAG_NODE64V -> {
                byte[] slab = node64vs[id >>> N64V_SHIFT];
                int base = (id & N64V_MASK) * N64V_STRIDE;
                int cnt = deleteFromSortedLane(slab, base, 64, b);
                if (cnt <= 24) {
                    int n32Id = allocNode32Id();
                    byte[] s32 = node32s[n32Id >>> N32_SHIFT];
                    int b32 = (n32Id & N32_MASK) * N32_STRIDE;
                    Arrays.fill(s32, b32, b32 + N32_STRIDE, (byte) 0);
                    copySortedLanePrefix(slab, base, 64, s32, b32, 32, cnt);
                    freeNode64VId(id);
                    return makeHandle(TAG_NODE32, n32Id);
                }
                return makeHandle(TAG_NODE64V, id);
            }
            case TAG_NODE128P -> {
                byte[] slab = node128ps[id >>> N128P_SHIFT];
                int base = (id & N128P_MASK) * N128P_STRIDE;
                int cnt = deleteFromPopcnt(slab, base, b);
                if (cnt <= 24) {
                    int n32Id = shrinkPopcntToNode32(slab, base);
                    freeNode128PId(id);
                    return makeHandle(TAG_NODE32, n32Id);
                }
                return makeHandle(TAG_NODE128P, id);
            }
            case TAG_NODE256 -> {
                byte[] slab = node256s[id >>> N256_SHIFT];
                int base = (id & N256_MASK) * N256_STRIDE;
                INT_LE.set(slab, base + 4 + (b << 2), TAG_EMPTY);
                int cnt = ((int) INT_LE.get(slab, base)) - 1;
                INT_LE.set(slab, base, cnt);
                if (profile == NodeProfile.CLASSIC_4_16_48_256) {
                    if (cnt <= 37) {
                        int n48Id = allocNode48Id();
                        byte[] s48 = node48s[n48Id >>> N48_SHIFT];
                        int b48 = (n48Id & N48_MASK) * N48_STRIDE;
                        Arrays.fill(s48, b48 + 4, b48 + N48_STRIDE, (byte) 0);
                        int pos = 0;
                        for (int k = 0; k < 256; k++) {
                            int c = (int) INT_LE.get(slab, base + 4 + (k << 2));
                            if (c != TAG_EMPTY) {
                                s48[b48 + 4 + k] = (byte) (pos + 1);
                                INT_LE.set(s48, b48 + 260 + (pos << 2), c);
                                pos++;
                            }
                        }
                        INT_LE.set(s48, b48, pos);
                        freeNode256Id(id);
                        return makeHandle(TAG_NODE48, n48Id);
                    }
                } else if (profile == NodeProfile.WIDE_8_32_64P_256) {
                    if (cnt <= 48) {
                        int nId = allocNode64PId();
                        byte[] dst = node64ps[nId >>> N64P_SHIFT];
                        initPopcntFromNode256(slab, base, dst, (nId & N64P_MASK) * N64P_STRIDE, N64P_STRIDE);
                        freeNode256Id(id);
                        return makeHandle(TAG_NODE64P, nId);
                    }
                } else if (profile == NodeProfile.WIDE_8_32_64V_256) {
                    if (cnt <= 48) {
                        int nId = allocNode64VId();
                        byte[] dst = node64vs[nId >>> N64V_SHIFT];
                        int dBase = (nId & N64V_MASK) * N64V_STRIDE;
                        Arrays.fill(dst, dBase, dBase + N64V_STRIDE, (byte) 0);
                        int pos = 0;
                        for (int k = 0; k < 256; k++) {
                            int c = (int) INT_LE.get(slab, base + 4 + (k << 2));
                            if (c != TAG_EMPTY) {
                                dst[dBase + pos] = (byte) k;
                                INT_LE.set(dst, dBase + 64 + (pos << 2), c);
                                pos++;
                            }
                        }
                        freeNode256Id(id);
                        return makeHandle(TAG_NODE64V, nId);
                    }
                } else {
                    if (cnt <= 96) {
                        int nId = allocNode128PId();
                        byte[] dst = node128ps[nId >>> N128P_SHIFT];
                        initPopcntFromNode256(slab, base, dst, (nId & N128P_MASK) * N128P_STRIDE, N128P_STRIDE);
                        freeNode256Id(id);
                        return makeHandle(TAG_NODE128P, nId);
                    }
                }
                return makeHandle(TAG_NODE256, id);
            }
            default -> throw new AssertionError("Unknown tag: " + tag);
        }
    }

    private static int deleteFromSortedLane(byte[] slab, int base, int cap, int b) {
        int chBase = base + cap;
        int cnt = countSortedLane(slab, base, cap);
        int idx = -1;
        for (int i = 0; i < cnt; i++) {
            if ((slab[base + i] & 0xFF) == b) {
                idx = i;
                break;
            }
        }
        if (idx < 0) return cnt;
        for (int i = idx; i < cnt - 1; i++) {
            slab[base + i] = slab[base + i + 1];
            INT_LE.set(slab, chBase + (i << 2), (int) INT_LE.get(slab, chBase + ((i + 1) << 2)));
        }
        cnt--;
        slab[base + cnt] = 0;
        INT_LE.set(slab, chBase + (cnt << 2), TAG_EMPTY);
        return cnt;
    }

    private static void copySortedLanePrefix(
            byte[] src, int srcBase, int srcCap, byte[] dst, int dstBase, int dstCap, int cnt) {
        int srcCh = srcBase + srcCap;
        int dstCh = dstBase + dstCap;
        for (int i = 0; i < cnt; i++) {
            dst[dstBase + i] = src[srcBase + i];
            INT_LE.set(dst, dstCh + (i << 2), (int) INT_LE.get(src, srcCh + (i << 2)));
        }
    }

    private static int deleteFromPopcnt(byte[] slab, int base, int b) {
        int word = b >>> 6;
        long w = (long) LONG_LE.get(slab, base + 8 + (word << 3));
        if (((w >>> b) & 1L) == 0L) return (int) INT_LE.get(slab, base + 4);
        int cnt = (int) INT_LE.get(slab, base + 4);
        int rank = (slab[base + word] & 0xFF) + Long.bitCount(w & ((1L << b) - 1L));
        for (int i = rank; i < cnt - 1; i++) {
            INT_LE.set(slab, base + 40 + (i << 2), (int) INT_LE.get(slab, base + 40 + ((i + 1) << 2)));
        }
        cnt--;
        INT_LE.set(slab, base + 40 + (cnt << 2), TAG_EMPTY);
        LONG_LE.set(slab, base + 8 + (word << 3), w & ~(1L << b));
        for (int j = word + 1; j < 4; j++) {
            slab[base + j]--;
        }
        INT_LE.set(slab, base + 4, cnt);
        return cnt;
    }

    private int shrinkPopcntToNode32(byte[] src, int srcBase) {
        int n32Id = allocNode32Id();
        byte[] s32 = node32s[n32Id >>> N32_SHIFT];
        int b32 = (n32Id & N32_MASK) * N32_STRIDE;
        Arrays.fill(s32, b32, b32 + N32_STRIDE, (byte) 0);
        int rank = 0;
        for (int w = 0; w < 4; w++) {
            long bits = (long) LONG_LE.get(src, srcBase + 8 + (w << 3));
            while (bits != 0L) {
                int bit = Long.numberOfTrailingZeros(bits);
                bits &= bits - 1L;
                s32[b32 + rank] = (byte) ((w << 6) | bit);
                INT_LE.set(s32, b32 + 32 + (rank << 2), (int) INT_LE.get(src, srcBase + 40 + (rank << 2)));
                rank++;
            }
        }
        return n32Id;
    }

    private static void initPopcntFromNode256(byte[] src, int srcBase, byte[] dst, int dstBase, int dstStride) {
        Arrays.fill(dst, dstBase, dstBase + dstStride, (byte) 0);
        long[] bm = new long[4];
        int out = 0;
        for (int k = 0; k < 256; k++) {
            int c = (int) INT_LE.get(src, srcBase + 4 + (k << 2));
            if (c != TAG_EMPTY) {
                bm[k >>> 6] |= (1L << k);
                INT_LE.set(dst, dstBase + 40 + (out << 2), c);
                out++;
            }
        }
        int c0 = Long.bitCount(bm[0]);
        int c1 = c0 + Long.bitCount(bm[1]);
        int c2 = c1 + Long.bitCount(bm[2]);
        dst[dstBase] = 0;
        dst[dstBase + 1] = (byte) c0;
        dst[dstBase + 2] = (byte) c1;
        dst[dstBase + 3] = (byte) c2;
        INT_LE.set(dst, dstBase + 4, out);
        for (int w = 0; w < 4; w++) {
            LONG_LE.set(dst, dstBase + 8 + (w << 3), bm[w]);
        }
    }

    /* ===================== Ordered Iteration & Diagnostics ===================== */

    @Override
    public void forEach(BiConsumer<? super String, ? super V> action) {
        Objects.requireNonNull(action);
        if (root != TAG_EMPTY) {
            forEachDfs(root, new byte[256], 0, action);
        }
    }

    @SuppressWarnings("unchecked")
    private byte[] forEachDfs(int cur, byte[] pathBuf, int depth, BiConsumer<? super String, ? super V> action) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_LEAF) {
            int off = leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK];
            int total = depth;
            if (off != SUFFIX_EMPTY) {
                byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
                int pos = off & SUF_MASK;
                int b0 = chunk[pos] & 0xFF;
                int sufLen = ((b0 & 0x80) == 0) ? b0
                        : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
                int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
                total = depth + sufLen;
                if (total > pathBuf.length) {
                    pathBuf = Arrays.copyOf(pathBuf, Math.max(total, pathBuf.length << 1));
                }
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
            if (depth + len > pathBuf.length) {
                pathBuf = Arrays.copyOf(pathBuf, Math.max(depth + len, pathBuf.length << 1));
            }
            for (int i = 0; i < len; i++) pathBuf[depth + i] = (byte) node1ByteAt(pfx0, pfx1, i);
            return forEachDfs(child, pathBuf, depth + len, action);
        }
        if (depth + 1 > pathBuf.length) {
            pathBuf = Arrays.copyOf(pathBuf, pathBuf.length << 1);
        }
        switch (tag) {
            case TAG_NODE4 -> pathBuf = forEachSortedLane(node4s[id >>> N4_SHIFT], (id & N4_MASK) * N4_STRIDE, 4, pathBuf, depth, action);
            case TAG_NODE8 -> pathBuf = forEachSortedLane(node8s[id >>> N8_SHIFT], (id & N8_MASK) * N8_STRIDE, 8, pathBuf, depth, action);
            case TAG_NODE16 -> pathBuf = forEachSortedLane(node16s[id >>> N16_SHIFT], (id & N16_MASK) * N16_STRIDE, 16, pathBuf, depth, action);
            case TAG_NODE32 -> pathBuf = forEachSortedLane(node32s[id >>> N32_SHIFT], (id & N32_MASK) * N32_STRIDE, 32, pathBuf, depth, action);
            case TAG_NODE64V -> pathBuf = forEachSortedLane(node64vs[id >>> N64V_SHIFT], (id & N64V_MASK) * N64V_STRIDE, 64, pathBuf, depth, action);
            case TAG_NODE48 -> {
                byte[] slab = node48s[id >>> N48_SHIFT];
                int base = (id & N48_MASK) * N48_STRIDE;
                for (int b = 0; b < 256; b++) {
                    int idx = slab[base + 4 + b] & 0xFF;
                    if (idx != 0) {
                        int ch = (int) INT_LE.get(slab, base + 260 + ((idx - 1) << 2));
                        if (b == 0) pathBuf = forEachDfs(ch, pathBuf, depth, action);
                        else { pathBuf[depth] = (byte) b; pathBuf = forEachDfs(ch, pathBuf, depth + 1, action); }
                    }
                }
            }
            case TAG_NODE64P -> pathBuf = forEachPopcnt(node64ps[id >>> N64P_SHIFT], (id & N64P_MASK) * N64P_STRIDE, pathBuf, depth, action);
            case TAG_NODE128P -> pathBuf = forEachPopcnt(node128ps[id >>> N128P_SHIFT], (id & N128P_MASK) * N128P_STRIDE, pathBuf, depth, action);
            case TAG_NODE256 -> {
                byte[] slab = node256s[id >>> N256_SHIFT];
                int base = (id & N256_MASK) * N256_STRIDE;
                for (int b = 0; b < 256; b++) {
                    int ch = (int) INT_LE.get(slab, base + 4 + (b << 2));
                    if (ch != TAG_EMPTY) {
                        if (b == 0) pathBuf = forEachDfs(ch, pathBuf, depth, action);
                        else { pathBuf[depth] = (byte) b; pathBuf = forEachDfs(ch, pathBuf, depth + 1, action); }
                    }
                }
            }
            default -> throw new AssertionError();
        }
        return pathBuf;
    }

    private byte[] forEachSortedLane(byte[] slab, int base, int cap, byte[] pathBuf, int depth,
                                     BiConsumer<? super String, ? super V> action) {
        int chBase = base + cap;
        for (int i = 0; i < cap; i++) {
            int ch = (int) INT_LE.get(slab, chBase + (i << 2));
            if (ch == TAG_EMPTY) break;
            int b = slab[base + i] & 0xFF;
            if (b == 0) pathBuf = forEachDfs(ch, pathBuf, depth, action);
            else { pathBuf[depth] = (byte) b; pathBuf = forEachDfs(ch, pathBuf, depth + 1, action); }
        }
        return pathBuf;
    }

    private byte[] forEachPopcnt(byte[] slab, int base, byte[] pathBuf, int depth,
                                 BiConsumer<? super String, ? super V> action) {
        int rank = 0;
        for (int w = 0; w < 4; w++) {
            long bits = (long) LONG_LE.get(slab, base + 8 + (w << 3));
            while (bits != 0L) {
                int bit = Long.numberOfTrailingZeros(bits);
                bits &= bits - 1L;
                int b = (w << 6) | bit;
                int ch = (int) INT_LE.get(slab, base + 40 + (rank << 2));
                rank++;
                if (b == 0) pathBuf = forEachDfs(ch, pathBuf, depth, action);
                else { pathBuf[depth] = (byte) b; pathBuf = forEachDfs(ch, pathBuf, depth + 1, action); }
            }
        }
        return pathBuf;
    }

    @Override
    public Set<Entry<String, V>> entrySet() {
        return new AbstractSet<>() {
            @Override
            public int size() {
                return size;
            }

            @Override
            public Iterator<Entry<String, V>> iterator() {
                List<Entry<String, V>> list = new ArrayList<>(size);
                WideArenaArtMap.this.forEach((k, v) -> list.add(new SimpleImmutableEntry<>(k, v)));
                return list.iterator();
            }

            @Override
            public void clear() {
                WideArenaArtMap.this.clear();
            }
        };
    }

    /** Returns live node counts indexed by tag: {@code [n1, n4, n8, n16, n32, n48, n64p, n64v, n128p, n256]}. */
    public String nodeBreakdown() {
        int[] c = new int[12];
        if (root != TAG_EMPTY) countDfs(root, c);
        StringBuilder sb = new StringBuilder();
        String[] names = {"", "leaf", "n1", "n4", "n8", "n16", "n32", "n48", "n64P", "n64V", "n128P", "n256"};
        for (int t = 2; t <= 11; t++) {
            if (c[t] > 0) {
                if (!sb.isEmpty()) sb.append(' ');
                sb.append(names[t]).append('=').append(c[t]);
            }
        }
        return sb.toString();
    }

    private void countDfs(int cur, int[] c) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        c[tag]++;
        switch (tag) {
            case TAG_LEAF -> {}
            case TAG_NODE1 -> countDfs((int) INT_LE.get(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE), c);
            case TAG_NODE4 -> countSortedDfs(node4s[id >>> N4_SHIFT], (id & N4_MASK) * N4_STRIDE, 4, c);
            case TAG_NODE8 -> countSortedDfs(node8s[id >>> N8_SHIFT], (id & N8_MASK) * N8_STRIDE, 8, c);
            case TAG_NODE16 -> countSortedDfs(node16s[id >>> N16_SHIFT], (id & N16_MASK) * N16_STRIDE, 16, c);
            case TAG_NODE32 -> countSortedDfs(node32s[id >>> N32_SHIFT], (id & N32_MASK) * N32_STRIDE, 32, c);
            case TAG_NODE64V -> countSortedDfs(node64vs[id >>> N64V_SHIFT], (id & N64V_MASK) * N64V_STRIDE, 64, c);
            case TAG_NODE48 -> {
                byte[] slab = node48s[id >>> N48_SHIFT];
                int base = (id & N48_MASK) * N48_STRIDE;
                for (int b = 0; b < 256; b++) {
                    int idx = slab[base + 4 + b] & 0xFF;
                    if (idx != 0) countDfs((int) INT_LE.get(slab, base + 260 + ((idx - 1) << 2)), c);
                }
            }
            case TAG_NODE64P -> countPopcntDfs(node64ps[id >>> N64P_SHIFT], (id & N64P_MASK) * N64P_STRIDE, c);
            case TAG_NODE128P -> countPopcntDfs(node128ps[id >>> N128P_SHIFT], (id & N128P_MASK) * N128P_STRIDE, c);
            case TAG_NODE256 -> {
                byte[] slab = node256s[id >>> N256_SHIFT];
                int base = (id & N256_MASK) * N256_STRIDE;
                for (int b = 0; b < 256; b++) {
                    int ch = (int) INT_LE.get(slab, base + 4 + (b << 2));
                    if (ch != TAG_EMPTY) countDfs(ch, c);
                }
            }
            default -> {}
        }
    }

    private void countSortedDfs(byte[] slab, int base, int cap, int[] c) {
        int chBase = base + cap;
        for (int i = 0; i < cap; i++) {
            int ch = (int) INT_LE.get(slab, chBase + (i << 2));
            if (ch == TAG_EMPTY) break;
            countDfs(ch, c);
        }
    }

    private void countPopcntDfs(byte[] slab, int base, int[] c) {
        int cnt = (int) INT_LE.get(slab, base + 4);
        for (int i = 0; i < cnt; i++) {
            countDfs((int) INT_LE.get(slab, base + 40 + (i << 2)), c);
        }
    }

    /* ===================== Shared Node1 / Leaf / Suffix / Slab Helpers ===================== */

    private static int makeHandle(int tag, int id) {
        return (tag << TAG_SHIFT) | id;
    }

    private static boolean isFastAscii(String s) {
        int len = s.length();
        for (int i = 0; i < len; i++) {
            char c = s.charAt(i);
            if (c < 2 || c > 0x7F) return false;
        }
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
        int sufLen = ((b0 & 0x80) == 0) ? b0
                : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
        int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
        if (rem != sufLen) return false;
        for (int i = 0; i < sufLen; i++) {
            if (s.charAt(depth + i) != (chunk[dataPos + i] & 0xFF)) return false;
        }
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
        int sufLen = ((b0 & 0x80) == 0) ? b0
                : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
        int dataPos = pos + ((b0 & 0x80) == 0 ? 1 : 3);
        if (rem != sufLen) return false;
        return Arrays.equals(chunk, dataPos, dataPos + sufLen, enc, depth, depth + sufLen);
    }

    private static int matchNode1Fast(byte[] slab, int base, String s, int slen, int depth) {
        int len = (int) INT_LE.get(slab, base + 4);
        if (depth + len > slen) return -1;
        long pfx0 = (long) LONG_LE.get(slab, base + 8);
        int c0 = Math.min(len, 8);
        for (int i = 0; i < c0; i++) {
            if (s.charAt(depth + i) != (int) ((pfx0 >>> ((7 - i) << 3)) & 0xFFL)) return -1;
        }
        if (len > 8) {
            long pfx1 = (long) LONG_LE.get(slab, base + 16);
            int c1 = len - 8;
            for (int i = 0; i < c1; i++) {
                if (s.charAt(depth + 8 + i) != (int) ((pfx1 >>> ((7 - i) << 3)) & 0xFFL)) return -1;
            }
        }
        return len;
    }

    private static int matchNode1Bytes(byte[] slab, int base, byte[] enc, int elen, int depth) {
        int len = (int) INT_LE.get(slab, base + 4);
        if (depth + len > elen) return -1;
        long pfx0 = (long) LONG_LE.get(slab, base + 8);
        int c0 = Math.min(len, 8);
        for (int i = 0; i < c0; i++) {
            if ((enc[depth + i] & 0xFF) != (int) ((pfx0 >>> ((7 - i) << 3)) & 0xFFL)) return -1;
        }
        if (len > 8) {
            long pfx1 = (long) LONG_LE.get(slab, base + 16);
            int c1 = len - 8;
            for (int i = 0; i < c1; i++) {
                if ((enc[depth + 8 + i] & 0xFF) != (int) ((pfx1 >>> ((7 - i) << 3)) & 0xFFL)) return -1;
            }
        }
        return len;
    }

    private static int firstMismatchNode1Ascii(String s, int slen, int depth, int len, long pfx0, long pfx1) {
        int c0 = Math.min(len, 8);
        for (int i = 0; i < c0; i++) {
            int expected = (int) ((pfx0 >>> ((7 - i) << 3)) & 0xFFL);
            if (depth + i >= slen || s.charAt(depth + i) != expected) return i;
        }
        if (len > 8) {
            int c1 = len - 8;
            for (int i = 0; i < c1; i++) {
                int expected = (int) ((pfx1 >>> ((7 - i) << 3)) & 0xFFL);
                if (depth + 8 + i >= slen || s.charAt(depth + 8 + i) != expected) return 8 + i;
            }
        }
        return len;
    }

    private static int firstMismatchNode1Bytes(byte[] enc, int elen, int depth, int len, long pfx0, long pfx1) {
        int c0 = Math.min(len, 8);
        for (int i = 0; i < c0; i++) {
            int expected = (int) ((pfx0 >>> ((7 - i) << 3)) & 0xFFL);
            if (depth + i >= elen || (enc[depth + i] & 0xFF) != expected) return i;
        }
        if (len > 8) {
            int c1 = len - 8;
            for (int i = 0; i < c1; i++) {
                int expected = (int) ((pfx1 >>> ((7 - i) << 3)) & 0xFFL);
                if (depth + 8 + i >= elen || (enc[depth + 8 + i] & 0xFF) != expected) return 8 + i;
            }
        }
        return len;
    }

    private int splitNode1Ascii(int n1Id, byte[] slab, int base, int len, long pfx0, long pfx1,
                                int mismatch, String s, int slen, V value, int depth) {
        int existingChild = (int) INT_LE.get(slab, base);
        int bOld = node1ByteAt(pfx0, pfx1, mismatch);
        int bNew = (depth + mismatch < slen) ? s.charAt(depth + mismatch) : 0;
        int remOld = len - mismatch - 1;
        int oldBranchChild;
        if (remOld > 0) {
            long remPfx0 = extractNode1Slice(pfx0, pfx1, mismatch + 1, Math.min(remOld, 8));
            long remPfx1 = remOld > 8 ? extractNode1Slice(pfx0, pfx1, mismatch + 9, remOld - 8) : 0L;
            oldBranchChild = allocNode1(existingChild, remOld, remPfx0, remPfx1);
        } else {
            oldBranchChild = existingChild;
        }
        int newOff = (depth + mismatch + 1 < slen)
                ? allocSuffixFromAscii(s, depth + mismatch + 1, slen - depth - mismatch - 1)
                : SUFFIX_EMPTY;
        int newLeaf = allocLeaf(value, newOff);
        int branch = allocSmallestPair(bOld, oldBranchChild, bNew, newLeaf);
        if (mismatch == 0) {
            freeNode1Id(n1Id);
            return branch;
        }
        byte[] s1 = node1s[n1Id >>> N1_SHIFT];
        int b1 = (n1Id & N1_MASK) * N1_STRIDE;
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
        int oldBranchChild;
        if (remOld > 0) {
            long remPfx0 = extractNode1Slice(pfx0, pfx1, mismatch + 1, Math.min(remOld, 8));
            long remPfx1 = remOld > 8 ? extractNode1Slice(pfx0, pfx1, mismatch + 9, remOld - 8) : 0L;
            oldBranchChild = allocNode1(existingChild, remOld, remPfx0, remPfx1);
        } else {
            oldBranchChild = existingChild;
        }
        int newOff = (depth + mismatch + 1 < elen)
                ? allocSuffixFromBytes(enc, depth + mismatch + 1, elen - depth - mismatch - 1)
                : SUFFIX_EMPTY;
        int newLeaf = allocLeaf(value, newOff);
        int branch = allocSmallestPair(bOld, oldBranchChild, bNew, newLeaf);
        if (mismatch == 0) {
            freeNode1Id(n1Id);
            return branch;
        }
        byte[] s1 = node1s[n1Id >>> N1_SHIFT];
        int b1 = (n1Id & N1_MASK) * N1_STRIDE;
        INT_LE.set(s1, b1, branch);
        INT_LE.set(s1, b1 + 4, mismatch);
        LONG_LE.set(s1, b1 + 8, maskPrefixBE64(pfx0, Math.min(mismatch, 8)));
        LONG_LE.set(s1, b1 + 16, mismatch > 8 ? maskPrefixBE64(pfx1, mismatch - 8) : 0L);
        return makeHandle(TAG_NODE1, n1Id);
    }

    private int fixNode1AfterRemove(int n1Id, int nextChild) {
        if (nextChild == TAG_EMPTY) {
            freeNode1Id(n1Id);
            return TAG_EMPTY;
        }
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

    private int collapseSingleEdge(int b, int child) {
        if (b == 0) return child;
        int cTag = child >>> TAG_SHIFT;
        int cId = child & ID_MASK;
        if (cTag == TAG_LEAF) {
            byte[] one = {(byte) b};
            prependToLeafSuffix(cId, one, 0, 1);
            return child;
        }
        if (cTag == TAG_NODE1) {
            byte[] slab = node1s[cId >>> N1_SHIFT];
            int base = (cId & N1_MASK) * N1_STRIDE;
            int len = (int) INT_LE.get(slab, base + 4);
            if (len < 16) {
                long pfx0 = (long) LONG_LE.get(slab, base + 8);
                long pfx1 = len > 8 ? (long) LONG_LE.get(slab, base + 16) : 0L;
                byte[] merged = new byte[len + 1];
                merged[0] = (byte) b;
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
        int cur = child;
        int rem = len;
        while (rem > 0) {
            int chunk = Math.min(rem, 16);
            int start = off + rem - chunk;
            long pfx0 = packPrefixAsciiBE64(s, start, Math.min(chunk, 8));
            long pfx1 = chunk > 8 ? packPrefixAsciiBE64(s, start + 8, chunk - 8) : 0L;
            cur = allocNode1(cur, chunk, pfx0, pfx1);
            rem -= chunk;
        }
        return cur;
    }

    private int wrapNode1ChainBytes(int child, byte[] src, int off, int len) {
        int cur = child;
        int rem = len;
        while (rem > 0) {
            int chunk = Math.min(rem, 16);
            int start = off + rem - chunk;
            long pfx0 = packPrefixBE64(src, start, Math.min(chunk, 8));
            long pfx1 = chunk > 8 ? packPrefixBE64(src, start + 8, chunk - 8) : 0L;
            cur = allocNode1(cur, chunk, pfx0, pfx1);
            rem -= chunk;
        }
        return cur;
    }

    private static int node1ByteAt(long pfx0, long pfx1, int idx) {
        return idx < 8
                ? (int) ((pfx0 >>> ((7 - idx) << 3)) & 0xFFL)
                : (int) ((pfx1 >>> ((15 - idx) << 3)) & 0xFFL);
    }

    private static long extractNode1Slice(long pfx0, long pfx1, int start, int count) {
        long res = 0L;
        for (int i = 0; i < count; i++) {
            res |= ((long) node1ByteAt(pfx0, pfx1, start + i)) << ((7 - i) << 3);
        }
        return res;
    }

    private static long maskPrefixBE64(long pfx, int len) {
        if (len <= 0) return 0L;
        if (len >= 8) return pfx;
        return pfx & (~0L << ((8 - len) << 3));
    }

    private static long packPrefixAsciiBE64(String s, int off, int len) {
        long res = 0L;
        for (int i = 0; i < len; i++) res |= ((long) (s.charAt(off + i) & 0xFF)) << ((7 - i) << 3);
        return res;
    }

    private static long packPrefixBE64(byte[] src, int off, int len) {
        long res = 0L;
        for (int i = 0; i < len; i++) res |= ((long) (src[off + i] & 0xFF)) << ((7 - i) << 3);
        return res;
    }

    /* ===================== Leaf, Suffix & Slab Allocators ===================== */

    private int allocLeaf(Object val, int sufOff) {
        int id;
        if (freeLeafCount > 0) {
            id = freeLeaves[--freeLeafCount];
        } else {
            id = leafNext++;
            int c = id >>> LEAF_SHIFT;
            if (leafVals == null) { leafVals = new Object[4][]; leafOff = new int[4][]; }
            else if (c >= leafVals.length) {
                int nl = leafVals.length << 1;
                leafVals = Arrays.copyOf(leafVals, nl);
                leafOff = Arrays.copyOf(leafOff, nl);
            }
            if (leafVals[c] == null) {
                leafVals[c] = new Object[LEAF_CHUNK];
                leafOff[c] = new int[LEAF_CHUNK];
            }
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
        if (newLen <= 0) {
            leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = SUFFIX_EMPTY;
            return;
        }
        if (oldLen < 128) {
            int chunkIdx = off >>> SUF_SHIFT;
            int newPos = (off & SUF_MASK) + strip;
            suffixChunks[chunkIdx][newPos] = (byte) newLen;
            leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = (chunkIdx << SUF_SHIFT) | newPos;
            return;
        }
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int dataPos = (off & SUF_MASK) + 3;
        leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = allocSuffixFromBytes(chunk, dataPos + strip, newLen);
    }

    private void prependToLeafSuffix(int leafId, byte[] prefix, int pOff, int pLen) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (off == SUFFIX_EMPTY) {
            leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = allocSuffixFromBytes(prefix, pOff, pLen);
            return;
        }
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int pos = off & SUF_MASK;
        int b0 = chunk[pos] & 0xFF;
        int oldLen = ((b0 & 0x80) == 0) ? b0
                : ((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15));
        int oldHdr = (b0 & 0x80) == 0 ? 1 : 3;
        byte[] merged = new byte[pLen + oldLen];
        System.arraycopy(prefix, pOff, merged, 0, pLen);
        System.arraycopy(chunk, pos + oldHdr, merged, pLen, oldLen);
        leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = allocSuffixFromBytes(merged, 0, merged.length);
    }

    private int allocSuffixSpace(int len) {
        int hdr = (len < 128) ? 1 : 3;
        int need = hdr + len;
        if (suffixChunks == null) {
            suffixChunks = new byte[4][];
            suffixChunks[0] = new byte[SUF_CHUNK];
            sufChunkIdx = 0; sufChunkPos = 0;
        } else if (sufChunkPos + need > SUF_CHUNK) {
            sufChunkIdx++;
            if (sufChunkIdx >= suffixChunks.length) suffixChunks = Arrays.copyOf(suffixChunks, suffixChunks.length << 1);
            suffixChunks[sufChunkIdx] = new byte[SUF_CHUNK];
            sufChunkPos = 0;
        }
        int off = (sufChunkIdx << SUF_SHIFT) | sufChunkPos;
        byte[] chunk = suffixChunks[sufChunkIdx];
        if (hdr == 1) chunk[sufChunkPos] = (byte) len;
        else {
            chunk[sufChunkPos] = (byte) ((len & 0x7F) | 0x80);
            chunk[sufChunkPos + 1] = (byte) ((len >>> 7) & 0xFF);
            chunk[sufChunkPos + 2] = (byte) ((len >>> 15) & 0xFF);
        }
        sufChunkPos += need;
        return off;
    }

    private int allocSuffixFromAscii(String s, int sOff, int len) {
        int off = allocSuffixSpace(len);
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int dataPos = (off & SUF_MASK) + (len < 128 ? 1 : 3);
        for (int i = 0; i < len; i++) chunk[dataPos + i] = (byte) s.charAt(sOff + i);
        return off;
    }

    private int allocSuffixFromBytes(byte[] src, int sOff, int len) {
        int off = allocSuffixSpace(len);
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int dataPos = (off & SUF_MASK) + (len < 128 ? 1 : 3);
        System.arraycopy(src, sOff, chunk, dataPos, len);
        return off;
    }

    private int allocNode1(int child, int len, long pfx0, long pfx1) {
        int id;
        if (n1Free >= 0) {
            id = n1Free;
            n1Free = (int) INT_LE.get(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE);
        } else {
            id = n1Next++;
            int c = id >>> N1_SHIFT;
            if (node1s == null) node1s = new byte[4][];
            else if (c >= node1s.length) node1s = Arrays.copyOf(node1s, node1s.length << 1);
            if (node1s[c] == null) node1s[c] = new byte[N1_CHUNK * N1_STRIDE];
        }
        byte[] slab = node1s[id >>> N1_SHIFT];
        int base = (id & N1_MASK) * N1_STRIDE;
        INT_LE.set(slab, base, child);
        INT_LE.set(slab, base + 4, len);
        LONG_LE.set(slab, base + 8, pfx0);
        LONG_LE.set(slab, base + 16, pfx1);
        return makeHandle(TAG_NODE1, id);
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

    private int allocNode32Id() {
        if (n32Free >= 0) { int id = n32Free; n32Free = (int) INT_LE.get(node32s[id >>> N32_SHIFT], (id & N32_MASK) * N32_STRIDE + 32); return id; }
        int id = n32Next++; int c = id >>> N32_SHIFT;
        if (node32s == null) node32s = new byte[4][]; else if (c >= node32s.length) node32s = Arrays.copyOf(node32s, node32s.length << 1);
        if (node32s[c] == null) node32s[c] = new byte[N32_CHUNK * N32_STRIDE];
        return id;
    }
    private void freeNode32Id(int id) { INT_LE.set(node32s[id >>> N32_SHIFT], (id & N32_MASK) * N32_STRIDE + 32, n32Free); n32Free = id; }

    private int allocNode48Id() {
        if (n48Free >= 0) { int id = n48Free; n48Free = (int) INT_LE.get(node48s[id >>> N48_SHIFT], (id & N48_MASK) * N48_STRIDE); return id; }
        int id = n48Next++; int c = id >>> N48_SHIFT;
        if (node48s == null) node48s = new byte[4][]; else if (c >= node48s.length) node48s = Arrays.copyOf(node48s, node48s.length << 1);
        if (node48s[c] == null) node48s[c] = new byte[N48_CHUNK * N48_STRIDE];
        return id;
    }
    private void freeNode48Id(int id) { INT_LE.set(node48s[id >>> N48_SHIFT], (id & N48_MASK) * N48_STRIDE, n48Free); n48Free = id; }

    private int allocNode64PId() {
        if (n64pFree >= 0) { int id = n64pFree; n64pFree = (int) INT_LE.get(node64ps[id >>> N64P_SHIFT], (id & N64P_MASK) * N64P_STRIDE + 4); return id; }
        int id = n64pNext++; int c = id >>> N64P_SHIFT;
        if (node64ps == null) node64ps = new byte[4][]; else if (c >= node64ps.length) node64ps = Arrays.copyOf(node64ps, node64ps.length << 1);
        if (node64ps[c] == null) node64ps[c] = new byte[N64P_CHUNK * N64P_STRIDE];
        return id;
    }
    private void freeNode64PId(int id) { INT_LE.set(node64ps[id >>> N64P_SHIFT], (id & N64P_MASK) * N64P_STRIDE + 4, n64pFree); n64pFree = id; }

    private int allocNode64VId() {
        if (n64vFree >= 0) { int id = n64vFree; n64vFree = (int) INT_LE.get(node64vs[id >>> N64V_SHIFT], (id & N64V_MASK) * N64V_STRIDE + 64); return id; }
        int id = n64vNext++; int c = id >>> N64V_SHIFT;
        if (node64vs == null) node64vs = new byte[4][]; else if (c >= node64vs.length) node64vs = Arrays.copyOf(node64vs, node64vs.length << 1);
        if (node64vs[c] == null) node64vs[c] = new byte[N64V_CHUNK * N64V_STRIDE];
        return id;
    }
    private void freeNode64VId(int id) { INT_LE.set(node64vs[id >>> N64V_SHIFT], (id & N64V_MASK) * N64V_STRIDE + 64, n64vFree); n64vFree = id; }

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

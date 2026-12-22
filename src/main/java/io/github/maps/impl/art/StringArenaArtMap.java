package io.github.maps.impl.art;

import io.github.maps.impl.csr.SwissCsrStringMap;
import io.github.maps.impl.hope.HopeEncoder;
import io.github.maps.impl.hope.HopeImmutableArtMap;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.util.AbstractMap;
import java.util.AbstractSet;
import java.util.Arrays;
import java.util.Iterator;
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.Set;
import java.util.function.BiConsumer;

/**
 * Key-absorbing Arena-packed Adaptive Radix Tree ({@code StringArenaArtMap<V>}) that eliminates
 * {@code String} key objects completely from the heap.
 *
 * <p>Unlike generic {@code Map<K, V>} implementations (which retain every {@code String} object and
 * its backing {@code byte[]}), {@code StringArenaArtMap} absorbs shared prefixes into exact
 * {@code Node1} / branching edges inside GC-invisible {@code byte[][]} slabs and stores only the
 * unshared leaf tail suffix bytes inside a compact chunked {@code byte[][] suffixArena}:
 * <ul>
 *   <li><b>Zero retained {@code String} objects</b>: {@code leafVals} stores only the 4 B value ref
 *       and {@code leafOff} stores a 4 B offset into {@code suffixArena} (eliminating 64–170+ B per
 *       key object + 2 GC-traced objects per entry).</li>
 *   <li><b>Zero-allocation fast-ASCII path</b>: Printable ASCII strings ({@code c in [0x02..0x7F]})
 *       are probed directly via {@code String.charAt}, comparing only the unshared leaf suffix at
 *       the leaf (never re-scanning shared prefixes!).</li>
 *   <li><b>Lossless general Unicode / NUL support</b>: Automatically transitions to escaped UTF-8
 *       ({@code 0x00 -> 0x01 0x01}, {@code 0x01 -> 0x01 0x02}, terminated by {@code 0x00}) with
 *       zero migration of existing fast-ASCII entries.</li>
 *   <li><b>128-bit SIMD {@code Node16}</b>: Uses {@link VectorNode16Helper} ({@code ByteVector.SPECIES_128})
 *       when {@code jdk.incubator.vector} is present, with automatic zero-flag fallback to branchless
 *       16-bit SWAR movemask.</li>
 * </ul>
 */
public final class StringArenaArtMap<V> extends AbstractMap<String, V> {

    private static final VarHandle INT_LE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private static final int TAG_SHIFT = 29;
    private static final int ID_MASK = (1 << TAG_SHIFT) - 1;

    private static final int TAG_EMPTY = 0;
    private static final int TAG_LEAF = 1;
    private static final int TAG_NODE1 = 2;
    private static final int TAG_NODE4 = 3;
    private static final int TAG_NODE16 = 4;
    private static final int TAG_NODE48 = 5;
    private static final int TAG_NODE256 = 6;

    // Chunk geometries
    private static final int LEAF_SHIFT = 11; // 2048 entries / chunk
    private static final int LEAF_CHUNK = 1 << LEAF_SHIFT;
    private static final int LEAF_MASK = LEAF_CHUNK - 1;

    private static final int SUF_SHIFT = 16; // 64 KiB / suffix chunk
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

    private static final int N16_STRIDE = 80;
    private static final int N16_SHIFT = 8;
    private static final int N16_CHUNK = 1 << N16_SHIFT;
    private static final int N16_MASK = N16_CHUNK - 1;

    private static final int N48_STRIDE = 456;
    private static final int N48_SHIFT = 6;
    private static final int N48_CHUNK = 1 << N48_SHIFT;
    private static final int N48_MASK = N48_CHUNK - 1;

    private static final int N256_STRIDE = 1028;
    private static final int N256_SHIFT = 5;
    private static final int N256_CHUNK = 1 << N256_SHIFT;
    private static final int N256_MASK = N256_CHUNK - 1;

    private static final int SHRINK_16_TO_4 = 3;
    private static final int SHRINK_48_TO_16 = 12;
    private static final int SHRINK_256_TO_48 = 37;

    private int root;
    private int size;
    private boolean allFastAscii = true;

    // Leaf arenas: 4 B value ref + 4 B suffixArena offset (NO String key reference!)
    private Object[][] leafVals;
    private int[][] leafOff;
    private int leafNext;
    private int[] freeLeaves;
    private int freeLeafCount;

    // Compact chunked suffix arena: [1 B or 3 B len][suffix bytes...]
    private byte[][] suffixChunks;
    private int sufChunkIdx;
    private int sufChunkPos;
    private long liveSuffixBytes;
    private long deadSuffixBytes;

    // Typed byte[][] node arenas with intrusive free lists
    private byte[][] node1s;
    private int n1Next;
    private int n1Free = -1;

    private byte[][] node4s;
    private int n4Next;
    private int n4Free = -1;

    private byte[][] node16s;
    private int n16Next;
    private int n16Free = -1;

    private byte[][] node48s;
    private int n48Next;
    private int n48Free = -1;

    private byte[][] node256s;
    private int n256Next;
    private int n256Free = -1;

    // Mutation scratch
    private Object oldValue;
    private boolean found;

    public StringArenaArtMap() {
    }

    public static <V> StringArenaArtMap<V> fromArrays(String[] keys, V[] values) {
        if (keys.length != values.length) {
            throw new IllegalArgumentException("keys and values length mismatch");
        }
        StringArenaArtMap<V> map = new StringArenaArtMap<>();
        for (int i = 0; i < keys.length; i++) {
            map.put(keys[i], values[i]);
        }
        return map;
    }

    @SuppressWarnings("unchecked")
    public static <V> StringArenaArtMap<V> fromObjectArrays(Object[] keys, Object[] values) {
        if (keys.length != values.length) {
            throw new IllegalArgumentException("keys and values length mismatch");
        }
        StringArenaArtMap<V> map = new StringArenaArtMap<>();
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
        if (leafId < 0) {
            return null;
        }
        return (V) leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
    }

    @Override
    public boolean containsKey(Object key) {
        return findLeafId(key) >= 0;
    }

    /* ===================== Hot-Path Lookup (0 B/op, C2-Inlined) ===================== */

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
                if (len < 0) {
                    return -1;
                }
                depth += len;
                cur = (int) INT_LE.get(slab, base);
            } else {
                int b;
                if (depth < slen) {
                    char ch = s.charAt(depth);
                    if (ch < 2 || ch > 0x7F) {
                        return -1;
                    }
                    b = ch;
                } else if (depth == slen) {
                    b = 0;
                } else {
                    return -1;
                }
                cur = findChild(tag, id, b);
                if (cur == TAG_EMPTY) {
                    return -1;
                }
                depth++;
            }
        }
    }

    private boolean matchLeafFast(int leafId, String s, int slen, int depth) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (depth > slen) {
            return off == SUFFIX_EMPTY;
        }
        int rem = slen - depth;
        if (off == SUFFIX_EMPTY) {
            return rem == 0;
        }
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int pos = off & SUF_MASK;
        int b0 = chunk[pos] & 0xFF;
        int sufLen;
        int dataPos;
        if ((b0 & 0x80) == 0) {
            sufLen = b0;
            dataPos = pos + 1;
        } else {
            sufLen = (b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15);
            dataPos = pos + 3;
        }
        if (rem != sufLen) {
            return false;
        }
        for (int i = 0; i < sufLen; i++) {
            if (s.charAt(depth + i) != (chunk[dataPos + i] & 0xFF)) {
                return false;
            }
        }
        return true;
    }

    private static int matchNode1Fast(byte[] slab, int base, String s, int slen, int depth) {
        int len = (int) INT_LE.get(slab, base + 4);
        if (depth + len > slen) {
            return -1;
        }
        long pfx0 = (long) LONG_LE.get(slab, base + 8);
        int c0 = Math.min(len, 8);
        for (int i = 0; i < c0; i++) {
            int expected = (int) ((pfx0 >>> ((7 - i) << 3)) & 0xFFL);
            if (s.charAt(depth + i) != expected) {
                return -1;
            }
        }
        if (len > 8) {
            long pfx1 = (long) LONG_LE.get(slab, base + 16);
            int c1 = len - 8;
            for (int i = 0; i < c1; i++) {
                int expected = (int) ((pfx1 >>> ((7 - i) << 3)) & 0xFFL);
                if (s.charAt(depth + 8 + i) != expected) {
                    return -1;
                }
            }
        }
        return len;
    }

    private int findLeafIdSlow(int cur, String s) {
        byte[] enc = encodeKey(s);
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
                int len = (int) INT_LE.get(slab, base + 4);
                if (depth + len > elen) {
                    return -1;
                }
                long pfx0 = (long) LONG_LE.get(slab, base + 8);
                int c0 = Math.min(len, 8);
                for (int i = 0; i < c0; i++) {
                    if ((enc[depth + i] & 0xFF) != ((int) ((pfx0 >>> ((7 - i) << 3)) & 0xFFL))) {
                        return -1;
                    }
                }
                if (len > 8) {
                    long pfx1 = (long) LONG_LE.get(slab, base + 16);
                    for (int i = 8; i < len; i++) {
                        if ((enc[depth + i] & 0xFF) != ((int) ((pfx1 >>> ((15 - i) << 3)) & 0xFFL))) {
                            return -1;
                        }
                    }
                }
                depth += len;
                cur = (int) INT_LE.get(slab, base);
            } else {
                int b = (depth < elen) ? (enc[depth] & 0xFF) : ((depth == elen) ? 0 : -1);
                if (b < 0) {
                    return -1;
                }
                cur = findChild(tag, id, b);
                if (cur == TAG_EMPTY) {
                    return -1;
                }
                depth++;
            }
        }
    }

    private boolean matchLeafBytes(int leafId, byte[] enc, int elen, int depth) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (depth > elen) {
            return off == SUFFIX_EMPTY;
        }
        int rem = elen - depth;
        if (off == SUFFIX_EMPTY) {
            return rem == 0;
        }
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int pos = off & SUF_MASK;
        int b0 = chunk[pos] & 0xFF;
        int sufLen;
        int dataPos;
        if ((b0 & 0x80) == 0) {
            sufLen = b0;
            dataPos = pos + 1;
        } else {
            sufLen = (b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15);
            dataPos = pos + 3;
        }
        if (rem != sufLen) {
            return false;
        }
        return Arrays.equals(enc, depth, elen, chunk, dataPos, dataPos + sufLen);
    }

    private int findChild(int tag, int id, int b) {
        if (tag == TAG_NODE4) {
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
                    : ArenaArtMap.findChildNode16Swar(slab, base, b);
        }
        return findChildLarge(tag, id, b);
    }

    private int findChildLarge(int tag, int id, int b) {
        if (tag == TAG_NODE48) {
            byte[] slab = node48s[id >>> N48_SHIFT];
            int base = (id & N48_MASK) * N48_STRIDE;
            int slot = slab[base + 8 + b];
            return slot != 0 ? (int) INT_LE.get(slab, base + 264 + ((slot - 1) << 2)) : TAG_EMPTY;
        }
        byte[] slab = node256s[id >>> N256_SHIFT];
        int base = (id & N256_MASK) * N256_STRIDE;
        return (int) INT_LE.get(slab, base + 4 + (b << 2));
    }

    /* ===================== Put / Insert ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public V put(String key, V value) {
        Objects.requireNonNull(key, "StringArenaArtMap does not support null keys");
        boolean fast = isFastAscii(key);
        if (allFastAscii && !fast) {
            allFastAscii = false;
        }
        oldValue = null;
        found = false;
        if (fast) {
            int slen = key.length();
            if (root == TAG_EMPTY) {
                int off = allocSuffixFromAscii(key, 0, slen);
                root = allocLeaf(value, off);
                size = 1;
                return null;
            }
            root = insertAscii(root, key, slen, value, 0);
        } else {
            byte[] enc = encodeKey(key);
            if (root == TAG_EMPTY) {
                int off = allocSuffixFromBytes(enc, 0, enc.length);
                root = allocLeaf(value, off);
                size = 1;
                return null;
            }
            root = insertBytes(root, enc, enc.length, value, 0);
        }
        if (!found) {
            size++;
        }
        V prev = (V) oldValue;
        oldValue = null;
        return prev;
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
            // Virtual terminator already matched at depth - 1: must be exact match!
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
        // Trim existing leaf suffix in-place (consumes lcp + 1 bytes if bOld != 0)
        if (sufLen > 0) {
            trimLeafSuffix(leafId, off, sufLen, (bOld == 0) ? sufLen : (lcp + 1));
        }
        int newOff = (depth + lcp + 1 < slen)
                ? allocSuffixFromAscii(s, depth + lcp + 1, slen - depth - lcp - 1)
                : SUFFIX_EMPTY;
        int newLeaf = allocLeaf(value, newOff);
        int branch = allocNode4Pair(bOld, leafHandle, bNew, newLeaf);
        return wrapNode1ChainAscii(branch, s, depth, lcp);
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
        int branch = allocNode4Pair(bOld, oldBranchChild, bNew, newLeaf);
        if (mismatch == 0) {
            freeNode1Id(n1Id);
            return branch;
        }
        // Shrink existing Node1 in place to prefix length = mismatch
        byte[] s1 = node1s[n1Id >>> N1_SHIFT];
        int b1 = (n1Id & N1_MASK) * N1_STRIDE;
        INT_LE.set(s1, b1, branch);
        INT_LE.set(s1, b1 + 4, mismatch);
        LONG_LE.set(s1, b1 + 8, maskPrefixBE64(pfx0, Math.min(mismatch, 8)));
        LONG_LE.set(s1, b1 + 16, mismatch > 8 ? maskPrefixBE64(pfx1, mismatch - 8) : 0L);
        return makeHandle(TAG_NODE1, n1Id);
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
        int branch = allocNode4Pair(bOld, leafHandle, bNew, newLeaf);
        return wrapNode1ChainBytes(branch, enc, depth, lcp);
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
        int branch = allocNode4Pair(bOld, oldBranchChild, bNew, newLeaf);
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

    /* ===================== Remove / Collapse / Compaction ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public V remove(Object key) {
        if (root == TAG_EMPTY || !(key instanceof String s)) {
            return null;
        }
        oldValue = null;
        found = false;
        if (allFastAscii) {
            if (!isFastAscii(s)) {
                return null;
            }
            root = deleteAscii(root, s, s.length(), 0);
        } else {
            byte[] enc = encodeKey(s);
            root = deleteBytes(root, enc, enc.length, 0);
        }
        V prev = (V) oldValue;
        oldValue = null;
        if (found) {
            size--;
            if (size == 0) {
                clear();
            } else if (deadSuffixBytes > 65_536L && deadSuffixBytes > liveSuffixBytes) {
                compactSuffixArena();
            }
        }
        return prev;
    }

    private int deleteAscii(int cur, String s, int slen, int depth) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_LEAF) {
            if (!matchLeafFast(id, s, slen, depth)) {
                return cur;
            }
            oldValue = leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK];
            found = true;
            freeLeaf(id);
            return TAG_EMPTY;
        }
        if (tag == TAG_NODE1) {
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int len = matchNode1Fast(slab, base, s, slen, depth);
            if (len < 0) {
                return cur;
            }
            int child = (int) INT_LE.get(slab, base);
            int nextChild = deleteAscii(child, s, slen, depth + len);
            if (!found) {
                return cur;
            }
            return collapseNode1AfterDelete(cur, id, nextChild);
        }
        int b = (depth < slen) ? s.charAt(depth) : ((depth == slen) ? 0 : -1);
        if (b < 0) {
            return cur;
        }
        int child = findChild(tag, id, b);
        if (child == TAG_EMPTY) {
            return cur;
        }
        int nextChild = deleteAscii(child, s, slen, depth + 1);
        if (!found) {
            return cur;
        }
        if (nextChild == TAG_EMPTY) {
            return removeChild(tag, id, b);
        }
        if (nextChild != child) {
            replaceChild(tag, id, b, nextChild);
        }
        return cur;
    }

    private int deleteBytes(int cur, byte[] enc, int elen, int depth) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_LEAF) {
            if (!matchLeafBytes(id, enc, elen, depth)) {
                return cur;
            }
            oldValue = leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK];
            found = true;
            freeLeaf(id);
            return TAG_EMPTY;
        }
        if (tag == TAG_NODE1) {
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int len = (int) INT_LE.get(slab, base + 4);
            long pfx0 = (long) LONG_LE.get(slab, base + 8);
            long pfx1 = len > 8 ? (long) LONG_LE.get(slab, base + 16) : 0L;
            if (firstMismatchNode1Bytes(enc, elen, depth, len, pfx0, pfx1) < len) {
                return cur;
            }
            int child = (int) INT_LE.get(slab, base);
            int nextChild = deleteBytes(child, enc, elen, depth + len);
            if (!found) {
                return cur;
            }
            return collapseNode1AfterDelete(cur, id, nextChild);
        }
        int b = (depth < elen) ? (enc[depth] & 0xFF) : ((depth == elen) ? 0 : -1);
        if (b < 0) {
            return cur;
        }
        int child = findChild(tag, id, b);
        if (child == TAG_EMPTY) {
            return cur;
        }
        int nextChild = deleteBytes(child, enc, elen, depth + 1);
        if (!found) {
            return cur;
        }
        if (nextChild == TAG_EMPTY) {
            return removeChild(tag, id, b);
        }
        if (nextChild != child) {
            replaceChild(tag, id, b, nextChild);
        }
        return cur;
    }

    private int collapseNode1AfterDelete(int n1Handle, int n1Id, int nextChild) {
        if (nextChild == TAG_EMPTY) {
            freeNode1Id(n1Id);
            return TAG_EMPTY;
        }
        byte[] slab = node1s[n1Id >>> N1_SHIFT];
        int base = (n1Id & N1_MASK) * N1_STRIDE;
        int nTag = nextChild >>> TAG_SHIFT;
        int nId = nextChild & ID_MASK;
        if (nTag == TAG_LEAF) {
            // Pull leaf up past Node1: prepend Node1's exact bytes onto leaf's suffix!
            prependNode1ToLeafSuffix(nId, slab, base);
            freeNode1Id(n1Id);
            return nextChild;
        }
        if (nTag == TAG_NODE1) {
            int len1 = (int) INT_LE.get(slab, base + 4);
            byte[] cSlab = node1s[nId >>> N1_SHIFT];
            int cBase = (nId & N1_MASK) * N1_STRIDE;
            int len2 = (int) INT_LE.get(cSlab, cBase + 4);
            if (len1 + len2 <= 16) {
                long p0 = (long) LONG_LE.get(slab, base + 8);
                long p1 = len1 > 8 ? (long) LONG_LE.get(slab, base + 16) : 0L;
                long q0 = (long) LONG_LE.get(cSlab, cBase + 8);
                long q1 = len2 > 8 ? (long) LONG_LE.get(cSlab, cBase + 16) : 0L;
                long[] merged = concatPrefixes(p0, p1, len1, q0, q1, len2);
                int grandChild = (int) INT_LE.get(cSlab, cBase);
                INT_LE.set(slab, base, grandChild);
                INT_LE.set(slab, base + 4, len1 + len2);
                LONG_LE.set(slab, base + 8, merged[0]);
                LONG_LE.set(slab, base + 16, merged[1]);
                freeNode1Id(nId);
                return n1Handle;
            }
        }
        INT_LE.set(slab, base, nextChild);
        return n1Handle;
    }

    @Override
    public void clear() {
        root = TAG_EMPTY;
        size = 0;
        allFastAscii = true;
        leafVals = null;
        leafOff = null;
        leafNext = 0;
        freeLeaves = null;
        freeLeafCount = 0;
        suffixChunks = null;
        sufChunkIdx = 0;
        sufChunkPos = 0;
        liveSuffixBytes = 0;
        deadSuffixBytes = 0;
        node1s = null;
        n1Next = 0;
        n1Free = -1;
        node4s = null;
        n4Next = 0;
        n4Free = -1;
        node16s = null;
        n16Next = 0;
        n16Free = -1;
        node48s = null;
        n48Next = 0;
        n48Free = -1;
        node256s = null;
        n256Next = 0;
        n256Free = -1;
        oldValue = null;
        found = false;
    }

    /* ===================== Traversal & String Reconstruction ===================== */

    /**
     * Zero-allocation callback receiving canonical raw bytes ({@code buf[0 .. len)}) in strict
     * ascending lexicographic order during an ART DFS.
     */
    @FunctionalInterface
    public interface RawEntryConsumer<V> {
        void accept(byte[] buf, int len, V value);
    }

    public boolean isAllFastAscii() {
        return allFastAscii;
    }

    /**
     * Streams all entries in strict ascending lexicographic order as canonical raw bytes (fast-ASCII
     * or escaped UTF-8 matching {@link HopeEncoder}'s wire format) with zero {@code String} allocations.
     */
    public void forEachRawBytes(RawEntryConsumer<V> action) {
        Objects.requireNonNull(action);
        if (root != TAG_EMPTY) {
            byte[] pathBuf = new byte[128];
            forEachRawNode(root, pathBuf, 0, action);
        }
    }

    /**
     * Callback invoked when folding {@code StringArenaArtMap} into prefix-aligned leaves:
     * {@code prefixDepth} is the exact ART branching depth shared by the current subtree before
     * descending to the entry (so callers can flush leaf boundaries right on ART prefix drops).
     */
    @FunctionalInterface
    public interface PrefixAwareEntryConsumer<V> {
        void accept(byte[] rawKey, int rawLen, int branchDepth, V value);
    }

    /**
     * Streams all entries in strict ascending order while exposing the exact ART prefix depth
     * of the enclosing branch node (reusing {@code Node1} compressed paths so downstream leaf
     * builders can align leaf splits with natural ART prefix boundaries).
     */
    public void forEachRawBytesWithBranchDepth(PrefixAwareEntryConsumer<V> action) {
        Objects.requireNonNull(action);
        if (root != TAG_EMPTY) {
            byte[] pathBuf = new byte[128];
            forEachRawNodeWithDepth(root, pathBuf, 0, 0, action);
        }
    }

    @SuppressWarnings("unchecked")
    private void forEachRawNodeWithDepth(int handle, byte[] pathBuf, int depth, int branchDepth,
                                         PrefixAwareEntryConsumer<V> action) {
        int tag = handle >>> TAG_SHIFT;
        int id = handle & ID_MASK;
        switch (tag) {
            case TAG_LEAF -> {
                int off = leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK];
                V v = (V) leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK];
                if (off == SUFFIX_EMPTY) {
                    action.accept(pathBuf, depth, branchDepth, v);
                    return;
                }
                byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
                int pos = off & SUF_MASK;
                int b0 = chunk[pos] & 0xFF;
                int sufLen;
                int dataPos;
                if ((b0 & 0x80) == 0) {
                    sufLen = b0;
                    dataPos = pos + 1;
                } else {
                    sufLen = (b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15);
                    dataPos = pos + 3;
                }
                byte[] full = ensureBuf(pathBuf, depth + sufLen);
                System.arraycopy(chunk, dataPos, full, depth, sufLen);
                action.accept(full, depth + sufLen, branchDepth, v);
            }
            case TAG_NODE1 -> {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = (int) INT_LE.get(slab, base + 4);
                pathBuf = ensureBuf(pathBuf, depth + len);
                long pfx0 = (long) LONG_LE.get(slab, base + 8);
                int c0 = Math.min(len, 8);
                for (int i = 0; i < c0; i++) {
                    pathBuf[depth + i] = (byte) ((pfx0 >>> ((7 - i) << 3)) & 0xFFL);
                }
                if (len > 8) {
                    long pfx1 = (long) LONG_LE.get(slab, base + 16);
                    for (int i = 8; i < len; i++) {
                        pathBuf[depth + i] = (byte) ((pfx1 >>> ((15 - i) << 3)) & 0xFFL);
                    }
                }
                forEachRawNodeWithDepth((int) INT_LE.get(slab, base), pathBuf, depth + len, depth + len, action);
            }
            case TAG_NODE4 -> {
                byte[] slab = node4s[id >>> N4_SHIFT];
                int base = (id & N4_MASK) * N4_STRIDE;
                int keys = (int) INT_LE.get(slab, base);
                pathBuf = ensureBuf(pathBuf, depth + 1);
                boolean first = true;
                for (int i = 0; i < 4; i++) {
                    int ch = (int) INT_LE.get(slab, base + 4 + (i << 2));
                    if (ch != TAG_EMPTY) {
                        int bd = first ? branchDepth : depth;
                        first = false;
                        int b = (keys >>> (i << 3)) & 0xFF;
                        if (b == 0) {
                            int lid = ch & ID_MASK;
                            action.accept(pathBuf, depth, bd, (V) leafVals[lid >>> LEAF_SHIFT][lid & LEAF_MASK]);
                        } else {
                            pathBuf[depth] = (byte) b;
                            forEachRawNodeWithDepth(ch, pathBuf, depth + 1, bd, action);
                        }
                    }
                }
            }
            case TAG_NODE16 -> {
                byte[] slab = node16s[id >>> N16_SHIFT];
                int base = (id & N16_MASK) * N16_STRIDE;
                pathBuf = ensureBuf(pathBuf, depth + 1);
                boolean first = true;
                for (int i = 0; i < 16; i++) {
                    int ch = (int) INT_LE.get(slab, base + 16 + (i << 2));
                    if (ch != TAG_EMPTY) {
                        int bd = first ? branchDepth : depth;
                        first = false;
                        int b = slab[base + i] & 0xFF;
                        if (b == 0) {
                            int lid = ch & ID_MASK;
                            action.accept(pathBuf, depth, bd, (V) leafVals[lid >>> LEAF_SHIFT][lid & LEAF_MASK]);
                        } else {
                            pathBuf[depth] = (byte) b;
                            forEachRawNodeWithDepth(ch, pathBuf, depth + 1, bd, action);
                        }
                    }
                }
            }
            case TAG_NODE48 -> {
                byte[] slab = node48s[id >>> N48_SHIFT];
                int base = (id & N48_MASK) * N48_STRIDE;
                pathBuf = ensureBuf(pathBuf, depth + 1);
                boolean first = true;
                for (int b = 0; b < 256; b++) {
                    int slot = slab[base + 8 + b];
                    if (slot != 0) {
                        int bd = first ? branchDepth : depth;
                        first = false;
                        int ch = (int) INT_LE.get(slab, base + 264 + ((slot - 1) << 2));
                        if (b == 0) {
                            int lid = ch & ID_MASK;
                            action.accept(pathBuf, depth, bd, (V) leafVals[lid >>> LEAF_SHIFT][lid & LEAF_MASK]);
                        } else {
                            pathBuf[depth] = (byte) b;
                            forEachRawNodeWithDepth(ch, pathBuf, depth + 1, bd, action);
                        }
                    }
                }
            }
            case TAG_NODE256 -> {
                byte[] slab = node256s[id >>> N256_SHIFT];
                int base = (id & N256_MASK) * N256_STRIDE;
                pathBuf = ensureBuf(pathBuf, depth + 1);
                boolean first = true;
                for (int b = 0; b < 256; b++) {
                    int ch = (int) INT_LE.get(slab, base + 4 + (b << 2));
                    if (ch != TAG_EMPTY) {
                        int bd = first ? branchDepth : depth;
                        first = false;
                        if (b == 0) {
                            int lid = ch & ID_MASK;
                            action.accept(pathBuf, depth, bd, (V) leafVals[lid >>> LEAF_SHIFT][lid & LEAF_MASK]);
                        } else {
                            pathBuf[depth] = (byte) b;
                            forEachRawNodeWithDepth(ch, pathBuf, depth + 1, bd, action);
                        }
                    }
                }
            }
            default -> {}
        }
    }

    @SuppressWarnings("unchecked")
    private void forEachRawNode(int handle, byte[] pathBuf, int depth, RawEntryConsumer<V> action) {
        int tag = handle >>> TAG_SHIFT;
        int id = handle & ID_MASK;
        switch (tag) {
            case TAG_LEAF -> {
                int off = leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK];
                V v = (V) leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK];
                if (off == SUFFIX_EMPTY) {
                    action.accept(pathBuf, depth, v);
                    return;
                }
                byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
                int pos = off & SUF_MASK;
                int b0 = chunk[pos] & 0xFF;
                int sufLen;
                int dataPos;
                if ((b0 & 0x80) == 0) {
                    sufLen = b0;
                    dataPos = pos + 1;
                } else {
                    sufLen = (b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15);
                    dataPos = pos + 3;
                }
                byte[] full = ensureBuf(pathBuf, depth + sufLen);
                System.arraycopy(chunk, dataPos, full, depth, sufLen);
                action.accept(full, depth + sufLen, v);
            }
            case TAG_NODE1 -> {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = (int) INT_LE.get(slab, base + 4);
                pathBuf = ensureBuf(pathBuf, depth + len);
                long pfx0 = (long) LONG_LE.get(slab, base + 8);
                int c0 = Math.min(len, 8);
                for (int i = 0; i < c0; i++) {
                    pathBuf[depth + i] = (byte) ((pfx0 >>> ((7 - i) << 3)) & 0xFFL);
                }
                if (len > 8) {
                    long pfx1 = (long) LONG_LE.get(slab, base + 16);
                    for (int i = 8; i < len; i++) {
                        pathBuf[depth + i] = (byte) ((pfx1 >>> ((15 - i) << 3)) & 0xFFL);
                    }
                }
                forEachRawNode((int) INT_LE.get(slab, base), pathBuf, depth + len, action);
            }
            case TAG_NODE4 -> {
                byte[] slab = node4s[id >>> N4_SHIFT];
                int base = (id & N4_MASK) * N4_STRIDE;
                int keys = (int) INT_LE.get(slab, base);
                pathBuf = ensureBuf(pathBuf, depth + 1);
                for (int i = 0; i < 4; i++) {
                    int ch = (int) INT_LE.get(slab, base + 4 + (i << 2));
                    if (ch != TAG_EMPTY) {
                        int b = (keys >>> (i << 3)) & 0xFF;
                        if (b == 0) {
                            int lid = ch & ID_MASK;
                            action.accept(pathBuf, depth, (V) leafVals[lid >>> LEAF_SHIFT][lid & LEAF_MASK]);
                        } else {
                            pathBuf[depth] = (byte) b;
                            forEachRawNode(ch, pathBuf, depth + 1, action);
                        }
                    }
                }
            }
            case TAG_NODE16 -> {
                byte[] slab = node16s[id >>> N16_SHIFT];
                int base = (id & N16_MASK) * N16_STRIDE;
                pathBuf = ensureBuf(pathBuf, depth + 1);
                for (int i = 0; i < 16; i++) {
                    int ch = (int) INT_LE.get(slab, base + 16 + (i << 2));
                    if (ch != TAG_EMPTY) {
                        int b = slab[base + i] & 0xFF;
                        if (b == 0) {
                            int lid = ch & ID_MASK;
                            action.accept(pathBuf, depth, (V) leafVals[lid >>> LEAF_SHIFT][lid & LEAF_MASK]);
                        } else {
                            pathBuf[depth] = (byte) b;
                            forEachRawNode(ch, pathBuf, depth + 1, action);
                        }
                    }
                }
            }
            case TAG_NODE48 -> {
                byte[] slab = node48s[id >>> N48_SHIFT];
                int base = (id & N48_MASK) * N48_STRIDE;
                pathBuf = ensureBuf(pathBuf, depth + 1);
                for (int b = 0; b < 256; b++) {
                    int slot = slab[base + 8 + b];
                    if (slot != 0) {
                        int ch = (int) INT_LE.get(slab, base + 264 + ((slot - 1) << 2));
                        if (b == 0) {
                            int lid = ch & ID_MASK;
                            action.accept(pathBuf, depth, (V) leafVals[lid >>> LEAF_SHIFT][lid & LEAF_MASK]);
                        } else {
                            pathBuf[depth] = (byte) b;
                            forEachRawNode(ch, pathBuf, depth + 1, action);
                        }
                    }
                }
            }
            case TAG_NODE256 -> {
                byte[] slab = node256s[id >>> N256_SHIFT];
                int base = (id & N256_MASK) * N256_STRIDE;
                pathBuf = ensureBuf(pathBuf, depth + 1);
                for (int b = 0; b < 256; b++) {
                    int ch = (int) INT_LE.get(slab, base + 4 + (b << 2));
                    if (ch != TAG_EMPTY) {
                        if (b == 0) {
                            int lid = ch & ID_MASK;
                            action.accept(pathBuf, depth, (V) leafVals[lid >>> LEAF_SHIFT][lid & LEAF_MASK]);
                        } else {
                            pathBuf[depth] = (byte) b;
                            forEachRawNode(ch, pathBuf, depth + 1, action);
                        }
                    }
                }
            }
            default -> {}
        }
    }

    /**
     * Trains a {@link HopeEncoder} directly from this trie's exact byte frequencies and merged
     * {@code Node1} chains — zero sampling bias, zero {@code String} allocations, and exact
     * {@code subSize}-weighted multi-byte prefix seeding for {@link HopeEncoder.Mode#ALM}.
     */
    public HopeEncoder trainHopeEncoder(HopeEncoder.Mode mode) {
        if (size == 0 || root == TAG_EMPTY) {
            return HopeEncoder.train(new String[0], 0, mode);
        }
        long[] byteFreqs = new long[256];
        byteFreqs[0] = Math.max(1L, size);
        if (mode == HopeEncoder.Mode.SINGLE_CHAR) {
            collectHopeStats(root, byteFreqs, null, null, null, false);
            return HopeEncoder.trainSingleCharFromHistogram(byteFreqs, allFastAscii);
        }
        if (mode == HopeEncoder.Mode.OPT_HOPE || mode == HopeEncoder.Mode.OPT_HOPE_12
                || mode == HopeEncoder.Mode.ONPAIR16_HOPE) {
            int maxSampleBytes = (mode == HopeEncoder.Mode.ONPAIR16_HOPE) ? (256 * 1024)
                    : (mode == HopeEncoder.Mode.OPT_HOPE_12 ? (128 * 1024) : (64 * 1024));
            int step = Math.max(1, size / (mode == HopeEncoder.Mode.ONPAIR16_HOPE ? 4096 : 2048));
            byte[][] samples = new byte[Math.min(size, 4096)][];
            int[] state = new int[]{0, 0, 0}; // [seen, sampleCount, sampleBytes]
            forEachRawBytes((raw, rawLen, val) -> {
                for (int i = 0; i < rawLen; i++) {
                    byteFreqs[raw[i] & 0xFF]++;
                }
                int idx = state[0]++;
                if (idx % step == 0 && state[1] < samples.length && state[2] < maxSampleBytes) {
                    samples[state[1]++] = java.util.Arrays.copyOf(raw, rawLen);
                    state[2] += rawLen;
                }
            });
            return (mode == HopeEncoder.Mode.ONPAIR16_HOPE)
                    ? HopeEncoder.trainOnPair16HopeFromSamples(samples, state[1], byteFreqs, allFastAscii)
                    : HopeEncoder.trainOptHopeFromSamples(samples, state[1], byteFreqs, allFastAscii, mode);
        }
        java.util.ArrayList<HopeEncoder.SeedPrefix> seeds = new java.util.ArrayList<>(128);
        int sufCap = Math.min(size, 2048);
        byte[][] sufSamples = new byte[sufCap][];
        int[] sufState = new int[]{0, Math.max(1, size / Math.max(1, sufCap)), 0};
        collectHopeStats(root, byteFreqs, seeds, sufSamples, sufState, true);
        return HopeEncoder.trainAlmFromArtSeeds(byteFreqs, seeds, sufSamples, sufState[2], size, allFastAscii);
    }

    /**
     * Freezes this mutable {@code StringArenaArtMap} directly into an exact-fit immutable
     * {@link HopeImmutableArtMap} using {@code Node1}-guided HOPE training and zero-allocation
     * raw-byte DFS streaming.
     */
    public HopeImmutableArtMap<V> toHopeImmutableArtMap(HopeEncoder.Mode mode) {
        return HopeImmutableArtMap.fromStringArenaArt(this, mode);
    }

    /**
     * Freezes this mutable {@code StringArenaArtMap} directly into an immutable 1-level
     * {@link SwissCsrStringMap} with zero sorting and zero {@code String} allocations.
     */
    public SwissCsrStringMap<V> toSwissCsrMap(SwissCsrStringMap.Mode mode) {
        return SwissCsrStringMap.fromStringArenaArt(this, mode);
    }

    private int collectHopeStats(int handle, long[] byteFreqs,
                                 java.util.List<HopeEncoder.SeedPrefix> seeds,
                                 byte[][] sufSamples, int[] sufState, boolean collectSeeds) {
        int tag = handle >>> TAG_SHIFT;
        int id = handle & ID_MASK;
        switch (tag) {
            case TAG_LEAF -> {
                int off = leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK];
                if (off != SUFFIX_EMPTY) {
                    byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
                    int pos = off & SUF_MASK;
                    int b0 = chunk[pos] & 0xFF;
                    int sufLen;
                    int dataPos;
                    if ((b0 & 0x80) == 0) {
                        sufLen = b0;
                        dataPos = pos + 1;
                    } else {
                        sufLen = (b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15);
                        dataPos = pos + 3;
                    }
                    for (int i = 0; i < sufLen; i++) {
                        byteFreqs[chunk[dataPos + i] & 0xFF]++;
                    }
                    if (collectSeeds && sufLen >= 2) {
                        int seen = sufState[0]++;
                        if (seen % sufState[1] == 0 && sufState[2] < sufSamples.length) {
                            byte[] copy = new byte[sufLen];
                            System.arraycopy(chunk, dataPos, copy, 0, sufLen);
                            sufSamples[sufState[2]++] = copy;
                        }
                    }
                }
                return 1;
            }
            case TAG_NODE1 -> {
                if (!collectSeeds) {
                    byte[] slab = node1s[id >>> N1_SHIFT];
                    int base = (id & N1_MASK) * N1_STRIDE;
                    int len = (int) INT_LE.get(slab, base + 4);
                    int child = (int) INT_LE.get(slab, base);
                    int sub = collectHopeStats(child, byteFreqs, null, null, null, false);
                    long pfx0 = (long) LONG_LE.get(slab, base + 8);
                    int c0 = Math.min(len, 8);
                    for (int i = 0; i < c0; i++) {
                        byteFreqs[(int) ((pfx0 >>> ((7 - i) << 3)) & 0xFFL)] += sub;
                    }
                    if (len > 8) {
                        long pfx1 = (long) LONG_LE.get(slab, base + 16);
                        for (int i = 8; i < len; i++) {
                            byteFreqs[(int) ((pfx1 >>> ((15 - i) << 3)) & 0xFFL)] += sub;
                        }
                    }
                    return sub;
                }
                // Merge consecutive Node1 chain into one exact multi-byte prefix seed!
                byte[] chainBuf = new byte[32];
                int chainLen = 0;
                int cur = handle;
                while ((cur >>> TAG_SHIFT) == TAG_NODE1) {
                    int cid = cur & ID_MASK;
                    byte[] slab = node1s[cid >>> N1_SHIFT];
                    int base = (cid & N1_MASK) * N1_STRIDE;
                    int len = (int) INT_LE.get(slab, base + 4);
                    if (chainLen + len > chainBuf.length) {
                        chainBuf = Arrays.copyOf(chainBuf, Math.max(chainBuf.length << 1, chainLen + len));
                    }
                    long pfx0 = (long) LONG_LE.get(slab, base + 8);
                    int c0 = Math.min(len, 8);
                    for (int i = 0; i < c0; i++) {
                        chainBuf[chainLen++] = (byte) ((pfx0 >>> ((7 - i) << 3)) & 0xFFL);
                    }
                    if (len > 8) {
                        long pfx1 = (long) LONG_LE.get(slab, base + 16);
                        for (int i = 8; i < len; i++) {
                            chainBuf[chainLen++] = (byte) ((pfx1 >>> ((15 - i) << 3)) & 0xFFL);
                        }
                    }
                    cur = (int) INT_LE.get(slab, base);
                }
                int sub = collectHopeStats(cur, byteFreqs, seeds, sufSamples, sufState, true);
                for (int i = 0; i < chainLen; i++) {
                    byteFreqs[chainBuf[i] & 0xFF] += sub;
                }
                if (chainLen >= 2 && sub >= Math.max(4, size >>> 8)) {
                    seeds.add(new HopeEncoder.SeedPrefix(Arrays.copyOf(chainBuf, chainLen), sub));
                }
                return sub;
            }
            case TAG_NODE4 -> {
                byte[] slab = node4s[id >>> N4_SHIFT];
                int base = (id & N4_MASK) * N4_STRIDE;
                int keys = (int) INT_LE.get(slab, base);
                int total = 0;
                for (int i = 0; i < 4; i++) {
                    int ch = (int) INT_LE.get(slab, base + 4 + (i << 2));
                    if (ch != TAG_EMPTY) {
                        int b = (keys >>> (i << 3)) & 0xFF;
                        int sub = (b == 0) ? 1 : collectHopeStats(ch, byteFreqs, seeds, sufSamples, sufState, collectSeeds);
                        if (b != 0) byteFreqs[b] += sub;
                        total += sub;
                    }
                }
                return total;
            }
            case TAG_NODE16 -> {
                byte[] slab = node16s[id >>> N16_SHIFT];
                int base = (id & N16_MASK) * N16_STRIDE;
                int total = 0;
                for (int i = 0; i < 16; i++) {
                    int ch = (int) INT_LE.get(slab, base + 16 + (i << 2));
                    if (ch != TAG_EMPTY) {
                        int b = slab[base + i] & 0xFF;
                        int sub = (b == 0) ? 1 : collectHopeStats(ch, byteFreqs, seeds, sufSamples, sufState, collectSeeds);
                        if (b != 0) byteFreqs[b] += sub;
                        total += sub;
                    }
                }
                return total;
            }
            case TAG_NODE48 -> {
                byte[] slab = node48s[id >>> N48_SHIFT];
                int base = (id & N48_MASK) * N48_STRIDE;
                int total = 0;
                for (int b = 0; b < 256; b++) {
                    int slot = slab[base + 8 + b];
                    if (slot != 0) {
                        int ch = (int) INT_LE.get(slab, base + 264 + ((slot - 1) << 2));
                        int sub = (b == 0) ? 1 : collectHopeStats(ch, byteFreqs, seeds, sufSamples, sufState, collectSeeds);
                        if (b != 0) byteFreqs[b] += sub;
                        total += sub;
                    }
                }
                return total;
            }
            case TAG_NODE256 -> {
                byte[] slab = node256s[id >>> N256_SHIFT];
                int base = (id & N256_MASK) * N256_STRIDE;
                int total = 0;
                for (int b = 0; b < 256; b++) {
                    int ch = (int) INT_LE.get(slab, base + 4 + (b << 2));
                    if (ch != TAG_EMPTY) {
                        int sub = (b == 0) ? 1 : collectHopeStats(ch, byteFreqs, seeds, sufSamples, sufState, collectSeeds);
                        if (b != 0) byteFreqs[b] += sub;
                        total += sub;
                    }
                }
                return total;
            }
            default -> {
                return 0;
            }
        }
    }

    @Override
    public void forEach(BiConsumer<? super String, ? super V> action) {
        Objects.requireNonNull(action);
        if (root != TAG_EMPTY) {
            byte[] pathBuf = new byte[128];
            forEachNode(root, pathBuf, 0, action);
        }
    }

    @SuppressWarnings("unchecked")
    private void forEachNode(int handle, byte[] pathBuf, int depth, BiConsumer<? super String, ? super V> action) {
        int tag = handle >>> TAG_SHIFT;
        int id = handle & ID_MASK;
        switch (tag) {
            case TAG_LEAF -> {
                String k = reconstructKey(id, pathBuf, depth);
                V v = (V) leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK];
                action.accept(k, v);
            }
            case TAG_NODE1 -> {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = (int) INT_LE.get(slab, base + 4);
                pathBuf = ensureBuf(pathBuf, depth + len);
                long pfx0 = (long) LONG_LE.get(slab, base + 8);
                int c0 = Math.min(len, 8);
                for (int i = 0; i < c0; i++) {
                    pathBuf[depth + i] = (byte) ((pfx0 >>> ((7 - i) << 3)) & 0xFFL);
                }
                if (len > 8) {
                    long pfx1 = (long) LONG_LE.get(slab, base + 16);
                    for (int i = 8; i < len; i++) {
                        pathBuf[depth + i] = (byte) ((pfx1 >>> ((15 - i) << 3)) & 0xFFL);
                    }
                }
                forEachNode((int) INT_LE.get(slab, base), pathBuf, depth + len, action);
            }
            case TAG_NODE4 -> {
                byte[] slab = node4s[id >>> N4_SHIFT];
                int base = (id & N4_MASK) * N4_STRIDE;
                int keys = (int) INT_LE.get(slab, base);
                pathBuf = ensureBuf(pathBuf, depth + 1);
                for (int i = 0; i < 4; i++) {
                    int ch = (int) INT_LE.get(slab, base + 4 + (i << 2));
                    if (ch != TAG_EMPTY) {
                        int b = (keys >>> (i << 3)) & 0xFF;
                        if (b == 0) {
                            // Virtual terminator edge: payload bytes end at depth!
                            forEachTerminatedLeaf(ch, pathBuf, depth, action);
                        } else {
                            pathBuf[depth] = (byte) b;
                            forEachNode(ch, pathBuf, depth + 1, action);
                        }
                    }
                }
            }
            case TAG_NODE16 -> {
                byte[] slab = node16s[id >>> N16_SHIFT];
                int base = (id & N16_MASK) * N16_STRIDE;
                pathBuf = ensureBuf(pathBuf, depth + 1);
                for (int i = 0; i < 16; i++) {
                    int ch = (int) INT_LE.get(slab, base + 16 + (i << 2));
                    if (ch != TAG_EMPTY) {
                        int b = slab[base + i] & 0xFF;
                        if (b == 0) {
                            forEachTerminatedLeaf(ch, pathBuf, depth, action);
                        } else {
                            pathBuf[depth] = (byte) b;
                            forEachNode(ch, pathBuf, depth + 1, action);
                        }
                    }
                }
            }
            case TAG_NODE48 -> {
                byte[] slab = node48s[id >>> N48_SHIFT];
                int base = (id & N48_MASK) * N48_STRIDE;
                pathBuf = ensureBuf(pathBuf, depth + 1);
                for (int b = 0; b < 256; b++) {
                    int slot = slab[base + 8 + b];
                    if (slot != 0) {
                        int ch = (int) INT_LE.get(slab, base + 264 + ((slot - 1) << 2));
                        if (b == 0) {
                            forEachTerminatedLeaf(ch, pathBuf, depth, action);
                        } else {
                            pathBuf[depth] = (byte) b;
                            forEachNode(ch, pathBuf, depth + 1, action);
                        }
                    }
                }
            }
            case TAG_NODE256 -> {
                byte[] slab = node256s[id >>> N256_SHIFT];
                int base = (id & N256_MASK) * N256_STRIDE;
                pathBuf = ensureBuf(pathBuf, depth + 1);
                for (int b = 0; b < 256; b++) {
                    int ch = (int) INT_LE.get(slab, base + 4 + (b << 2));
                    if (ch != TAG_EMPTY) {
                        if (b == 0) {
                            forEachTerminatedLeaf(ch, pathBuf, depth, action);
                        } else {
                            pathBuf[depth] = (byte) b;
                            forEachNode(ch, pathBuf, depth + 1, action);
                        }
                    }
                }
            }
            default -> {}
        }
    }

    @SuppressWarnings("unchecked")
    private void forEachTerminatedLeaf(int leafHandle, byte[] pathBuf, int depth,
                                       BiConsumer<? super String, ? super V> action) {
        int id = leafHandle & ID_MASK;
        String k = decodeBytes(pathBuf, depth);
        V v = (V) leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK];
        action.accept(k, v);
    }

    private String reconstructKey(int leafId, byte[] pathBuf, int depth) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (off == SUFFIX_EMPTY) {
            return decodeBytes(pathBuf, depth);
        }
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int pos = off & SUF_MASK;
        int b0 = chunk[pos] & 0xFF;
        int sufLen;
        int dataPos;
        if ((b0 & 0x80) == 0) {
            sufLen = b0;
            dataPos = pos + 1;
        } else {
            sufLen = (b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15);
            dataPos = pos + 3;
        }
        byte[] full = ensureBuf(pathBuf, depth + sufLen);
        System.arraycopy(chunk, dataPos, full, depth, sufLen);
        return decodeBytes(full, depth + sufLen);
    }

    private String decodeBytes(byte[] buf, int len) {
        if (len == 0) {
            return "";
        }
        if (allFastAscii) {
            return new String(buf, 0, len, StandardCharsets.ISO_8859_1);
        }
        // Unescape 0x01 0x01 -> 0x00, 0x01 0x02 -> 0x01, then UTF-8 decode
        byte[] raw = new byte[len];
        int out = 0;
        for (int i = 0; i < len; i++) {
            int b = buf[i] & 0xFF;
            if (b == 1 && i + 1 < len) {
                int next = buf[++i] & 0xFF;
                raw[out++] = (byte) (next == 1 ? 0 : 1);
            } else {
                raw[out++] = (byte) b;
            }
        }
        return new String(raw, 0, out, StandardCharsets.UTF_8);
    }

    private static byte[] ensureBuf(byte[] buf, int needed) {
        if (needed <= buf.length) {
            return buf;
        }
        return Arrays.copyOf(buf, Math.max(needed, buf.length << 1));
    }

    /* ===================== Encoding Helpers ===================== */

    private static boolean isFastAscii(String s) {
        int n = s.length();
        for (int i = 0; i < n; i++) {
            char c = s.charAt(i);
            if (c < 2 || c > 0x7F) {
                return false;
            }
        }
        return true;
    }

    private static byte[] encodeKey(String s) {
        byte[] utf8 = s.getBytes(StandardCharsets.UTF_8);
        int extra = 0;
        for (byte b : utf8) {
            if (b == 0 || b == 1) {
                extra++;
            }
        }
        if (extra == 0) {
            return utf8;
        }
        byte[] out = new byte[utf8.length + extra];
        int p = 0;
        for (byte b : utf8) {
            if (b == 0) {
                out[p++] = 1;
                out[p++] = 1;
            } else if (b == 1) {
                out[p++] = 1;
                out[p++] = 2;
            } else {
                out[p++] = b;
            }
        }
        return out;
    }

    /* ===================== Suffix Arena Allocator & Compaction ===================== */

    private int allocSuffixSpace(int len) {
        if (len == 0) {
            return SUFFIX_EMPTY;
        }
        int hdrLen = (len < 128) ? 1 : 3;
        int total = hdrLen + len;
        if (suffixChunks == null) {
            suffixChunks = new byte[8][];
            int initCap = Math.max(256, total);
            suffixChunks[0] = new byte[Math.min(initCap, SUF_CHUNK)];
            if (total > SUF_CHUNK) {
                suffixChunks[0] = new byte[total];
            }
            sufChunkIdx = 0;
            sufChunkPos = 0;
        }
        byte[] cur = suffixChunks[sufChunkIdx];
        if (sufChunkIdx == 0 && sufChunkPos + total > cur.length && cur.length < SUF_CHUNK && total <= SUF_CHUNK) {
            int newCap = Math.min(SUF_CHUNK, Math.max(cur.length << 1, sufChunkPos + total));
            suffixChunks[0] = Arrays.copyOf(cur, newCap);
            cur = suffixChunks[0];
        }
        if (sufChunkPos + total > cur.length) {
            sufChunkIdx++;
            if (sufChunkIdx >= suffixChunks.length) {
                suffixChunks = Arrays.copyOf(suffixChunks, suffixChunks.length << 1);
            }
            suffixChunks[sufChunkIdx] = new byte[Math.max(SUF_CHUNK, total)];
            sufChunkPos = 0;
            cur = suffixChunks[sufChunkIdx];
        }
        int pos = sufChunkPos;
        if (hdrLen == 1) {
            cur[pos] = (byte) len;
        } else {
            cur[pos] = (byte) (0x80 | (len & 0x7F));
            cur[pos + 1] = (byte) ((len >>> 7) & 0xFF);
            cur[pos + 2] = (byte) ((len >>> 15) & 0xFF);
        }
        sufChunkPos += total;
        liveSuffixBytes += total;
        return (sufChunkIdx << SUF_SHIFT) | pos;
    }

    private int allocSuffixFromAscii(String s, int from, int len) {
        if (len <= 0) {
            return SUFFIX_EMPTY;
        }
        int off = allocSuffixSpace(len);
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int dataPos = (off & SUF_MASK) + (len < 128 ? 1 : 3);
        for (int i = 0; i < len; i++) {
            chunk[dataPos + i] = (byte) s.charAt(from + i);
        }
        return off;
    }

    private int allocSuffixFromBytes(byte[] src, int from, int len) {
        if (len <= 0) {
            return SUFFIX_EMPTY;
        }
        int off = allocSuffixSpace(len);
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int dataPos = (off & SUF_MASK) + (len < 128 ? 1 : 3);
        System.arraycopy(src, from, chunk, dataPos, len);
        return off;
    }

    /**
     * Trims {@code consume} leading bytes from {@code leafId}'s suffix.
     * For {@code oldLen < 128}, trims 100% in-place with zero allocation!
     */
    private void trimLeafSuffix(int leafId, int off, int oldLen, int consume) {
        int newLen = oldLen - consume;
        if (newLen <= 0) {
            int oldTotal = oldLen + (oldLen < 128 ? 1 : 3);
            liveSuffixBytes -= oldTotal;
            deadSuffixBytes += oldTotal;
            leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = SUFFIX_EMPTY;
            return;
        }
        if (oldLen < 128) {
            // In-place trim: overwrite the last consumed byte with new 1-byte length header!
            int chunkIdx = off >>> SUF_SHIFT;
            int newPos = (off & SUF_MASK) + consume;
            suffixChunks[chunkIdx][newPos] = (byte) newLen;
            leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = (chunkIdx << SUF_SHIFT) | newPos;
            liveSuffixBytes -= consume;
            deadSuffixBytes += consume;
            return;
        }
        byte[] oldChunk = suffixChunks[off >>> SUF_SHIFT];
        int oldDataPos = (off & SUF_MASK) + 3;
        int newOff = allocSuffixFromBytes(oldChunk, oldDataPos + consume, newLen);
        int oldTotal = oldLen + 3;
        liveSuffixBytes -= oldTotal;
        deadSuffixBytes += oldTotal;
        leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = newOff;
    }

    private void prependByteToLeafSuffix(int leafId, int b) {
        int oldOff = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (oldOff == SUFFIX_EMPTY) {
            int newOff = allocSuffixSpace(1);
            suffixChunks[newOff >>> SUF_SHIFT][(newOff & SUF_MASK) + 1] = (byte) b;
            leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = newOff;
            return;
        }
        byte[] oldChunk = suffixChunks[oldOff >>> SUF_SHIFT];
        int oldPos = oldOff & SUF_MASK;
        int b0 = oldChunk[oldPos] & 0xFF;
        int oldLen;
        int oldHdr;
        if ((b0 & 0x80) == 0) {
            oldLen = b0;
            oldHdr = 1;
        } else {
            oldLen = (b0 & 0x7F) | ((oldChunk[oldPos + 1] & 0xFF) << 7) | ((oldChunk[oldPos + 2] & 0xFF) << 15);
            oldHdr = 3;
        }
        int newLen = oldLen + 1;
        int newOff = allocSuffixSpace(newLen);
        byte[] newChunk = suffixChunks[newOff >>> SUF_SHIFT];
        int newDataPos = (newOff & SUF_MASK) + (newLen < 128 ? 1 : 3);
        newChunk[newDataPos] = (byte) b;
        System.arraycopy(oldChunk, oldPos + oldHdr, newChunk, newDataPos + 1, oldLen);
        int oldTotal = oldLen + oldHdr;
        liveSuffixBytes -= oldTotal;
        deadSuffixBytes += oldTotal;
        leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = newOff;
    }

    private void prependNode1ToLeafSuffix(int leafId, byte[] n1Slab, int n1Base) {
        int n1Len = (int) INT_LE.get(n1Slab, n1Base + 4);
        long pfx0 = (long) LONG_LE.get(n1Slab, n1Base + 8);
        long pfx1 = n1Len > 8 ? (long) LONG_LE.get(n1Slab, n1Base + 16) : 0L;

        int oldOff = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        int oldLen = 0;
        int oldHdr = 0;
        byte[] oldChunk = null;
        int oldPos = 0;
        if (oldOff != SUFFIX_EMPTY) {
            oldChunk = suffixChunks[oldOff >>> SUF_SHIFT];
            oldPos = oldOff & SUF_MASK;
            int b0 = oldChunk[oldPos] & 0xFF;
            if ((b0 & 0x80) == 0) {
                oldLen = b0;
                oldHdr = 1;
            } else {
                oldLen = (b0 & 0x7F) | ((oldChunk[oldPos + 1] & 0xFF) << 7) | ((oldChunk[oldPos + 2] & 0xFF) << 15);
                oldHdr = 3;
            }
        }
        int newLen = n1Len + oldLen;
        int newOff = allocSuffixSpace(newLen);
        byte[] newChunk = suffixChunks[newOff >>> SUF_SHIFT];
        int newDataPos = (newOff & SUF_MASK) + (newLen < 128 ? 1 : 3);
        int c0 = Math.min(n1Len, 8);
        for (int i = 0; i < c0; i++) {
            newChunk[newDataPos + i] = (byte) ((pfx0 >>> ((7 - i) << 3)) & 0xFFL);
        }
        for (int i = 8; i < n1Len; i++) {
            newChunk[newDataPos + i] = (byte) ((pfx1 >>> ((15 - i) << 3)) & 0xFFL);
        }
        if (oldLen > 0) {
            System.arraycopy(oldChunk, oldPos + oldHdr, newChunk, newDataPos + n1Len, oldLen);
            int oldTotal = oldLen + oldHdr;
            liveSuffixBytes -= oldTotal;
            deadSuffixBytes += oldTotal;
        }
        leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = newOff;
    }

    private void compactSuffixArena() {
        byte[][] oldChunks = this.suffixChunks;
        this.suffixChunks = null;
        this.sufChunkIdx = 0;
        this.sufChunkPos = 0;
        this.liveSuffixBytes = 0;
        this.deadSuffixBytes = 0;
        for (int id = 0; id < leafNext; id++) {
            int off = leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK];
            if (off >= 0) {
                byte[] oc = oldChunks[off >>> SUF_SHIFT];
                int op = off & SUF_MASK;
                int b0 = oc[op] & 0xFF;
                int len = ((b0 & 0x80) == 0)
                        ? b0
                        : ((b0 & 0x7F) | ((oc[op + 1] & 0xFF) << 7) | ((oc[op + 2] & 0xFF) << 15));
                int hdr = (b0 & 0x80) == 0 ? 1 : 3;
                leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK] = allocSuffixFromBytes(oc, op + hdr, len);
            }
        }
    }

    /* ===================== Leaf & Node Slab Allocators ===================== */

    private static int makeHandle(int tag, int id) {
        return (tag << TAG_SHIFT) | id;
    }

    private int allocLeaf(V val, int sufOff) {
        int id;
        if (freeLeafCount > 0) {
            id = freeLeaves[--freeLeafCount];
        } else {
            id = leafNext++;
            int chunkIdx = id >>> LEAF_SHIFT;
            int local = id & LEAF_MASK;
            if (leafVals == null) {
                leafVals = new Object[8][];
                leafOff = new int[8][];
            }
            if (chunkIdx >= leafVals.length) {
                int newLen = leafVals.length << 1;
                leafVals = Arrays.copyOf(leafVals, newLen);
                leafOff = Arrays.copyOf(leafOff, newLen);
            }
            if (chunkIdx == 0) {
                if (leafVals[0] == null) {
                    leafVals[0] = new Object[16];
                    leafOff[0] = new int[16];
                } else if (local >= leafVals[0].length) {
                    int newCap = Math.min(LEAF_CHUNK, leafVals[0].length << 1);
                    leafVals[0] = Arrays.copyOf(leafVals[0], newCap);
                    leafOff[0] = Arrays.copyOf(leafOff[0], newCap);
                }
            } else if (leafVals[chunkIdx] == null) {
                leafVals[chunkIdx] = new Object[LEAF_CHUNK];
                leafOff[chunkIdx] = new int[LEAF_CHUNK];
            }
        }
        leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK] = val;
        leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK] = sufOff;
        return makeHandle(TAG_LEAF, id);
    }

    private void freeLeaf(int id) {
        int c = id >>> LEAF_SHIFT;
        int l = id & LEAF_MASK;
        int off = leafOff[c][l];
        if (off >= 0) {
            byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
            int pos = off & SUF_MASK;
            int b0 = chunk[pos] & 0xFF;
            int oldTotal = ((b0 & 0x80) == 0)
                    ? (b0 + 1)
                    : (((b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15)) + 3);
            liveSuffixBytes -= oldTotal;
            deadSuffixBytes += oldTotal;
        }
        leafVals[c][l] = null;
        leafOff[c][l] = SUFFIX_FREED;
        if (freeLeaves == null) {
            freeLeaves = new int[16];
        } else if (freeLeafCount == freeLeaves.length) {
            freeLeaves = Arrays.copyOf(freeLeaves, freeLeaves.length << 1);
        }
        freeLeaves[freeLeafCount++] = id;
    }

    private int allocNode1(int child, int len, long pfx0, long pfx1) {
        int id;
        if (n1Free >= 0) {
            id = n1Free;
            byte[] slab = node1s[id >>> N1_SHIFT];
            n1Free = (int) INT_LE.get(slab, (id & N1_MASK) * N1_STRIDE);
        } else {
            id = n1Next++;
            int chunkIdx = id >>> N1_SHIFT;
            int local = id & N1_MASK;
            if (node1s == null) node1s = new byte[8][];
            if (chunkIdx >= node1s.length) node1s = Arrays.copyOf(node1s, node1s.length << 1);
            if (chunkIdx == 0) {
                if (node1s[0] == null) node1s[0] = new byte[8 * N1_STRIDE];
                else if (local >= node1s[0].length / N1_STRIDE) {
                    int newCap = Math.min(N1_CHUNK, (node1s[0].length / N1_STRIDE) << 1);
                    node1s[0] = Arrays.copyOf(node1s[0], newCap * N1_STRIDE);
                }
            } else if (node1s[chunkIdx] == null) {
                node1s[chunkIdx] = new byte[N1_CHUNK * N1_STRIDE];
            }
        }
        byte[] slab = node1s[id >>> N1_SHIFT];
        int base = (id & N1_MASK) * N1_STRIDE;
        INT_LE.set(slab, base, child);
        INT_LE.set(slab, base + 4, len);
        LONG_LE.set(slab, base + 8, pfx0);
        LONG_LE.set(slab, base + 16, pfx1);
        return makeHandle(TAG_NODE1, id);
    }

    private void freeNode1Id(int id) {
        byte[] slab = node1s[id >>> N1_SHIFT];
        INT_LE.set(slab, (id & N1_MASK) * N1_STRIDE, n1Free);
        n1Free = id;
    }

    private int allocNode4Id() {
        int id;
        if (n4Free >= 0) {
            id = n4Free;
            byte[] slab = node4s[id >>> N4_SHIFT];
            int base = (id & N4_MASK) * N4_STRIDE;
            n4Free = (int) INT_LE.get(slab, base);
            Arrays.fill(slab, base, base + N4_STRIDE, (byte) 0);
            return id;
        }
        id = n4Next++;
        int chunkIdx = id >>> N4_SHIFT;
        int local = id & N4_MASK;
        if (node4s == null) node4s = new byte[8][];
        if (chunkIdx >= node4s.length) node4s = Arrays.copyOf(node4s, node4s.length << 1);
        if (chunkIdx == 0) {
            if (node4s[0] == null) node4s[0] = new byte[8 * N4_STRIDE];
            else if (local >= node4s[0].length / N4_STRIDE) {
                int newCap = Math.min(N4_CHUNK, (node4s[0].length / N4_STRIDE) << 1);
                node4s[0] = Arrays.copyOf(node4s[0], newCap * N4_STRIDE);
            }
        } else if (node4s[chunkIdx] == null) {
            node4s[chunkIdx] = new byte[N4_CHUNK * N4_STRIDE];
        }
        return id;
    }

    private void freeNode4Id(int id) {
        byte[] slab = node4s[id >>> N4_SHIFT];
        INT_LE.set(slab, (id & N4_MASK) * N4_STRIDE, n4Free);
        n4Free = id;
    }

    private int allocNode4Pair(int b1, int c1, int b2, int c2) {
        int id = allocNode4Id();
        byte[] slab = node4s[id >>> N4_SHIFT];
        int base = (id & N4_MASK) * N4_STRIDE;
        if (b1 < b2) {
            INT_LE.set(slab, base, b1 | (b2 << 8));
            INT_LE.set(slab, base + 4, c1);
            INT_LE.set(slab, base + 8, c2);
        } else {
            INT_LE.set(slab, base, b2 | (b1 << 8));
            INT_LE.set(slab, base + 4, c2);
            INT_LE.set(slab, base + 8, c1);
        }
        return makeHandle(TAG_NODE4, id);
    }

    private int allocNode16Id() {
        int id;
        if (n16Free >= 0) {
            id = n16Free;
            byte[] slab = node16s[id >>> N16_SHIFT];
            int base = (id & N16_MASK) * N16_STRIDE;
            n16Free = (int) INT_LE.get(slab, base);
            Arrays.fill(slab, base, base + N16_STRIDE, (byte) 0);
            return id;
        }
        id = n16Next++;
        int chunkIdx = id >>> N16_SHIFT;
        int local = id & N16_MASK;
        if (node16s == null) node16s = new byte[8][];
        if (chunkIdx >= node16s.length) node16s = Arrays.copyOf(node16s, node16s.length << 1);
        if (chunkIdx == 0) {
            if (node16s[0] == null) node16s[0] = new byte[4 * N16_STRIDE];
            else if (local >= node16s[0].length / N16_STRIDE) {
                int newCap = Math.min(N16_CHUNK, (node16s[0].length / N16_STRIDE) << 1);
                node16s[0] = Arrays.copyOf(node16s[0], newCap * N16_STRIDE);
            }
        } else if (node16s[chunkIdx] == null) {
            node16s[chunkIdx] = new byte[N16_CHUNK * N16_STRIDE];
        }
        return id;
    }

    private void freeNode16Id(int id) {
        byte[] slab = node16s[id >>> N16_SHIFT];
        INT_LE.set(slab, (id & N16_MASK) * N16_STRIDE, n16Free);
        n16Free = id;
    }

    private int allocNode48Id() {
        int id;
        if (n48Free >= 0) {
            id = n48Free;
            byte[] slab = node48s[id >>> N48_SHIFT];
            int base = (id & N48_MASK) * N48_STRIDE;
            n48Free = (int) INT_LE.get(slab, base);
            Arrays.fill(slab, base, base + N48_STRIDE, (byte) 0);
            return id;
        }
        id = n48Next++;
        int chunkIdx = id >>> N48_SHIFT;
        int local = id & N48_MASK;
        if (node48s == null) node48s = new byte[8][];
        if (chunkIdx >= node48s.length) node48s = Arrays.copyOf(node48s, node48s.length << 1);
        if (chunkIdx == 0) {
            if (node48s[0] == null) node48s[0] = new byte[2 * N48_STRIDE];
            else if (local >= node48s[0].length / N48_STRIDE) {
                int newCap = Math.min(N48_CHUNK, (node48s[0].length / N48_STRIDE) << 1);
                node48s[0] = Arrays.copyOf(node48s[0], newCap * N48_STRIDE);
            }
        } else if (node48s[chunkIdx] == null) {
            node48s[chunkIdx] = new byte[N48_CHUNK * N48_STRIDE];
        }
        return id;
    }

    private void freeNode48Id(int id) {
        byte[] slab = node48s[id >>> N48_SHIFT];
        INT_LE.set(slab, (id & N48_MASK) * N48_STRIDE, n48Free);
        n48Free = id;
    }

    private int allocNode256Id() {
        int id;
        if (n256Free >= 0) {
            id = n256Free;
            byte[] slab = node256s[id >>> N256_SHIFT];
            int base = (id & N256_MASK) * N256_STRIDE;
            n256Free = (int) INT_LE.get(slab, base);
            Arrays.fill(slab, base, base + N256_STRIDE, (byte) 0);
            return id;
        }
        id = n256Next++;
        int chunkIdx = id >>> N256_SHIFT;
        int local = id & N256_MASK;
        if (node256s == null) node256s = new byte[8][];
        if (chunkIdx >= node256s.length) node256s = Arrays.copyOf(node256s, node256s.length << 1);
        if (chunkIdx == 0) {
            if (node256s[0] == null) node256s[0] = new byte[N256_STRIDE];
            else if (local >= node256s[0].length / N256_STRIDE) {
                int newCap = Math.min(N256_CHUNK, (node256s[0].length / N256_STRIDE) << 1);
                node256s[0] = Arrays.copyOf(node256s[0], newCap * N256_STRIDE);
            }
        } else if (node256s[chunkIdx] == null) {
            node256s[chunkIdx] = new byte[N256_CHUNK * N256_STRIDE];
        }
        return id;
    }

    private void freeNode256Id(int id) {
        byte[] slab = node256s[id >>> N256_SHIFT];
        INT_LE.set(slab, (id & N256_MASK) * N256_STRIDE, n256Free);
        n256Free = id;
    }

    /* ===================== Node Child Mutation (Node4/16/48/256) ===================== */

    private void replaceChild(int tag, int id, int b, int child) {
        switch (tag) {
            case TAG_NODE4 -> {
                byte[] slab = node4s[id >>> N4_SHIFT];
                int base = (id & N4_MASK) * N4_STRIDE;
                int k = (int) INT_LE.get(slab, base);
                if ((k & 0xFF) == b) INT_LE.set(slab, base + 4, child);
                else if (((k >>> 8) & 0xFF) == b) INT_LE.set(slab, base + 8, child);
                else if (((k >>> 16) & 0xFF) == b) INT_LE.set(slab, base + 12, child);
                else INT_LE.set(slab, base + 16, child);
            }
            case TAG_NODE16 -> {
                byte[] slab = node16s[id >>> N16_SHIFT];
                int base = (id & N16_MASK) * N16_STRIDE;
                int cnt = node16Count(slab, base);
                for (int i = 0; i < cnt; i++) {
                    if ((slab[base + i] & 0xFF) == b) {
                        INT_LE.set(slab, base + 16 + (i << 2), child);
                        return;
                    }
                }
            }
            case TAG_NODE48 -> {
                byte[] slab = node48s[id >>> N48_SHIFT];
                int base = (id & N48_MASK) * N48_STRIDE;
                int slot = slab[base + 8 + b];
                INT_LE.set(slab, base + 264 + ((slot - 1) << 2), child);
            }
            case TAG_NODE256 -> {
                byte[] slab = node256s[id >>> N256_SHIFT];
                int base = (id & N256_MASK) * N256_STRIDE;
                INT_LE.set(slab, base + 4 + (b << 2), child);
            }
            default -> {}
        }
    }

    private int addChild(int tag, int id, int b, int child) {
        return switch (tag) {
            case TAG_NODE4 -> addChildNode4(id, b, child);
            case TAG_NODE16 -> addChildNode16(id, b, child);
            case TAG_NODE48 -> addChildNode48(id, b, child);
            case TAG_NODE256 -> addChildNode256(id, b, child);
            default -> throw new IllegalStateException("Unexpected tag: " + tag);
        };
    }

    private int addChildNode4(int id, int b, int child) {
        byte[] slab = node4s[id >>> N4_SHIFT];
        int base = (id & N4_MASK) * N4_STRIDE;
        int cnt = node4Count(slab, base);
        int k = (int) INT_LE.get(slab, base);
        if (cnt < 4) {
            int pos = 0;
            while (pos < cnt && ((k >>> (pos << 3)) & 0xFF) < b) {
                pos++;
            }
            for (int i = cnt; i > pos; i--) {
                INT_LE.set(slab, base + 4 + (i << 2), (int) INT_LE.get(slab, base + 4 + ((i - 1) << 2)));
            }
            INT_LE.set(slab, base + 4 + (pos << 2), child);
            int loMask = (pos == 0) ? 0 : (-1 >>> ((4 - pos) << 3));
            INT_LE.set(slab, base, (k & loMask) | (b << (pos << 3)) | ((k & ~loMask) << 8));
            return makeHandle(TAG_NODE4, id);
        }
        int c0 = (int) INT_LE.get(slab, base + 4);
        int c1 = (int) INT_LE.get(slab, base + 8);
        int c2 = (int) INT_LE.get(slab, base + 12);
        int c3 = (int) INT_LE.get(slab, base + 16);
        freeNode4Id(id);
        int n16Id = allocNode16Id();
        byte[] dst = node16s[n16Id >>> N16_SHIFT];
        int dBase = (n16Id & N16_MASK) * N16_STRIDE;
        LONG_LE.set(dst, dBase, Integer.toUnsignedLong(k));
        INT_LE.set(dst, dBase + 16, c0);
        INT_LE.set(dst, dBase + 20, c1);
        INT_LE.set(dst, dBase + 24, c2);
        INT_LE.set(dst, dBase + 28, c3);
        return addChildNode16(n16Id, b, child);
    }

    private int addChildNode16(int id, int b, int child) {
        byte[] slab = node16s[id >>> N16_SHIFT];
        int base = (id & N16_MASK) * N16_STRIDE;
        int cnt = node16Count(slab, base);
        if (cnt < 16) {
            int pos = 0;
            while (pos < cnt && (slab[base + pos] & 0xFF) < b) {
                pos++;
            }
            if (pos < cnt) {
                System.arraycopy(slab, base + pos, slab, base + pos + 1, cnt - pos);
                System.arraycopy(slab, base + 16 + (pos << 2), slab, base + 16 + ((pos + 1) << 2), (cnt - pos) << 2);
            }
            slab[base + pos] = (byte) b;
            INT_LE.set(slab, base + 16 + (pos << 2), child);
            return makeHandle(TAG_NODE16, id);
        }
        int n48Id = allocNode48Id();
        byte[] dst = node48s[n48Id >>> N48_SHIFT];
        int dBase = (n48Id & N48_MASK) * N48_STRIDE;
        for (int i = 0; i < 16; i++) {
            int kb = slab[base + i] & 0xFF;
            dst[dBase + 8 + kb] = (byte) (i + 1);
            INT_LE.set(dst, dBase + 264 + (i << 2), (int) INT_LE.get(slab, base + 16 + (i << 2)));
        }
        LONG_LE.set(dst, dBase, 0xFFFFL);
        freeNode16Id(id);
        return addChildNode48(n48Id, b, child);
    }

    private int addChildNode48(int id, int b, int child) {
        byte[] slab = node48s[id >>> N48_SHIFT];
        int base = (id & N48_MASK) * N48_STRIDE;
        long occ = (long) LONG_LE.get(slab, base);
        long freeBits = ~occ & 0xFFFF_FFFF_FFFFL;
        if (freeBits != 0L) {
            int slot = Long.numberOfTrailingZeros(freeBits);
            LONG_LE.set(slab, base, occ | (1L << slot));
            slab[base + 8 + b] = (byte) (slot + 1);
            INT_LE.set(slab, base + 264 + (slot << 2), child);
            return makeHandle(TAG_NODE48, id);
        }
        int n256Id = allocNode256Id();
        byte[] dst = node256s[n256Id >>> N256_SHIFT];
        int dBase = (n256Id & N256_MASK) * N256_STRIDE;
        for (int i = 0; i < 256; i++) {
            int slot = slab[base + 8 + i];
            if (slot != 0) {
                INT_LE.set(dst, dBase + 4 + (i << 2), (int) INT_LE.get(slab, base + 264 + ((slot - 1) << 2)));
            }
        }
        INT_LE.set(dst, dBase, 48);
        freeNode48Id(id);
        return addChildNode256(n256Id, b, child);
    }

    private int addChildNode256(int id, int b, int child) {
        byte[] slab = node256s[id >>> N256_SHIFT];
        int base = (id & N256_MASK) * N256_STRIDE;
        int cnt = (int) INT_LE.get(slab, base);
        INT_LE.set(slab, base, cnt + 1);
        INT_LE.set(slab, base + 4 + (b << 2), child);
        return makeHandle(TAG_NODE256, id);
    }

    private int removeChild(int tag, int id, int b) {
        return switch (tag) {
            case TAG_NODE4 -> removeChildNode4(id, b);
            case TAG_NODE16 -> removeChildNode16(id, b);
            case TAG_NODE48 -> removeChildNode48(id, b);
            case TAG_NODE256 -> removeChildNode256(id, b);
            default -> TAG_EMPTY;
        };
    }

    private int removeChildNode4(int id, int b) {
        byte[] slab = node4s[id >>> N4_SHIFT];
        int base = (id & N4_MASK) * N4_STRIDE;
        int cnt = node4Count(slab, base);
        int k = (int) INT_LE.get(slab, base);
        int pos = -1;
        for (int i = 0; i < cnt; i++) {
            if (((k >>> (i << 3)) & 0xFF) == b) {
                pos = i;
                break;
            }
        }
        if (pos < 0) {
            return makeHandle(TAG_NODE4, id);
        }
        for (int i = pos; i < cnt - 1; i++) {
            INT_LE.set(slab, base + 4 + (i << 2), (int) INT_LE.get(slab, base + 4 + ((i + 1) << 2)));
        }
        INT_LE.set(slab, base + 4 + ((cnt - 1) << 2), TAG_EMPTY);
        int loMask = (pos == 0) ? 0 : (-1 >>> ((4 - pos) << 3));
        int hiMask = (pos == 3) ? 0 : (-1 << ((pos + 1) << 3));
        int newK = (k & loMask) | ((k & hiMask) >>> 8);
        INT_LE.set(slab, base, newK);
        if (cnt - 1 == 1) {
            int onlyByte = newK & 0xFF;
            int onlyChild = (int) INT_LE.get(slab, base + 4);
            freeNode4Id(id);
            int cTag = onlyChild >>> TAG_SHIFT;
            int cId = onlyChild & ID_MASK;
            if (cTag == TAG_LEAF) {
                // Pull surviving leaf up past Node4: prepend onlyByte unless it is virtual terminator 0!
                if (onlyByte != 0) {
                    prependByteToLeafSuffix(cId, onlyByte);
                }
                return onlyChild;
            }
            if (cTag == TAG_NODE1) {
                byte[] cSlab = node1s[cId >>> N1_SHIFT];
                int cBase = (cId & N1_MASK) * N1_STRIDE;
                int cLen = (int) INT_LE.get(cSlab, cBase + 4);
                if (cLen < 16) {
                    long q0 = (long) LONG_LE.get(cSlab, cBase + 8);
                    long q1 = cLen > 8 ? (long) LONG_LE.get(cSlab, cBase + 16) : 0L;
                    long[] merged = concatPrefixes(((long) onlyByte) << 56, 0L, 1, q0, q1, cLen);
                    INT_LE.set(cSlab, cBase + 4, cLen + 1);
                    LONG_LE.set(cSlab, cBase + 8, merged[0]);
                    LONG_LE.set(cSlab, cBase + 16, merged[1]);
                    return onlyChild;
                }
            }
            return allocNode1(onlyChild, 1, ((long) onlyByte) << 56, 0L);
        }
        return makeHandle(TAG_NODE4, id);
    }

    private int removeChildNode16(int id, int b) {
        byte[] slab = node16s[id >>> N16_SHIFT];
        int base = (id & N16_MASK) * N16_STRIDE;
        int cnt = node16Count(slab, base);
        int pos = -1;
        for (int i = 0; i < cnt; i++) {
            if ((slab[base + i] & 0xFF) == b) {
                pos = i;
                break;
            }
        }
        if (pos < 0) {
            return makeHandle(TAG_NODE16, id);
        }
        int last = cnt - 1;
        if (pos < last) {
            System.arraycopy(slab, base + pos + 1, slab, base + pos, last - pos);
            System.arraycopy(slab, base + 16 + ((pos + 1) << 2), slab, base + 16 + (pos << 2), (last - pos) << 2);
        }
        slab[base + last] = 0;
        INT_LE.set(slab, base + 16 + (last << 2), TAG_EMPTY);
        if (last <= SHRINK_16_TO_4) {
            int n4Id = allocNode4Id();
            byte[] dst = node4s[n4Id >>> N4_SHIFT];
            int dBase = (n4Id & N4_MASK) * N4_STRIDE;
            int keys4 = 0;
            for (int i = 0; i < last; i++) {
                keys4 |= (slab[base + i] & 0xFF) << (i << 3);
                INT_LE.set(dst, dBase + 4 + (i << 2), (int) INT_LE.get(slab, base + 16 + (i << 2)));
            }
            INT_LE.set(dst, dBase, keys4);
            freeNode16Id(id);
            return makeHandle(TAG_NODE4, n4Id);
        }
        return makeHandle(TAG_NODE16, id);
    }

    private int removeChildNode48(int id, int b) {
        byte[] slab = node48s[id >>> N48_SHIFT];
        int base = (id & N48_MASK) * N48_STRIDE;
        int slot1 = slab[base + 8 + b];
        if (slot1 == 0) {
            return makeHandle(TAG_NODE48, id);
        }
        int slot = slot1 - 1;
        slab[base + 8 + b] = 0;
        INT_LE.set(slab, base + 264 + (slot << 2), TAG_EMPTY);
        long occ = ((long) LONG_LE.get(slab, base)) & ~(1L << slot);
        LONG_LE.set(slab, base, occ);
        if (Long.bitCount(occ) <= SHRINK_48_TO_16) {
            int n16Id = allocNode16Id();
            byte[] dst = node16s[n16Id >>> N16_SHIFT];
            int dBase = (n16Id & N16_MASK) * N16_STRIDE;
            int idx = 0;
            for (int kb = 0; kb < 256; kb++) {
                int s = slab[base + 8 + kb];
                if (s != 0) {
                    dst[dBase + idx] = (byte) kb;
                    INT_LE.set(dst, dBase + 16 + (idx << 2), (int) INT_LE.get(slab, base + 264 + ((s - 1) << 2)));
                    idx++;
                }
            }
            freeNode48Id(id);
            return makeHandle(TAG_NODE16, n16Id);
        }
        return makeHandle(TAG_NODE48, id);
    }

    private int removeChildNode256(int id, int b) {
        byte[] slab = node256s[id >>> N256_SHIFT];
        int base = (id & N256_MASK) * N256_STRIDE;
        if ((int) INT_LE.get(slab, base + 4 + (b << 2)) == TAG_EMPTY) {
            return makeHandle(TAG_NODE256, id);
        }
        INT_LE.set(slab, base + 4 + (b << 2), TAG_EMPTY);
        int cnt = ((int) INT_LE.get(slab, base)) - 1;
        INT_LE.set(slab, base, cnt);
        if (cnt <= SHRINK_256_TO_48) {
            int n48Id = allocNode48Id();
            byte[] dst = node48s[n48Id >>> N48_SHIFT];
            int dBase = (n48Id & N48_MASK) * N48_STRIDE;
            int slot = 0;
            for (int kb = 0; kb < 256; kb++) {
                int ch = (int) INT_LE.get(slab, base + 4 + (kb << 2));
                if (ch != TAG_EMPTY) {
                    dst[dBase + 8 + kb] = (byte) (slot + 1);
                    INT_LE.set(dst, dBase + 264 + (slot << 2), ch);
                    slot++;
                }
            }
            LONG_LE.set(dst, dBase, (1L << slot) - 1L);
            freeNode256Id(id);
            return makeHandle(TAG_NODE48, n48Id);
        }
        return makeHandle(TAG_NODE256, id);
    }

    /* ===================== Prefix & Node Utility Helpers ===================== */

    private int wrapNode1ChainAscii(int child, String s, int depth, int len) {
        int cur = child;
        int rem = len;
        while (rem > 0) {
            int chunk = Math.min(rem, 16);
            int start = depth + rem - chunk;
            long pfx0 = packAsciiBE64(s, start, Math.min(chunk, 8));
            long pfx1 = chunk > 8 ? packAsciiBE64(s, start + 8, chunk - 8) : 0L;
            cur = allocNode1(cur, chunk, pfx0, pfx1);
            rem -= chunk;
        }
        return cur;
    }

    private int wrapNode1ChainBytes(int child, byte[] enc, int depth, int len) {
        int cur = child;
        int rem = len;
        while (rem > 0) {
            int chunk = Math.min(rem, 16);
            int start = depth + rem - chunk;
            long pfx0 = packBytesBE64(enc, start, Math.min(chunk, 8));
            long pfx1 = chunk > 8 ? packBytesBE64(enc, start + 8, chunk - 8) : 0L;
            cur = allocNode1(cur, chunk, pfx0, pfx1);
            rem -= chunk;
        }
        return cur;
    }

    private static long packAsciiBE64(String s, int from, int count) {
        long w = 0L;
        for (int i = 0; i < count; i++) {
            w |= ((long) (s.charAt(from + i) & 0xFF)) << ((7 - i) << 3);
        }
        return w;
    }

    private static long packBytesBE64(byte[] b, int from, int count) {
        long w = 0L;
        for (int i = 0; i < count; i++) {
            w |= ((long) (b[from + i] & 0xFF)) << ((7 - i) << 3);
        }
        return w;
    }

    private static int firstMismatchNode1Ascii(String s, int slen, int depth, int len, long pfx0, long pfx1) {
        for (int i = 0; i < len; i++) {
            int kb = (depth + i < slen) ? s.charAt(depth + i) : 0;
            if (kb != node1ByteAt(pfx0, pfx1, i)) {
                return i;
            }
        }
        return len;
    }

    private static int firstMismatchNode1Bytes(byte[] enc, int elen, int depth, int len, long pfx0, long pfx1) {
        for (int i = 0; i < len; i++) {
            int kb = (depth + i < elen) ? (enc[depth + i] & 0xFF) : 0;
            if (kb != node1ByteAt(pfx0, pfx1, i)) {
                return i;
            }
        }
        return len;
    }

    private static int node1ByteAt(long pfx0, long pfx1, int i) {
        return i < 8
                ? (int) ((pfx0 >>> ((7 - i) << 3)) & 0xFFL)
                : (int) ((pfx1 >>> ((15 - i) << 3)) & 0xFFL);
    }

    private static long extractNode1Slice(long pfx0, long pfx1, int from, int count) {
        long w = 0L;
        for (int i = 0; i < count; i++) {
            w |= ((long) node1ByteAt(pfx0, pfx1, from + i)) << ((7 - i) << 3);
        }
        return w;
    }

    private static long maskPrefixBE64(long word, int len) {
        if (len <= 0) return 0L;
        if (len >= 8) return word;
        return word & (-1L << ((8 - len) << 3));
    }

    private static long[] concatPrefixes(long p0, long p1, int len1, long q0, long q1, int len2) {
        long r0 = 0L;
        long r1 = 0L;
        int total = len1 + len2;
        for (int i = 0; i < total; i++) {
            int b = (i < len1) ? node1ByteAt(p0, p1, i) : node1ByteAt(q0, q1, i - len1);
            if (i < 8) {
                r0 |= ((long) b) << ((7 - i) << 3);
            } else {
                r1 |= ((long) b) << ((15 - i) << 3);
            }
        }
        return new long[]{r0, r1};
    }

    private static int node4Count(byte[] slab, int base) {
        int c = 0;
        while (c < 4 && (int) INT_LE.get(slab, base + 4 + (c << 2)) != TAG_EMPTY) c++;
        return c;
    }

    private static int node16Count(byte[] slab, int base) {
        int c = 0;
        while (c < 16 && (int) INT_LE.get(slab, base + 16 + (c << 2)) != TAG_EMPTY) c++;
        return c;
    }

    /* ===================== EntrySet & Iterator ===================== */

    @Override
    public Set<Map.Entry<String, V>> entrySet() {
        return new EntrySet();
    }

    private final class EntrySet extends AbstractSet<Map.Entry<String, V>> {
        @Override
        public int size() {
            return StringArenaArtMap.this.size;
        }

        @Override
        public void clear() {
            StringArenaArtMap.this.clear();
        }

        @Override
        public boolean contains(Object o) {
            if (!(o instanceof Map.Entry<?, ?> e) || !(e.getKey() instanceof String k)) {
                return false;
            }
            int leafId = findLeafId(k);
            if (leafId < 0) {
                return false;
            }
            return Objects.equals(leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK], e.getValue());
        }

        @Override
        public boolean remove(Object o) {
            if (!(o instanceof Map.Entry<?, ?> e) || !(e.getKey() instanceof String k)) {
                return false;
            }
            int leafId = findLeafId(k);
            if (leafId < 0) {
                return false;
            }
            if (!Objects.equals(leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK], e.getValue())) {
                return false;
            }
            StringArenaArtMap.this.remove(k);
            return true;
        }

        @Override
        public Iterator<Map.Entry<String, V>> iterator() {
            return new EntryIterator();
        }
    }

    private final class EntryIterator implements Iterator<Map.Entry<String, V>> {
        private final java.util.ArrayList<Map.Entry<String, V>> snapshot;
        private int idx;
        private String lastKey;
        private boolean canRemove;

        EntryIterator() {
            this.snapshot = new java.util.ArrayList<>(size);
            forEach((k, v) -> snapshot.add(new MapEntry(k, v)));
        }

        @Override
        public boolean hasNext() {
            return idx < snapshot.size();
        }

        @Override
        public Map.Entry<String, V> next() {
            if (idx >= snapshot.size()) {
                throw new NoSuchElementException();
            }
            Map.Entry<String, V> e = snapshot.get(idx++);
            lastKey = e.getKey();
            canRemove = true;
            return e;
        }

        @Override
        public void remove() {
            if (!canRemove) {
                throw new IllegalStateException();
            }
            StringArenaArtMap.this.remove(lastKey);
            canRemove = false;
        }
    }

    private final class MapEntry implements Map.Entry<String, V> {
        private final String key;
        private V value;

        MapEntry(String key, V value) {
            this.key = key;
            this.value = value;
        }

        @Override
        public String getKey() {
            return key;
        }

        @Override
        public V getValue() {
            return value;
        }

        @Override
        public V setValue(V newValue) {
            V prev = StringArenaArtMap.this.put(key, newValue);
            this.value = newValue;
            return prev;
        }

        @Override
        public boolean equals(Object o) {
            return o instanceof Map.Entry<?, ?> e
                    && Objects.equals(key, e.getKey())
                    && Objects.equals(value, e.getValue());
        }

        @Override
        public int hashCode() {
            return Objects.hashCode(key) ^ Objects.hashCode(value);
        }
    }
}

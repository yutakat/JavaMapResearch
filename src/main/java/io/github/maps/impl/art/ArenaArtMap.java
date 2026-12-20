package io.github.maps.impl.art;

import io.github.maps.impl.hot.KeyEncoder;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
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
 * Arena-packed Adaptive Radix Tree ({@code ArenaArtMap}) using chunked {@code byte[][]} node slabs,
 * 32-bit tagged handles ({@code (tag << 29) | nodeId}), dedicated {@code Node1} path-compression
 * nodes, and flat {@code Object[][]} leaf key/value arenas.
 *
 * <p>Eliminates per-entry {@code Leaf<K,V>} wrapper objects (24 B &rarr; 8 B/entry) and JVM object
 * headers/child-array indirections on inner nodes, while keeping all inner nodes invisible to GC:
 * <ul>
 *   <li>{@code Leaf}: chunked {@code Object[][] leafKV} ({@code 8 B/entry}; absorbs full key suffix).</li>
 *   <li>{@code Node1}: {@code 24 B} in {@code byte[][] node1s} ({@code child(4), len(4), pfx0(8), pfx1(8)})
 *       storing exact 1..16 byte compressed paths (chained for {@code > 16 B} prefixes; never points directly to a leaf).</li>
 *   <li>{@code Node4}: {@code 20 B} in {@code byte[][] node4s} ({@code keys(4), c0..c3(16)}).</li>
 *   <li>{@code Node16}: {@code 80 B} in {@code byte[][] node16s} ({@code keys0(8), keys1(8), c0..c15(64)}, 2&times;64-bit SWAR).</li>
 *   <li>{@code Node48}: {@code 456 B} in {@code byte[][] node48s} ({@code occupiedMask(8), childIndex(256), c0..c47(192)}).</li>
 *   <li>{@code Node256}: {@code 1,028 B} in {@code byte[][] node256s} ({@code count(4), c0..c255(1024)}).</li>
 * </ul>
 *
 * <p>Freed node slots are chained via an O(1) intrusive free-list inside the slab bytes, achieving
 * {@code 0 B/op} allocation on steady-state {@code removeAndReinsert} churn.
 */
public final class ArenaArtMap<K, V> extends AbstractMap<K, V> {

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

    private static final byte KEY_CUSTOM = 0;
    private static final byte KEY_INT = 1;
    private static final byte KEY_LONG = 2;
    private static final byte KEY_STRING = 3;

    // Chunk geometries (chunk 0 grows lazily up to CHUNK size so small maps stay lean)
    private static final int LEAF_SHIFT = 11; // 2048 entries / chunk = 16 KiB
    private static final int LEAF_CHUNK = 1 << LEAF_SHIFT;
    private static final int LEAF_MASK = LEAF_CHUNK - 1;

    private static final int N1_STRIDE = 24; // child(4), len(4), pfx0(8), pfx1(8)
    private static final int N1_SHIFT = 9;   // 512 nodes / chunk = 12 KiB
    private static final int N1_CHUNK = 1 << N1_SHIFT;
    private static final int N1_MASK = N1_CHUNK - 1;

    private static final int N4_STRIDE = 20; // keys(4), c0..c3(16)
    private static final int N4_SHIFT = 10;  // 1024 nodes / chunk = 20 KiB
    private static final int N4_CHUNK = 1 << N4_SHIFT;
    private static final int N4_MASK = N4_CHUNK - 1;

    private static final int N16_STRIDE = 80; // keys0(8), keys1(8), c0..c15(64)
    private static final int N16_SHIFT = 8;   // 256 nodes / chunk = 20 KiB
    private static final int N16_CHUNK = 1 << N16_SHIFT;
    private static final int N16_MASK = N16_CHUNK - 1;

    private static final int N48_STRIDE = 456; // occupiedMask(8), childIndex(256), c0..c47(192)
    private static final int N48_SHIFT = 6;    // 64 nodes / chunk = 28.5 KiB
    private static final int N48_CHUNK = 1 << N48_SHIFT;
    private static final int N48_MASK = N48_CHUNK - 1;

    private static final int N256_STRIDE = 1028; // count(4), c0..c255(1024)
    private static final int N256_SHIFT = 5;     // 32 nodes / chunk = 32 KiB
    private static final int N256_CHUNK = 1 << N256_SHIFT;
    private static final int N256_MASK = N256_CHUNK - 1;

    private static final int SHRINK_16_TO_4 = 3;
    private static final int SHRINK_48_TO_16 = 12;
    private static final int SHRINK_256_TO_48 = 37;

    private static final long SWAR_ONES = 0x0101_0101_0101_0101L;
    private static final long SWAR_HIGHS = 0x8080_8080_8080_8080L;
    /** Exact carry-free SWAR 8-lane movemask multiplier: maps bit 8k -> bit 56+k. */
    private static final long SWAR_MOVEMASK = 0x0102_0408_1020_4080L;

    /**
     * Enables 128-bit SIMD ({@code ByteVector.SPECIES_128}) on {@code Node16} when
     * {@code jdk.incubator.vector} is present (constant-folded by HotSpot C2; zero-flag fallback
     * uses branchless 16-bit SWAR movemask).
     */
    public static final boolean VECTOR_NODE16_ENABLED = detectVectorModule();

    private static boolean detectVectorModule() {
        if (Boolean.getBoolean("io.github.maps.art.disableVector")) {
            return false;
        }
        try {
            Class.forName("jdk.incubator.vector.ByteVector");
            return true;
        } catch (Throwable t) {
            return false;
        }
    }

    private KeyEncoder<K> encoder;
    private int root;
    private int size;
    private byte keyKind;
    private boolean allFastKeys = true;

    // Flat leaf arena: Object[chunk][(localId << 1)] = K, [+1] = V
    private Object[][] leafKV;
    private int leafNext;
    private int[] freeLeaves;
    private int freeLeafCount;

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

    // Reusable mutation-result carrier fields (zero per-op allocation)
    private V oldValue;
    private boolean found;

    public ArenaArtMap() {
    }

    public ArenaArtMap(KeyEncoder<K> encoder) {
        this.encoder = Objects.requireNonNull(encoder, "encoder");
    }

    public static <K, V> ArenaArtMap<K, V> fromArrays(K[] keys, V[] values) {
        if (keys.length != values.length) {
            throw new IllegalArgumentException("keys and values length mismatch");
        }
        ArenaArtMap<K, V> map = new ArenaArtMap<>();
        int n = keys.length;
        if (n == 0) {
            return map;
        }
        map.resolveEncoder(keys[0]);
        for (int i = 0; i < n; i++) {
            map.put(keys[i], values[i]);
        }
        return map;
    }

    public static <K, V> ArenaArtMap<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
        ArenaArtMap<K, V> map = new ArenaArtMap<>();
        int n = entries.length;
        if (n == 0) {
            return map;
        }
        map.resolveEncoder(entries[0].getKey());
        for (int i = 0; i < n; i++) {
            Map.Entry<K, V> e = entries[i];
            map.put(e.getKey(), e.getValue());
        }
        return map;
    }

    @SuppressWarnings("unchecked")
    private KeyEncoder<K> resolveEncoder(K sampleKey) {
        KeyEncoder<K> enc = this.encoder;
        if (enc != null) {
            return enc;
        }
        Objects.requireNonNull(sampleKey, "ArenaArtMap does not support null keys");
        if (sampleKey instanceof Integer) {
            this.keyKind = KEY_INT;
            this.encoder = (KeyEncoder<K>) KeyEncoder.INTEGER;
        } else if (sampleKey instanceof Long) {
            this.keyKind = KEY_LONG;
            this.encoder = (KeyEncoder<K>) KeyEncoder.LONG;
        } else if (sampleKey instanceof String) {
            this.keyKind = KEY_STRING;
            this.encoder = (KeyEncoder<K>) KeyEncoder.STRING;
        } else {
            throw new IllegalArgumentException(
                    "No default KeyEncoder for key type " + sampleKey.getClass().getName()
                            + "; pass a custom KeyEncoder<K> to ArenaArtMap(KeyEncoder)");
        }
        return this.encoder;
    }

    private boolean isCompatibleKey(Object key) {
        return switch (keyKind) {
            case KEY_INT -> key instanceof Integer;
            case KEY_LONG -> key instanceof Long;
            case KEY_STRING -> key instanceof String;
            default -> true;
        };
    }

    private static int makeHandle(int tag, int id) {
        return (tag << TAG_SHIFT) | id;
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
        return (V) leafKV[leafId >>> LEAF_SHIFT][((leafId & LEAF_MASK) << 1) + 1];
    }

    /** Diagnostic live node counts: {@code [n1, n4, n16, n48, n256]} (allocated slots). */
    public String nodeStats() {
        int[] counts = new int[5];
        if (root != TAG_EMPTY) {
            countNodes(root, counts);
        }
        return String.format("N1=%d N4=%d N16=%d N48=%d N256=%d",
                counts[0], counts[1], counts[2], counts[3], counts[4]);
    }

    private void countNodes(int handle, int[] c) {
        int tag = handle >>> TAG_SHIFT;
        int id = handle & ID_MASK;
        switch (tag) {
            case TAG_LEAF -> {}
            case TAG_NODE1 -> {
                c[0]++;
                countNodes((int) INT_LE.get(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE), c);
            }
            case TAG_NODE4 -> {
                c[1]++;
                byte[] slab = node4s[id >>> N4_SHIFT];
                int base = (id & N4_MASK) * N4_STRIDE;
                for (int i = 0; i < 4; i++) {
                    int ch = (int) INT_LE.get(slab, base + 4 + (i << 2));
                    if (ch != TAG_EMPTY) countNodes(ch, c);
                }
            }
            case TAG_NODE16 -> {
                c[2]++;
                byte[] slab = node16s[id >>> N16_SHIFT];
                int base = (id & N16_MASK) * N16_STRIDE;
                for (int i = 0; i < 16; i++) {
                    int ch = (int) INT_LE.get(slab, base + 16 + (i << 2));
                    if (ch != TAG_EMPTY) countNodes(ch, c);
                }
            }
            case TAG_NODE48 -> {
                c[3]++;
                byte[] slab = node48s[id >>> N48_SHIFT];
                int base = (id & N48_MASK) * N48_STRIDE;
                long occ = (long) LONG_LE.get(slab, base);
                while (occ != 0L) {
                    int slot = Long.numberOfTrailingZeros(occ);
                    countNodes((int) INT_LE.get(slab, base + 264 + (slot << 2)), c);
                    occ &= occ - 1L;
                }
            }
            case TAG_NODE256 -> {
                c[4]++;
                byte[] slab = node256s[id >>> N256_SHIFT];
                int base = (id & N256_MASK) * N256_STRIDE;
                for (int i = 0; i < 256; i++) {
                    int ch = (int) INT_LE.get(slab, base + 4 + (i << 2));
                    if (ch != TAG_EMPTY) countNodes(ch, c);
                }
            }
            default -> {}
        }
    }

    @Override
    public boolean containsKey(Object key) {
        return findLeafId(key) >= 0;
    }

    /**
     * Zero-allocation lookup returning the leaf's {@code nodeId}, or {@code -1} if absent.
     * Kept well below HotSpot C2 {@code FreqInlineSize = 325} bytes.
     */
    @SuppressWarnings("unchecked")
    private int findLeafId(Object key) {
        int cur = this.root;
        if (key == null || cur == TAG_EMPTY || !isCompatibleKey(key)) {
            return -1;
        }
        KeyEncoder<K> enc = this.encoder;
        K k = (K) key;
        if (!this.allFastKeys) {
            return findLeafIdSlow(cur, k, enc);
        }
        int depth = 0;
        while (true) {
            int tag = cur >>> TAG_SHIFT;
            int id = cur & ID_MASK;
            if (tag == TAG_LEAF) {
                Object lk = leafKV[id >>> LEAF_SHIFT][(id & LEAF_MASK) << 1];
                return (lk == k || lk.equals(k)) ? id : -1;
            }
            if (tag == TAG_NODE1) {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = matchNode1Fast(slab, base, k, depth, enc);
                if (len < 0) {
                    return -1;
                }
                depth += len;
                cur = (int) INT_LE.get(slab, base);
            } else {
                int b = enc.byteAtFast(k, depth) & 0xFF;
                cur = findChild(tag, id, b);
                if (cur == TAG_EMPTY) {
                    return -1;
                }
                depth++;
            }
        }
    }

    private static <K> int matchNode1Fast(byte[] slab, int base, K k, int depth, KeyEncoder<K> enc) {
        int len = (int) INT_LE.get(slab, base + 4);
        long pfx0 = (long) LONG_LE.get(slab, base + 8);
        int c0 = Math.min(len, 8);
        long d0 = enc.loadBE64Fast(k, depth) ^ pfx0;
        if ((d0 >>> ((8 - c0) << 3)) != 0L) {
            return -1;
        }
        if (len > 8) {
            long pfx1 = (long) LONG_LE.get(slab, base + 16);
            long d1 = enc.loadBE64Fast(k, depth + 8) ^ pfx1;
            if ((d1 >>> ((16 - len) << 3)) != 0L) {
                return -1;
            }
        }
        return len;
    }

    private int findLeafIdSlow(int cur, K k, KeyEncoder<K> enc) {
        int depth = 0;
        while (true) {
            int tag = cur >>> TAG_SHIFT;
            int id = cur & ID_MASK;
            if (tag == TAG_LEAF) {
                Object lk = leafKV[id >>> LEAF_SHIFT][(id & LEAF_MASK) << 1];
                return (lk == k || lk.equals(k)) ? id : -1;
            }
            if (tag == TAG_NODE1) {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = (int) INT_LE.get(slab, base + 4);
                long pfx0 = (long) LONG_LE.get(slab, base + 8);
                int c0 = Math.min(len, 8);
                long d0 = enc.loadBE64(k, depth) ^ pfx0;
                if ((d0 >>> ((8 - c0) << 3)) != 0L) {
                    return -1;
                }
                if (len > 8) {
                    long pfx1 = (long) LONG_LE.get(slab, base + 16);
                    long d1 = enc.loadBE64(k, depth + 8) ^ pfx1;
                    if ((d1 >>> ((16 - len) << 3)) != 0L) {
                        return -1;
                    }
                }
                depth += len;
                cur = (int) INT_LE.get(slab, base);
            } else {
                int b = enc.byteAt(k, depth);
                cur = findChild(tag, id, b);
                if (cur == TAG_EMPTY) {
                    return -1;
                }
                depth++;
            }
        }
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
            return VECTOR_NODE16_ENABLED
                    ? VectorNode16Helper.findChildNode16(slab, base, b)
                    : findChildNode16Swar(slab, base, b);
        }
        return findChildLarge(tag, id, b);
    }

    /**
     * Branchless 2x64-bit SWAR movemask lookup for {@code Node16} (zero-flag fallback when
     * {@code jdk.incubator.vector} is unavailable).
     */
    public static int findChildNode16Swar(byte[] slab, int base, int b) {
        long broadcast = (b & 0xFFL) * SWAR_ONES;
        long x0 = ((long) LONG_LE.get(slab, base)) ^ broadcast;
        long x1 = ((long) LONG_LE.get(slab, base + 8)) ^ broadcast;
        long m0 = (x0 - SWAR_ONES) & ~x0 & SWAR_HIGHS;
        long m1 = (x1 - SWAR_ONES) & ~x1 & SWAR_HIGHS;
        int bits = (int) (((m0 >>> 7) * SWAR_MOVEMASK) >>> 56)
                | ((int) (((m1 >>> 7) * SWAR_MOVEMASK) >>> 48) & 0xFF00);
        return bits != 0
                ? (int) INT_LE.get(slab, base + 16 + (Integer.numberOfTrailingZeros(bits) << 2))
                : TAG_EMPTY;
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

    @Override
    public V put(K key, V value) {
        Objects.requireNonNull(key, "ArenaArtMap does not support null keys");
        KeyEncoder<K> enc = resolveEncoder(key);
        if (allFastKeys && !enc.isFastKey(key)) {
            allFastKeys = false;
        }
        if (root == TAG_EMPTY) {
            root = allocLeaf(key, value);
            size = 1;
            return null;
        }
        oldValue = null;
        found = false;
        root = insert(root, key, value, 0, enc, allFastKeys);
        if (!found) {
            size++;
            return null;
        }
        V prev = oldValue;
        oldValue = null;
        return prev;
    }

    @SuppressWarnings("unchecked")
    private int insert(int handle, K key, V value, int depth, KeyEncoder<K> enc, boolean fast) {
        int tag = handle >>> TAG_SHIFT;
        int id = handle & ID_MASK;
        if (tag == TAG_LEAF) {
            Object[] chunk = leafKV[id >>> LEAF_SHIFT];
            int off = (id & LEAF_MASK) << 1;
            K lk = (K) chunk[off];
            if (lk == key || lk.equals(key)) {
                oldValue = (V) chunk[off + 1];
                chunk[off + 1] = value;
                found = true;
                return handle;
            }
            // Lazy expansion: split single leaf at first differing byte d >= depth
            int d = firstDiffByte(enc, lk, key, depth, fast);
            int bOld = byteAt(enc, lk, d, fast);
            int bNew = byteAt(enc, key, d, fast);
            int newLeaf = allocLeaf(key, value);
            int branch = allocNode4Pair(bOld, handle, bNew, newLeaf);
            if (d > depth) {
                return wrapNode1Chain(enc, lk, depth, d, branch, fast);
            }
            return branch;
        }

        if (tag == TAG_NODE1) {
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int child = (int) INT_LE.get(slab, base);
            int len = (int) INT_LE.get(slab, base + 4);
            long pfx0 = (long) LONG_LE.get(slab, base + 8);
            long pfx1 = (long) LONG_LE.get(slab, base + 16);

            int mismatch = firstMismatchNode1(enc, key, depth, len, pfx0, pfx1, fast);
            if (mismatch < len) {
                int bOld = prefixByteAt(pfx0, pfx1, mismatch);
                int bNew = byteAt(enc, key, depth + mismatch, fast);
                int newLeaf = allocLeaf(key, value);
                int remLen = len - mismatch - 1;

                if (mismatch == 0) {
                    int oldBranch;
                    if (remLen == 0) {
                        freeNode1(id);
                        oldBranch = child;
                    } else {
                        // Reuse this Node1 for remaining suffix [1..len)
                        writeShiftedNode1(slab, base, child, remLen, pfx0, pfx1, 1);
                        oldBranch = handle;
                    }
                    return allocNode4Pair(bOld, oldBranch, bNew, newLeaf);
                }

                // mismatch > 0: keep this Node1 as the shared top prefix [0..mismatch)
                int oldBranch;
                if (remLen == 0) {
                    oldBranch = child;
                } else {
                    oldBranch = allocShiftedNode1(child, remLen, pfx0, pfx1, mismatch + 1);
                }
                int branch = allocNode4Pair(bOld, oldBranch, bNew, newLeaf);
                // Re-fetch slab in case allocShiftedNode1 grew chunk 0 of node1s!
                byte[] curSlab = node1s[id >>> N1_SHIFT];
                INT_LE.set(curSlab, base, branch);
                INT_LE.set(curSlab, base + 4, mismatch);
                if (mismatch <= 8) {
                    LONG_LE.set(curSlab, base + 8, maskTopBytes(pfx0, mismatch));
                    LONG_LE.set(curSlab, base + 16, 0L);
                } else {
                    LONG_LE.set(curSlab, base + 8, pfx0);
                    LONG_LE.set(curSlab, base + 16, maskTopBytes(pfx1, mismatch - 8));
                }
                return handle;
            }

            int updated = insert(child, key, value, depth + len, enc, fast);
            if (updated != child) {
                // Re-fetch slab in case recursive insert grew chunk 0 of node1s!
                INT_LE.set(node1s[id >>> N1_SHIFT], base, updated);
            }
            return handle;
        }

        int b = byteAt(enc, key, depth, fast);
        int child = findChild(tag, id, b);
        if (child == TAG_EMPTY) {
            int newLeaf = allocLeaf(key, value);
            return addChild(tag, id, b, newLeaf);
        }
        int updated = insert(child, key, value, depth + 1, enc, fast);
        if (updated != child) {
            replaceChild(tag, id, b, updated);
        }
        return handle;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V remove(Object key) {
        if (key == null || root == TAG_EMPTY || !isCompatibleKey(key)) {
            return null;
        }
        KeyEncoder<K> enc = this.encoder;
        K k = (K) key;
        oldValue = null;
        found = false;
        root = delete(root, k, 0, enc, allFastKeys);
        if (!found) {
            return null;
        }
        size--;
        V prev = oldValue;
        oldValue = null;
        return prev;
    }

    @SuppressWarnings("unchecked")
    private int delete(int handle, K key, int depth, KeyEncoder<K> enc, boolean fast) {
        int tag = handle >>> TAG_SHIFT;
        int id = handle & ID_MASK;
        if (tag == TAG_LEAF) {
            Object[] chunk = leafKV[id >>> LEAF_SHIFT];
            int off = (id & LEAF_MASK) << 1;
            K lk = (K) chunk[off];
            if (lk == key || lk.equals(key)) {
                oldValue = (V) chunk[off + 1];
                found = true;
                freeLeaf(id);
                return TAG_EMPTY;
            }
            return handle;
        }

        if (tag == TAG_NODE1) {
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            int child = (int) INT_LE.get(slab, base);
            int len = (int) INT_LE.get(slab, base + 4);
            long pfx0 = (long) LONG_LE.get(slab, base + 8);
            long pfx1 = (long) LONG_LE.get(slab, base + 16);

            if (firstMismatchNode1(enc, key, depth, len, pfx0, pfx1, fast) < len) {
                return handle;
            }
            int updated = delete(child, key, depth + len, enc, fast);
            if (!found) {
                return handle;
            }
            int updTag = updated >>> TAG_SHIFT;
            if (updated == TAG_EMPTY || updTag == TAG_LEAF) {
                // Lazy-expansion collapse: Node1 never points directly to a Leaf!
                freeNode1(id);
                return updated;
            }
            if (updTag == TAG_NODE1) {
                int childId = updated & ID_MASK;
                byte[] cSlab = node1s[childId >>> N1_SHIFT];
                int cBase = (childId & N1_MASK) * N1_STRIDE;
                int cLen = (int) INT_LE.get(cSlab, cBase + 4);
                if (len + cLen <= 16) {
                    int grandChild = (int) INT_LE.get(cSlab, cBase);
                    long cPfx0 = (long) LONG_LE.get(cSlab, cBase + 8);
                    long cPfx1 = (long) LONG_LE.get(cSlab, cBase + 16);
                    mergeNode1InPlace(node1s[id >>> N1_SHIFT], base, grandChild, len, pfx0, pfx1, cLen, cPfx0, cPfx1);
                    freeNode1(childId);
                    return handle;
                }
            }
            if (updated != child) {
                INT_LE.set(node1s[id >>> N1_SHIFT], base, updated);
            }
            return handle;
        }

        int b = byteAt(enc, key, depth, fast);
        int child = findChild(tag, id, b);
        if (child == TAG_EMPTY) {
            return handle;
        }
        int updated = delete(child, key, depth + 1, enc, fast);
        if (!found) {
            return handle;
        }
        if (updated == TAG_EMPTY) {
            return removeChild(tag, id, b);
        }
        if (updated != child) {
            replaceChild(tag, id, b, updated);
        }
        return handle;
    }

    @Override
    public void clear() {
        root = TAG_EMPTY;
        size = 0;
        allFastKeys = true;
        oldValue = null;
        found = false;
        leafKV = null;
        leafNext = 0;
        freeLeaves = null;
        freeLeafCount = 0;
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
    }

    @Override
    public void forEach(BiConsumer<? super K, ? super V> action) {
        Objects.requireNonNull(action, "action");
        if (root != TAG_EMPTY) {
            forEachHandle(root, action);
        }
    }

    @SuppressWarnings("unchecked")
    private void forEachHandle(int handle, BiConsumer<? super K, ? super V> action) {
        int tag = handle >>> TAG_SHIFT;
        int id = handle & ID_MASK;
        switch (tag) {
            case TAG_LEAF -> {
                Object[] chunk = leafKV[id >>> LEAF_SHIFT];
                int off = (id & LEAF_MASK) << 1;
                action.accept((K) chunk[off], (V) chunk[off + 1]);
            }
            case TAG_NODE1 -> {
                int child = (int) INT_LE.get(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE);
                forEachHandle(child, action);
            }
            case TAG_NODE4 -> {
                byte[] slab = node4s[id >>> N4_SHIFT];
                int base = (id & N4_MASK) * N4_STRIDE;
                for (int i = 0; i < 4; i++) {
                    int ch = (int) INT_LE.get(slab, base + 4 + (i << 2));
                    if (ch == TAG_EMPTY) break;
                    forEachHandle(ch, action);
                }
            }
            case TAG_NODE16 -> {
                byte[] slab = node16s[id >>> N16_SHIFT];
                int base = (id & N16_MASK) * N16_STRIDE;
                for (int i = 0; i < 16; i++) {
                    int ch = (int) INT_LE.get(slab, base + 16 + (i << 2));
                    if (ch == TAG_EMPTY) break;
                    forEachHandle(ch, action);
                }
            }
            case TAG_NODE48 -> {
                byte[] slab = node48s[id >>> N48_SHIFT];
                int base = (id & N48_MASK) * N48_STRIDE;
                for (int b = 0; b < 256; b++) {
                    int slot = slab[base + 8 + b];
                    if (slot != 0) {
                        int ch = (int) INT_LE.get(slab, base + 264 + ((slot - 1) << 2));
                        forEachHandle(ch, action);
                    }
                }
            }
            default -> {
                byte[] slab = node256s[id >>> N256_SHIFT];
                int base = (id & N256_MASK) * N256_STRIDE;
                for (int b = 0; b < 256; b++) {
                    int ch = (int) INT_LE.get(slab, base + 4 + (b << 2));
                    if (ch != TAG_EMPTY) {
                        forEachHandle(ch, action);
                    }
                }
            }
        }
    }

    @Override
    public Set<Map.Entry<K, V>> entrySet() {
        return new EntrySet();
    }

    /* ===================== Leaf Arena ===================== */

    private int allocLeaf(K key, V value) {
        int id;
        if (freeLeafCount > 0) {
            id = freeLeaves[--freeLeafCount];
        } else {
            id = leafNext++;
            int chunkIdx = id >>> LEAF_SHIFT;
            int local = id & LEAF_MASK;
            if (leafKV == null) {
                leafKV = new Object[4][];
                leafKV[0] = new Object[16 << 1];
            } else if (chunkIdx == 0) {
                int cap = leafKV[0].length >>> 1;
                if (local >= cap) {
                    int newCap = Math.min(LEAF_CHUNK, cap << 2);
                    leafKV[0] = Arrays.copyOf(leafKV[0], newCap << 1);
                }
            } else {
                if (chunkIdx >= leafKV.length) {
                    leafKV = Arrays.copyOf(leafKV, leafKV.length << 1);
                }
                if (leafKV[chunkIdx] == null) {
                    leafKV[chunkIdx] = new Object[LEAF_CHUNK << 1];
                }
            }
        }
        Object[] chunk = leafKV[id >>> LEAF_SHIFT];
        int off = (id & LEAF_MASK) << 1;
        chunk[off] = key;
        chunk[off + 1] = value;
        return makeHandle(TAG_LEAF, id);
    }

    private void freeLeaf(int id) {
        Object[] chunk = leafKV[id >>> LEAF_SHIFT];
        int off = (id & LEAF_MASK) << 1;
        chunk[off] = null;
        chunk[off + 1] = null;
        if (freeLeaves == null) {
            freeLeaves = new int[16];
        } else if (freeLeafCount == freeLeaves.length) {
            freeLeaves = Arrays.copyOf(freeLeaves, freeLeafCount << 1);
        }
        freeLeaves[freeLeafCount++] = id;
    }

    /* ===================== Node1 Arena (24 B) ===================== */

    private int allocNode1Id() {
        if (n1Free >= 0) {
            int id = n1Free;
            byte[] slab = node1s[id >>> N1_SHIFT];
            n1Free = (int) INT_LE.get(slab, (id & N1_MASK) * N1_STRIDE);
            return id;
        }
        int id = n1Next++;
        int chunkIdx = id >>> N1_SHIFT;
        int local = id & N1_MASK;
        if (node1s == null) {
            node1s = new byte[4][];
            node1s[0] = new byte[8 * N1_STRIDE];
        } else if (chunkIdx == 0) {
            int cap = node1s[0].length / N1_STRIDE;
            if (local >= cap) {
                int newCap = Math.min(N1_CHUNK, cap << 2);
                node1s[0] = Arrays.copyOf(node1s[0], newCap * N1_STRIDE);
            }
        } else {
            if (chunkIdx >= node1s.length) {
                node1s = Arrays.copyOf(node1s, node1s.length << 1);
            }
            if (node1s[chunkIdx] == null) {
                node1s[chunkIdx] = new byte[N1_CHUNK * N1_STRIDE];
            }
        }
        return id;
    }

    private void freeNode1(int id) {
        byte[] slab = node1s[id >>> N1_SHIFT];
        INT_LE.set(slab, (id & N1_MASK) * N1_STRIDE, n1Free);
        n1Free = id;
    }

    private int wrapNode1Chain(KeyEncoder<K> enc, K key, int fromDepth, int toDepth, int childHandle, boolean fast) {
        int cur = childHandle;
        int pos = toDepth;
        while (pos > fromDepth) {
            int rem = pos - fromDepth;
            int chunkLen = rem > 16 ? ((rem & 15) == 0 ? 16 : (rem & 15)) : rem;
            int start = pos - chunkLen;
            int id = allocNode1Id();
            byte[] slab = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            INT_LE.set(slab, base, cur);
            INT_LE.set(slab, base + 4, chunkLen);
            long p0 = maskTopBytes(loadBE64(enc, key, start, fast), chunkLen);
            long p1 = chunkLen > 8 ? maskTopBytes(loadBE64(enc, key, start + 8, fast), chunkLen - 8) : 0L;
            LONG_LE.set(slab, base + 8, p0);
            LONG_LE.set(slab, base + 16, p1);
            cur = makeHandle(TAG_NODE1, id);
            pos = start;
        }
        return cur;
    }

    private int allocNode1SingleByte(int b, int childHandle) {
        int id = allocNode1Id();
        byte[] slab = node1s[id >>> N1_SHIFT];
        int base = (id & N1_MASK) * N1_STRIDE;
        INT_LE.set(slab, base, childHandle);
        INT_LE.set(slab, base + 4, 1);
        LONG_LE.set(slab, base + 8, ((long) b) << 56);
        LONG_LE.set(slab, base + 16, 0L);
        return makeHandle(TAG_NODE1, id);
    }

    private int allocShiftedNode1(int childHandle, int remLen, long pfx0, long pfx1, int shiftBytes) {
        int id = allocNode1Id();
        byte[] slab = node1s[id >>> N1_SHIFT];
        int base = (id & N1_MASK) * N1_STRIDE;
        writeShiftedNode1(slab, base, childHandle, remLen, pfx0, pfx1, shiftBytes);
        return makeHandle(TAG_NODE1, id);
    }

    private static void writeShiftedNode1(
            byte[] slab, int base, int childHandle, int remLen, long pfx0, long pfx1, int shiftBytes) {
        long r0;
        long r1;
        if (shiftBytes < 8) {
            int bits = shiftBytes << 3;
            r0 = (pfx0 << bits) | (pfx1 >>> (64 - bits));
            r1 = pfx1 << bits;
        } else if (shiftBytes == 8) {
            r0 = pfx1;
            r1 = 0L;
        } else {
            int bits = (shiftBytes - 8) << 3;
            r0 = pfx1 << bits;
            r1 = 0L;
        }
        if (remLen <= 8) {
            r0 = maskTopBytes(r0, remLen);
            r1 = 0L;
        } else {
            r1 = maskTopBytes(r1, remLen - 8);
        }
        INT_LE.set(slab, base, childHandle);
        INT_LE.set(slab, base + 4, remLen);
        LONG_LE.set(slab, base + 8, r0);
        LONG_LE.set(slab, base + 16, r1);
    }

    private static void prependByteToNode1(byte[] slab, int base, int b, int oldLen) {
        long p0 = (long) LONG_LE.get(slab, base + 8);
        long p1 = (long) LONG_LE.get(slab, base + 16);
        long np1 = (p1 >>> 8) | ((p0 & 0xFFL) << 56);
        long np0 = (p0 >>> 8) | (((long) b) << 56);
        INT_LE.set(slab, base + 4, oldLen + 1);
        LONG_LE.set(slab, base + 8, np0);
        LONG_LE.set(slab, base + 16, np1);
    }

    private static void mergeNode1InPlace(
            byte[] slab, int base, int grandChild,
            int len1, long a0, long a1,
            int len2, long b0, long b1) {
        long r0;
        long r1;
        if (len1 < 8) {
            int sh = len1 << 3;
            r0 = a0 | (b0 >>> sh);
            r1 = (b0 << (64 - sh)) | (b1 >>> sh);
        } else if (len1 == 8) {
            r0 = a0;
            r1 = b0;
        } else {
            int sh = (len1 - 8) << 3;
            r0 = a0;
            r1 = a1 | (b0 >>> sh);
        }
        int total = len1 + len2;
        if (total <= 8) {
            r0 = maskTopBytes(r0, total);
            r1 = 0L;
        } else {
            r1 = maskTopBytes(r1, total - 8);
        }
        INT_LE.set(slab, base, grandChild);
        INT_LE.set(slab, base + 4, total);
        LONG_LE.set(slab, base + 8, r0);
        LONG_LE.set(slab, base + 16, r1);
    }

    private static <K> int firstMismatchNode1(
            KeyEncoder<K> enc, K key, int depth, int len, long pfx0, long pfx1, boolean fast) {
        int c0 = Math.min(len, 8);
        long d0 = loadBE64(enc, key, depth, fast) ^ pfx0;
        if ((d0 >>> ((8 - c0) << 3)) != 0L) {
            return Long.numberOfLeadingZeros(d0) >>> 3;
        }
        if (len > 8) {
            long d1 = loadBE64(enc, key, depth + 8, fast) ^ pfx1;
            if ((d1 >>> ((16 - len) << 3)) != 0L) {
                return 8 + (Long.numberOfLeadingZeros(d1) >>> 3);
            }
        }
        return len;
    }

    private static int prefixByteAt(long pfx0, long pfx1, int idx) {
        return idx < 8
                ? (int) ((pfx0 >>> ((7 - idx) << 3)) & 0xFFL)
                : (int) ((pfx1 >>> ((15 - idx) << 3)) & 0xFFL);
    }

    /* ===================== Node4 Arena (20 B) ===================== */

    private int allocNode4Id() {
        if (n4Free >= 0) {
            int id = n4Free;
            byte[] slab = node4s[id >>> N4_SHIFT];
            n4Free = (int) INT_LE.get(slab, (id & N4_MASK) * N4_STRIDE);
            return id;
        }
        int id = n4Next++;
        int chunkIdx = id >>> N4_SHIFT;
        int local = id & N4_MASK;
        if (node4s == null) {
            node4s = new byte[4][];
            node4s[0] = new byte[8 * N4_STRIDE];
        } else if (chunkIdx == 0) {
            int cap = node4s[0].length / N4_STRIDE;
            if (local >= cap) {
                int newCap = Math.min(N4_CHUNK, cap << 2);
                node4s[0] = Arrays.copyOf(node4s[0], newCap * N4_STRIDE);
            }
        } else {
            if (chunkIdx >= node4s.length) {
                node4s = Arrays.copyOf(node4s, node4s.length << 1);
            }
            if (node4s[chunkIdx] == null) {
                node4s[chunkIdx] = new byte[N4_CHUNK * N4_STRIDE];
            }
        }
        return id;
    }

    private void freeNode4(int id) {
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
        INT_LE.set(slab, base + 12, TAG_EMPTY);
        INT_LE.set(slab, base + 16, TAG_EMPTY);
        return makeHandle(TAG_NODE4, id);
    }

    private static int node4Count(byte[] slab, int base) {
        if ((int) INT_LE.get(slab, base + 16) != TAG_EMPTY) return 4;
        if ((int) INT_LE.get(slab, base + 12) != TAG_EMPTY) return 3;
        if ((int) INT_LE.get(slab, base + 8) != TAG_EMPTY) return 2;
        return (int) INT_LE.get(slab, base + 4) != TAG_EMPTY ? 1 : 0;
    }

    /* ===================== Node16 Arena (80 B) ===================== */

    private int allocNode16Id() {
        if (n16Free >= 0) {
            int id = n16Free;
            byte[] slab = node16s[id >>> N16_SHIFT];
            int base = (id & N16_MASK) * N16_STRIDE;
            n16Free = (int) INT_LE.get(slab, base);
            Arrays.fill(slab, base, base + N16_STRIDE, (byte) 0);
            return id;
        }
        int id = n16Next++;
        int chunkIdx = id >>> N16_SHIFT;
        int local = id & N16_MASK;
        if (node16s == null) {
            node16s = new byte[4][];
            node16s[0] = new byte[4 * N16_STRIDE];
        } else if (chunkIdx == 0) {
            int cap = node16s[0].length / N16_STRIDE;
            if (local >= cap) {
                int newCap = Math.min(N16_CHUNK, cap << 2);
                node16s[0] = Arrays.copyOf(node16s[0], newCap * N16_STRIDE);
            }
        } else {
            if (chunkIdx >= node16s.length) {
                node16s = Arrays.copyOf(node16s, node16s.length << 1);
            }
            if (node16s[chunkIdx] == null) {
                node16s[chunkIdx] = new byte[N16_CHUNK * N16_STRIDE];
            }
        }
        return id;
    }

    private void freeNode16(int id) {
        byte[] slab = node16s[id >>> N16_SHIFT];
        INT_LE.set(slab, (id & N16_MASK) * N16_STRIDE, n16Free);
        n16Free = id;
    }

    private static int node16Count(byte[] slab, int base) {
        int cnt = 16;
        while (cnt > 0 && (int) INT_LE.get(slab, base + 16 + ((cnt - 1) << 2)) == TAG_EMPTY) {
            cnt--;
        }
        return cnt;
    }

    private static int node16KeyAt(long k0, long k1, int idx) {
        return idx < 8
                ? (int) ((k0 >>> (idx << 3)) & 0xFFL)
                : (int) ((k1 >>> ((idx - 8) << 3)) & 0xFFL);
    }

    private static int node16FindPos(byte[] slab, int base, int b, int cnt) {
        long broadcast = (b & 0xFFL) * SWAR_ONES;
        long x0 = ((long) LONG_LE.get(slab, base)) ^ broadcast;
        long m0 = (x0 - SWAR_ONES) & ~x0 & SWAR_HIGHS;
        if (m0 != 0L) {
            int idx = Long.numberOfTrailingZeros(m0) >>> 3;
            return idx < cnt ? idx : -1;
        }
        long x1 = ((long) LONG_LE.get(slab, base + 8)) ^ broadcast;
        long m1 = (x1 - SWAR_ONES) & ~x1 & SWAR_HIGHS;
        if (m1 != 0L) {
            int idx = 8 + (Long.numberOfTrailingZeros(m1) >>> 3);
            return idx < cnt ? idx : -1;
        }
        return -1;
    }

    /* ===================== Node48 Arena (456 B) ===================== */

    private int allocNode48Id() {
        if (n48Free >= 0) {
            int id = n48Free;
            byte[] slab = node48s[id >>> N48_SHIFT];
            int base = (id & N48_MASK) * N48_STRIDE;
            n48Free = (int) INT_LE.get(slab, base);
            Arrays.fill(slab, base, base + N48_STRIDE, (byte) 0);
            return id;
        }
        int id = n48Next++;
        int chunkIdx = id >>> N48_SHIFT;
        int local = id & N48_MASK;
        if (node48s == null) {
            node48s = new byte[4][];
            node48s[0] = new byte[2 * N48_STRIDE];
        } else if (chunkIdx == 0) {
            int cap = node48s[0].length / N48_STRIDE;
            if (local >= cap) {
                int newCap = Math.min(N48_CHUNK, cap << 2);
                node48s[0] = Arrays.copyOf(node48s[0], newCap * N48_STRIDE);
            }
        } else {
            if (chunkIdx >= node48s.length) {
                node48s = Arrays.copyOf(node48s, node48s.length << 1);
            }
            if (node48s[chunkIdx] == null) {
                node48s[chunkIdx] = new byte[N48_CHUNK * N48_STRIDE];
            }
        }
        return id;
    }

    private void freeNode48(int id) {
        byte[] slab = node48s[id >>> N48_SHIFT];
        INT_LE.set(slab, (id & N48_MASK) * N48_STRIDE, n48Free);
        n48Free = id;
    }

    /* ===================== Node256 Arena (1028 B) ===================== */

    private int allocNode256Id() {
        if (n256Free >= 0) {
            int id = n256Free;
            byte[] slab = node256s[id >>> N256_SHIFT];
            int base = (id & N256_MASK) * N256_STRIDE;
            n256Free = (int) INT_LE.get(slab, base);
            Arrays.fill(slab, base, base + N256_STRIDE, (byte) 0);
            return id;
        }
        int id = n256Next++;
        int chunkIdx = id >>> N256_SHIFT;
        int local = id & N256_MASK;
        if (node256s == null) {
            node256s = new byte[4][];
            node256s[0] = new byte[N256_STRIDE];
        } else if (chunkIdx == 0) {
            int cap = node256s[0].length / N256_STRIDE;
            if (local >= cap) {
                int newCap = Math.min(N256_CHUNK, cap << 2);
                node256s[0] = Arrays.copyOf(node256s[0], newCap * N256_STRIDE);
            }
        } else {
            if (chunkIdx >= node256s.length) {
                node256s = Arrays.copyOf(node256s, node256s.length << 1);
            }
            if (node256s[chunkIdx] == null) {
                node256s[chunkIdx] = new byte[N256_CHUNK * N256_STRIDE];
            }
        }
        return id;
    }

    private void freeNode256(int id) {
        byte[] slab = node256s[id >>> N256_SHIFT];
        INT_LE.set(slab, (id & N256_MASK) * N256_STRIDE, n256Free);
        n256Free = id;
    }

    /* ===================== Inner Node Child Mutation ===================== */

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
                int pos = node16FindPos(slab, base, b, node16Count(slab, base));
                if (pos >= 0) {
                    INT_LE.set(slab, base + 16 + (pos << 2), child);
                }
            }
            case TAG_NODE48 -> {
                byte[] slab = node48s[id >>> N48_SHIFT];
                int base = (id & N48_MASK) * N48_STRIDE;
                int slot = slab[base + 8 + b];
                if (slot != 0) {
                    INT_LE.set(slab, base + 264 + ((slot - 1) << 2), child);
                }
            }
            default -> {
                byte[] slab = node256s[id >>> N256_SHIFT];
                int base = (id & N256_MASK) * N256_STRIDE;
                INT_LE.set(slab, base + 4 + (b << 2), child);
            }
        }
    }

    private int addChild(int tag, int id, int b, int child) {
        return switch (tag) {
            case TAG_NODE4 -> addChildNode4(id, b, child);
            case TAG_NODE16 -> addChildNode16(id, b, child);
            case TAG_NODE48 -> addChildNode48(id, b, child);
            default -> addChildNode256(id, b, child);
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
            int loMask = (pos == 0) ? 0 : (-1 >>> ((4 - pos) << 3));
            INT_LE.set(slab, base, (k & loMask) | (b << (pos << 3)) | ((k & ~loMask) << 8));
            for (int i = cnt; i > pos; i--) {
                INT_LE.set(slab, base + 4 + (i << 2), (int) INT_LE.get(slab, base + 4 + ((i - 1) << 2)));
            }
            INT_LE.set(slab, base + 4 + (pos << 2), child);
            return makeHandle(TAG_NODE4, id);
        }
        // Grow Node4 -> Node16
        int c0 = (int) INT_LE.get(slab, base + 4);
        int c1 = (int) INT_LE.get(slab, base + 8);
        int c2 = (int) INT_LE.get(slab, base + 12);
        int c3 = (int) INT_LE.get(slab, base + 16);
        freeNode4(id);

        int n16Id = allocNode16Id();
        byte[] dst = node16s[n16Id >>> N16_SHIFT];
        int dBase = (n16Id & N16_MASK) * N16_STRIDE;
        LONG_LE.set(dst, dBase, Integer.toUnsignedLong(k));
        LONG_LE.set(dst, dBase + 8, 0L);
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
        long k0 = (long) LONG_LE.get(slab, base);
        long k1 = (long) LONG_LE.get(slab, base + 8);
        if (cnt < 16) {
            int pos = 0;
            while (pos < cnt && node16KeyAt(k0, k1, pos) < b) {
                pos++;
            }
            if (pos < cnt) {
                System.arraycopy(slab, base + 16 + (pos << 2), slab, base + 16 + ((pos + 1) << 2), (cnt - pos) << 2);
            }
            INT_LE.set(slab, base + 16 + (pos << 2), child);
            if (pos < 8) {
                k1 = (k1 << 8) | (k0 >>> 56);
                long loMask = (pos == 0) ? 0L : (-1L >>> ((8 - pos) << 3));
                k0 = (k0 & loMask) | ((b & 0xFFL) << (pos << 3)) | ((k0 & ~loMask) << 8);
            } else {
                int p = pos - 8;
                long loMask = (p == 0) ? 0L : (-1L >>> ((8 - p) << 3));
                k1 = (k1 & loMask) | ((b & 0xFFL) << (p << 3)) | ((k1 & ~loMask) << 8);
            }
            LONG_LE.set(slab, base, k0);
            LONG_LE.set(slab, base + 8, k1);
            return makeHandle(TAG_NODE16, id);
        }
        // Grow Node16 -> Node48
        int n48Id = allocNode48Id();
        byte[] dst = node48s[n48Id >>> N48_SHIFT];
        int dBase = (n48Id & N48_MASK) * N48_STRIDE;
        for (int i = 0; i < 16; i++) {
            int kb = node16KeyAt(k0, k1, i);
            dst[dBase + 8 + kb] = (byte) (i + 1);
            INT_LE.set(dst, dBase + 264 + (i << 2), (int) INT_LE.get(slab, base + 16 + (i << 2)));
        }
        LONG_LE.set(dst, dBase, 0xFFFFL);
        freeNode16(id);
        return addChildNode48(n48Id, b, child);
    }

    private int addChildNode48(int id, int b, int child) {
        byte[] slab = node48s[id >>> N48_SHIFT];
        int base = (id & N48_MASK) * N48_STRIDE;
        long occ = (long) LONG_LE.get(slab, base);
        int cnt = Long.bitCount(occ);
        if (cnt < 48) {
            int slot = Long.numberOfTrailingZeros(~occ);
            LONG_LE.set(slab, base, occ | (1L << slot));
            slab[base + 8 + b] = (byte) (slot + 1);
            INT_LE.set(slab, base + 264 + (slot << 2), child);
            return makeHandle(TAG_NODE48, id);
        }
        // Grow Node48 -> Node256
        int n256Id = allocNode256Id();
        byte[] dst = node256s[n256Id >>> N256_SHIFT];
        int dBase = (n256Id & N256_MASK) * N256_STRIDE;
        for (int kb = 0; kb < 256; kb++) {
            int slot = slab[base + 8 + kb];
            if (slot != 0) {
                INT_LE.set(dst, dBase + 4 + (kb << 2), (int) INT_LE.get(slab, base + 264 + ((slot - 1) << 2)));
            }
        }
        INT_LE.set(dst, dBase, cnt);
        freeNode48(id);
        return addChildNode256(n256Id, b, child);
    }

    private int addChildNode256(int id, int b, int child) {
        byte[] slab = node256s[id >>> N256_SHIFT];
        int base = (id & N256_MASK) * N256_STRIDE;
        if ((int) INT_LE.get(slab, base + 4 + (b << 2)) == TAG_EMPTY) {
            INT_LE.set(slab, base, ((int) INT_LE.get(slab, base)) + 1);
        }
        INT_LE.set(slab, base + 4 + (b << 2), child);
        return makeHandle(TAG_NODE256, id);
    }

    private int removeChild(int tag, int id, int b) {
        return switch (tag) {
            case TAG_NODE4 -> removeChildNode4(id, b);
            case TAG_NODE16 -> removeChildNode16(id, b);
            case TAG_NODE48 -> removeChildNode48(id, b);
            default -> removeChildNode256(id, b);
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
        int loMask = (pos == 0) ? 0 : (-1 >>> ((4 - pos) << 3));
        int hiMask = (pos == 3) ? 0 : (-1 << ((pos + 1) << 3));
        int newKeys = (k & loMask) | ((k & hiMask) >>> 8);
        INT_LE.set(slab, base, newKeys);
        for (int i = pos; i < cnt - 1; i++) {
            INT_LE.set(slab, base + 4 + (i << 2), (int) INT_LE.get(slab, base + 4 + ((i + 1) << 2)));
        }
        INT_LE.set(slab, base + 4 + ((cnt - 1) << 2), TAG_EMPTY);
        int newCnt = cnt - 1;
        if (newCnt == 0) {
            freeNode4(id);
            return TAG_EMPTY;
        }
        if (newCnt == 1) {
            int soleByte = newKeys & 0xFF;
            int soleChild = (int) INT_LE.get(slab, base + 4);
            freeNode4(id);
            int soleTag = soleChild >>> TAG_SHIFT;
            if (soleTag == TAG_LEAF) {
                return soleChild;
            }
            if (soleTag == TAG_NODE1) {
                int cId = soleChild & ID_MASK;
                byte[] cSlab = node1s[cId >>> N1_SHIFT];
                int cBase = (cId & N1_MASK) * N1_STRIDE;
                int cLen = (int) INT_LE.get(cSlab, cBase + 4);
                if (cLen < 16) {
                    prependByteToNode1(cSlab, cBase, soleByte, cLen);
                    return soleChild;
                }
            }
            return allocNode1SingleByte(soleByte, soleChild);
        }
        return makeHandle(TAG_NODE4, id);
    }

    private int removeChildNode16(int id, int b) {
        byte[] slab = node16s[id >>> N16_SHIFT];
        int base = (id & N16_MASK) * N16_STRIDE;
        int cnt = node16Count(slab, base);
        int pos = node16FindPos(slab, base, b, cnt);
        if (pos < 0) {
            return makeHandle(TAG_NODE16, id);
        }
        int tail = cnt - pos - 1;
        if (tail > 0) {
            System.arraycopy(slab, base + 16 + ((pos + 1) << 2), slab, base + 16 + (pos << 2), tail << 2);
        }
        INT_LE.set(slab, base + 16 + ((cnt - 1) << 2), TAG_EMPTY);
        long k0 = (long) LONG_LE.get(slab, base);
        long k1 = (long) LONG_LE.get(slab, base + 8);
        if (pos < 8) {
            long loMask = (pos == 0) ? 0L : (-1L >>> ((8 - pos) << 3));
            long hiMask = (pos == 7) ? 0L : (-1L << ((pos + 1) << 3));
            k0 = (k0 & loMask) | ((k0 & hiMask) >>> 8) | ((k1 & 0xFFL) << 56);
            k1 >>>= 8;
        } else {
            int p = pos - 8;
            long loMask = (p == 0) ? 0L : (-1L >>> ((8 - p) << 3));
            long hiMask = (p == 7) ? 0L : (-1L << ((p + 1) << 3));
            k1 = (k1 & loMask) | ((k1 & hiMask) >>> 8);
        }
        LONG_LE.set(slab, base, k0);
        LONG_LE.set(slab, base + 8, k1);
        int newCnt = cnt - 1;
        if (newCnt <= SHRINK_16_TO_4) {
            int n4Id = allocNode4Id();
            byte[] dst = node4s[n4Id >>> N4_SHIFT];
            int dBase = (n4Id & N4_MASK) * N4_STRIDE;
            INT_LE.set(dst, dBase, (int) k0);
            INT_LE.set(dst, dBase + 4, newCnt > 0 ? (int) INT_LE.get(slab, base + 16) : TAG_EMPTY);
            INT_LE.set(dst, dBase + 8, newCnt > 1 ? (int) INT_LE.get(slab, base + 20) : TAG_EMPTY);
            INT_LE.set(dst, dBase + 12, newCnt > 2 ? (int) INT_LE.get(slab, base + 24) : TAG_EMPTY);
            INT_LE.set(dst, dBase + 16, TAG_EMPTY);
            freeNode16(id);
            return makeHandle(TAG_NODE4, n4Id);
        }
        return makeHandle(TAG_NODE16, id);
    }

    private int removeChildNode48(int id, int b) {
        byte[] slab = node48s[id >>> N48_SHIFT];
        int base = (id & N48_MASK) * N48_STRIDE;
        int slotIdx = slab[base + 8 + b];
        if (slotIdx == 0) {
            return makeHandle(TAG_NODE48, id);
        }
        int slot = slotIdx - 1;
        slab[base + 8 + b] = 0;
        INT_LE.set(slab, base + 264 + (slot << 2), TAG_EMPTY);
        long occ = ((long) LONG_LE.get(slab, base)) & ~(1L << slot);
        LONG_LE.set(slab, base, occ);
        int newCnt = Long.bitCount(occ);
        if (newCnt <= SHRINK_48_TO_16) {
            int n16Id = allocNode16Id();
            byte[] dst = node16s[n16Id >>> N16_SHIFT];
            int dBase = (n16Id & N16_MASK) * N16_STRIDE;
            long k0 = 0L;
            long k1 = 0L;
            int pos = 0;
            for (int kb = 0; kb < 256; kb++) {
                int ci = slab[base + 8 + kb];
                if (ci != 0) {
                    if (pos < 8) {
                        k0 |= ((long) kb) << (pos << 3);
                    } else {
                        k1 |= ((long) kb) << ((pos - 8) << 3);
                    }
                    INT_LE.set(dst, dBase + 16 + (pos << 2), (int) INT_LE.get(slab, base + 264 + ((ci - 1) << 2)));
                    pos++;
                }
            }
            LONG_LE.set(dst, dBase, k0);
            LONG_LE.set(dst, dBase + 8, k1);
            freeNode48(id);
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
        int newCnt = ((int) INT_LE.get(slab, base)) - 1;
        INT_LE.set(slab, base, newCnt);
        if (newCnt <= SHRINK_256_TO_48) {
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
            LONG_LE.set(dst, dBase, (slot == 64) ? -1L : ((1L << slot) - 1L));
            freeNode256(id);
            return makeHandle(TAG_NODE48, n48Id);
        }
        return makeHandle(TAG_NODE256, id);
    }

    /* ===================== Key Helpers ===================== */

    private static <K> int byteAt(KeyEncoder<K> enc, K key, int idx, boolean fast) {
        return fast ? (enc.byteAtFast(key, idx) & 0xFF) : enc.byteAt(key, idx);
    }

    private static <K> long loadBE64(KeyEncoder<K> enc, K key, int baseByte, boolean fast) {
        return fast ? enc.loadBE64Fast(key, baseByte) : enc.loadBE64(key, baseByte);
    }

    private static long maskTopBytes(long word, int len) {
        if (len <= 0) {
            return 0L;
        }
        if (len >= 8) {
            return word;
        }
        return word & (-1L << ((8 - len) << 3));
    }

    private static <K> int firstDiffByte(KeyEncoder<K> enc, K k1, K k2, int depth, boolean fast) {
        if (fast) {
            int d = depth;
            while (true) {
                long diff = enc.loadBE64Fast(k1, d) ^ enc.loadBE64Fast(k2, d);
                if (diff != 0L) {
                    return d + (Long.numberOfLeadingZeros(diff) >>> 3);
                }
                d += 8;
            }
        }
        return enc.firstDiffBit(k1, k2) >>> 3;
    }

    /* ===================== EntrySet & Ordered Iterator ===================== */

    private final class EntrySet extends AbstractSet<Map.Entry<K, V>> {
        @Override
        public int size() {
            return ArenaArtMap.this.size;
        }

        @Override
        public boolean isEmpty() {
            return ArenaArtMap.this.size == 0;
        }

        @Override
        public void clear() {
            ArenaArtMap.this.clear();
        }

        @Override
        public boolean contains(Object o) {
            if (!(o instanceof Map.Entry<?, ?> e)) {
                return false;
            }
            int leafId = findLeafId(e.getKey());
            if (leafId < 0) {
                return false;
            }
            Object val = leafKV[leafId >>> LEAF_SHIFT][((leafId & LEAF_MASK) << 1) + 1];
            return Objects.equals(val, e.getValue());
        }

        @Override
        public boolean remove(Object o) {
            if (!(o instanceof Map.Entry<?, ?> e)) {
                return false;
            }
            int leafId = findLeafId(e.getKey());
            if (leafId < 0) {
                return false;
            }
            Object val = leafKV[leafId >>> LEAF_SHIFT][((leafId & LEAF_MASK) << 1) + 1];
            if (Objects.equals(val, e.getValue())) {
                ArenaArtMap.this.remove(e.getKey());
                return true;
            }
            return false;
        }

        @Override
        public Iterator<Map.Entry<K, V>> iterator() {
            return new EntryIterator();
        }
    }

    private final class EntryIterator implements Iterator<Map.Entry<K, V>> {
        private int[] handleStack = new int[16];
        private int[] cursorStack = new int[16];
        private int depth;
        private int nextLeafId = -1;
        private K lastReturnedKey;

        EntryIterator() {
            if (root != TAG_EMPTY) {
                descendLeft(root);
            }
        }

        private void descendLeft(int cur) {
            while (true) {
                int tag = cur >>> TAG_SHIFT;
                int id = cur & ID_MASK;
                if (tag == TAG_LEAF) {
                    nextLeafId = id;
                    return;
                }
                if (tag == TAG_NODE1) {
                    cur = (int) INT_LE.get(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE);
                    continue;
                }
                if (depth == handleStack.length) {
                    handleStack = Arrays.copyOf(handleStack, depth << 1);
                    cursorStack = Arrays.copyOf(cursorStack, depth << 1);
                }
                int idx = nextChildCursor(tag, id, 0);
                if (idx < 0) {
                    nextLeafId = -1;
                    return;
                }
                handleStack[depth] = cur;
                cursorStack[depth] = idx + 1;
                depth++;
                cur = childAtCursor(tag, id, idx);
            }
        }

        private void advance() {
            nextLeafId = -1;
            while (depth > 0) {
                int parent = handleStack[depth - 1];
                int tag = parent >>> TAG_SHIFT;
                int id = parent & ID_MASK;
                int nextIdx = nextChildCursor(tag, id, cursorStack[depth - 1]);
                if (nextIdx >= 0) {
                    cursorStack[depth - 1] = nextIdx + 1;
                    descendLeft(childAtCursor(tag, id, nextIdx));
                    return;
                }
                depth--;
            }
        }

        private int nextChildCursor(int tag, int id, int from) {
            return switch (tag) {
                case TAG_NODE4 -> {
                    byte[] slab = node4s[id >>> N4_SHIFT];
                    int base = (id & N4_MASK) * N4_STRIDE;
                    yield (from < 4 && (int) INT_LE.get(slab, base + 4 + (from << 2)) != TAG_EMPTY) ? from : -1;
                }
                case TAG_NODE16 -> {
                    byte[] slab = node16s[id >>> N16_SHIFT];
                    int base = (id & N16_MASK) * N16_STRIDE;
                    yield (from < 16 && (int) INT_LE.get(slab, base + 16 + (from << 2)) != TAG_EMPTY) ? from : -1;
                }
                case TAG_NODE48 -> {
                    byte[] slab = node48s[id >>> N48_SHIFT];
                    int base = (id & N48_MASK) * N48_STRIDE;
                    for (int b = from; b < 256; b++) {
                        if (slab[base + 8 + b] != 0) yield b;
                    }
                    yield -1;
                }
                default -> {
                    byte[] slab = node256s[id >>> N256_SHIFT];
                    int base = (id & N256_MASK) * N256_STRIDE;
                    for (int b = from; b < 256; b++) {
                        if ((int) INT_LE.get(slab, base + 4 + (b << 2)) != TAG_EMPTY) yield b;
                    }
                    yield -1;
                }
            };
        }

        private int childAtCursor(int tag, int id, int cursor) {
            return switch (tag) {
                case TAG_NODE4 -> (int) INT_LE.get(node4s[id >>> N4_SHIFT], (id & N4_MASK) * N4_STRIDE + 4 + (cursor << 2));
                case TAG_NODE16 -> (int) INT_LE.get(node16s[id >>> N16_SHIFT], (id & N16_MASK) * N16_STRIDE + 16 + (cursor << 2));
                case TAG_NODE48 -> {
                    byte[] slab = node48s[id >>> N48_SHIFT];
                    int base = (id & N48_MASK) * N48_STRIDE;
                    int slot = slab[base + 8 + cursor];
                    yield (int) INT_LE.get(slab, base + 264 + ((slot - 1) << 2));
                }
                default -> (int) INT_LE.get(node256s[id >>> N256_SHIFT], (id & N256_MASK) * N256_STRIDE + 4 + (cursor << 2));
            };
        }

        @Override
        public boolean hasNext() {
            return nextLeafId >= 0;
        }

        @Override
        @SuppressWarnings("unchecked")
        public Map.Entry<K, V> next() {
            int leafId = nextLeafId;
            if (leafId < 0) {
                throw new NoSuchElementException();
            }
            K key = (K) leafKV[leafId >>> LEAF_SHIFT][(leafId & LEAF_MASK) << 1];
            lastReturnedKey = key;
            advance();
            return new ArenaEntry(leafId, key);
        }

        @Override
        @SuppressWarnings("unchecked")
        public void remove() {
            if (lastReturnedKey == null) {
                throw new IllegalStateException();
            }
            K removeKey = lastReturnedKey;
            lastReturnedKey = null;
            K resumeKey = nextLeafId >= 0
                    ? (K) leafKV[nextLeafId >>> LEAF_SHIFT][(nextLeafId & LEAF_MASK) << 1]
                    : null;
            ArenaArtMap.this.remove(removeKey);
            depth = 0;
            nextLeafId = -1;
            if (resumeKey != null && root != TAG_EMPTY) {
                seekExact(resumeKey);
            }
        }

        private void seekExact(K target) {
            KeyEncoder<K> enc = ArenaArtMap.this.encoder;
            boolean fast = ArenaArtMap.this.allFastKeys;
            int cur = root;
            int byteDepth = 0;
            while (true) {
                int tag = cur >>> TAG_SHIFT;
                int id = cur & ID_MASK;
                if (tag == TAG_LEAF) {
                    nextLeafId = id;
                    return;
                }
                if (tag == TAG_NODE1) {
                    byte[] slab = node1s[id >>> N1_SHIFT];
                    int base = (id & N1_MASK) * N1_STRIDE;
                    byteDepth += (int) INT_LE.get(slab, base + 4);
                    cur = (int) INT_LE.get(slab, base);
                    continue;
                }
                if (depth == handleStack.length) {
                    handleStack = Arrays.copyOf(handleStack, depth << 1);
                    cursorStack = Arrays.copyOf(cursorStack, depth << 1);
                }
                int b = byteAt(enc, target, byteDepth, fast);
                int curPos = findCursorGe(tag, id, b);
                if (curPos < 0) {
                    advance();
                    return;
                }
                handleStack[depth] = cur;
                cursorStack[depth] = curPos + 1;
                depth++;
                cur = childAtCursor(tag, id, curPos);
                byteDepth++;
            }
        }

        private int findCursorGe(int tag, int id, int b) {
            return switch (tag) {
                case TAG_NODE4 -> {
                    byte[] slab = node4s[id >>> N4_SHIFT];
                    int base = (id & N4_MASK) * N4_STRIDE;
                    int k = (int) INT_LE.get(slab, base);
                    int cnt = node4Count(slab, base);
                    for (int i = 0; i < cnt; i++) {
                        if (((k >>> (i << 3)) & 0xFF) >= b) yield i;
                    }
                    yield -1;
                }
                case TAG_NODE16 -> {
                    byte[] slab = node16s[id >>> N16_SHIFT];
                    int base = (id & N16_MASK) * N16_STRIDE;
                    long k0 = (long) LONG_LE.get(slab, base);
                    long k1 = (long) LONG_LE.get(slab, base + 8);
                    int cnt = node16Count(slab, base);
                    for (int i = 0; i < cnt; i++) {
                        if (node16KeyAt(k0, k1, i) >= b) yield i;
                    }
                    yield -1;
                }
                default -> nextChildCursor(tag, id, b);
            };
        }
    }

    private final class ArenaEntry implements Map.Entry<K, V> {
        private final int leafId;
        private final K key;

        ArenaEntry(int leafId, K key) {
            this.leafId = leafId;
            this.key = key;
        }

        @Override
        public K getKey() {
            return key;
        }

        @Override
        @SuppressWarnings("unchecked")
        public V getValue() {
            return (V) leafKV[leafId >>> LEAF_SHIFT][((leafId & LEAF_MASK) << 1) + 1];
        }

        @Override
        @SuppressWarnings("unchecked")
        public V setValue(V value) {
            Object[] chunk = leafKV[leafId >>> LEAF_SHIFT];
            int off = ((leafId & LEAF_MASK) << 1) + 1;
            V old = (V) chunk[off];
            chunk[off] = value;
            return old;
        }

        @Override
        public boolean equals(Object o) {
            if (!(o instanceof Map.Entry<?, ?> e)) {
                return false;
            }
            return Objects.equals(key, e.getKey()) && Objects.equals(getValue(), e.getValue());
        }

        @Override
        public int hashCode() {
            return Objects.hashCode(key) ^ Objects.hashCode(getValue());
        }

        @Override
        public String toString() {
            return key + "=" + getValue();
        }
    }
}

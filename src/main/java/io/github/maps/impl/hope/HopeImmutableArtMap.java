package io.github.maps.impl.hope;

import io.github.maps.impl.art.ArenaArtMap;
import io.github.maps.impl.art.StringArenaArtMap;
import io.github.maps.impl.art.VectorNode16Helper;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.util.AbstractMap;
import java.util.AbstractSet;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Iterator;
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.Set;
import java.util.function.BiConsumer;

/**
 * Immutable ordered {@code Map<String, V>} combining {@link HopeEncoder} (High-speed
 * Order-Preserving Encoder, SIGMOD 2020) with a key-absorbing, exact-fit Arena-packed Adaptive
 * Radix Tree ({@code byte[][]` slabs + 128-bit {@code ByteVector} {@code Node16}}).
 *
 * <p>Compresses string keys into strictly shorter, prefix-free, order-preserving binary byte
 * keys before inserting into ART:
 * <ul>
 *   <li>Eliminates all {@code String} key objects AND compresses both shared prefixes (collapsing
 *       chained {@code Node1}s and sparse {@code Node16}s into denser {@code Node48}/{@code Node256}
 *       levels) and unshared leaf tails inside an exact-fit {@code byte[][] suffixArena}.</li>
 *   <li>{@code 0 B/op} lookups via a {@code ThreadLocal<byte[]>} encode scratch buffer, fast
 *       unaligned 64-bit {@code Node1} XOR matching, AVX2 {@code Arrays.equals} leaf suffix checks,
 *       and instant rejection of queries containing characters outside the trained alphabet.</li>
 *   <li>Exact ascending lexicographic {@link #forEach} iteration (justified by the Lean 4 proofs in
 *       {@code formal/hope/}).</li>
 * </ul>
 */
public final class HopeImmutableArtMap<V> extends AbstractMap<String, V> {

    private static final VarHandle INT_LE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private static final ThreadLocal<byte[]> ENCODE_SCRATCH =
            ThreadLocal.withInitial(() -> new byte[512]);

    private static final int TAG_SHIFT = 29;
    private static final int ID_MASK = (1 << TAG_SHIFT) - 1;

    private static final int TAG_EMPTY = 0;
    private static final int TAG_LEAF = 1;
    private static final int TAG_NODE1 = 2;
    private static final int TAG_NODE4 = 3;
    private static final int TAG_NODE16 = 4;
    private static final int TAG_NODE48 = 5;
    private static final int TAG_NODE256 = 6;

    private static final int LEAF_SHIFT = 11;
    private static final int LEAF_CHUNK = 1 << LEAF_SHIFT;
    private static final int LEAF_MASK = LEAF_CHUNK - 1;

    private static final int SUF_SHIFT = 16;
    private static final int SUF_CHUNK = 1 << SUF_SHIFT;
    private static final int SUF_MASK = SUF_CHUNK - 1;
    private static final int SUFFIX_EMPTY = -1;

    // Node1 stores: child(4), len(4), raw prefix bytes[0..15] at offset 8..23 (little-endian long match!)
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

    private final HopeEncoder encoder;
    private final int root;
    private final int size;

    private final Object[][] leafVals;
    private final int[][] leafOff;
    private final byte[][] suffixChunks;

    private final byte[][] node1s;
    private final byte[][] node4s;
    private final byte[][] node16s;
    private final byte[][] node48s;
    private final byte[][] node256s;

    private HopeImmutableArtMap(HopeEncoder encoder, int root, int size,
                                Object[][] leafVals, int[][] leafOff, byte[][] suffixChunks,
                                byte[][] node1s, byte[][] node4s, byte[][] node16s,
                                byte[][] node48s, byte[][] node256s) {
        this.encoder = encoder;
        this.root = root;
        this.size = size;
        this.leafVals = leafVals;
        this.leafOff = leafOff;
        this.suffixChunks = suffixChunks;
        this.node1s = node1s;
        this.node4s = node4s;
        this.node16s = node16s;
        this.node48s = node48s;
        this.node256s = node256s;
    }

    public static <V> HopeImmutableArtMap<V> fromArrays(String[] keys, V[] values, HopeEncoder.Mode mode) {
        if (keys.length != values.length) {
            throw new IllegalArgumentException("keys and values length mismatch");
        }
        int n = keys.length;
        for (int i = 0; i < n; i++) {
            Objects.requireNonNull(keys[i], "HopeImmutableArtMap does not support null keys");
        }
        if (n == 0) {
            HopeEncoder enc = HopeEncoder.train(keys, 0, mode);
            return new HopeImmutableArtMap<>(enc, TAG_EMPTY, 0, null, null, null, null, null, null, null, null);
        }
        HopeEncoder enc = HopeEncoder.train(keys, n, mode);
        Builder<V> b = new Builder<>(enc);
        byte[] tmp = new byte[512];
        for (int i = 0; i < n; i++) {
            String k = keys[i];
            int needed = k.length() * 4 + 32;
            if (needed > tmp.length) {
                tmp = new byte[needed];
            }
            int len = enc.encode(k, tmp);
            if (len < 0) {
                throw new IllegalStateException("Training key rejected by encoder: " + k);
            }
            b.put(tmp, len, values[i]);
        }
        return b.build();
    }

    /**
     * Freezes an existing {@link StringArenaArtMap} directly into an exact-fit
     * {@code HopeImmutableArtMap} using {@code Node1}-guided HOPE training (zero sampling, zero
     * sorting, zero {@code String} allocations during streaming).
     */
    public static <V> HopeImmutableArtMap<V> fromStringArenaArt(StringArenaArtMap<V> art, HopeEncoder.Mode mode) {
        Objects.requireNonNull(art, "art");
        Objects.requireNonNull(mode, "mode");
        int n = art.size();
        if (n == 0) {
            HopeEncoder enc = HopeEncoder.train(new String[0], 0, mode);
            return new HopeImmutableArtMap<>(enc, TAG_EMPTY, 0, null, null, null, null, null, null, null, null);
        }
        HopeEncoder enc = art.trainHopeEncoder(mode);
        Builder<V> b = new Builder<>(enc);
        byte[][] tmpRef = {new byte[512]};
        art.forEachRawBytes((raw, rawLen, val) -> {
            byte[] tmp = tmpRef[0];
            int needed = rawLen * 4 + 32;
            if (needed > tmp.length) {
                tmp = new byte[needed];
                tmpRef[0] = tmp;
            }
            int encLen = enc.encodeBytes(raw, 0, rawLen, tmp);
            if (encLen < 0) {
                throw new IllegalStateException("ART key rejected by Node1-trained encoder");
            }
            b.put(tmp, encLen, val);
        });
        return b.build();
    }

    @SuppressWarnings("unchecked")
    public static <V> HopeImmutableArtMap<V> fromObjectArrays(Object[] keys, Object[] values, HopeEncoder.Mode mode) {
        String[] sk = new String[keys.length];
        for (int i = 0; i < keys.length; i++) {
            sk[i] = (String) keys[i];
        }
        return fromArrays(sk, (V[]) values, mode);
    }

    public HopeEncoder encoder() {
        return encoder;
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
    public V put(String key, V value) {
        throw new UnsupportedOperationException("HopeImmutableArtMap is immutable");
    }

    @Override
    public V remove(Object key) {
        throw new UnsupportedOperationException("HopeImmutableArtMap is immutable");
    }

    @Override
    public void clear() {
        throw new UnsupportedOperationException("HopeImmutableArtMap is immutable");
    }

    /* ===================== Hot-Path Lookup (0 B/op, C2-Inlined) ===================== */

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

    private int findLeafId(Object key) {
        int cur = this.root;
        if (cur == TAG_EMPTY || !(key instanceof String s)) {
            return -1;
        }
        byte[] buf = ENCODE_SCRATCH.get();
        int maxEnc = (s.length() << 2) + 32;
        if (maxEnc > buf.length) {
            buf = new byte[maxEnc];
            ENCODE_SCRATCH.set(buf);
        }
        int encLen = encoder.encode(s, buf);
        if (encLen < 0) {
            return -1;
        }
        return findLeafIdEncoded(cur, buf, encLen);
    }

    private int findLeafIdEncoded(int cur, byte[] buf, int encLen) {
        int depth = 0;
        while (true) {
            int tag = cur >>> TAG_SHIFT;
            int id = cur & ID_MASK;
            if (tag == TAG_LEAF) {
                return matchLeaf(id, buf, encLen, depth) ? id : -1;
            }
            if (tag == TAG_NODE1) {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = matchNode1(slab, base, buf, encLen, depth);
                if (len < 0) {
                    return -1;
                }
                depth += len;
                cur = (int) INT_LE.get(slab, base);
            } else {
                if (depth >= encLen) {
                    return -1;
                }
                cur = findChild(tag, id, buf[depth] & 0xFF);
                if (cur == TAG_EMPTY) {
                    return -1;
                }
                depth++;
            }
        }
    }

    private static int matchNode1(byte[] slab, int base, byte[] buf, int encLen, int depth) {
        int len = (int) INT_LE.get(slab, base + 4);
        if (depth + len > encLen) {
            return -1;
        }
        long diff0 = ((long) LONG_LE.get(slab, base + 8)) ^ ((long) LONG_LE.get(buf, depth));
        if (len <= 8) {
            long mask = (len == 8) ? -1L : ((1L << (len << 3)) - 1L);
            return (diff0 & mask) == 0L ? len : -1;
        }
        if (diff0 != 0L) {
            return -1;
        }
        long diff1 = ((long) LONG_LE.get(slab, base + 16)) ^ ((long) LONG_LE.get(buf, depth + 8));
        int r = len - 8;
        long mask1 = (r == 8) ? -1L : ((1L << (r << 3)) - 1L);
        return (diff1 & mask1) == 0L ? len : -1;
    }

    private boolean matchLeaf(int leafId, byte[] buf, int encLen, int depth) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        int rem = encLen - depth;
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
        return Arrays.equals(buf, depth, encLen, chunk, dataPos, dataPos + sufLen);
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

    /* ===================== Ordered Traversal & Decoding ===================== */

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
                String k = decodeLeafKey(id, pathBuf, depth);
                V v = (V) leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK];
                action.accept(k, v);
            }
            case TAG_NODE1 -> {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = (int) INT_LE.get(slab, base + 4);
                pathBuf = ensureBuf(pathBuf, depth + len);
                System.arraycopy(slab, base + 8, pathBuf, depth, len);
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
                        pathBuf[depth] = (byte) ((keys >>> (i << 3)) & 0xFF);
                        forEachNode(ch, pathBuf, depth + 1, action);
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
                        pathBuf[depth] = slab[base + i];
                        forEachNode(ch, pathBuf, depth + 1, action);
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
                        pathBuf[depth] = (byte) b;
                        forEachNode((int) INT_LE.get(slab, base + 264 + ((slot - 1) << 2)), pathBuf, depth + 1, action);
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
                        pathBuf[depth] = (byte) b;
                        forEachNode(ch, pathBuf, depth + 1, action);
                    }
                }
            }
            default -> {}
        }
    }

    private String decodeLeafKey(int leafId, byte[] pathBuf, int depth) {
        int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        if (off == SUFFIX_EMPTY) {
            return encoder.decode(pathBuf, depth);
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
        return encoder.decode(full, depth + sufLen);
    }

    private static byte[] ensureBuf(byte[] buf, int needed) {
        return (needed <= buf.length) ? buf : Arrays.copyOf(buf, Math.max(needed, buf.length << 1));
    }

    /** Diagnostic node distribution string. */
    public String nodeStats() {
        int[] c = new int[5];
        if (root != TAG_EMPTY) countNodes(root, c);
        return String.format("N1=%d N4=%d N16=%d N48=%d N256=%d syms=%d",
                c[0], c[1], c[2], c[3], c[4], encoder.symbolCount());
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
                byte[] s = node4s[id >>> N4_SHIFT];
                int b = (id & N4_MASK) * N4_STRIDE;
                for (int i = 0; i < 4; i++) {
                    int ch = (int) INT_LE.get(s, b + 4 + (i << 2));
                    if (ch != TAG_EMPTY) countNodes(ch, c);
                }
            }
            case TAG_NODE16 -> {
                c[2]++;
                byte[] s = node16s[id >>> N16_SHIFT];
                int b = (id & N16_MASK) * N16_STRIDE;
                for (int i = 0; i < 16; i++) {
                    int ch = (int) INT_LE.get(s, b + 16 + (i << 2));
                    if (ch != TAG_EMPTY) countNodes(ch, c);
                }
            }
            case TAG_NODE48 -> {
                c[3]++;
                byte[] s = node48s[id >>> N48_SHIFT];
                int b = (id & N48_MASK) * N48_STRIDE;
                long occ = (long) LONG_LE.get(s, b);
                while (occ != 0L) {
                    int slot = Long.numberOfTrailingZeros(occ);
                    countNodes((int) INT_LE.get(s, b + 264 + (slot << 2)), c);
                    occ &= occ - 1L;
                }
            }
            case TAG_NODE256 -> {
                c[4]++;
                byte[] s = node256s[id >>> N256_SHIFT];
                int b = (id & N256_MASK) * N256_STRIDE;
                for (int i = 0; i < 256; i++) {
                    int ch = (int) INT_LE.get(s, b + 4 + (i << 2));
                    if (ch != TAG_EMPTY) countNodes(ch, c);
                }
            }
            default -> {}
        }
    }

    /* ===================== EntrySet ===================== */

    @Override
    public Set<Map.Entry<String, V>> entrySet() {
        return new AbstractSet<>() {
            @Override
            public int size() {
                return HopeImmutableArtMap.this.size;
            }

            @Override
            public boolean contains(Object o) {
                if (!(o instanceof Map.Entry<?, ?> e) || !(e.getKey() instanceof String k)) {
                    return false;
                }
                int lid = findLeafId(k);
                return lid >= 0 && Objects.equals(leafVals[lid >>> LEAF_SHIFT][lid & LEAF_MASK], e.getValue());
            }

            @Override
            public Iterator<Map.Entry<String, V>> iterator() {
                ArrayList<Map.Entry<String, V>> entries = new ArrayList<>(size);
                HopeImmutableArtMap.this.forEach((k, v) -> entries.add(new AbstractMap.SimpleImmutableEntry<>(k, v)));
                return new Iterator<>() {
                    private int i;
                    @Override public boolean hasNext() { return i < entries.size(); }
                    @Override public Map.Entry<String, V> next() {
                        if (i >= entries.size()) throw new NoSuchElementException();
                        return entries.get(i++);
                    }
                };
            }
        };
    }

    /* ===================== Exact-Fit Immutable Arena Builder ===================== */

    private static final class Builder<V> {
        private final HopeEncoder encoder;
        private int root = TAG_EMPTY;
        private int size;

        private Object[][] leafVals;
        private int[][] leafOff;
        private int leafNext;

        private byte[][] suffixChunks;
        private int sufChunkIdx;
        private int sufChunkPos;
        private long deadSuffixBytes;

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

        private boolean updatedExisting;

        Builder(HopeEncoder encoder) {
            this.encoder = encoder;
        }

        void put(byte[] key, int klen, V val) {
            updatedExisting = false;
            if (root == TAG_EMPTY) {
                int off = allocSuffix(key, 0, klen);
                root = allocLeaf(val, off);
                size = 1;
                return;
            }
            root = insert(root, key, klen, val, 0);
            if (!updatedExisting) {
                size++;
            }
        }

        private int insert(int cur, byte[] key, int klen, V val, int depth) {
            int tag = cur >>> TAG_SHIFT;
            int id = cur & ID_MASK;
            if (tag == TAG_LEAF) {
                return splitOrUpdateLeaf(cur, id, key, klen, val, depth);
            }
            if (tag == TAG_NODE1) {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = (int) INT_LE.get(slab, base + 4);
                int mismatch = 0;
                while (mismatch < len && depth + mismatch < klen
                        && slab[base + 8 + mismatch] == key[depth + mismatch]) {
                    mismatch++;
                }
                if (mismatch < len) {
                    return splitNode1(id, slab, base, len, mismatch, key, klen, val, depth);
                }
                int child = (int) INT_LE.get(slab, base);
                int nextChild = insert(child, key, klen, val, depth + len);
                if (nextChild != child) {
                    INT_LE.set(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE, nextChild);
                }
                return cur;
            }
            int b = key[depth] & 0xFF;
            int child = findChild(tag, id, b);
            if (child != TAG_EMPTY) {
                int nextChild = insert(child, key, klen, val, depth + 1);
                if (nextChild != child) {
                    replaceChild(tag, id, b, nextChild);
                }
                return cur;
            }
            int off = (depth + 1 < klen) ? allocSuffix(key, depth + 1, klen - depth - 1) : SUFFIX_EMPTY;
            int newLeaf = allocLeaf(val, off);
            return addChild(tag, id, b, newLeaf);
        }

        private int splitOrUpdateLeaf(int leafHandle, int leafId, byte[] key, int klen, V val, int depth) {
            int off = leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
            int remNew = klen - depth;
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
            while (lcp < minLen && chunk[dataPos + lcp] == key[depth + lcp]) {
                lcp++;
            }
            if (lcp == sufLen && lcp == remNew) {
                leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = val;
                updatedExisting = true;
                return leafHandle;
            }
            // Because HOPE encoded keys are strictly prefix-free, lcp < min(sufLen, remNew)!
            int bOld = chunk[dataPos + lcp] & 0xFF;
            int bNew = key[depth + lcp] & 0xFF;
            trimLeafSuffix(leafId, off, sufLen, lcp + 1);
            int newOff = (depth + lcp + 1 < klen)
                    ? allocSuffix(key, depth + lcp + 1, klen - depth - lcp - 1)
                    : SUFFIX_EMPTY;
            int newLeaf = allocLeaf(val, newOff);
            int branch = allocNode4Pair(bOld, leafHandle, bNew, newLeaf);
            return wrapNode1Chain(branch, key, depth, lcp);
        }

        private int splitNode1(int n1Id, byte[] slab, int base, int len, int mismatch,
                               byte[] key, int klen, V val, int depth) {
            int existingChild = (int) INT_LE.get(slab, base);
            int bOld = slab[base + 8 + mismatch] & 0xFF;
            int bNew = key[depth + mismatch] & 0xFF;
            int remOld = len - mismatch - 1;
            int oldBranchChild;
            if (remOld > 0) {
                byte[] remBytes = Arrays.copyOfRange(slab, base + 8 + mismatch + 1, base + 8 + len);
                oldBranchChild = allocNode1(existingChild, remBytes, 0, remOld);
            } else {
                oldBranchChild = existingChild;
            }
            int newOff = (depth + mismatch + 1 < klen)
                    ? allocSuffix(key, depth + mismatch + 1, klen - depth - mismatch - 1)
                    : SUFFIX_EMPTY;
            int newLeaf = allocLeaf(val, newOff);
            int branch = allocNode4Pair(bOld, oldBranchChild, bNew, newLeaf);
            if (mismatch == 0) {
                freeNode1Id(n1Id);
                return branch;
            }
            byte[] s1 = node1s[n1Id >>> N1_SHIFT];
            int b1 = (n1Id & N1_MASK) * N1_STRIDE;
            INT_LE.set(s1, b1, branch);
            INT_LE.set(s1, b1 + 4, mismatch);
            Arrays.fill(s1, b1 + 8 + mismatch, b1 + 24, (byte) 0);
            return makeHandle(TAG_NODE1, n1Id);
        }

        private int wrapNode1Chain(int child, byte[] key, int depth, int len) {
            int cur = child;
            int rem = len;
            while (rem > 0) {
                int chunk = Math.min(rem, 16);
                int start = depth + rem - chunk;
                cur = allocNode1(cur, key, start, chunk);
                rem -= chunk;
            }
            return cur;
        }

        private int allocSuffix(byte[] src, int from, int len) {
            if (len <= 0) return SUFFIX_EMPTY;
            int hdr = (len < 128) ? 1 : 3;
            int total = hdr + len;
            if (suffixChunks == null) {
                suffixChunks = new byte[8][];
                suffixChunks[0] = new byte[Math.max(256, Math.min(SUF_CHUNK, total))];
                if (total > SUF_CHUNK) suffixChunks[0] = new byte[total];
                sufChunkIdx = 0;
                sufChunkPos = 0;
            }
            byte[] cur = suffixChunks[sufChunkIdx];
            if (sufChunkIdx == 0 && sufChunkPos + total > cur.length && cur.length < SUF_CHUNK && total <= SUF_CHUNK) {
                suffixChunks[0] = Arrays.copyOf(cur, Math.min(SUF_CHUNK, Math.max(cur.length << 1, sufChunkPos + total)));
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
            if (hdr == 1) {
                cur[pos] = (byte) len;
            } else {
                cur[pos] = (byte) (0x80 | (len & 0x7F));
                cur[pos + 1] = (byte) ((len >>> 7) & 0xFF);
                cur[pos + 2] = (byte) ((len >>> 15) & 0xFF);
            }
            System.arraycopy(src, from, cur, pos + hdr, len);
            sufChunkPos += total;
            return (sufChunkIdx << SUF_SHIFT) | pos;
        }

        private void trimLeafSuffix(int leafId, int off, int oldLen, int consume) {
            int newLen = oldLen - consume;
            if (newLen <= 0) {
                deadSuffixBytes += oldLen + (oldLen < 128 ? 1 : 3);
                leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = SUFFIX_EMPTY;
                return;
            }
            if (oldLen < 128) {
                int chunkIdx = off >>> SUF_SHIFT;
                int newPos = (off & SUF_MASK) + consume;
                suffixChunks[chunkIdx][newPos] = (byte) newLen;
                leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = (chunkIdx << SUF_SHIFT) | newPos;
                deadSuffixBytes += consume;
                return;
            }
            byte[] oldChunk = suffixChunks[off >>> SUF_SHIFT];
            int newOff = allocSuffix(oldChunk, (off & SUF_MASK) + 3 + consume, newLen);
            deadSuffixBytes += oldLen + 3;
            leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = newOff;
        }

        private int allocLeaf(V val, int sufOff) {
            int id = leafNext++;
            int c = id >>> LEAF_SHIFT;
            int l = id & LEAF_MASK;
            if (leafVals == null) {
                leafVals = new Object[8][];
                leafOff = new int[8][];
            }
            if (c >= leafVals.length) {
                leafVals = Arrays.copyOf(leafVals, leafVals.length << 1);
                leafOff = Arrays.copyOf(leafOff, leafOff.length << 1);
            }
            if (c == 0) {
                if (leafVals[0] == null) {
                    leafVals[0] = new Object[16];
                    leafOff[0] = new int[16];
                } else if (l >= leafVals[0].length) {
                    int nc = Math.min(LEAF_CHUNK, leafVals[0].length << 1);
                    leafVals[0] = Arrays.copyOf(leafVals[0], nc);
                    leafOff[0] = Arrays.copyOf(leafOff[0], nc);
                }
            } else if (leafVals[c] == null) {
                leafVals[c] = new Object[LEAF_CHUNK];
                leafOff[c] = new int[LEAF_CHUNK];
            }
            leafVals[c][l] = val;
            leafOff[c][l] = sufOff;
            return makeHandle(TAG_LEAF, id);
        }

        private int allocNode1(int child, byte[] src, int from, int len) {
            int id;
            if (n1Free >= 0) {
                id = n1Free;
                byte[] s = node1s[id >>> N1_SHIFT];
                n1Free = (int) INT_LE.get(s, (id & N1_MASK) * N1_STRIDE);
                Arrays.fill(s, (id & N1_MASK) * N1_STRIDE, (id & N1_MASK) * N1_STRIDE + N1_STRIDE, (byte) 0);
            } else {
                id = n1Next++;
                int c = id >>> N1_SHIFT;
                int l = id & N1_MASK;
                if (node1s == null) node1s = new byte[8][];
                if (c >= node1s.length) node1s = Arrays.copyOf(node1s, node1s.length << 1);
                if (c == 0) {
                    if (node1s[0] == null) node1s[0] = new byte[8 * N1_STRIDE];
                    else if (l >= node1s[0].length / N1_STRIDE) {
                        node1s[0] = Arrays.copyOf(node1s[0], Math.min(N1_CHUNK, (node1s[0].length / N1_STRIDE) << 1) * N1_STRIDE);
                    }
                } else if (node1s[c] == null) {
                    node1s[c] = new byte[N1_CHUNK * N1_STRIDE];
                }
            }
            byte[] s = node1s[id >>> N1_SHIFT];
            int base = (id & N1_MASK) * N1_STRIDE;
            INT_LE.set(s, base, child);
            INT_LE.set(s, base + 4, len);
            System.arraycopy(src, from, s, base + 8, len);
            return makeHandle(TAG_NODE1, id);
        }

        private void freeNode1Id(int id) {
            INT_LE.set(node1s[id >>> N1_SHIFT], (id & N1_MASK) * N1_STRIDE, n1Free);
            n1Free = id;
        }

        private int allocNode4Id() {
            int id;
            if (n4Free >= 0) {
                id = n4Free;
                byte[] s = node4s[id >>> N4_SHIFT];
                int base = (id & N4_MASK) * N4_STRIDE;
                n4Free = (int) INT_LE.get(s, base);
                Arrays.fill(s, base, base + N4_STRIDE, (byte) 0);
                return id;
            }
            id = n4Next++;
            int c = id >>> N4_SHIFT;
            int l = id & N4_MASK;
            if (node4s == null) node4s = new byte[8][];
            if (c >= node4s.length) node4s = Arrays.copyOf(node4s, node4s.length << 1);
            if (c == 0) {
                if (node4s[0] == null) node4s[0] = new byte[8 * N4_STRIDE];
                else if (l >= node4s[0].length / N4_STRIDE) {
                    node4s[0] = Arrays.copyOf(node4s[0], Math.min(N4_CHUNK, (node4s[0].length / N4_STRIDE) << 1) * N4_STRIDE);
                }
            } else if (node4s[c] == null) {
                node4s[c] = new byte[N4_CHUNK * N4_STRIDE];
            }
            return id;
        }

        private void freeNode4Id(int id) {
            INT_LE.set(node4s[id >>> N4_SHIFT], (id & N4_MASK) * N4_STRIDE, n4Free);
            n4Free = id;
        }

        private int allocNode4Pair(int b1, int c1, int b2, int c2) {
            int id = allocNode4Id();
            byte[] s = node4s[id >>> N4_SHIFT];
            int base = (id & N4_MASK) * N4_STRIDE;
            if (b1 < b2) {
                INT_LE.set(s, base, b1 | (b2 << 8));
                INT_LE.set(s, base + 4, c1);
                INT_LE.set(s, base + 8, c2);
            } else {
                INT_LE.set(s, base, b2 | (b1 << 8));
                INT_LE.set(s, base + 4, c2);
                INT_LE.set(s, base + 8, c1);
            }
            return makeHandle(TAG_NODE4, id);
        }

        private int allocNode16Id() {
            int id;
            if (n16Free >= 0) {
                id = n16Free;
                byte[] s = node16s[id >>> N16_SHIFT];
                int base = (id & N16_MASK) * N16_STRIDE;
                n16Free = (int) INT_LE.get(s, base);
                Arrays.fill(s, base, base + N16_STRIDE, (byte) 0);
                return id;
            }
            id = n16Next++;
            int c = id >>> N16_SHIFT;
            int l = id & N16_MASK;
            if (node16s == null) node16s = new byte[8][];
            if (c >= node16s.length) node16s = Arrays.copyOf(node16s, node16s.length << 1);
            if (c == 0) {
                if (node16s[0] == null) node16s[0] = new byte[4 * N16_STRIDE];
                else if (l >= node16s[0].length / N16_STRIDE) {
                    node16s[0] = Arrays.copyOf(node16s[0], Math.min(N16_CHUNK, (node16s[0].length / N16_STRIDE) << 1) * N16_STRIDE);
                }
            } else if (node16s[c] == null) {
                node16s[c] = new byte[N16_CHUNK * N16_STRIDE];
            }
            return id;
        }

        private void freeNode16Id(int id) {
            INT_LE.set(node16s[id >>> N16_SHIFT], (id & N16_MASK) * N16_STRIDE, n16Free);
            n16Free = id;
        }

        private int allocNode48Id() {
            int id;
            if (n48Free >= 0) {
                id = n48Free;
                byte[] s = node48s[id >>> N48_SHIFT];
                int base = (id & N48_MASK) * N48_STRIDE;
                n48Free = (int) INT_LE.get(s, base);
                Arrays.fill(s, base, base + N48_STRIDE, (byte) 0);
                return id;
            }
            id = n48Next++;
            int c = id >>> N48_SHIFT;
            int l = id & N48_MASK;
            if (node48s == null) node48s = new byte[8][];
            if (c >= node48s.length) node48s = Arrays.copyOf(node48s, node48s.length << 1);
            if (c == 0) {
                if (node48s[0] == null) node48s[0] = new byte[2 * N48_STRIDE];
                else if (l >= node48s[0].length / N48_STRIDE) {
                    node48s[0] = Arrays.copyOf(node48s[0], Math.min(N48_CHUNK, (node48s[0].length / N48_STRIDE) << 1) * N48_STRIDE);
                }
            } else if (node48s[c] == null) {
                node48s[c] = new byte[N48_CHUNK * N48_STRIDE];
            }
            return id;
        }

        private void freeNode48Id(int id) {
            INT_LE.set(node48s[id >>> N48_SHIFT], (id & N48_MASK) * N48_STRIDE, n48Free);
            n48Free = id;
        }

        private int allocNode256Id() {
            int id = n256Next++;
            int c = id >>> N256_SHIFT;
            int l = id & N256_MASK;
            if (node256s == null) node256s = new byte[8][];
            if (c >= node256s.length) node256s = Arrays.copyOf(node256s, node256s.length << 1);
            if (c == 0) {
                if (node256s[0] == null) node256s[0] = new byte[N256_STRIDE];
                else if (l >= node256s[0].length / N256_STRIDE) {
                    node256s[0] = Arrays.copyOf(node256s[0], Math.min(N256_CHUNK, (node256s[0].length / N256_STRIDE) << 1) * N256_STRIDE);
                }
            } else if (node256s[c] == null) {
                node256s[c] = new byte[N256_CHUNK * N256_STRIDE];
            }
            return id;
        }

        private int findChild(int tag, int id, int b) {
            if (tag == TAG_NODE4) {
                byte[] s = node4s[id >>> N4_SHIFT];
                int base = (id & N4_MASK) * N4_STRIDE;
                int k = (int) INT_LE.get(s, base);
                if ((k & 0xFF) == b) return (int) INT_LE.get(s, base + 4);
                if (((k >>> 8) & 0xFF) == b) return (int) INT_LE.get(s, base + 8);
                if (((k >>> 16) & 0xFF) == b) return (int) INT_LE.get(s, base + 12);
                if ((k >>> 24) == b) return (int) INT_LE.get(s, base + 16);
                return TAG_EMPTY;
            }
            if (tag == TAG_NODE16) {
                byte[] s = node16s[id >>> N16_SHIFT];
                int base = (id & N16_MASK) * N16_STRIDE;
                return ArenaArtMap.VECTOR_NODE16_ENABLED
                        ? VectorNode16Helper.findChildNode16(s, base, b)
                        : ArenaArtMap.findChildNode16Swar(s, base, b);
            }
            if (tag == TAG_NODE48) {
                byte[] s = node48s[id >>> N48_SHIFT];
                int base = (id & N48_MASK) * N48_STRIDE;
                int slot = s[base + 8 + b];
                return slot != 0 ? (int) INT_LE.get(s, base + 264 + ((slot - 1) << 2)) : TAG_EMPTY;
            }
            byte[] s = node256s[id >>> N256_SHIFT];
            int base = (id & N256_MASK) * N256_STRIDE;
            return (int) INT_LE.get(s, base + 4 + (b << 2));
        }

        private void replaceChild(int tag, int id, int b, int child) {
            switch (tag) {
                case TAG_NODE4 -> {
                    byte[] s = node4s[id >>> N4_SHIFT];
                    int base = (id & N4_MASK) * N4_STRIDE;
                    int k = (int) INT_LE.get(s, base);
                    if ((k & 0xFF) == b) INT_LE.set(s, base + 4, child);
                    else if (((k >>> 8) & 0xFF) == b) INT_LE.set(s, base + 8, child);
                    else if (((k >>> 16) & 0xFF) == b) INT_LE.set(s, base + 12, child);
                    else INT_LE.set(s, base + 16, child);
                }
                case TAG_NODE16 -> {
                    byte[] s = node16s[id >>> N16_SHIFT];
                    int base = (id & N16_MASK) * N16_STRIDE;
                    int cnt = node16Count(s, base);
                    for (int i = 0; i < cnt; i++) {
                        if ((s[base + i] & 0xFF) == b) {
                            INT_LE.set(s, base + 16 + (i << 2), child);
                            return;
                        }
                    }
                }
                case TAG_NODE48 -> {
                    byte[] s = node48s[id >>> N48_SHIFT];
                    int base = (id & N48_MASK) * N48_STRIDE;
                    int slot = s[base + 8 + b];
                    INT_LE.set(s, base + 264 + ((slot - 1) << 2), child);
                }
                case TAG_NODE256 -> {
                    byte[] s = node256s[id >>> N256_SHIFT];
                    int base = (id & N256_MASK) * N256_STRIDE;
                    INT_LE.set(s, base + 4 + (b << 2), child);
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
                default -> throw new IllegalStateException();
            };
        }

        private int addChildNode4(int id, int b, int child) {
            byte[] s = node4s[id >>> N4_SHIFT];
            int base = (id & N4_MASK) * N4_STRIDE;
            int cnt = node4Count(s, base);
            int k = (int) INT_LE.get(s, base);
            if (cnt < 4) {
                int pos = 0;
                while (pos < cnt && ((k >>> (pos << 3)) & 0xFF) < b) pos++;
                for (int i = cnt; i > pos; i--) {
                    INT_LE.set(s, base + 4 + (i << 2), (int) INT_LE.get(s, base + 4 + ((i - 1) << 2)));
                }
                INT_LE.set(s, base + 4 + (pos << 2), child);
                int loMask = (pos == 0) ? 0 : (-1 >>> ((4 - pos) << 3));
                INT_LE.set(s, base, (k & loMask) | (b << (pos << 3)) | ((k & ~loMask) << 8));
                return makeHandle(TAG_NODE4, id);
            }
            int c0 = (int) INT_LE.get(s, base + 4);
            int c1 = (int) INT_LE.get(s, base + 8);
            int c2 = (int) INT_LE.get(s, base + 12);
            int c3 = (int) INT_LE.get(s, base + 16);
            freeNode4Id(id);
            int n16Id = allocNode16Id();
            byte[] d = node16s[n16Id >>> N16_SHIFT];
            int db = (n16Id & N16_MASK) * N16_STRIDE;
            LONG_LE.set(d, db, Integer.toUnsignedLong(k));
            INT_LE.set(d, db + 16, c0);
            INT_LE.set(d, db + 20, c1);
            INT_LE.set(d, db + 24, c2);
            INT_LE.set(d, db + 28, c3);
            return addChildNode16(n16Id, b, child);
        }

        private int addChildNode16(int id, int b, int child) {
            byte[] s = node16s[id >>> N16_SHIFT];
            int base = (id & N16_MASK) * N16_STRIDE;
            int cnt = node16Count(s, base);
            if (cnt < 16) {
                int pos = 0;
                while (pos < cnt && (s[base + pos] & 0xFF) < b) pos++;
                if (pos < cnt) {
                    System.arraycopy(s, base + pos, s, base + pos + 1, cnt - pos);
                    System.arraycopy(s, base + 16 + (pos << 2), s, base + 16 + ((pos + 1) << 2), (cnt - pos) << 2);
                }
                s[base + pos] = (byte) b;
                INT_LE.set(s, base + 16 + (pos << 2), child);
                return makeHandle(TAG_NODE16, id);
            }
            int n48Id = allocNode48Id();
            byte[] d = node48s[n48Id >>> N48_SHIFT];
            int db = (n48Id & N48_MASK) * N48_STRIDE;
            for (int i = 0; i < 16; i++) {
                int kb = s[base + i] & 0xFF;
                d[db + 8 + kb] = (byte) (i + 1);
                INT_LE.set(d, db + 264 + (i << 2), (int) INT_LE.get(s, base + 16 + (i << 2)));
            }
            LONG_LE.set(d, db, 0xFFFFL);
            freeNode16Id(id);
            return addChildNode48(n48Id, b, child);
        }

        private int addChildNode48(int id, int b, int child) {
            byte[] s = node48s[id >>> N48_SHIFT];
            int base = (id & N48_MASK) * N48_STRIDE;
            long occ = (long) LONG_LE.get(s, base);
            long freeBits = ~occ & 0xFFFF_FFFF_FFFFL;
            if (freeBits != 0L) {
                int slot = Long.numberOfTrailingZeros(freeBits);
                LONG_LE.set(s, base, occ | (1L << slot));
                s[base + 8 + b] = (byte) (slot + 1);
                INT_LE.set(s, base + 264 + (slot << 2), child);
                return makeHandle(TAG_NODE48, id);
            }
            int n256Id = allocNode256Id();
            byte[] d = node256s[n256Id >>> N256_SHIFT];
            int db = (n256Id & N256_MASK) * N256_STRIDE;
            for (int i = 0; i < 256; i++) {
                int slot = s[base + 8 + i];
                if (slot != 0) {
                    INT_LE.set(d, db + 4 + (i << 2), (int) INT_LE.get(s, base + 264 + ((slot - 1) << 2)));
                }
            }
            INT_LE.set(d, db, 48);
            freeNode48Id(id);
            return addChildNode256(n256Id, b, child);
        }

        private int addChildNode256(int id, int b, int child) {
            byte[] s = node256s[id >>> N256_SHIFT];
            int base = (id & N256_MASK) * N256_STRIDE;
            INT_LE.set(s, base, ((int) INT_LE.get(s, base)) + 1);
            INT_LE.set(s, base + 4 + (b << 2), child);
            return makeHandle(TAG_NODE256, id);
        }

        private static int node4Count(byte[] s, int b) {
            int c = 0;
            while (c < 4 && (int) INT_LE.get(s, b + 4 + (c << 2)) != TAG_EMPTY) c++;
            return c;
        }

        private static int node16Count(byte[] s, int b) {
            int c = 0;
            while (c < 16 && (int) INT_LE.get(s, b + 16 + (c << 2)) != TAG_EMPTY) c++;
            return c;
        }

        private static int makeHandle(int tag, int id) {
            return (tag << TAG_SHIFT) | id;
        }

        /** Compacts suffixArena (removing all split-trimmed dead bytes) and trims all outer/last chunks tightly! */
        HopeImmutableArtMap<V> build() {
            // Compact suffix arena if split-trimming left dead bytes
            if (suffixChunks != null && deadSuffixBytes > 0) {
                byte[][] oldChunks = this.suffixChunks;
                this.suffixChunks = null;
                this.sufChunkIdx = 0;
                this.sufChunkPos = 0;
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
                        leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK] = allocSuffix(oc, op + hdr, len);
                    }
                }
            }
            // Trim suffixChunks tightly
            if (suffixChunks != null) {
                suffixChunks = Arrays.copyOf(suffixChunks, sufChunkIdx + 1);
                if (sufChunkPos < suffixChunks[sufChunkIdx].length) {
                    suffixChunks[sufChunkIdx] = Arrays.copyOf(suffixChunks[sufChunkIdx], sufChunkPos);
                }
            }
            // Trim leaf chunks tightly
            if (leafVals != null) {
                int numLeafChunks = ((leafNext - 1) >>> LEAF_SHIFT) + 1;
                leafVals = Arrays.copyOf(leafVals, numLeafChunks);
                leafOff = Arrays.copyOf(leafOff, numLeafChunks);
                int lastCount = ((leafNext - 1) & LEAF_MASK) + 1;
                if (leafVals[numLeafChunks - 1].length > lastCount) {
                    leafVals[numLeafChunks - 1] = Arrays.copyOf(leafVals[numLeafChunks - 1], lastCount);
                    leafOff[numLeafChunks - 1] = Arrays.copyOf(leafOff[numLeafChunks - 1], lastCount);
                }
            }
            node1s = trimSlab(node1s, n1Next, N1_SHIFT, N1_MASK, N1_STRIDE);
            node4s = trimSlab(node4s, n4Next, N4_SHIFT, N4_MASK, N4_STRIDE);
            node16s = trimSlab(node16s, n16Next, N16_SHIFT, N16_MASK, N16_STRIDE);
            node48s = trimSlab(node48s, n48Next, N48_SHIFT, N48_MASK, N48_STRIDE);
            node256s = trimSlab(node256s, n256Next, N256_SHIFT, N256_MASK, N256_STRIDE);

            return new HopeImmutableArtMap<>(encoder, root, size,
                    leafVals, leafOff, suffixChunks,
                    node1s, node4s, node16s, node48s, node256s);
        }

        private static byte[][] trimSlab(byte[][] slab, int count, int shift, int mask, int stride) {
            if (slab == null || count == 0) return null;
            int chunks = ((count - 1) >>> shift) + 1;
            slab = Arrays.copyOf(slab, chunks);
            int lastBytes = (((count - 1) & mask) + 1) * stride;
            if (slab[chunks - 1].length > lastBytes) {
                slab[chunks - 1] = Arrays.copyOf(slab[chunks - 1], lastBytes);
            }
            return slab;
        }
    }
}

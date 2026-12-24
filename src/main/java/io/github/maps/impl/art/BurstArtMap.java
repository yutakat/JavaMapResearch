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
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.Set;
import java.util.function.BiConsumer;

/**
 * **Adaptive Burst-ART ({@code BurstArtMap<V>})**: a 100% mutable, strictly ordered,
 * key-absorbing {@code Map<String, V>} that unifies an arena-packed Adaptive Radix Tree
 * ({@code Node1}/{@code Node4}/{@code Node16}/{@code Node48}/{@code Node256} + singleton
 * {@code TAG_LEAF}) with a Wormhole-style SWAR burst leaf ({@code TAG_NODEWH}, using the free
 * 3-bit node tag {@code 7}).
 *
 * <p>Backed by the Lean 4 formal proofs in {@code formal/burstart/BurstArt/Model.lean}:
 * <ul>
 *   <li>{@code swarLookup_eq_fullLookup}: 1-byte SWAR tag-filtered lookup on an unsorted
 *       {@code NodeWH} has zero false negatives and exact lookup equivalence.</li>
 *   <li>{@code whInsert_lookup}: unsorted O(1) append/overwrite satisfies exact map semantics.</li>
 *   <li>{@code burst_strictly_smaller}: radix bursting a full {@code NodeWH} after stripping its
 *       LCP produces strictly smaller child buckets in a single step (guaranteed termination).</li>
 *   <li>{@code burst_lookup_equiv} / {@code fold_lookup_equiv}: bursting and bottom-up folding
 *       ({@link #compact()}) preserve exact lookup equivalence for all keys.</li>
 * </ul>
 *
 * <p>Key engineering highlights:
 * <ul>
 *   <li><b>Zero retained {@code String} key objects</b>: shared prefixes live in arena-packed
 *       {@code Node1}s; leaf suffixes live inside either singleton {@code suffixChunks} or
 *       contiguous 2-array {@code NodeWH} containers ({@code Object[] vals} + single packed
 *       {@code byte[] buf} storing {@code [tags | sufOffLen | sufArena]}, only 64 B fixed
 *       object/array-header overhead).</li>
 *   <li><b>Fewer pointer chases + 8-way SWAR {@code 0 B/op} lookup</b>: collapses the bottom
 *       3–4 levels of tiny {@code Node4}/{@code Node1} nodes into a single cache-contiguous
 *       {@code NodeWH}, rejecting misses via 8-way SWAR fingerprints.</li>
 *   <li><b>Unsorted O(1) append {@code put()} + lazy on-demand sort</b>: avoids array shifting
 *       during mutations; bursts in O(K) by next byte when {@code count == burstLimit}; sorts
 *       {@code NodeWH} slots in-place only on ordered iteration.</li>
 *   <li><b>Optional bottom-up {@link #compact()} &amp; Suffix-HOPE {@link #compact(SuffixMode)}</b>:
 *       folds small ART subtrees ({@code <= burstLimit}) into exact-sized sorted {@code NodeWH}s
 *       and optionally compresses their post-LCP suffixes with order-preserving Suffix-HOPE while
 *       remaining 100% mutable.</li>
 * </ul>
 */
public final class BurstArtMap<V> extends AbstractMap<String, V> {

    public enum SuffixMode {
        RAW,
        SUFFIX_HOPE_SC,
        SUFFIX_HOPE_ALM,
        SUFFIX_OPT_HOPE,
        SUFFIX_ONPAIR16_HOPE
    }

    public static final int DEFAULT_BURST_LIMIT = 32;
    public static final int MIN_BURST_LIMIT = 4;
    public static final int MAX_BURST_LIMIT = 64;

    private static final VarHandle INT_LE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private static final long SWAR_ONES = 0x0101_0101_0101_0101L;
    private static final long SWAR_HIGH = 0x8080_8080_8080_8080L;

    // 3-bit node tags (0..7 all utilized!)
    private static final int TAG_SHIFT = 29;
    private static final int ID_MASK = (1 << TAG_SHIFT) - 1;

    private static final int TAG_EMPTY = 0;
    private static final int TAG_LEAF = 1;
    private static final int TAG_NODE1 = 2;
    private static final int TAG_NODE4 = 3;
    private static final int TAG_NODE16 = 4;
    private static final int TAG_NODE48 = 5;
    private static final int TAG_NODE256 = 6;
    private static final int TAG_NODEWH = 7;

    // Packed (off << 13) | len inside NodeWH: max suffix 8191 B, max arena 262143 B
    private static final int WH_LEN_BITS = 13;
    private static final int WH_LEN_MASK = (1 << WH_LEN_BITS) - 1;
    private static final int WH_MAX_OFF = (1 << (31 - WH_LEN_BITS)) - 1;
    private static final int WH_FLAG_SORTED = 1 << 30;
    private static final int WH_FLAG_HOPE = 1 << 31;
    private static final int WH_DEAD_MASK = (1 << 30) - 1;

    // Chunk geometries (identical to StringArenaArtMap)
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

    private static final byte[] EMPTY_BYTES = new byte[0];

    /**
     * Compact 2-array Wormhole-style burst container:
     * {@code buf} packs {@code [tags (multiple of 8 B) | int[cap] sufOffLen | sufArena]} into
     * one cache-contiguous byte array, keeping fixed overhead at ~64 B per {@code NodeWH}.
     */
    private static final class NodeWH {
        int count;
        int cap;
        int arenaPos;
        int meta; // deadBytes (bits 0..29) | SORTED (bit 30) | HOPE (bit 31)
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

        static int tagsBytes(int cap) {
            return (cap + 7) & ~7;
        }

        static int arenaBase(int cap) {
            return tagsBytes(cap) + (cap << 2);
        }

        boolean isSorted() {
            return (meta & WH_FLAG_SORTED) != 0;
        }

        boolean isHope() {
            return (meta & WH_FLAG_HOPE) != 0;
        }

        int deadBytes() {
            return meta & WH_DEAD_MASK;
        }

        void setSorted(boolean s) {
            if (s) meta |= WH_FLAG_SORTED;
            else meta &= ~WH_FLAG_SORTED;
        }

        void addDeadBytes(int n) {
            int d = (meta & WH_DEAD_MASK) + n;
            meta = (meta & ~WH_DEAD_MASK) | (d & WH_DEAD_MASK);
        }

        void clearDeadBytes() {
            meta &= ~WH_DEAD_MASK;
        }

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
            if (!growSlots && !growArena) {
                return;
            }

            if (!growSlots && deadBytes() > (arenaPos >>> 2)) {
                compactBufInPlace(curCap, Math.max(curArenaCap, arenaPos - deadBytes() + needBytes));
                return;
            }

            int newCap = curCap;
            if (growSlots) {
                newCap = Math.min(maxCap, Math.max(needSlots, curCap + Math.max(4, curCap >>> 2)));
            }
            int liveBytes = arenaPos - deadBytes();
            int newArenaCap;
            if (growArena) {
                int target = Math.max(liveBytes + needBytes, curArenaCap + Math.max(24, curArenaCap >>> 2));
                newArenaCap = Math.min(WH_MAX_OFF, target);
            } else {
                newArenaCap = Math.max(curArenaCap, arenaPos);
            }

            if (growSlots) {
                vals = Arrays.copyOf(vals, newCap);
            }
            if (deadBytes() > 0 && (growArena || growSlots)) {
                compactBufInPlace(newCap, Math.max(liveBytes + needBytes, newArenaCap));
            } else {
                int newOffBase = tagsBytes(newCap);
                int newABase = newOffBase + (newCap << 2);
                byte[] nb = new byte[newABase + newArenaCap];
                System.arraycopy(buf, 0, nb, 0, count);
                System.arraycopy(buf, curOffBase, nb, newOffBase, count << 2);
                if (arenaPos > 0) {
                    System.arraycopy(buf, curABase, nb, newABase, arenaPos);
                }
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
            if (vals.length != targetCap) {
                vals = Arrays.copyOf(vals, targetCap);
            }
            this.cap = targetCap;
            this.buf = nb;
            this.arenaPos = pos;
            clearDeadBytes();
        }

        void shrinkExact() {
            int live = arenaPos - deadBytes();
            if (cap == count && deadBytes() == 0 && buf.length == arenaBase(count) + live) {
                return;
            }
            compactBufInPlace(Math.max(2, count), live);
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
            // Insertion sort: count <= 64, zero allocation, AVX2-intrinsified compareUnsigned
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
                    if (Arrays.compareUnsigned(b, jOff, jOff + jLen, b, kOff, kOff + kLen) <= 0) {
                        break;
                    }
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

    // Optional Suffix-HOPE encoder for NodeWH leaves (null in RAW mode)
    private SuffixMode suffixMode = SuffixMode.RAW;
    private HopeEncoder hopeEncoder;
    private byte[] probeRawBuf = new byte[256];
    private byte[] probeEncBuf = new byte[512];

    // Singleton leaf arenas (TAG_LEAF)
    private Object[][] leafVals;
    private int[][] leafOff;
    private int leafNext;
    private int[] freeLeaves;
    private int freeLeafCount;

    // Compact chunked suffix arena for TAG_LEAF
    private byte[][] suffixChunks;
    private int sufChunkIdx;
    private int sufChunkPos;
    private long liveSuffixBytes;
    private long deadSuffixBytes;

    // NodeWH table with free list (TAG_NODEWH)
    private NodeWH[] whNodes;
    private int whNext;
    private int[] freeWhNodes;
    private int freeWhCount;

    // Typed byte[][] ART node arenas with intrusive free lists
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

    public BurstArtMap() {
        this(DEFAULT_BURST_LIMIT);
    }

    public BurstArtMap(int burstLimit) {
        this(burstLimit, false);
    }

    /**
     * Creates a {@code BurstArtMap} with optional {@code deferredFold} bulk-build mode.
     * When {@code deferredFold} is {@code true}, {@link #put} inserts directly as a pure
     * Arena-ART (zero {@code NodeWH} growth or bursting overhead) until {@link #compact()}
     * folds all small subtrees ({@code 2 <= count <= burstLimit}) into exact-sized sorted
     * {@code NodeWH}s in one pass and switches back to normal Burst-ART mode.
     */
    public BurstArtMap(int burstLimit, boolean deferredFold) {
        if (burstLimit < MIN_BURST_LIMIT || burstLimit > MAX_BURST_LIMIT) {
            throw new IllegalArgumentException(
                    "burstLimit must be in [" + MIN_BURST_LIMIT + ", " + MAX_BURST_LIMIT + "]: " + burstLimit);
        }
        this.burstLimit = burstLimit;
        this.deferredFold = deferredFold;
    }

    public int burstLimit() {
        return burstLimit;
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

    public static <V> BurstArtMap<V> fromArrays(String[] keys, V[] values) {
        return fromArrays(keys, values, DEFAULT_BURST_LIMIT);
    }

    public static <V> BurstArtMap<V> fromArrays(String[] keys, V[] values, int burstLimit) {
        if (keys.length != values.length) {
            throw new IllegalArgumentException("keys and values length mismatch");
        }
        BurstArtMap<V> map = new BurstArtMap<>(burstLimit);
        for (int i = 0; i < keys.length; i++) {
            map.put(keys[i], values[i]);
        }
        return map;
    }

    @SuppressWarnings("unchecked")
    public static <V> BurstArtMap<V> fromObjectArrays(Object[] keys, Object[] values, int burstLimit) {
        return fromObjectArrays(keys, values, burstLimit, false);
    }

    @SuppressWarnings("unchecked")
    public static <V> BurstArtMap<V> fromObjectArrays(
            Object[] keys, Object[] values, int burstLimit, boolean deferredFold) {
        if (keys.length != values.length) {
            throw new IllegalArgumentException("keys and values length mismatch");
        }
        BurstArtMap<V> map = new BurstArtMap<>(burstLimit, deferredFold);
        for (int i = 0; i < keys.length; i++) {
            map.put((String) keys[i], (V) values[i]);
        }
        return map;
    }

    /**
     * Direct zero-sort bulk construction from an existing {@link StringArenaArtMap}, followed by
     * exact bottom-up compaction and optional Suffix-HOPE compression.
     */
    public static <V> BurstArtMap<V> fromStringArenaArt(
            StringArenaArtMap<V> art, int burstLimit, SuffixMode mode) {
        BurstArtMap<V> map = new BurstArtMap<>(burstLimit);
        if (art.isEmpty()) {
            return map;
        }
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
                    if (b < 2 || b > 0x7F) {
                        fast[0] = false;
                        break;
                    }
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
        int cur = this.root;
        if (cur == TAG_EMPTY || !(key instanceof String s)) {
            return null;
        }
        if (!this.allFastAscii) {
            return getSlow(cur, s);
        }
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
                if (len < 0) {
                    return null;
                }
                depth += len;
                cur = (int) INT_LE.get(slab, base);
            } else {
                int b;
                if (depth < slen) {
                    char ch = s.charAt(depth);
                    if (ch < 2 || ch > 0x7F) {
                        return null;
                    }
                    b = ch;
                } else if (depth == slen) {
                    b = 0;
                } else {
                    return null;
                }
                cur = findChild(tag, id, b);
                if (cur == TAG_EMPTY) {
                    return null;
                }
                depth++;
            }
        }
    }

    @Override
    public boolean containsKey(Object key) {
        int cur = this.root;
        if (cur == TAG_EMPTY || !(key instanceof String s)) {
            return false;
        }
        if (!this.allFastAscii) {
            return containsSlow(cur, s);
        }
        int slen = s.length();
        int depth = 0;
        while (true) {
            int tag = cur >>> TAG_SHIFT;
            int id = cur & ID_MASK;
            if (tag == TAG_NODEWH) {
                return findSlotInWhFastAscii(whNodes[id], s, slen, depth) >= 0;
            }
            if (tag == TAG_LEAF) {
                return matchLeafFast(id, s, slen, depth);
            }
            if (tag == TAG_NODE1) {
                byte[] slab = node1s[id >>> N1_SHIFT];
                int base = (id & N1_MASK) * N1_STRIDE;
                int len = matchNode1Fast(slab, base, s, slen, depth);
                if (len < 0) {
                    return false;
                }
                depth += len;
                cur = (int) INT_LE.get(slab, base);
            } else {
                int b;
                if (depth < slen) {
                    char ch = s.charAt(depth);
                    if (ch < 2 || ch > 0x7F) {
                        return false;
                    }
                    b = ch;
                } else if (depth == slen) {
                    b = 0;
                } else {
                    return false;
                }
                cur = findChild(tag, id, b);
                if (cur == TAG_EMPTY) {
                    return false;
                }
                depth++;
            }
        }
    }

    /* ===================== NodeWH Fast-Path SWAR Lookup (0 B/op) ===================== */

    private Object getFromWhFastAscii(NodeWH wh, String s, int slen, int depth) {
        if (depth > slen) {
            return null;
        }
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
        if (depth > slen) {
            return -1;
        }
        int rem = slen - depth;
        if (wh.isHope()) {
            return findSlotInWhHopeAscii(wh, s, depth, rem);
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
                        return slot;
                    }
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
        int encLen = -2; // lazy: skip HOPE encoding completely when SWAR tags reject!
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
                        if (ch < 2 || ch > 0x7F) {
                            return -1;
                        }
                        probeRawBuf[i] = (byte) ch;
                    }
                    encLen = encodeToProbeBuf(probeRawBuf, 0, rem);
                    if (encLen < 0) {
                        return -1;
                    }
                }
                int offLen = (int) INT_LE.get(buf, offBase + (slot << 2));
                if ((offLen & WH_LEN_MASK) == encLen) {
                    int pos = arenaBase + (offLen >>> WH_LEN_BITS);
                    if (Arrays.equals(buf, pos, pos + encLen, probeEncBuf, 0, encLen)) {
                        return slot;
                    }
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
                    if (Arrays.equals(buf, pos, pos + len, target, off, off + len)) {
                        return slot;
                    }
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
                    if (Arrays.equals(buf, pos, pos + encLen, probeEncBuf, 0, encLen)) {
                        return slot;
                    }
                }
            }
        }
        return -1;
    }

    private int findSlotInWhRawBytes(NodeWH wh, byte[] enc, int depth, int elen) {
        if (depth > elen) {
            return -1;
        }
        int rem = elen - depth;
        if (wh.isHope()) {
            return findSlotInWhHopeRawBytes(wh, enc, depth, rem);
        }
        return findSlotInWhBytes(wh, tagOfBytes(enc, depth, rem), enc, depth, rem);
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
            if (tag == TAG_NODEWH) {
                return findSlotInWhRawBytes(whNodes[id], enc, depth, elen) >= 0;
            }
            if (tag == TAG_LEAF) {
                return matchLeafBytes(id, enc, elen, depth);
            }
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

        boolean fastAsciiKey = isFastAscii(key);
        if (allFastAscii && !fastAsciiKey) {
            upgradeToGeneralUtf8();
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
        if (!found) {
            size++;
        }
        return (V) oldValue;
    }

    private void upgradeToGeneralUtf8() {
        if (hopeEncoder != null) {
            downgradeAllWhToRaw();
        }
        allFastAscii = false;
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
            if (!isFastAscii(s)) {
                return null;
            }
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
        whNodes = null;
        whNext = 0;
        freeWhNodes = null;
        freeWhCount = 0;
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

    /* ===================== Insert & Burst Logic ===================== */

    private int insertAscii(int cur, String s, int slen, V value, int depth) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_NODEWH) {
            return insertIntoWhAscii(cur, id, s, slen, value, depth);
        }
        if (tag == TAG_LEAF) {
            return promoteOrUpdateLeafAscii(cur, id, s, slen, value, depth);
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

    /**
     * When a singleton {@code TAG_LEAF} receives a second distinct key:
     * strip their LCP into a {@code Node1} chain and promote both into a compact {@code NodeWH(cap=4)}.
     */
    private int promoteOrUpdateLeafAscii(int leafHandle, int leafId, String s, int slen, V value, int depth) {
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
        int oldRemLen = sufLen - lcp;
        int newRemLen = remNew - lcp;
        // Fallback to Node4 if deferredFold is active OR either suffix exceeds NodeWH limit (8191 B)
        if (deferredFold || oldRemLen > WH_LEN_MASK || newRemLen > WH_LEN_MASK) {
            int bOld = (lcp < sufLen) ? (chunk[dataPos + lcp] & 0xFF) : 0;
            int bNew = (lcp < remNew) ? s.charAt(depth + lcp) : 0;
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

        Object existingVal = leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        // Copy old suffix slice before freeing leaf
        byte[] oldRem = oldRemLen > 0 ? Arrays.copyOfRange(chunk, dataPos + lcp, dataPos + sufLen) : EMPTY_BYTES;
        freeLeaf(leafId);

        int whHandle = createPairWhAscii(oldRem, existingVal, s, depth + lcp, newRemLen, value);
        return wrapNode1ChainAscii(whHandle, s, depth, lcp);
    }

    private int createPairWhAscii(byte[] s1, Object v1, String s2, int off2, int len2, Object v2) {
        if (hopeEncoder != null) {
            byte[] b2 = new byte[len2];
            for (int i = 0; i < len2; i++) b2[i] = (byte) s2.charAt(off2 + i);
            return createPairWhBytes(s1, v1, b2, 0, len2, v2);
        }
        int initArena = Math.max(16, s1.length + len2 + 16);
        int whId = allocWh(4, initArena, false, false);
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
                int initArena = Math.max(16, e1Len + e2Len + 12);
                int whId = allocWh(4, initArena, false, true);
                NodeWH wh = whNodes[whId];
                wh.appendEntry(t1, e1, 0, e1Len, v1, burstLimit);
                wh.appendEntry(t2, probeEncBuf, 0, e2Len, v2, burstLimit);
                return makeHandle(TAG_NODEWH, whId);
            }
            downgradeAllWhToRaw();
        }
        int initArena = Math.max(16, s1.length + len2 + 12);
        int whId = allocWh(4, initArena, false, false);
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
            for (int i = 0; i < rem; i++) {
                probeRawBuf[i] = (byte) s.charAt(depth + i);
            }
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
        // Full (or oversized suffix): radix burst NodeWH!
        byte[] newRaw = new byte[rem];
        for (int i = 0; i < rem; i++) {
            newRaw[i] = (byte) s.charAt(depth + i);
        }
        return burstNodeWh(whId, newRaw, value);
    }

    private int insertBytes(int cur, byte[] enc, int elen, V value, int depth) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_NODEWH) {
            return insertIntoWhBytes(cur, id, enc, depth, elen - depth, value);
        }
        if (tag == TAG_LEAF) {
            return promoteOrUpdateLeafBytes(cur, id, enc, elen, value, depth);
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

    private int promoteOrUpdateLeafBytes(int leafHandle, int leafId, byte[] enc, int elen, V value, int depth) {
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
        int oldRemLen = sufLen - lcp;
        int newRemLen = remNew - lcp;
        if (deferredFold || oldRemLen > WH_LEN_MASK || newRemLen > WH_LEN_MASK) {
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

        Object existingVal = leafVals[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK];
        byte[] oldRem = oldRemLen > 0 ? Arrays.copyOfRange(chunk, dataPos + lcp, dataPos + sufLen) : EMPTY_BYTES;
        freeLeaf(leafId);

        int whHandle = createPairWhBytes(oldRem, existingVal, enc, depth + lcp, newRemLen, value);
        return wrapNode1ChainBytes(whHandle, enc, depth, lcp);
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
                byte[] newRaw = Arrays.copyOfRange(raw, rawOff, rawOff + rawLen);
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
        byte[] newRaw = Arrays.copyOfRange(raw, rawOff, rawOff + rawLen);
        return burstNodeWh(whId, newRaw, value);
    }

    /**
     * Radix-bursts a full {@code NodeWH} + incoming entry into:
     * {@code Node1(commonLcp) -> Branch(Node4/16/48/256) -> {TAG_LEAF (singleton) | Node1(blcp) + NodeWH (bucket >= 2)}}.
     * Proved to terminate in a single step with exact lookup equivalence in {@code BurstArt/Model.lean}.
     */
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
        // 1. Compute common LCP across all n entries
        byte[] first = rawSufs[0];
        int common = first.length - startDepth;
        for (int i = 1; i < n && common > 0; i++) {
            byte[] s = rawSufs[i];
            int max = Math.min(common, s.length - startDepth);
            int k = 0;
            while (k < max && first[startDepth + k] == s[startDepth + k]) {
                k++;
            }
            common = k;
        }
        int branchDepth = startDepth + common;

        // 2. Partition into buckets by headByte (0 if len == branchDepth, else s[branchDepth] & 0xFF)
        int[] bucketCounts = new int[256];
        int[] bucketHeads = new int[256];
        Arrays.fill(bucketHeads, -1);
        int[] nextInBucket = new int[n];
        int distinctBytes = 0;
        for (int i = 0; i < n; i++) {
            byte[] s = rawSufs[i];
            int b = (s.length == branchDepth) ? 0 : (s[branchDepth] & 0xFF);
            if (bucketCounts[b] == 0) {
                distinctBytes++;
            }
            bucketCounts[b]++;
            nextInBucket[i] = bucketHeads[b];
            bucketHeads[b] = i;
        }

        // 3. Build child handle for each non-empty bucket in ascending byte order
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
                // Collect bucket entries
                byte[][] bSufs = new byte[cnt][];
                Object[] bVals = new Object[cnt];
                int k = 0;
                for (int idx = bucketHeads[b]; idx != -1; idx = nextInBucket[idx]) {
                    bSufs[k] = rawSufs[idx];
                    bVals[k] = vals[idx];
                    k++;
                }
                int childStart = branchDepth + 1;
                // Compute bucket LCP
                byte[] bf = bSufs[0];
                int blcp = bf.length - childStart;
                for (int i = 1; i < cnt && blcp > 0; i++) {
                    byte[] bs = bSufs[i];
                    int max = Math.min(blcp, bs.length - childStart);
                    int m = 0;
                    while (m < max && bf[childStart + m] == bs[childStart + m]) {
                        m++;
                    }
                    blcp = m;
                }
                int leafStart = childStart + blcp;
                // Check max suffix length
                boolean oversized = false;
                int totalBytes = 0;
                for (int i = 0; i < cnt; i++) {
                    int rlen = bSufs[i].length - leafStart;
                    if (rlen > WH_LEN_MASK) {
                        oversized = true;
                        break;
                    }
                    totalBytes += rlen;
                }
                int childHandle;
                if (oversized) {
                    childHandle = burstEntries(bSufs, bVals, leafStart, cnt);
                } else {
                    childHandle = buildWhFromRaw(bSufs, bVals, cnt, leafStart, totalBytes, false);
                }
                childHandles[ci] = wrapNode1ChainBytes(childHandle, bf, childStart, blcp);
            }
            ci++;
        }

        int branch = allocBranchFromSorted(childBytes, childHandles, distinctBytes);
        return wrapNode1ChainBytes(branch, first, startDepth, common);
    }

    private int buildWhFromRaw(byte[][] rawSufs, Object[] vals, int cnt, int startOff,
                               int totalRawBytes, boolean exactCompact) {
        boolean useHope = (hopeEncoder != null);
        if (useHope) {
            byte[][] encSufs = new byte[cnt][];
            byte[] rawTags = new byte[cnt];
            int totalEnc = 0;
            boolean ok = true;
            for (int i = 0; i < cnt; i++) {
                byte[] s = rawSufs[i];
                int rlen = s.length - startOff;
                rawTags[i] = tagOfBytes(s, startOff, rlen);
                int elen = encodeToProbeBuf(s, startOff, rlen);
                if (elen < 0 || elen > WH_LEN_MASK) {
                    ok = false;
                    break;
                }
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

    /* ===================== Remove Logic ===================== */

    private int removeAscii(int cur, String s, int slen, int depth) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_NODEWH) {
            NodeWH wh = whNodes[id];
            int slot = findSlotInWhFastAscii(wh, s, slen, depth);
            if (slot < 0) return cur;
            return removeSlotFromWh(cur, id, wh, slot);
        }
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
        if (nextChild == TAG_EMPTY) {
            return removeChild(tag, id, b);
        }
        if (nextChild != child) {
            replaceChild(tag, id, b, nextChild);
        }
        return cur;
    }

    private int removeBytes(int cur, byte[] enc, int elen, int depth) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        if (tag == TAG_NODEWH) {
            NodeWH wh = whNodes[id];
            int slot = findSlotInWhRawBytes(wh, enc, depth, elen);
            if (slot < 0) return cur;
            return removeSlotFromWh(cur, id, wh, slot);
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
        if (nextChild == TAG_EMPTY) {
            return removeChild(tag, id, b);
        }
        if (nextChild != child) {
            replaceChild(tag, id, b, nextChild);
        }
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
            int lastOl = (int) INT_LE.get(wh.buf, offBase + (last << 2));
            INT_LE.set(wh.buf, offBase + (slot << 2), lastOl);
            wh.vals[slot] = wh.vals[last];
            wh.setSorted(false);
        }
        wh.buf[last] = 0;
        wh.vals[last] = null;
        wh.count = last;

        if (last == 0) {
            freeWh(whId);
            return TAG_EMPTY;
        }
        if (last == 1) {
            // Demote 1-element NodeWH back to a lightweight TAG_LEAF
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
            // Merge Node1 prefix back into singleton TAG_LEAF suffix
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

    /* ===================== Bottom-Up Compaction & Optional Suffix-HOPE ===================== */

    /**
     * Bottom-up compaction: folds small ART subtrees ({@code 2 <= count <= burstLimit}) into
     * exact-sized sorted {@code NodeWH} leaves with shared {@code Node1} prefixes, shrinks all
     * existing {@code NodeWH}s to exact capacity with zero arena slack, and keeps the map 100% mutable.
     */
    public void compact() {
        compact(this.suffixMode);
    }

    /**
     * Runs exact bottom-up compaction and applies {@code mode} ({@link SuffixMode#RAW} or
     * order-preserving Suffix-HOPE trained on the exact post-LCP suffixes of all {@code NodeWH}s).
     */
    public void compact(SuffixMode mode) {
        Objects.requireNonNull(mode, "mode");
        if (root == TAG_EMPTY) {
            this.deferredFold = false;
            this.suffixMode = mode;
            this.hopeEncoder = null;
            return;
        }
        // Extract all entries in exact sorted order, rebuild optimal burst-ART cleanly
        // (eliminates all dead arena/slab fragmentation and guarantees tightest memory!)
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
            int off = rem > 0 ? allocSuffixFromBytes(k, depth, rem) : SUFFIX_EMPTY;
            return allocLeaf(vals[lo], off);
        }
        // Compute exact LCP of rawKeys[lo..hi-1] from depth
        // Since rawKeys is strictly sorted, LCP(lo..hi-1) == LCP(rawKeys[lo], rawKeys[hi-1])!
        byte[] first = rawKeys[lo];
        byte[] last = rawKeys[hi - 1];
        int maxLcp = Math.min(first.length, last.length) - depth;
        int lcp = 0;
        while (lcp < maxLcp && first[depth + lcp] == last[depth + lcp]) {
            lcp++;
        }
        int nextDepth = depth + lcp;

        if (count <= burstLimit) {
            boolean oversized = false;
            int totalBytes = 0;
            for (int i = lo; i < hi; i++) {
                int rlen = rawKeys[i].length - nextDepth;
                if (rlen > WH_LEN_MASK) {
                    oversized = true;
                    break;
                }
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

        // Partition sorted range [lo, hi) into contiguous runs by byte at nextDepth
        int[] childBytes = new int[256];
        int[] childHandles = new int[256];
        int nc = 0;
        int i = lo;
        while (i < hi) {
            byte[] k = rawKeys[i];
            int b = (k.length == nextDepth) ? 0 : (k[nextDepth] & 0xFF);
            int j = i + 1;
            if (b != 0) {
                while (j < hi && rawKeys[j].length > nextDepth && (rawKeys[j][nextDepth] & 0xFF) == b) {
                    j++;
                }
            }
            childBytes[nc] = b;
            if (b == 0) {
                childHandles[nc] = allocLeaf(vals[i], SUFFIX_EMPTY);
            } else {
                childHandles[nc] = buildSortedSubtree(rawKeys, vals, i, j, nextDepth + 1);
            }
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
        // 1. Collect exact byte histogram + stratified sample directly from live NodeWH suffixes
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
                for (int p = 0; p < len; p++) {
                    freq[buf[pos + p] & 0xFF]++;
                }
            }
        }
        if (totalEntries == 0) {
            this.suffixMode = SuffixMode.RAW;
            this.hopeEncoder = null;
            return;
        }
        freq[0] = Math.max(1L, totalEntries);
        // Universal ASCII floor so subsequent mutable puts remain encodable
        for (int b = 1; b < 128; b++) {
            if (freq[b] == 0) freq[b] = 1L;
        }
        if (!allFastAscii) {
            for (int b = 128; b < 256; b++) {
                if (freq[b] == 0) freq[b] = 1L;
            }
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
            int sc = 0;
            int sBytes = 0;
            int cursor = 0;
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

        // 2. Re-encode every live NodeWH in place (exact-sized, preserving sorted flag!)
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
                if (elen < 0 || elen > WH_LEN_MASK) {
                    ok = false;
                    break;
                }
                encSufs[i] = Arrays.copyOf(probeEncBuf, elen);
                totalEnc += elen;
            }
            if (!ok) {
                downgradeAllWhToRaw();
                return;
            }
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
        if (enc == null) {
            this.suffixMode = SuffixMode.RAW;
            return;
        }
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

    /* ===================== Ordered Iteration & Fast forEach ===================== */

    @Override
    public void forEach(BiConsumer<? super String, ? super V> action) {
        Objects.requireNonNull(action);
        if (root == TAG_EMPTY) return;
        byte[] pathBuf = new byte[256];
        byte[] decScratch = (hopeEncoder != null) ? new byte[512] : null;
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
            Object[] vals = wh.vals;
            if (wh.isHope() && hopeEncoder != null) {
                HopeEncoder enc = this.hopeEncoder;
                for (int i = 0; i < count; i++) {
                    int ol = (int) INT_LE.get(buf, offBase + (i << 2));
                    int pos = aBase + (ol >>> WH_LEN_BITS);
                    int len = ol & WH_LEN_MASK;
                    String k = enc.decodeWithPrefix(pathBuf, 0, depth, buf, pos, len, decScratch);
                    action.accept(k, (V) vals[i]);
                }
            } else if (allFastAscii) {
                for (int i = 0; i < count; i++) {
                    int ol = (int) INT_LE.get(buf, offBase + (i << 2));
                    int pos = aBase + (ol >>> WH_LEN_BITS);
                    int len = ol & WH_LEN_MASK;
                    int total = depth + len;
                    if (total > pathBuf.length) {
                        pathBuf = Arrays.copyOf(pathBuf, Math.max(total, pathBuf.length << 1));
                    }
                    if (len > 0) {
                        System.arraycopy(buf, pos, pathBuf, depth, len);
                    }
                    action.accept(new String(pathBuf, 0, total, StandardCharsets.ISO_8859_1), (V) vals[i]);
                }
            } else {
                for (int i = 0; i < count; i++) {
                    int ol = (int) INT_LE.get(buf, offBase + (i << 2));
                    int pos = aBase + (ol >>> WH_LEN_BITS);
                    int len = ol & WH_LEN_MASK;
                    int total = depth + len;
                    if (total > pathBuf.length) {
                        pathBuf = Arrays.copyOf(pathBuf, Math.max(total, pathBuf.length << 1));
                    }
                    if (len > 0) {
                        System.arraycopy(buf, pos, pathBuf, depth, len);
                    }
                    action.accept(decodeKeyBytes(pathBuf, total), (V) vals[i]);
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
                int sufLen;
                int dataPos;
                if ((b0 & 0x80) == 0) {
                    sufLen = b0;
                    dataPos = pos + 1;
                } else {
                    sufLen = (b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15);
                    dataPos = pos + 3;
                }
                total = depth + sufLen;
                if (total > pathBuf.length) {
                    pathBuf = Arrays.copyOf(pathBuf, Math.max(total, pathBuf.length << 1));
                }
                System.arraycopy(chunk, dataPos, pathBuf, depth, sufLen);
            }
            String k = allFastAscii
                    ? new String(pathBuf, 0, total, StandardCharsets.ISO_8859_1)
                    : decodeKeyBytes(pathBuf, total);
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
            for (int i = 0; i < len; i++) {
                pathBuf[depth + i] = (byte) node1ByteAt(pfx0, pfx1, i);
            }
            return forEachDfs(child, pathBuf, depth + len, decScratch, action);
        }
        if (depth + 1 > pathBuf.length) {
            pathBuf = Arrays.copyOf(pathBuf, pathBuf.length << 1);
        }
        if (tag == TAG_NODE4) {
            byte[] slab = node4s[id >>> N4_SHIFT];
            int base = (id & N4_MASK) * N4_STRIDE;
            for (int i = 0; i < 4; i++) {
                int child = (int) INT_LE.get(slab, base + 4 + (i << 2));
                if (child == TAG_EMPTY) break;
                int b = slab[base + i] & 0xFF;
                if (b == 0) {
                    pathBuf = forEachDfs(child, pathBuf, depth, decScratch, action);
                } else {
                    pathBuf[depth] = (byte) b;
                    pathBuf = forEachDfs(child, pathBuf, depth + 1, decScratch, action);
                }
            }
        } else if (tag == TAG_NODE16) {
            byte[] slab = node16s[id >>> N16_SHIFT];
            int base = (id & N16_MASK) * N16_STRIDE;
            for (int i = 0; i < 16; i++) {
                int child = (int) INT_LE.get(slab, base + 16 + (i << 2));
                if (child == TAG_EMPTY) break;
                int b = slab[base + i] & 0xFF;
                if (b == 0) {
                    pathBuf = forEachDfs(child, pathBuf, depth, decScratch, action);
                } else {
                    pathBuf[depth] = (byte) b;
                    pathBuf = forEachDfs(child, pathBuf, depth + 1, decScratch, action);
                }
            }
        } else if (tag == TAG_NODE48) {
            byte[] slab = node48s[id >>> N48_SHIFT];
            int base = (id & N48_MASK) * N48_STRIDE;
            for (int b = 0; b < 256; b++) {
                int idx = slab[base + 4 + b] & 0xFF;
                if (idx != 0) {
                    int child = (int) INT_LE.get(slab, base + 260 + ((idx - 1) << 2));
                    if (b == 0) {
                        pathBuf = forEachDfs(child, pathBuf, depth, decScratch, action);
                    } else {
                        pathBuf[depth] = (byte) b;
                        pathBuf = forEachDfs(child, pathBuf, depth + 1, decScratch, action);
                    }
                }
            }
        } else {
            byte[] slab = node256s[id >>> N256_SHIFT];
            int base = (id & N256_MASK) * N256_STRIDE;
            for (int b = 0; b < 256; b++) {
                int child = (int) INT_LE.get(slab, base + 4 + (b << 2));
                if (child != TAG_EMPTY) {
                    if (b == 0) {
                        pathBuf = forEachDfs(child, pathBuf, depth, decScratch, action);
                    } else {
                        pathBuf[depth] = (byte) b;
                        pathBuf = forEachDfs(child, pathBuf, depth + 1, decScratch, action);
                    }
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
                int sufLen;
                int dataPos;
                if ((b0 & 0x80) == 0) {
                    sufLen = b0;
                    dataPos = pos + 1;
                } else {
                    sufLen = (b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15);
                    dataPos = pos + 3;
                }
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
            if (depth + len > pathBuf.length) {
                pathBuf = Arrays.copyOf(pathBuf, Math.max(depth + len, pathBuf.length << 1));
            }
            for (int i = 0; i < len; i++) {
                pathBuf[depth + i] = (byte) node1ByteAt(pfx0, pfx1, i);
            }
            return collectAllRawSorted(child, pathBuf, depth + len, outKeys, outVals, cursor);
        }
        if (depth + 1 > pathBuf.length) {
            pathBuf = Arrays.copyOf(pathBuf, pathBuf.length << 1);
        }
        if (tag == TAG_NODE4) {
            byte[] slab = node4s[id >>> N4_SHIFT];
            int base = (id & N4_MASK) * N4_STRIDE;
            for (int i = 0; i < 4; i++) {
                int child = (int) INT_LE.get(slab, base + 4 + (i << 2));
                if (child == TAG_EMPTY) break;
                int b = slab[base + i] & 0xFF;
                if (b == 0) {
                    pathBuf = collectAllRawSorted(child, pathBuf, depth, outKeys, outVals, cursor);
                } else {
                    pathBuf[depth] = (byte) b;
                    pathBuf = collectAllRawSorted(child, pathBuf, depth + 1, outKeys, outVals, cursor);
                }
            }
        } else if (tag == TAG_NODE16) {
            byte[] slab = node16s[id >>> N16_SHIFT];
            int base = (id & N16_MASK) * N16_STRIDE;
            for (int i = 0; i < 16; i++) {
                int child = (int) INT_LE.get(slab, base + 16 + (i << 2));
                if (child == TAG_EMPTY) break;
                int b = slab[base + i] & 0xFF;
                if (b == 0) {
                    pathBuf = collectAllRawSorted(child, pathBuf, depth, outKeys, outVals, cursor);
                } else {
                    pathBuf[depth] = (byte) b;
                    pathBuf = collectAllRawSorted(child, pathBuf, depth + 1, outKeys, outVals, cursor);
                }
            }
        } else if (tag == TAG_NODE48) {
            byte[] slab = node48s[id >>> N48_SHIFT];
            int base = (id & N48_MASK) * N48_STRIDE;
            for (int b = 0; b < 256; b++) {
                int idx = slab[base + 4 + b] & 0xFF;
                if (idx != 0) {
                    int child = (int) INT_LE.get(slab, base + 260 + ((idx - 1) << 2));
                    if (b == 0) {
                        pathBuf = collectAllRawSorted(child, pathBuf, depth, outKeys, outVals, cursor);
                    } else {
                        pathBuf[depth] = (byte) b;
                        pathBuf = collectAllRawSorted(child, pathBuf, depth + 1, outKeys, outVals, cursor);
                    }
                }
            }
        } else {
            byte[] slab = node256s[id >>> N256_SHIFT];
            int base = (id & N256_MASK) * N256_STRIDE;
            for (int b = 0; b < 256; b++) {
                int child = (int) INT_LE.get(slab, base + 4 + (b << 2));
                if (child != TAG_EMPTY) {
                    if (b == 0) {
                        pathBuf = collectAllRawSorted(child, pathBuf, depth, outKeys, outVals, cursor);
                    } else {
                        pathBuf[depth] = (byte) b;
                        pathBuf = collectAllRawSorted(child, pathBuf, depth + 1, outKeys, outVals, cursor);
                    }
                }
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
                BurstArtMap.this.forEach((k, v) -> list.add(new SimpleImmutableEntry<>(k, v)));
                return list.iterator();
            }

            @Override
            public void clear() {
                BurstArtMap.this.clear();
            }
        };
    }

    /** Diagnostics: returns {@code [liveWhNodes, liveSingleLeaves, liveNode1, liveNode4, liveNode16, liveNode48, liveNode256]}. */
    public int[] nodeStats() {
        int[] stats = new int[7];
        if (root != TAG_EMPTY) {
            countStatsDfs(root, stats);
        }
        return stats;
    }

    private void countStatsDfs(int cur, int[] stats) {
        int tag = cur >>> TAG_SHIFT;
        int id = cur & ID_MASK;
        switch (tag) {
            case TAG_NODEWH -> stats[0]++;
            case TAG_LEAF -> stats[1]++;
            case TAG_NODE1 -> {
                stats[2]++;
                byte[] slab = node1s[id >>> N1_SHIFT];
                int child = (int) INT_LE.get(slab, (id & N1_MASK) * N1_STRIDE);
                countStatsDfs(child, stats);
            }
            case TAG_NODE4 -> {
                stats[3]++;
                byte[] slab = node4s[id >>> N4_SHIFT];
                int base = (id & N4_MASK) * N4_STRIDE;
                for (int i = 0; i < 4; i++) {
                    int c = (int) INT_LE.get(slab, base + 4 + (i << 2));
                    if (c == TAG_EMPTY) break;
                    countStatsDfs(c, stats);
                }
            }
            case TAG_NODE16 -> {
                stats[4]++;
                byte[] slab = node16s[id >>> N16_SHIFT];
                int base = (id & N16_MASK) * N16_STRIDE;
                for (int i = 0; i < 16; i++) {
                    int c = (int) INT_LE.get(slab, base + 16 + (i << 2));
                    if (c == TAG_EMPTY) break;
                    countStatsDfs(c, stats);
                }
            }
            case TAG_NODE48 -> {
                stats[5]++;
                byte[] slab = node48s[id >>> N48_SHIFT];
                int base = (id & N48_MASK) * N48_STRIDE;
                for (int b = 0; b < 256; b++) {
                    int idx = slab[base + 4 + b] & 0xFF;
                    if (idx != 0) {
                        countStatsDfs((int) INT_LE.get(slab, base + 260 + ((idx - 1) << 2)), stats);
                    }
                }
            }
            case TAG_NODE256 -> {
                stats[6]++;
                byte[] slab = node256s[id >>> N256_SHIFT];
                int base = (id & N256_MASK) * N256_STRIDE;
                for (int b = 0; b < 256; b++) {
                    int c = (int) INT_LE.get(slab, base + 4 + (b << 2));
                    if (c != TAG_EMPTY) countStatsDfs(c, stats);
                }
            }
            default -> {
            }
        }
    }

    /* ===================== NodeWH Allocator & Tag/HOPE Helpers ===================== */

    private int allocWh(int initCap, int initArenaCap, boolean sorted, boolean hope) {
        int id;
        if (freeWhCount > 0) {
            id = freeWhNodes[--freeWhCount];
        } else {
            id = whNext++;
            if (whNodes == null) {
                whNodes = new NodeWH[8];
            } else if (id >= whNodes.length) {
                whNodes = Arrays.copyOf(whNodes, whNodes.length << 1);
            }
        }
        whNodes[id] = new NodeWH(initCap, initArenaCap, sorted, hope);
        return id;
    }

    private void freeWh(int id) {
        whNodes[id] = null;
        if (freeWhNodes == null) {
            freeWhNodes = new int[8];
        } else if (freeWhCount == freeWhNodes.length) {
            freeWhNodes = Arrays.copyOf(freeWhNodes, freeWhNodes.length << 1);
        }
        freeWhNodes[freeWhCount++] = id;
    }

    private void ensureProbeRaw(int len) {
        if (probeRawBuf.length < len) {
            probeRawBuf = new byte[Math.max(len, probeRawBuf.length << 1)];
        }
    }

    private int encodeToProbeBuf(byte[] raw, int off, int len) {
        int need = len * 4 + 32;
        if (probeEncBuf.length < need) {
            probeEncBuf = new byte[Math.max(need, probeEncBuf.length << 1)];
        }
        return hopeEncoder.encodeBytes(raw, off, len, probeEncBuf);
    }

    private static byte tagOfAscii(String s, int off, int len) {
        int h = len * 0x9E3779B1;
        if (len > 0) {
            h ^= (s.charAt(off) & 0xFF) * 31;
            h ^= (s.charAt(off + (len >>> 1)) & 0xFF) * 131;
            h ^= (s.charAt(off + len - 1) & 0xFF) * 17;
        }
        h ^= (h >>> 16);
        h ^= (h >>> 8);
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
        h ^= (h >>> 16);
        h ^= (h >>> 8);
        int t = h & 0x7F;
        return (byte) (t == 0 ? 1 : t);
    }

    private static boolean equalsAscii(byte[] buf, int pos, String s, int sOff, int len) {
        for (int i = 0; i < len; i++) {
            if ((buf[pos + i] & 0xFF) != s.charAt(sOff + i)) {
                return false;
            }
        }
        return true;
    }

    private static int nextPow2(int v) {
        int r = Integer.highestOneBit(v - 1) << 1;
        return r <= 0 ? 1 : r;
    }

    /* ===================== Standard ART Node & Arena Operations ===================== */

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

    private static byte[] encodeKey(String s) {
        return HopeEncoder.encodeCanonicalUtf8(s);
    }

    private static String decodeKeyBytes(byte[] raw, int len) {
        return HopeEncoder.decodeRawBytesToString(raw, 0, len, false);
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
        if (rem != sufLen) return false;
        for (int i = 0; i < sufLen; i++) {
            if (s.charAt(depth + i) != (chunk[dataPos + i] & 0xFF)) {
                return false;
            }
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
        int sufLen;
        int dataPos;
        if ((b0 & 0x80) == 0) {
            sufLen = b0;
            dataPos = pos + 1;
        } else {
            sufLen = (b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15);
            dataPos = pos + 3;
        }
        if (rem != sufLen) return false;
        return Arrays.equals(chunk, dataPos, dataPos + sufLen, enc, depth, depth + sufLen);
    }

    private static int matchNode1Fast(byte[] slab, int base, String s, int slen, int depth) {
        int len = (int) INT_LE.get(slab, base + 4);
        if (depth + len > slen) return -1;
        long pfx0 = (long) LONG_LE.get(slab, base + 8);
        int c0 = Math.min(len, 8);
        for (int i = 0; i < c0; i++) {
            if (s.charAt(depth + i) != (int) ((pfx0 >>> ((7 - i) << 3)) & 0xFFL)) {
                return -1;
            }
        }
        if (len > 8) {
            long pfx1 = (long) LONG_LE.get(slab, base + 16);
            int c1 = len - 8;
            for (int i = 0; i < c1; i++) {
                if (s.charAt(depth + 8 + i) != (int) ((pfx1 >>> ((7 - i) << 3)) & 0xFFL)) {
                    return -1;
                }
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
            if ((enc[depth + i] & 0xFF) != (int) ((pfx0 >>> ((7 - i) << 3)) & 0xFFL)) {
                return -1;
            }
        }
        if (len > 8) {
            long pfx1 = (long) LONG_LE.get(slab, base + 16);
            int c1 = len - 8;
            for (int i = 0; i < c1; i++) {
                if ((enc[depth + 8 + i] & 0xFF) != (int) ((pfx1 >>> ((7 - i) << 3)) & 0xFFL)) {
                    return -1;
                }
            }
        }
        return len;
    }

    private static int firstMismatchNode1Ascii(String s, int slen, int depth, int len, long pfx0, long pfx1) {
        int c0 = Math.min(len, 8);
        for (int i = 0; i < c0; i++) {
            int expected = (int) ((pfx0 >>> ((7 - i) << 3)) & 0xFFL);
            if (depth + i >= slen || s.charAt(depth + i) != expected) {
                return i;
            }
        }
        if (len > 8) {
            int c1 = len - 8;
            for (int i = 0; i < c1; i++) {
                int expected = (int) ((pfx1 >>> ((7 - i) << 3)) & 0xFFL);
                if (depth + 8 + i >= slen || s.charAt(depth + 8 + i) != expected) {
                    return 8 + i;
                }
            }
        }
        return len;
    }

    private static int firstMismatchNode1Bytes(byte[] enc, int elen, int depth, int len, long pfx0, long pfx1) {
        int c0 = Math.min(len, 8);
        for (int i = 0; i < c0; i++) {
            int expected = (int) ((pfx0 >>> ((7 - i) << 3)) & 0xFFL);
            if (depth + i >= elen || (enc[depth + i] & 0xFF) != expected) {
                return i;
            }
        }
        if (len > 8) {
            int c1 = len - 8;
            for (int i = 0; i < c1; i++) {
                int expected = (int) ((pfx1 >>> ((7 - i) << 3)) & 0xFFL);
                if (depth + 8 + i >= elen || (enc[depth + 8 + i] & 0xFF) != expected) {
                    return 8 + i;
                }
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
        if (idx < 8) return (int) ((pfx0 >>> ((7 - idx) << 3)) & 0xFFL);
        return (int) ((pfx1 >>> ((15 - idx) << 3)) & 0xFFL);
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
        for (int i = 0; i < len; i++) {
            res |= ((long) (s.charAt(off + i) & 0xFF)) << ((7 - i) << 3);
        }
        return res;
    }

    private static long packPrefixBE64(byte[] src, int off, int len) {
        long res = 0L;
        for (int i = 0; i < len; i++) {
            res |= ((long) (src[off + i] & 0xFF)) << ((7 - i) << 3);
        }
        return res;
    }

    /* ===================== ART Child Lookup / Add / Replace / Remove ===================== */

    private static int countNode4(byte[] slab, int base) {
        int cnt = 0;
        while (cnt < 4 && (int) INT_LE.get(slab, base + 4 + (cnt << 2)) != TAG_EMPTY) {
            cnt++;
        }
        return cnt;
    }

    private static int countNode16(byte[] slab, int base) {
        int cnt = 0;
        while (cnt < 16 && (int) INT_LE.get(slab, base + 16 + (cnt << 2)) != TAG_EMPTY) {
            cnt++;
        }
        return cnt;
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

    private static int findIndex16(byte[] slab, int base, int cnt, int b) {
        for (int i = 0; i < cnt; i++) {
            if ((slab[base + i] & 0xFF) == b) return i;
        }
        return -1;
    }

    private void replaceChild(int tag, int id, int b, int nextChild) {
        if (tag == TAG_NODE4) {
            byte[] slab = node4s[id >>> N4_SHIFT];
            int base = (id & N4_MASK) * N4_STRIDE;
            for (int i = 0; i < 4; i++) {
                int c = (int) INT_LE.get(slab, base + 4 + (i << 2));
                if (c == TAG_EMPTY) break;
                if ((slab[base + i] & 0xFF) == b) {
                    INT_LE.set(slab, base + 4 + (i << 2), nextChild);
                    return;
                }
            }
        } else if (tag == TAG_NODE16) {
            byte[] slab = node16s[id >>> N16_SHIFT];
            int base = (id & N16_MASK) * N16_STRIDE;
            int cnt = countNode16(slab, base);
            int idx = findIndex16(slab, base, cnt, b);
            if (idx >= 0) {
                INT_LE.set(slab, base + 16 + (idx << 2), nextChild);
            }
        } else if (tag == TAG_NODE48) {
            byte[] slab = node48s[id >>> N48_SHIFT];
            int base = (id & N48_MASK) * N48_STRIDE;
            int idx = slab[base + 4 + b] & 0xFF;
            if (idx != 0) {
                INT_LE.set(slab, base + 260 + ((idx - 1) << 2), nextChild);
            }
        } else {
            byte[] slab = node256s[id >>> N256_SHIFT];
            int base = (id & N256_MASK) * N256_STRIDE;
            INT_LE.set(slab, base + 4 + (b << 2), nextChild);
        }
    }

    private int addChild(int tag, int id, int b, int childHandle) {
        if (tag == TAG_NODE4) {
            byte[] slab = node4s[id >>> N4_SHIFT];
            int base = (id & N4_MASK) * N4_STRIDE;
            int cnt = countNode4(slab, base);
            if (cnt < 4) {
                int pos = cnt;
                while (pos > 0 && (slab[base + pos - 1] & 0xFF) > b) {
                    slab[base + pos] = slab[base + pos - 1];
                    INT_LE.set(slab, base + 4 + (pos << 2), (int) INT_LE.get(slab, base + 4 + ((pos - 1) << 2)));
                    pos--;
                }
                slab[base + pos] = (byte) b;
                INT_LE.set(slab, base + 4 + (pos << 2), childHandle);
                return makeHandle(TAG_NODE4, id);
            }
            // Grow Node4 -> Node16
            int n16Id = allocNode16Id();
            byte[] s16 = node16s[n16Id >>> N16_SHIFT];
            int b16 = (n16Id & N16_MASK) * N16_STRIDE;
            Arrays.fill(s16, b16, b16 + N16_STRIDE, (byte) 0);
            int pos = 0;
            while (pos < 4 && (slab[base + pos] & 0xFF) < b) {
                s16[b16 + pos] = slab[base + pos];
                INT_LE.set(s16, b16 + 16 + (pos << 2), (int) INT_LE.get(slab, base + 4 + (pos << 2)));
                pos++;
            }
            s16[b16 + pos] = (byte) b;
            INT_LE.set(s16, b16 + 16 + (pos << 2), childHandle);
            for (int i = pos; i < 4; i++) {
                s16[b16 + i + 1] = slab[base + i];
                INT_LE.set(s16, b16 + 16 + ((i + 1) << 2), (int) INT_LE.get(slab, base + 4 + (i << 2)));
            }
            freeNode4Id(id);
            return makeHandle(TAG_NODE16, n16Id);
        }
        if (tag == TAG_NODE16) {
            byte[] slab = node16s[id >>> N16_SHIFT];
            int base = (id & N16_MASK) * N16_STRIDE;
            int cnt = countNode16(slab, base);
            if (cnt < 16) {
                int pos = cnt;
                while (pos > 0 && (slab[base + pos - 1] & 0xFF) > b) {
                    slab[base + pos] = slab[base + pos - 1];
                    INT_LE.set(slab, base + 16 + (pos << 2), (int) INT_LE.get(slab, base + 16 + ((pos - 1) << 2)));
                    pos--;
                }
                slab[base + pos] = (byte) b;
                INT_LE.set(slab, base + 16 + (pos << 2), childHandle);
                return makeHandle(TAG_NODE16, id);
            }
            // Grow Node16 -> Node48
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
        if (tag == TAG_NODE48) {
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
            // Grow Node48 -> Node256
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
        byte[] slab = node256s[id >>> N256_SHIFT];
        int base = (id & N256_MASK) * N256_STRIDE;
        INT_LE.set(slab, base + 4 + (b << 2), childHandle);
        INT_LE.set(slab, base, ((int) INT_LE.get(slab, base)) + 1);
        return makeHandle(TAG_NODE256, id);
    }

    private int removeChild(int tag, int id, int b) {
        if (tag == TAG_NODE4) {
            byte[] slab = node4s[id >>> N4_SHIFT];
            int base = (id & N4_MASK) * N4_STRIDE;
            int cnt = countNode4(slab, base);
            int idx = -1;
            for (int i = 0; i < cnt; i++) {
                if ((slab[base + i] & 0xFF) == b) {
                    idx = i;
                    break;
                }
            }
            if (idx < 0) return makeHandle(TAG_NODE4, id);
            for (int i = idx; i < cnt - 1; i++) {
                slab[base + i] = slab[base + i + 1];
                INT_LE.set(slab, base + 4 + (i << 2), (int) INT_LE.get(slab, base + 4 + ((i + 1) << 2)));
            }
            cnt--;
            slab[base + cnt] = 0;
            INT_LE.set(slab, base + 4 + (cnt << 2), TAG_EMPTY);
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
        if (tag == TAG_NODE16) {
            byte[] slab = node16s[id >>> N16_SHIFT];
            int base = (id & N16_MASK) * N16_STRIDE;
            int cnt = countNode16(slab, base);
            int idx = findIndex16(slab, base, cnt, b);
            if (idx < 0) return makeHandle(TAG_NODE16, id);
            for (int i = idx; i < cnt - 1; i++) {
                slab[base + i] = slab[base + i + 1];
                INT_LE.set(slab, base + 16 + (i << 2), (int) INT_LE.get(slab, base + 16 + ((i + 1) << 2)));
            }
            cnt--;
            slab[base + cnt] = 0;
            INT_LE.set(slab, base + 16 + (cnt << 2), TAG_EMPTY);
            if (cnt <= SHRINK_16_TO_4) {
                int n4Id = allocNode4Id();
                byte[] s4 = node4s[n4Id >>> N4_SHIFT];
                int b4 = (n4Id & N4_MASK) * N4_STRIDE;
                Arrays.fill(s4, b4, b4 + N4_STRIDE, (byte) 0);
                for (int i = 0; i < cnt; i++) {
                    s4[b4 + i] = slab[base + i];
                    INT_LE.set(s4, b4 + 4 + (i << 2), (int) INT_LE.get(slab, base + 16 + (i << 2)));
                }
                freeNode16Id(id);
                return makeHandle(TAG_NODE4, n4Id);
            }
            return makeHandle(TAG_NODE16, id);
        }
        if (tag == TAG_NODE48) {
            byte[] slab = node48s[id >>> N48_SHIFT];
            int base = (id & N48_MASK) * N48_STRIDE;
            int idx = slab[base + 4 + b] & 0xFF;
            if (idx == 0) return makeHandle(TAG_NODE48, id);
            slab[base + 4 + b] = 0;
            INT_LE.set(slab, base + 260 + ((idx - 1) << 2), TAG_EMPTY);
            int cnt = ((int) INT_LE.get(slab, base)) - 1;
            INT_LE.set(slab, base, cnt);
            if (cnt <= SHRINK_48_TO_16) {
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
        byte[] slab = node256s[id >>> N256_SHIFT];
        int base = (id & N256_MASK) * N256_STRIDE;
        INT_LE.set(slab, base + 4 + (b << 2), TAG_EMPTY);
        int cnt = ((int) INT_LE.get(slab, base)) - 1;
        INT_LE.set(slab, base, cnt);
        if (cnt <= SHRINK_256_TO_48) {
            int n48Id = allocNode48Id();
            byte[] s48 = node48s[n48Id >>> N48_SHIFT];
            int b48 = (n48Id & N48_MASK) * N48_STRIDE;
            Arrays.fill(s48, b48 + 4, b48 + 260, (byte) 0);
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
        return makeHandle(TAG_NODE256, id);
    }

    private int collapseSingleEdge(int b, int child) {
        int cTag = child >>> TAG_SHIFT;
        int cId = child & ID_MASK;
        if (b == 0) {
            // Byte 0 is virtual terminator, child is always TAG_LEAF with SUFFIX_EMPTY
            return child;
        }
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

    private int allocBranchFromSorted(int[] childBytes, int[] childHandles, int count) {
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
        if (count <= 48) {
            int id = allocNode48Id();
            byte[] slab = node48s[id >>> N48_SHIFT];
            int base = (id & N48_MASK) * N48_STRIDE;
            Arrays.fill(slab, base + 4, base + 260, (byte) 0);
            Arrays.fill(slab, base + 260, base + N48_STRIDE, (byte) 0);
            for (int i = 0; i < count; i++) {
                slab[base + 4 + childBytes[i]] = (byte) (i + 1);
                INT_LE.set(slab, base + 260 + (i << 2), childHandles[i]);
            }
            INT_LE.set(slab, base, count);
            return makeHandle(TAG_NODE48, id);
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

    private int allocNode4Pair(int b1, int c1, int b2, int c2) {
        int id = allocNode4Id();
        byte[] slab = node4s[id >>> N4_SHIFT];
        int base = (id & N4_MASK) * N4_STRIDE;
        Arrays.fill(slab, base, base + N4_STRIDE, (byte) 0);
        if (b1 < b2) {
            slab[base] = (byte) b1;
            slab[base + 1] = (byte) b2;
            INT_LE.set(slab, base + 4, c1);
            INT_LE.set(slab, base + 8, c2);
        } else {
            slab[base] = (byte) b2;
            slab[base + 1] = (byte) b1;
            INT_LE.set(slab, base + 4, c2);
            INT_LE.set(slab, base + 8, c1);
        }
        return makeHandle(TAG_NODE4, id);
    }

    /* ===================== Singleton Leaf & Suffix Chunk Allocators ===================== */

    private int allocLeaf(Object val, int sufOff) {
        int id;
        if (freeLeafCount > 0) {
            id = freeLeaves[--freeLeafCount];
        } else {
            id = leafNext++;
            int chunkIdx = id >>> LEAF_SHIFT;
            if (leafVals == null) {
                leafVals = new Object[4][];
                leafOff = new int[4][];
            } else if (chunkIdx >= leafVals.length) {
                int nl = leafVals.length << 1;
                leafVals = Arrays.copyOf(leafVals, nl);
                leafOff = Arrays.copyOf(leafOff, nl);
            }
            if (leafVals[chunkIdx] == null) {
                leafVals[chunkIdx] = new Object[LEAF_CHUNK];
                leafOff[chunkIdx] = new int[LEAF_CHUNK];
            }
        }
        leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK] = val;
        leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK] = sufOff;
        return makeHandle(TAG_LEAF, id);
    }

    private void freeLeaf(int id) {
        int off = leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK];
        if (off != SUFFIX_EMPTY && off != SUFFIX_FREED) {
            int len = readSuffixLen(off);
            int hdr = (len < 128) ? 1 : 3;
            liveSuffixBytes -= (len + hdr);
            deadSuffixBytes += (len + hdr);
        }
        leafVals[id >>> LEAF_SHIFT][id & LEAF_MASK] = null;
        leafOff[id >>> LEAF_SHIFT][id & LEAF_MASK] = SUFFIX_FREED;
        if (freeLeaves == null) {
            freeLeaves = new int[16];
        } else if (freeLeafCount == freeLeaves.length) {
            freeLeaves = Arrays.copyOf(freeLeaves, freeLeaves.length << 1);
        }
        freeLeaves[freeLeafCount++] = id;
    }

    private int readSuffixLen(int off) {
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int pos = off & SUF_MASK;
        int b0 = chunk[pos] & 0xFF;
        if ((b0 & 0x80) == 0) return b0;
        return (b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15);
    }

    private void trimLeafSuffix(int leafId, int off, int oldLen, int strip) {
        int newLen = oldLen - strip;
        int oldHdr = (oldLen < 128) ? 1 : 3;
        liveSuffixBytes -= (oldLen + oldHdr);
        deadSuffixBytes += (oldLen + oldHdr);
        if (newLen <= 0) {
            leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = SUFFIX_EMPTY;
            return;
        }
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int dataPos = (off & SUF_MASK) + oldHdr;
        int newOff = allocSuffixFromBytes(chunk, dataPos + strip, newLen);
        leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = newOff;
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
        int oldLen;
        int oldHdr;
        if ((b0 & 0x80) == 0) {
            oldLen = b0;
            oldHdr = 1;
        } else {
            oldLen = (b0 & 0x7F) | ((chunk[pos + 1] & 0xFF) << 7) | ((chunk[pos + 2] & 0xFF) << 15);
            oldHdr = 3;
        }
        byte[] merged = new byte[pLen + oldLen];
        System.arraycopy(prefix, pOff, merged, 0, pLen);
        System.arraycopy(chunk, pos + oldHdr, merged, pLen, oldLen);
        liveSuffixBytes -= (oldLen + oldHdr);
        deadSuffixBytes += (oldLen + oldHdr);
        leafOff[leafId >>> LEAF_SHIFT][leafId & LEAF_MASK] = allocSuffixFromBytes(merged, 0, merged.length);
    }

    private int allocSuffixSpace(int len) {
        int hdr = (len < 128) ? 1 : 3;
        int need = hdr + len;
        if (need > SUF_CHUNK) {
            throw new IllegalArgumentException("Key suffix exceeds 64 KiB: " + len);
        }
        if (suffixChunks == null) {
            suffixChunks = new byte[4][];
            suffixChunks[0] = new byte[SUF_CHUNK];
            sufChunkIdx = 0;
            sufChunkPos = 0;
        } else if (sufChunkPos + need > SUF_CHUNK) {
            sufChunkIdx++;
            if (sufChunkIdx >= suffixChunks.length) {
                suffixChunks = Arrays.copyOf(suffixChunks, suffixChunks.length << 1);
            }
            suffixChunks[sufChunkIdx] = new byte[SUF_CHUNK];
            sufChunkPos = 0;
        }
        int off = (sufChunkIdx << SUF_SHIFT) | sufChunkPos;
        byte[] chunk = suffixChunks[sufChunkIdx];
        if (hdr == 1) {
            chunk[sufChunkPos] = (byte) len;
        } else {
            chunk[sufChunkPos] = (byte) ((len & 0x7F) | 0x80);
            chunk[sufChunkPos + 1] = (byte) ((len >>> 7) & 0xFF);
            chunk[sufChunkPos + 2] = (byte) ((len >>> 15) & 0xFF);
        }
        sufChunkPos += need;
        liveSuffixBytes += need;
        return off;
    }

    private int allocSuffixFromAscii(String s, int sOff, int len) {
        int off = allocSuffixSpace(len);
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int dataPos = (off & SUF_MASK) + (len < 128 ? 1 : 3);
        for (int i = 0; i < len; i++) {
            chunk[dataPos + i] = (byte) s.charAt(sOff + i);
        }
        return off;
    }

    private int allocSuffixFromBytes(byte[] src, int sOff, int len) {
        int off = allocSuffixSpace(len);
        byte[] chunk = suffixChunks[off >>> SUF_SHIFT];
        int dataPos = (off & SUF_MASK) + (len < 128 ? 1 : 3);
        System.arraycopy(src, sOff, chunk, dataPos, len);
        return off;
    }

    /* ===================== Node1..256 Slab Allocators ===================== */

    private int allocNode1(int child, int len, long pfx0, long pfx1) {
        int id;
        if (n1Free >= 0) {
            id = n1Free;
            byte[] slab = node1s[id >>> N1_SHIFT];
            n1Free = (int) INT_LE.get(slab, (id & N1_MASK) * N1_STRIDE);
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

    private void freeNode1Id(int id) {
        byte[] slab = node1s[id >>> N1_SHIFT];
        INT_LE.set(slab, (id & N1_MASK) * N1_STRIDE, n1Free);
        n1Free = id;
    }

    private int allocNode4Id() {
        if (n4Free >= 0) {
            int id = n4Free;
            byte[] slab = node4s[id >>> N4_SHIFT];
            n4Free = (int) INT_LE.get(slab, (id & N4_MASK) * N4_STRIDE + 4);
            return id;
        }
        int id = n4Next++;
        int c = id >>> N4_SHIFT;
        if (node4s == null) node4s = new byte[4][];
        else if (c >= node4s.length) node4s = Arrays.copyOf(node4s, node4s.length << 1);
        if (node4s[c] == null) node4s[c] = new byte[N4_CHUNK * N4_STRIDE];
        return id;
    }

    private void freeNode4Id(int id) {
        byte[] slab = node4s[id >>> N4_SHIFT];
        int base = (id & N4_MASK) * N4_STRIDE;
        INT_LE.set(slab, base + 4, n4Free);
        n4Free = id;
    }

    private int allocNode16Id() {
        if (n16Free >= 0) {
            int id = n16Free;
            byte[] slab = node16s[id >>> N16_SHIFT];
            n16Free = (int) INT_LE.get(slab, (id & N16_MASK) * N16_STRIDE + 16);
            return id;
        }
        int id = n16Next++;
        int c = id >>> N16_SHIFT;
        if (node16s == null) node16s = new byte[4][];
        else if (c >= node16s.length) node16s = Arrays.copyOf(node16s, node16s.length << 1);
        if (node16s[c] == null) node16s[c] = new byte[N16_CHUNK * N16_STRIDE];
        return id;
    }

    private void freeNode16Id(int id) {
        byte[] slab = node16s[id >>> N16_SHIFT];
        int base = (id & N16_MASK) * N16_STRIDE;
        INT_LE.set(slab, base + 16, n16Free);
        n16Free = id;
    }

    private int allocNode48Id() {
        if (n48Free >= 0) {
            int id = n48Free;
            byte[] slab = node48s[id >>> N48_SHIFT];
            n48Free = (int) INT_LE.get(slab, (id & N48_MASK) * N48_STRIDE);
            return id;
        }
        int id = n48Next++;
        int c = id >>> N48_SHIFT;
        if (node48s == null) node48s = new byte[4][];
        else if (c >= node48s.length) node48s = Arrays.copyOf(node48s, node48s.length << 1);
        if (node48s[c] == null) node48s[c] = new byte[N48_CHUNK * N48_STRIDE];
        return id;
    }

    private void freeNode48Id(int id) {
        byte[] slab = node48s[id >>> N48_SHIFT];
        int base = (id & N48_MASK) * N48_STRIDE;
        INT_LE.set(slab, base, n48Free);
        n48Free = id;
    }

    private int allocNode256Id() {
        if (n256Free >= 0) {
            int id = n256Free;
            byte[] slab = node256s[id >>> N256_SHIFT];
            n256Free = (int) INT_LE.get(slab, (id & N256_MASK) * N256_STRIDE);
            return id;
        }
        int id = n256Next++;
        int c = id >>> N256_SHIFT;
        if (node256s == null) node256s = new byte[4][];
        else if (c >= node256s.length) node256s = Arrays.copyOf(node256s, node256s.length << 1);
        if (node256s[c] == null) node256s[c] = new byte[N256_CHUNK * N256_STRIDE];
        return id;
    }

    private void freeNode256Id(int id) {
        byte[] slab = node256s[id >>> N256_SHIFT];
        int base = (id & N256_MASK) * N256_STRIDE;
        INT_LE.set(slab, base, n256Free);
        n256Free = id;
    }
}

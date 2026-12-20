package io.github.maps.impl.art;

import io.github.maps.impl.hot.KeyEncoder;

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
import java.util.concurrent.ConcurrentMap;
import java.util.concurrent.atomic.LongAdder;
import java.util.function.BiConsumer;

/**
 * Arena-packed Concurrent Ordered {@link ConcurrentMap} combining Adaptive Radix Tree
 * <b>Optimistic Lock Coupling (ART-OLC)</b> with GC-invisible {@code byte[][]} node slabs,
 * parallel {@code int[][]} 32-bit monotonic {@code versionLock} arrays (native {@code VarHandle}
 * {@code getAcquire}/{@code setRelease}/{@code compareAndSet}), flat {@code Object[][] leafKV},
 * 128-bit {@code ByteVector} {@code Node16}, and zero-ABA free-list slot recycling (formally
 * verified in {@code formal/artolc/ArtOlc/ArenaReuse.lean}).
 *
 * <p>All four inner node classes ({@code Node4/16/48/256}) share an 8-byte-aligned 16-byte header
 * inside their {@code byte[][]} slabs while storing their 32-bit OLC {@code versionLock} in a
 * parallel {@code int[][]} array (required by the JMM since {@code byteArrayViewVarHandle} does
 * not support atomic CAS/acquire/release on {@code byte[]}):
 * <pre>
 *   [0..7]   long prefix8     (optimistic 8-byte inline prefix, zero byte[] arrays)
 *   [8..11]  int  cntAndPLen  ((count &lt;&lt; 23) | (prefixLen &amp; 0x007F_FFFF))
 *   [12..15] int  keys4       (4 sorted key bytes in Node4; unused padding in Node16/48/256)
 * </pre>
 */
public final class ArenaConcurrentArtOlcMap<K, V> extends AbstractMap<K, V> implements ConcurrentMap<K, V> {

    private static final VarHandle INT_LE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle INT_ARR = MethodHandles.arrayElementVarHandle(int[].class);
    private static final VarHandle OBJ_ARR = MethodHandles.arrayElementVarHandle(Object[].class);
    private static final VarHandle ROOT_VL;
    private static final VarHandle STRIPE_LOCK;

    static {
        try {
            ROOT_VL = MethodHandles.lookup().findVarHandle(ArenaConcurrentArtOlcMap.class, "rootVL", int.class);
            STRIPE_LOCK = MethodHandles.lookup().findVarHandle(FreeStripe.class, "lock", int.class);
        } catch (ReflectiveOperationException e) {
            throw new ExceptionInInitializerError(e);
        }
    }

    private static final byte KIND_GENERIC = 0;
    private static final byte KIND_INT = 1;
    private static final byte KIND_LONG = 2;
    private static final byte KIND_STRING = 3;

    private static final int TAG_SHIFT = 29;
    private static final int ID_MASK = (1 << TAG_SHIFT) - 1;

    private static final int TAG_EMPTY = 0;
    private static final int TAG_LEAF = 1;
    private static final int TAG_NODE4 = 2;
    private static final int TAG_NODE16 = 3;
    private static final int TAG_NODE48 = 4;
    private static final int TAG_NODE256 = 5;
    private static final int TAG_ROOT = 7;
    private static final int HANDLE_ROOT = TAG_ROOT << TAG_SHIFT;

    private static final int SHRINK_16_TO_4 = 3;
    private static final int SHRINK_48_TO_16 = 12;
    private static final int SHRINK_256_TO_48 = 37;

    // Shared 16-byte slab header offsets
    private static final int OFF_P8 = 0;
    private static final int OFF_META = 8;   // (count << 23) | (prefixLen & 0x007F_FFFF)
    private static final int OFF_KEYS4 = 12;
    private static final int PLEN_MASK = 0x007F_FFFF;
    private static final int COUNT_SHIFT = 23;

    // Chunk geometries (all strides are multiples of 8!)
    private static final int LEAF_SHIFT = 11; // 2048 leaves / chunk
    private static final int LEAF_CHUNK = 1 << LEAF_SHIFT;
    private static final int LEAF_MASK = LEAF_CHUNK - 1;

    private static final int N4_STRIDE = 32;    // 16 header + 16 children[4]
    private static final int N4_SHIFT = 10;     // 1024 / chunk
    private static final int N4_CHUNK = 1 << N4_SHIFT;
    private static final int N4_MASK = N4_CHUNK - 1;

    private static final int N16_STRIDE = 96;   // 16 header + 16 keys + 64 children[16]
    private static final int N16_SHIFT = 8;     // 256 / chunk
    private static final int N16_CHUNK = 1 << N16_SHIFT;
    private static final int N16_MASK = N16_CHUNK - 1;

    private static final int N48_STRIDE = 472;  // 16 header + 8 occMask + 256 childIndex + 192 children[48]
    private static final int N48_SHIFT = 6;     // 64 / chunk
    private static final int N48_CHUNK = 1 << N48_SHIFT;
    private static final int N48_MASK = N48_CHUNK - 1;

    private static final int N256_STRIDE = 1040; // 16 header + 1024 children[256]
    private static final int N256_SHIFT = 5;     // 32 / chunk
    private static final int N256_CHUNK = 1 << N256_SHIFT;
    private static final int N256_MASK = N256_CHUNK - 1;

    private static final Object ANY_EXPECTED = new Object();
    private static final Object COND_MISMATCH = new Object();
    private static final Object NOT_FOUND = new Object();

    private final KeyEncoder<K> encoder;
    private final byte keyKind;
    private final LongAdder sizeAdder = new LongAdder();
    private volatile boolean allFastKeys = true;

    @SuppressWarnings("unused")
    private volatile int rootVL;
    private volatile int rootChild = TAG_EMPTY;

    // Volatile grow-only leaf arenas + 16-stripe lock-free-spin free pool
    private volatile Object[][] leafKV = new Object[16][];
    private volatile int[][] leafVer = new int[16][];
    private final Object leafAllocLock = new Object();
    private int leafNext;
    private final FreeStripePool leafFreePool = new FreeStripePool();

    private final SlabPool n4Pool = new SlabPool(N4_SHIFT, N4_STRIDE);
    private final SlabPool n16Pool = new SlabPool(N16_SHIFT, N16_STRIDE);
    private final SlabPool n48Pool = new SlabPool(N48_SHIFT, N48_STRIDE);
    private final SlabPool n256Pool = new SlabPool(N256_SHIFT, N256_STRIDE);

    public ArenaConcurrentArtOlcMap(KeyEncoder<K> encoder) {
        this.encoder = Objects.requireNonNull(encoder, "encoder");
        if (encoder == KeyEncoder.INTEGER) {
            this.keyKind = KIND_INT;
        } else if (encoder == KeyEncoder.LONG) {
            this.keyKind = KIND_LONG;
        } else if (encoder == KeyEncoder.STRING) {
            this.keyKind = KIND_STRING;
        } else {
            this.keyKind = KIND_GENERIC;
        }
    }

    public static <V> ArenaConcurrentArtOlcMap<Integer, V> forIntegers() {
        return new ArenaConcurrentArtOlcMap<>(KeyEncoder.INTEGER);
    }

    public static <V> ArenaConcurrentArtOlcMap<Long, V> forLongs() {
        return new ArenaConcurrentArtOlcMap<>(KeyEncoder.LONG);
    }

    public static <V> ArenaConcurrentArtOlcMap<String, V> forStrings() {
        return new ArenaConcurrentArtOlcMap<>(KeyEncoder.STRING);
    }

    @Override
    public int size() {
        long s = sizeAdder.sum();
        return s < 0L ? 0 : (s > Integer.MAX_VALUE ? Integer.MAX_VALUE : (int) s);
    }

    @Override
    public boolean isEmpty() {
        return rootChild == TAG_EMPTY && size() == 0;
    }

    /* ===================== Lock-Free Optimistic Point Lookups (0 B/op) ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public V get(Object key) {
        if (key == null) {
            throw new NullPointerException("ArenaConcurrentArtOlcMap does not permit null keys");
        }
        if (keyKind == KIND_INT) {
            if (!(key instanceof Integer ik)) return null;
            return getInt(ik.intValue());
        }
        if (keyKind == KIND_LONG) {
            if (!(key instanceof Long lk)) return null;
            return getLong(lk.longValue());
        }
        if (keyKind == KIND_STRING) {
            if (!(key instanceof String sk)) return null;
            if (allFastKeys && isFastAscii(sk)) {
                return getStringAscii(sk);
            }
            return getGeneral((K) sk);
        }
        return getGeneral((K) key);
    }

    @Override
    public boolean containsKey(Object key) {
        return get(key) != null;
    }

    @SuppressWarnings("unchecked")
    private V getInt(int keyVal) {
        int ordered = keyVal ^ Integer.MIN_VALUE;
        restart:
        for (;;) {
            int pv = readRootVL();
            if (pv == -1) { Thread.onSpinWait(); continue; }
            int cur = rootChild;
            if (cur == TAG_EMPTY) {
                if (checkRootVL(pv)) return null;
                continue;
            }
            int pHandle = HANDLE_ROOT;
            int[] pVChunk = null;
            int pSlot = 0;
            int depth = 0;
            for (;;) {
                int tag = cur >>> TAG_SHIFT;
                int id = cur & ID_MASK;
                if (tag == TAG_LEAF) {
                    int cIdx = id >>> LEAF_SHIFT;
                    int slot = id & LEAF_MASK;
                    int[] vChunk = leafVer[cIdx];
                    int lv = readVL(vChunk, slot);
                    if (lv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) {
                        Thread.onSpinWait();
                        continue restart;
                    }
                    Object[] kv = leafKV[cIdx];
                    int ks = slot << 1;
                    Object lk = kv[ks];
                    Object val = kv[ks + 1];
                    if (!checkVL(vChunk, slot, lv)) continue restart;
                    return (lk != null && ((Integer) lk).intValue() == keyVal) ? (V) val : null;
                }
                SlabPool pool = poolFor(tag);
                int cIdx = id >>> pool.shift;
                int slot = id & pool.mask;
                int[] vChunk = pool.vers[cIdx];
                int nv = readVL(vChunk, slot);
                if (nv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) {
                    Thread.onSpinWait();
                    continue restart;
                }
                byte[] slab = pool.slabs[cIdx];
                int base = slot * pool.stride;
                int pLen = ((int) INT_LE.get(slab, base + OFF_META)) & PLEN_MASK;
                if (pLen > 0) {
                    long p8 = (long) LONG_LE.get(slab, base + OFF_P8);
                    if (depth + pLen > 4 || !matchIntPrefix(ordered, depth, pLen, p8)) {
                        if (!checkVL(vChunk, slot, nv)) continue restart;
                        return null;
                    }
                    depth += pLen;
                }
                if (depth >= 4) {
                    if (!checkVL(vChunk, slot, nv)) continue restart;
                    return null;
                }
                int next = findChildSafe(tag, slab, base, (ordered >>> ((3 - depth) << 3)) & 0xFF);
                if (next == TAG_EMPTY) {
                    if (!checkVL(vChunk, slot, nv)) continue restart;
                    return null;
                }
                pHandle = cur; pVChunk = vChunk; pSlot = slot; pv = nv;
                cur = next;
                depth++;
            }
        }
    }

    @SuppressWarnings("unchecked")
    private V getLong(long keyVal) {
        long ordered = keyVal ^ Long.MIN_VALUE;
        restart:
        for (;;) {
            int pv = readRootVL();
            if (pv == -1) { Thread.onSpinWait(); continue; }
            int cur = rootChild;
            if (cur == TAG_EMPTY) {
                if (checkRootVL(pv)) return null;
                continue;
            }
            int pHandle = HANDLE_ROOT;
            int[] pVChunk = null;
            int pSlot = 0;
            int depth = 0;
            for (;;) {
                int tag = cur >>> TAG_SHIFT;
                int id = cur & ID_MASK;
                if (tag == TAG_LEAF) {
                    int cIdx = id >>> LEAF_SHIFT;
                    int slot = id & LEAF_MASK;
                    int[] vChunk = leafVer[cIdx];
                    int lv = readVL(vChunk, slot);
                    if (lv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) {
                        Thread.onSpinWait();
                        continue restart;
                    }
                    Object[] kv = leafKV[cIdx];
                    int ks = slot << 1;
                    Object lk = kv[ks];
                    Object val = kv[ks + 1];
                    if (!checkVL(vChunk, slot, lv)) continue restart;
                    return (lk != null && ((Long) lk).longValue() == keyVal) ? (V) val : null;
                }
                SlabPool pool = poolFor(tag);
                int cIdx = id >>> pool.shift;
                int slot = id & pool.mask;
                int[] vChunk = pool.vers[cIdx];
                int nv = readVL(vChunk, slot);
                if (nv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) {
                    Thread.onSpinWait();
                    continue restart;
                }
                byte[] slab = pool.slabs[cIdx];
                int base = slot * pool.stride;
                int pLen = ((int) INT_LE.get(slab, base + OFF_META)) & PLEN_MASK;
                if (pLen > 0) {
                    long p8 = (long) LONG_LE.get(slab, base + OFF_P8);
                    if (depth + pLen > 8 || !matchLongPrefix(ordered, depth, pLen, p8)) {
                        if (!checkVL(vChunk, slot, nv)) continue restart;
                        return null;
                    }
                    depth += pLen;
                }
                if (depth >= 8) {
                    if (!checkVL(vChunk, slot, nv)) continue restart;
                    return null;
                }
                int next = findChildSafe(tag, slab, base, (int) ((ordered >>> ((7 - depth) << 3)) & 0xFFL));
                if (next == TAG_EMPTY) {
                    if (!checkVL(vChunk, slot, nv)) continue restart;
                    return null;
                }
                pHandle = cur; pVChunk = vChunk; pSlot = slot; pv = nv;
                cur = next;
                depth++;
            }
        }
    }

    @SuppressWarnings("unchecked")
    private V getStringAscii(String s) {
        int sLen = s.length();
        restart:
        for (;;) {
            int pv = readRootVL();
            if (pv == -1) { Thread.onSpinWait(); continue; }
            int cur = rootChild;
            if (cur == TAG_EMPTY) {
                if (checkRootVL(pv)) return null;
                continue;
            }
            int pHandle = HANDLE_ROOT;
            int[] pVChunk = null;
            int pSlot = 0;
            int depth = 0;
            for (;;) {
                int tag = cur >>> TAG_SHIFT;
                int id = cur & ID_MASK;
                if (tag == TAG_LEAF) {
                    int cIdx = id >>> LEAF_SHIFT;
                    int slot = id & LEAF_MASK;
                    int[] vChunk = leafVer[cIdx];
                    int lv = readVL(vChunk, slot);
                    if (lv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) {
                        Thread.onSpinWait();
                        continue restart;
                    }
                    Object[] kv = leafKV[cIdx];
                    int ks = slot << 1;
                    Object lk = kv[ks];
                    Object val = kv[ks + 1];
                    if (!checkVL(vChunk, slot, lv)) continue restart;
                    return s.equals(lk) ? (V) val : null;
                }
                SlabPool pool = poolFor(tag);
                int cIdx = id >>> pool.shift;
                int slot = id & pool.mask;
                int[] vChunk = pool.vers[cIdx];
                int nv = readVL(vChunk, slot);
                if (nv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) {
                    Thread.onSpinWait();
                    continue restart;
                }
                byte[] slab = pool.slabs[cIdx];
                int base = slot * pool.stride;
                int pLen = ((int) INT_LE.get(slab, base + OFF_META)) & PLEN_MASK;
                if (pLen > 0) {
                    long p8 = (long) LONG_LE.get(slab, base + OFF_P8);
                    if (depth + pLen > sLen || !matchAsciiPrefix8(s, depth, pLen, p8)) {
                        if (!checkVL(vChunk, slot, nv)) continue restart;
                        return null;
                    }
                    depth += pLen;
                }
                int next = findChildSafe(tag, slab, base, (depth < sLen) ? s.charAt(depth) : 0);
                if (next == TAG_EMPTY) {
                    if (!checkVL(vChunk, slot, nv)) continue restart;
                    return null;
                }
                pHandle = cur; pVChunk = vChunk; pSlot = slot; pv = nv;
                cur = next;
                depth++;
            }
        }
    }

    @SuppressWarnings("unchecked")
    private V getGeneral(K key) {
        restart:
        for (;;) {
            int pv = readRootVL();
            if (pv == -1) { Thread.onSpinWait(); continue; }
            int cur = rootChild;
            if (cur == TAG_EMPTY) {
                if (checkRootVL(pv)) return null;
                continue;
            }
            int pHandle = HANDLE_ROOT;
            int[] pVChunk = null;
            int pSlot = 0;
            int depth = 0;
            for (;;) {
                int tag = cur >>> TAG_SHIFT;
                int id = cur & ID_MASK;
                if (tag == TAG_LEAF) {
                    int cIdx = id >>> LEAF_SHIFT;
                    int slot = id & LEAF_MASK;
                    int[] vChunk = leafVer[cIdx];
                    int lv = readVL(vChunk, slot);
                    if (lv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) {
                        Thread.onSpinWait();
                        continue restart;
                    }
                    Object[] kv = leafKV[cIdx];
                    int ks = slot << 1;
                    Object lk = kv[ks];
                    Object val = kv[ks + 1];
                    if (!checkVL(vChunk, slot, lv)) continue restart;
                    return key.equals(lk) ? (V) val : null;
                }
                SlabPool pool = poolFor(tag);
                int cIdx = id >>> pool.shift;
                int slot = id & pool.mask;
                int[] vChunk = pool.vers[cIdx];
                int nv = readVL(vChunk, slot);
                if (nv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) {
                    Thread.onSpinWait();
                    continue restart;
                }
                byte[] slab = pool.slabs[cIdx];
                int base = slot * pool.stride;
                int pLen = ((int) INT_LE.get(slab, base + OFF_META)) & PLEN_MASK;
                if (pLen > 0) {
                    long p8 = (long) LONG_LE.get(slab, base + OFF_P8);
                    if (!matchGeneralPrefix8(key, depth, pLen, p8)) {
                        if (!checkVL(vChunk, slot, nv)) continue restart;
                        return null;
                    }
                    depth += pLen;
                }
                int next = findChildSafe(tag, slab, base, encoder.byteAt(key, depth));
                if (next == TAG_EMPTY) {
                    if (!checkVL(vChunk, slot, nv)) continue restart;
                    return null;
                }
                pHandle = cur; pVChunk = vChunk; pSlot = slot; pv = nv;
                cur = next;
                depth++;
            }
        }
    }

    /* ===================== ConcurrentMap Mutations (0 B/op Churn!) ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public V put(K key, V value) {
        Objects.requireNonNull(key, "key");
        Objects.requireNonNull(value, "value");
        Object fast = tryFastUpdateExisting(key, value);
        if (fast != NOT_FOUND) {
            return (V) fast;
        }
        return putInternal(key, value, false);
    }

    @Override
    public V putIfAbsent(K key, V value) {
        Objects.requireNonNull(key, "key");
        Objects.requireNonNull(value, "value");
        return putInternal(key, value, true);
    }

    @Override
    @SuppressWarnings("unchecked")
    public V replace(K key, V value) {
        Objects.requireNonNull(key, "key");
        Objects.requireNonNull(value, "value");
        return (V) replaceLoop(key, ANY_EXPECTED, value);
    }

    @Override
    public boolean replace(K key, V oldValue, V newValue) {
        Objects.requireNonNull(key, "key");
        Objects.requireNonNull(oldValue, "oldValue");
        Objects.requireNonNull(newValue, "newValue");
        return replaceLoop(key, oldValue, newValue) != COND_MISMATCH;
    }

    private Object tryFastUpdateExisting(K key, V value) {
        if (keyKind == KIND_INT) {
            int keyVal = ((Integer) key).intValue();
            int ordered = keyVal ^ Integer.MIN_VALUE;
            restart:
            for (;;) {
                int pv = readRootVL();
                if (pv == -1) { Thread.onSpinWait(); continue; }
                int cur = rootChild;
                if (cur == TAG_EMPTY) {
                    if (checkRootVL(pv)) return NOT_FOUND;
                    continue;
                }
                int pHandle = HANDLE_ROOT; int[] pVChunk = null; int pSlot = 0; int depth = 0;
                for (;;) {
                    int tag = cur >>> TAG_SHIFT;
                    int id = cur & ID_MASK;
                    if (tag == TAG_LEAF) {
                        int cIdx = id >>> LEAF_SHIFT; int slot = id & LEAF_MASK;
                        int[] vChunk = leafVer[cIdx];
                        int lv = readVL(vChunk, slot);
                        if (lv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) {
                            Thread.onSpinWait(); continue restart;
                        }
                        Object[] kv = leafKV[cIdx];
                        int ks = slot << 1;
                        Object lk = kv[ks];
                        if (lk == null || ((Integer) lk).intValue() != keyVal) {
                            if (!checkVL(vChunk, slot, lv)) continue restart;
                            return NOT_FOUND;
                        }
                        if (!upgradeVL(vChunk, slot, lv)) { Thread.onSpinWait(); continue restart; }
                        Object old = kv[ks + 1];
                        kv[ks + 1] = value;
                        unlockVL(vChunk, slot, lv + 1);
                        return old;
                    }
                    SlabPool pool = poolFor(tag);
                    int cIdx = id >>> pool.shift; int slot = id & pool.mask;
                    int[] vChunk = pool.vers[cIdx];
                    int nv = readVL(vChunk, slot);
                    if (nv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) {
                        Thread.onSpinWait(); continue restart;
                    }
                    byte[] slab = pool.slabs[cIdx]; int base = slot * pool.stride;
                    int pLen = ((int) INT_LE.get(slab, base + OFF_META)) & PLEN_MASK;
                    if (pLen > 0) {
                        long p8 = (long) LONG_LE.get(slab, base + OFF_P8);
                        if (depth + pLen > 4 || !matchIntPrefix(ordered, depth, pLen, p8)) {
                            if (!checkVL(vChunk, slot, nv)) continue restart;
                            return NOT_FOUND;
                        }
                        depth += pLen;
                    }
                    if (depth >= 4) {
                        if (!checkVL(vChunk, slot, nv)) continue restart;
                        return NOT_FOUND;
                    }
                    int next = findChildSafe(tag, slab, base, (ordered >>> ((3 - depth) << 3)) & 0xFF);
                    if (next == TAG_EMPTY) {
                        if (!checkVL(vChunk, slot, nv)) continue restart;
                        return NOT_FOUND;
                    }
                    pHandle = cur; pVChunk = vChunk; pSlot = slot; pv = nv; cur = next; depth++;
                }
            }
        }
        if (keyKind == KIND_STRING && allFastKeys && isFastAscii((String) key)) {
            String s = (String) key;
            int sLen = s.length();
            restart:
            for (;;) {
                int pv = readRootVL();
                if (pv == -1) { Thread.onSpinWait(); continue; }
                int cur = rootChild;
                if (cur == TAG_EMPTY) {
                    if (checkRootVL(pv)) return NOT_FOUND;
                    continue;
                }
                int pHandle = HANDLE_ROOT; int[] pVChunk = null; int pSlot = 0; int depth = 0;
                for (;;) {
                    int tag = cur >>> TAG_SHIFT;
                    int id = cur & ID_MASK;
                    if (tag == TAG_LEAF) {
                        int cIdx = id >>> LEAF_SHIFT; int slot = id & LEAF_MASK;
                        int[] vChunk = leafVer[cIdx];
                        int lv = readVL(vChunk, slot);
                        if (lv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) {
                            Thread.onSpinWait(); continue restart;
                        }
                        Object[] kv = leafKV[cIdx];
                        int ks = slot << 1;
                        Object lk = kv[ks];
                        if (!s.equals(lk)) {
                            if (!checkVL(vChunk, slot, lv)) continue restart;
                            return NOT_FOUND;
                        }
                        if (!upgradeVL(vChunk, slot, lv)) { Thread.onSpinWait(); continue restart; }
                        Object old = kv[ks + 1];
                        kv[ks + 1] = value;
                        unlockVL(vChunk, slot, lv + 1);
                        return old;
                    }
                    SlabPool pool = poolFor(tag);
                    int cIdx = id >>> pool.shift; int slot = id & pool.mask;
                    int[] vChunk = pool.vers[cIdx];
                    int nv = readVL(vChunk, slot);
                    if (nv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) {
                        Thread.onSpinWait(); continue restart;
                    }
                    byte[] slab = pool.slabs[cIdx]; int base = slot * pool.stride;
                    int pLen = ((int) INT_LE.get(slab, base + OFF_META)) & PLEN_MASK;
                    if (pLen > 0) {
                        long p8 = (long) LONG_LE.get(slab, base + OFF_P8);
                        if (depth + pLen > sLen || !matchAsciiPrefix8(s, depth, pLen, p8)) {
                            if (!checkVL(vChunk, slot, nv)) continue restart;
                            return NOT_FOUND;
                        }
                        depth += pLen;
                    }
                    int next = findChildSafe(tag, slab, base, (depth < sLen) ? s.charAt(depth) : 0);
                    if (next == TAG_EMPTY) {
                        if (!checkVL(vChunk, slot, nv)) continue restart;
                        return NOT_FOUND;
                    }
                    pHandle = cur; pVChunk = vChunk; pSlot = slot; pv = nv; cur = next; depth++;
                }
            }
        }
        return NOT_FOUND;
    }

    private Object replaceLoop(K key, Object expectedOld, V newValue) {
        int intOrd = (keyKind == KIND_INT) ? (((Integer) key).intValue() ^ Integer.MIN_VALUE) : 0;
        long longOrd = (keyKind == KIND_LONG) ? (((Long) key).longValue() ^ Long.MIN_VALUE) : 0L;
        boolean fastStr = (keyKind == KIND_STRING && allFastKeys && isFastAscii((String) key));
        String sKey = fastStr ? (String) key : null;
        int sLen = fastStr ? sKey.length() : 0;

        restart:
        for (;;) {
            if (fastStr && !allFastKeys) { fastStr = false; sKey = null; }
            int pv = readRootVL();
            if (pv == -1) { Thread.onSpinWait(); continue; }
            int cur = rootChild;
            if (cur == TAG_EMPTY) {
                if (checkRootVL(pv)) return (expectedOld == ANY_EXPECTED) ? null : COND_MISMATCH;
                continue;
            }
            int pHandle = HANDLE_ROOT; int[] pVChunk = null; int pSlot = 0; int depth = 0;
            for (;;) {
                int tag = cur >>> TAG_SHIFT;
                int id = cur & ID_MASK;
                if (tag == TAG_LEAF) {
                    int cIdx = id >>> LEAF_SHIFT; int slot = id & LEAF_MASK;
                    int[] vChunk = leafVer[cIdx];
                    int lv = readVL(vChunk, slot);
                    if (lv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) {
                        Thread.onSpinWait(); continue restart;
                    }
                    Object[] kv = leafKV[cIdx];
                    int ks = slot << 1;
                    if (!key.equals(kv[ks])) {
                        if (!checkVL(vChunk, slot, lv)) continue restart;
                        return (expectedOld == ANY_EXPECTED) ? null : COND_MISMATCH;
                    }
                    if (!upgradeVL(vChunk, slot, lv)) { Thread.onSpinWait(); continue restart; }
                    Object old = kv[ks + 1];
                    if (expectedOld != ANY_EXPECTED && !expectedOld.equals(old)) {
                        unlockVL(vChunk, slot, lv + 1);
                        return COND_MISMATCH;
                    }
                    kv[ks + 1] = newValue;
                    unlockVL(vChunk, slot, lv + 1);
                    return old;
                }
                SlabPool pool = poolFor(tag);
                int cIdx = id >>> pool.shift; int slot = id & pool.mask;
                int[] vChunk = pool.vers[cIdx];
                int nv = readVL(vChunk, slot);
                if (nv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) {
                    Thread.onSpinWait(); continue restart;
                }
                byte[] slab = pool.slabs[cIdx]; int base = slot * pool.stride;
                int pLen = ((int) INT_LE.get(slab, base + OFF_META)) & PLEN_MASK;
                if (pLen > 0) {
                    long p8 = (long) LONG_LE.get(slab, base + OFF_P8);
                    if (!matchPrefix8Dispatch(key, intOrd, longOrd, sKey, sLen, depth, pLen, p8)) {
                        if (!checkVL(vChunk, slot, nv)) continue restart;
                        return (expectedOld == ANY_EXPECTED) ? null : COND_MISMATCH;
                    }
                    depth += pLen;
                }
                int b = byteAtDispatch(key, intOrd, longOrd, sKey, sLen, depth);
                if (b < 0) {
                    if (!checkVL(vChunk, slot, nv)) continue restart;
                    return (expectedOld == ANY_EXPECTED) ? null : COND_MISMATCH;
                }
                int next = findChildSafe(tag, slab, base, b);
                if (next == TAG_EMPTY) {
                    if (!checkVL(vChunk, slot, nv)) continue restart;
                    return (expectedOld == ANY_EXPECTED) ? null : COND_MISMATCH;
                }
                pHandle = cur; pVChunk = vChunk; pSlot = slot; pv = nv; cur = next; depth++;
            }
        }
    }

    @SuppressWarnings("unchecked")
    private V putInternal(K key, V value, boolean onlyIfAbsent) {
        if (keyKind == KIND_STRING && allFastKeys && !isFastAscii((String) key)) {
            allFastKeys = false;
        }
        int intOrd = (keyKind == KIND_INT) ? (((Integer) key).intValue() ^ Integer.MIN_VALUE) : 0;
        long longOrd = (keyKind == KIND_LONG) ? (((Long) key).longValue() ^ Long.MIN_VALUE) : 0L;
        boolean fastStr = (keyKind == KIND_STRING && allFastKeys);
        String sKey = fastStr ? (String) key : null;
        int sLen = fastStr ? sKey.length() : 0;

        restart:
        for (;;) {
            if (fastStr && !allFastKeys) { fastStr = false; sKey = null; }
            int pv = readRootVL();
            if (pv == -1) { Thread.onSpinWait(); continue; }
            int cur = rootChild;
            if (cur == TAG_EMPTY) {
                if (!upgradeRootVL(pv)) { Thread.onSpinWait(); continue; }
                rootChild = allocLeaf(key, value);
                unlockRootVL(pv + 1);
                sizeAdder.increment();
                return null;
            }

            int pHandle = HANDLE_ROOT;
            byte[] pSlab = null; int pBase = 0; int[] pVChunk = null; int pSlot = 0;
            int pByte = 0;
            int depth = 0;
            for (;;) {
                int tag = cur >>> TAG_SHIFT;
                int id = cur & ID_MASK;
                if (tag == TAG_LEAF) {
                    int cIdx = id >>> LEAF_SHIFT; int slot = id & LEAF_MASK;
                    int[] vChunk = leafVer[cIdx];
                    int lv = readVL(vChunk, slot);
                    if (lv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) {
                        Thread.onSpinWait(); continue restart;
                    }
                    Object[] kv = leafKV[cIdx];
                    int ks = slot << 1;
                    Object lkObj = kv[ks];
                    if (lkObj == null) continue restart;
                    K lk = (K) lkObj;
                    if (key.equals(lk)) {
                        if (onlyIfAbsent) {
                            Object val = kv[ks + 1];
                            if (!checkVL(vChunk, slot, lv)) continue restart;
                            return (V) val;
                        }
                        if (!upgradeVL(vChunk, slot, lv)) { Thread.onSpinWait(); continue restart; }
                        Object old = kv[ks + 1];
                        kv[ks + 1] = value;
                        unlockVL(vChunk, slot, lv + 1);
                        return (V) old;
                    }
                    // Split Leaf with new Node4 under parent write lock
                    if (!upgradeParentVL(pHandle, pVChunk, pSlot, pv)) {
                        Thread.onSpinWait(); continue restart;
                    }
                    if (fastStr && !allFastKeys) {
                        unlockParentVL(pHandle, pVChunk, pSlot, pv + 1);
                        continue restart;
                    }
                    int lcp = computeKeyLcp(lk, key, intOrd, longOrd, sKey, sLen, depth);
                    int bOld = keyByteAt(lk, depth + lcp);
                    int bNew = byteAtDispatch(key, intOrd, longOrd, sKey, sLen, depth + lcp);
                    long p8 = extractPrefix8Dispatch(key, intOrd, longOrd, sKey, sLen, depth, lcp);
                    int newLeaf = allocLeaf(key, value);
                    int n4 = allocNode4Pair(p8, lcp, bOld, cur, bNew, newLeaf);
                    replaceChild(pHandle, pSlab, pBase, pByte, n4);
                    unlockParentVL(pHandle, pVChunk, pSlot, pv + 1);
                    sizeAdder.increment();
                    return null;
                }

                SlabPool pool = poolFor(tag);
                int cIdx = id >>> pool.shift; int slot = id & pool.mask;
                int[] vChunk = pool.vers[cIdx];
                int nv = readVL(vChunk, slot);
                if (nv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) {
                    Thread.onSpinWait(); continue restart;
                }
                byte[] slab = pool.slabs[cIdx]; int base = slot * pool.stride;
                int meta = (int) INT_LE.get(slab, base + OFF_META);
                int pLen = meta & PLEN_MASK;
                if (pLen > 0) {
                    int mismatch = findPrefixMismatchSafe(tag, slab, base, vChunk, slot, nv,
                            key, intOrd, longOrd, sKey, sLen, depth, pLen);
                    if (mismatch == -2) continue restart;
                    if (mismatch < pLen) {
                        K sampleKey = findAnyLeafKeySafe(tag, slab, base);
                        if (sampleKey == null || !checkVL(vChunk, slot, nv)) continue restart;
                        if (!upgradeParentVL(pHandle, pVChunk, pSlot, pv)) {
                            Thread.onSpinWait(); continue restart;
                        }
                        if (!upgradeVL(vChunk, slot, nv)) {
                            unlockParentVL(pHandle, pVChunk, pSlot, pv + 1);
                            Thread.onSpinWait(); continue restart;
                        }
                        if (fastStr && !allFastKeys) {
                            unlockVL(vChunk, slot, nv + 1);
                            unlockParentVL(pHandle, pVChunk, pSlot, pv + 1);
                            continue restart;
                        }
                        int bOld = keyByteAt(sampleKey, depth + mismatch);
                        int bNew = byteAtDispatch(key, intOrd, longOrd, sKey, sLen, depth + mismatch);
                        long newP8 = extractPrefix8Dispatch(key, intOrd, longOrd, sKey, sLen, depth, mismatch);
                        int remLen = pLen - mismatch - 1;
                        int curCnt = ((int) INT_LE.get(slab, base + OFF_META)) >>> COUNT_SHIFT;
                        INT_LE.set(slab, base + OFF_META, (curCnt << COUNT_SHIFT) | remLen);
                        LONG_LE.set(slab, base + OFF_P8, extractKeyPrefix8(sampleKey, depth + mismatch + 1, remLen));
                        int newLeaf = allocLeaf(key, value);
                        int splitNode = allocNode4Pair(newP8, mismatch, bOld, cur, bNew, newLeaf);
                        replaceChild(pHandle, pSlab, pBase, pByte, splitNode);
                        unlockVL(vChunk, slot, nv + 1);
                        unlockParentVL(pHandle, pVChunk, pSlot, pv + 1);
                        sizeAdder.increment();
                        return null;
                    }
                    depth += pLen;
                }

                int b = byteAtDispatch(key, intOrd, longOrd, sKey, sLen, depth);
                int next = findChildSafe(tag, slab, base, b);
                if (next == TAG_EMPTY) {
                    int cnt = ((int) INT_LE.get(slab, base + OFF_META)) >>> COUNT_SHIFT;
                    if (!isNodeFull(tag, cnt)) {
                        if (!upgradeVL(vChunk, slot, nv)) { Thread.onSpinWait(); continue restart; }
                        int newLeaf = allocLeaf(key, value);
                        addChildInPlace(tag, slab, base, b, newLeaf);
                        unlockVL(vChunk, slot, nv + 1);
                        sizeAdder.increment();
                        return null;
                    }
                    // Grow under top-down (parent, node) locks, retire & recycle old node
                    if (!upgradeParentVL(pHandle, pVChunk, pSlot, pv)) {
                        Thread.onSpinWait(); continue restart;
                    }
                    if (!upgradeVL(vChunk, slot, nv)) {
                        unlockParentVL(pHandle, pVChunk, pSlot, pv + 1);
                        Thread.onSpinWait(); continue restart;
                    }
                    int newLeaf = allocLeaf(key, value);
                    int grown = growNodeWithChild(tag, slab, base, b, newLeaf);
                    replaceChild(pHandle, pSlab, pBase, pByte, grown);
                    unlockObsoleteVL(vChunk, slot, nv + 1);
                    unlockParentVL(pHandle, pVChunk, pSlot, pv + 1);
                    freeNodeId(tag, id);
                    sizeAdder.increment();
                    return null;
                }

                pHandle = cur; pSlab = slab; pBase = base; pVChunk = vChunk; pSlot = slot; pv = nv; pByte = b;
                cur = next;
                depth++;
            }
        }
    }

    @Override
    @SuppressWarnings("unchecked")
    public V remove(Object key) {
        Objects.requireNonNull(key, "key");
        if (keyKind == KIND_INT && !(key instanceof Integer)) return null;
        if (keyKind == KIND_LONG && !(key instanceof Long)) return null;
        if (keyKind == KIND_STRING && !(key instanceof String)) return null;
        Object r = removeInternal((K) key, ANY_EXPECTED);
        return r == COND_MISMATCH ? null : (V) r;
    }

    @Override
    @SuppressWarnings("unchecked")
    public boolean remove(Object key, Object value) {
        Objects.requireNonNull(key, "key");
        if (value == null) return false;
        if (keyKind == KIND_INT && !(key instanceof Integer)) return false;
        if (keyKind == KIND_LONG && !(key instanceof Long)) return false;
        if (keyKind == KIND_STRING && !(key instanceof String)) return false;
        Object r = removeInternal((K) key, value);
        return r != null && r != COND_MISMATCH;
    }

    @SuppressWarnings("unchecked")
    private Object removeInternal(K key, Object expectedVal) {
        int intOrd = (keyKind == KIND_INT) ? (((Integer) key).intValue() ^ Integer.MIN_VALUE) : 0;
        long longOrd = (keyKind == KIND_LONG) ? (((Long) key).longValue() ^ Long.MIN_VALUE) : 0L;
        boolean fastStr = (keyKind == KIND_STRING && allFastKeys && isFastAscii((String) key));
        String sKey = fastStr ? (String) key : null;
        int sLen = fastStr ? sKey.length() : 0;

        restart:
        for (;;) {
            if (fastStr && !allFastKeys) { fastStr = false; sKey = null; }
            int gpHandle = TAG_EMPTY; byte[] gpSlab = null; int gpBase = 0; int[] gpVChunk = null; int gpSlot = 0;
            int gpv = 0; int gpByte = 0;

            int pv = readRootVL();
            if (pv == -1) { Thread.onSpinWait(); continue; }
            int cur = rootChild;
            if (cur == TAG_EMPTY) {
                if (checkRootVL(pv)) return null;
                continue;
            }

            int pHandle = HANDLE_ROOT; byte[] pSlab = null; int pBase = 0; int[] pVChunk = null; int pSlot = 0;
            int pByte = 0;
            int depth = 0;
            for (;;) {
                int tag = cur >>> TAG_SHIFT;
                int id = cur & ID_MASK;
                if (tag == TAG_LEAF) {
                    int cIdx = id >>> LEAF_SHIFT; int slot = id & LEAF_MASK;
                    int[] vChunk = leafVer[cIdx];
                    int lv = readVL(vChunk, slot);
                    if (lv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) {
                        Thread.onSpinWait(); continue restart;
                    }
                    Object[] kv = leafKV[cIdx];
                    int ks = slot << 1;
                    if (!key.equals(kv[ks])) {
                        if (!checkVL(vChunk, slot, lv)) continue restart;
                        return null;
                    }

                    if (pHandle == HANDLE_ROOT) {
                        if (!upgradeRootVL(pv)) { Thread.onSpinWait(); continue restart; }
                        int lvLocked = lockUnderParentLock(vChunk, slot);
                        Object old = kv[ks + 1];
                        if (expectedVal != ANY_EXPECTED && !expectedVal.equals(old)) {
                            unlockVL(vChunk, slot, lvLocked);
                            unlockRootVL(pv + 1);
                            return COND_MISMATCH;
                        }
                        kv[ks] = null; kv[ks + 1] = null;
                        rootChild = TAG_EMPTY;
                        unlockObsoleteVL(vChunk, slot, lvLocked);
                        unlockRootVL(pv + 1);
                        freeLeafId(id);
                        sizeAdder.decrement();
                        return old;
                    }

                    int pTag = pHandle >>> TAG_SHIFT;
                    int pId = pHandle & ID_MASK;
                    int pCnt = ((int) INT_LE.get(pSlab, pBase + OFF_META)) >>> COUNT_SHIFT;
                    if (!willShrinkOrCollapse(pTag, pCnt)) {
                        if (!upgradeVL(pVChunk, pSlot, pv)) { Thread.onSpinWait(); continue restart; }
                        int lvLocked = lockUnderParentLock(vChunk, slot);
                        Object old = kv[ks + 1];
                        if (expectedVal != ANY_EXPECTED && !expectedVal.equals(old)) {
                            unlockVL(vChunk, slot, lvLocked);
                            unlockVL(pVChunk, pSlot, pv + 1);
                            return COND_MISMATCH;
                        }
                        kv[ks] = null; kv[ks + 1] = null;
                        removeChildInPlace(pTag, pSlab, pBase, pByte);
                        unlockObsoleteVL(vChunk, slot, lvLocked);
                        unlockVL(pVChunk, pSlot, pv + 1);
                        freeLeafId(id);
                        sizeAdder.decrement();
                        return old;
                    }

                    // Shrink or collapse under top-down gp -> parent -> leaf locks
                    if (!upgradeParentVL(gpHandle, gpVChunk, gpSlot, gpv)) {
                        Thread.onSpinWait(); continue restart;
                    }
                    if (!upgradeVL(pVChunk, pSlot, pv)) {
                        unlockParentVL(gpHandle, gpVChunk, gpSlot, gpv + 1);
                        Thread.onSpinWait(); continue restart;
                    }
                    int lvLocked = lockUnderParentLock(vChunk, slot);
                    Object old = kv[ks + 1];
                    if (expectedVal != ANY_EXPECTED && !expectedVal.equals(old)) {
                        unlockVL(vChunk, slot, lvLocked);
                        unlockVL(pVChunk, pSlot, pv + 1);
                        unlockParentVL(gpHandle, gpVChunk, gpSlot, gpv + 1);
                        return COND_MISMATCH;
                    }
                    kv[ks] = null; kv[ks + 1] = null;

                    if (pTag == TAG_NODE4 && pCnt == 2) {
                        int sib = survivingSiblingNode4(pSlab, pBase, pByte);
                        int sibTag = sib >>> TAG_SHIFT;
                        int sibId = sib & ID_MASK;
                        if (sibTag != TAG_LEAF) {
                            SlabPool sibPool = poolFor(sibTag);
                            int sCIdx = sibId >>> sibPool.shift;
                            int sSlot = sibId & sibPool.mask;
                            int[] sVChunk = sibPool.vers[sCIdx];
                            int svLocked = lockUnderParentLock(sVChunk, sSlot);
                            byte[] sibSlab = sibPool.slabs[sCIdx];
                            int sibBase = sSlot * sibPool.stride;
                            int n4PLen = ((int) INT_LE.get(pSlab, pBase + OFF_META)) & PLEN_MASK;
                            int sibMeta = (int) INT_LE.get(sibSlab, sibBase + OFF_META);
                            int sibCnt = sibMeta >>> COUNT_SHIFT;
                            int sibPLen = sibMeta & PLEN_MASK;
                            int parentDepth = depth - 1 - n4PLen;
                            int combinedLen = n4PLen + 1 + sibPLen;
                            K anyKey = findAnyLeafKeyUnderLock(sibTag, sibSlab, sibBase);
                            INT_LE.set(sibSlab, sibBase + OFF_META, (sibCnt << COUNT_SHIFT) | combinedLen);
                            LONG_LE.set(sibSlab, sibBase + OFF_P8, extractKeyPrefix8(anyKey, parentDepth, combinedLen));
                            replaceChild(gpHandle, gpSlab, gpBase, gpByte, sib);
                            unlockVL(sVChunk, sSlot, svLocked);
                        } else {
                            replaceChild(gpHandle, gpSlab, gpBase, gpByte, sib);
                        }
                    } else if (pTag == TAG_NODE4 && pCnt <= 1) {
                        replaceChild(gpHandle, gpSlab, gpBase, gpByte, TAG_EMPTY);
                    } else {
                        int shrunk = shrinkNodeWithout(pTag, pSlab, pBase, pByte);
                        replaceChild(gpHandle, gpSlab, gpBase, gpByte, shrunk);
                    }
                    unlockObsoleteVL(vChunk, slot, lvLocked);
                    unlockObsoleteVL(pVChunk, pSlot, pv + 1);
                    unlockParentVL(gpHandle, gpVChunk, gpSlot, gpv + 1);
                    freeLeafId(id);
                    freeNodeId(pTag, pId);
                    sizeAdder.decrement();
                    return old;
                }

                SlabPool pool = poolFor(tag);
                int cIdx = id >>> pool.shift; int slot = id & pool.mask;
                int[] vChunk = pool.vers[cIdx];
                int nv = readVL(vChunk, slot);
                if (nv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) {
                    Thread.onSpinWait(); continue restart;
                }
                byte[] slab = pool.slabs[cIdx]; int base = slot * pool.stride;
                int pLen = ((int) INT_LE.get(slab, base + OFF_META)) & PLEN_MASK;
                if (pLen > 0) {
                    long p8 = (long) LONG_LE.get(slab, base + OFF_P8);
                    if (!matchPrefix8Dispatch(key, intOrd, longOrd, sKey, sLen, depth, pLen, p8)) {
                        if (!checkVL(vChunk, slot, nv)) continue restart;
                        return null;
                    }
                    depth += pLen;
                }
                int b = byteAtDispatch(key, intOrd, longOrd, sKey, sLen, depth);
                if (b < 0) {
                    if (!checkVL(vChunk, slot, nv)) continue restart;
                    return null;
                }
                int next = findChildSafe(tag, slab, base, b);
                if (next == TAG_EMPTY) {
                    if (!checkVL(vChunk, slot, nv)) continue restart;
                    return null;
                }

                gpHandle = pHandle; gpSlab = pSlab; gpBase = pBase; gpVChunk = pVChunk; gpSlot = pSlot; gpv = pv; gpByte = pByte;
                pHandle = cur; pSlab = slab; pBase = base; pVChunk = vChunk; pSlot = slot; pv = nv; pByte = b;
                cur = next;
                depth++;
            }
        }
    }

    @Override
    public void clear() {
        for (;;) {
            int pv = readRootVL();
            if (pv == -1) { Thread.onSpinWait(); continue; }
            if (!upgradeRootVL(pv)) { Thread.onSpinWait(); continue; }
            rootChild = TAG_EMPTY;
            sizeAdder.reset();
            unlockRootVL(pv + 1);
            return;
        }
    }

    /* ===================== Lock-Free Ordered Operations & Flat Stack forEach ===================== */

    @SuppressWarnings("unchecked")
    public K firstKey() {
        restart:
        for (;;) {
            int pv = readRootVL();
            if (pv == -1) { Thread.onSpinWait(); continue; }
            int cur = rootChild;
            if (cur == TAG_EMPTY) {
                if (checkRootVL(pv)) throw new NoSuchElementException();
                continue;
            }
            int pHandle = HANDLE_ROOT; int[] pVChunk = null; int pSlot = 0;
            for (;;) {
                int tag = cur >>> TAG_SHIFT; int id = cur & ID_MASK;
                if (tag == TAG_LEAF) {
                    int cIdx = id >>> LEAF_SHIFT; int slot = id & LEAF_MASK;
                    int[] vChunk = leafVer[cIdx];
                    int lv = readVL(vChunk, slot);
                    if (lv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) continue restart;
                    Object lk = leafKV[cIdx][slot << 1];
                    if (!checkVL(vChunk, slot, lv) || lk == null) continue restart;
                    return (K) lk;
                }
                SlabPool pool = poolFor(tag);
                int cIdx = id >>> pool.shift; int slot = id & pool.mask;
                int[] vChunk = pool.vers[cIdx];
                int nv = readVL(vChunk, slot);
                if (nv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) continue restart;
                int next = firstChildSafe(tag, pool.slabs[cIdx], slot * pool.stride);
                if (next == TAG_EMPTY) {
                    if (!checkVL(vChunk, slot, nv)) continue restart;
                    throw new NoSuchElementException();
                }
                pHandle = cur; pVChunk = vChunk; pSlot = slot; pv = nv; cur = next;
            }
        }
    }

    @SuppressWarnings("unchecked")
    public K lastKey() {
        restart:
        for (;;) {
            int pv = readRootVL();
            if (pv == -1) { Thread.onSpinWait(); continue; }
            int cur = rootChild;
            if (cur == TAG_EMPTY) {
                if (checkRootVL(pv)) throw new NoSuchElementException();
                continue;
            }
            int pHandle = HANDLE_ROOT; int[] pVChunk = null; int pSlot = 0;
            for (;;) {
                int tag = cur >>> TAG_SHIFT; int id = cur & ID_MASK;
                if (tag == TAG_LEAF) {
                    int cIdx = id >>> LEAF_SHIFT; int slot = id & LEAF_MASK;
                    int[] vChunk = leafVer[cIdx];
                    int lv = readVL(vChunk, slot);
                    if (lv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) continue restart;
                    Object lk = leafKV[cIdx][slot << 1];
                    if (!checkVL(vChunk, slot, lv) || lk == null) continue restart;
                    return (K) lk;
                }
                SlabPool pool = poolFor(tag);
                int cIdx = id >>> pool.shift; int slot = id & pool.mask;
                int[] vChunk = pool.vers[cIdx];
                int nv = readVL(vChunk, slot);
                if (nv == -1 || !checkParentVL(pHandle, pVChunk, pSlot, pv)) continue restart;
                int next = lastChildSafe(tag, pool.slabs[cIdx], slot * pool.stride);
                if (next == TAG_EMPTY) {
                    if (!checkVL(vChunk, slot, nv)) continue restart;
                    throw new NoSuchElementException();
                }
                pHandle = cur; pVChunk = vChunk; pSlot = slot; pv = nv; cur = next;
            }
        }
    }

    @Override
    @SuppressWarnings("unchecked")
    public void forEach(BiConsumer<? super K, ? super V> action) {
        Objects.requireNonNull(action);
        int root = rootChild;
        if (root == TAG_EMPTY) return;
        int[] stack = new int[512];
        int[] scratchChildren = new int[256];
        int top = 0;
        stack[top++] = root;
        while (top > 0) {
            int cur = stack[--top];
            int tag = cur >>> TAG_SHIFT; int id = cur & ID_MASK;
            if (tag == TAG_LEAF) {
                int cIdx = id >>> LEAF_SHIFT; int slot = id & LEAF_MASK;
                int[] vChunk = leafVer[cIdx];
                int lv = readVL(vChunk, slot);
                if (lv == -1) continue;
                Object[] kv = leafKV[cIdx];
                int ks = slot << 1;
                Object lk = kv[ks]; Object val = kv[ks + 1];
                if (lk != null && val != null && checkVL(vChunk, slot, lv)) {
                    action.accept((K) lk, (V) val);
                }
                continue;
            }
            SlabPool pool = poolFor(tag);
            int cIdx = id >>> pool.shift; int slot = id & pool.mask;
            int[] vChunk = pool.vers[cIdx];
            byte[] slab = pool.slabs[cIdx]; int base = slot * pool.stride;
            int cnt;
            for (;;) {
                int nv = readVL(vChunk, slot);
                if (nv == -1) {
                    if ((((int) INT_ARR.getAcquire(vChunk, slot)) & 2) != 0) {
                        cnt = 0;
                        break;
                    }
                    Thread.onSpinWait();
                    continue;
                }
                cnt = snapshotChildren(tag, slab, base, scratchChildren);
                if (checkVL(vChunk, slot, nv)) break;
                Thread.onSpinWait();
            }
            if (top + cnt > stack.length) {
                stack = Arrays.copyOf(stack, Math.max(stack.length << 1, top + cnt));
            }
            for (int i = cnt - 1; i >= 0; i--) {
                int ch = scratchChildren[i];
                if (ch != TAG_EMPTY) stack[top++] = ch;
            }
        }
    }

    @Override
    public Set<Map.Entry<K, V>> entrySet() {
        return new AbstractSet<>() {
            @Override public int size() { return ArenaConcurrentArtOlcMap.this.size(); }
            @Override public void clear() { ArenaConcurrentArtOlcMap.this.clear(); }
            @Override public boolean contains(Object o) {
                if (!(o instanceof Map.Entry<?, ?> e) || e.getKey() == null || e.getValue() == null) return false;
                return e.getValue().equals(ArenaConcurrentArtOlcMap.this.get(e.getKey()));
            }
            @Override public boolean remove(Object o) {
                if (!(o instanceof Map.Entry<?, ?> e) || e.getKey() == null || e.getValue() == null) return false;
                return ArenaConcurrentArtOlcMap.this.remove(e.getKey(), e.getValue());
            }
            @Override public Iterator<Map.Entry<K, V>> iterator() {
                ArrayList<Map.Entry<K, V>> snap = new ArrayList<>(Math.max(16, ArenaConcurrentArtOlcMap.this.size()));
                ArenaConcurrentArtOlcMap.this.forEach((k, v) -> snap.add(new SimpleEntry<>(k, v)));
                return snap.iterator();
            }
        };
    }

    /* ===================== Native 32-Bit OLC VersionLock Primitives ===================== */

    private int readRootVL() {
        int v = (int) ROOT_VL.getAcquire(this);
        if ((v & 3) == 0) return v;
        for (int i = 0; i < 8; i++) {
            Thread.onSpinWait();
            v = (int) ROOT_VL.getAcquire(this);
            if ((v & 3) == 0) return v;
        }
        return -1;
    }

    private boolean checkRootVL(int startVer) {
        VarHandle.loadLoadFence();
        return (int) ROOT_VL.getAcquire(this) == startVer;
    }

    private boolean upgradeRootVL(int startVer) {
        return ROOT_VL.compareAndSet(this, startVer, startVer + 1);
    }

    private void unlockRootVL(int lockedVer) {
        ROOT_VL.setRelease(this, lockedVer + 3);
    }

    private static int readVL(int[] vChunk, int slot) {
        int v = (int) INT_ARR.getAcquire(vChunk, slot);
        if ((v & 3) == 0) return v;
        if ((v & 2) != 0) return -1;
        for (int i = 0; i < 8; i++) {
            Thread.onSpinWait();
            v = (int) INT_ARR.getAcquire(vChunk, slot);
            if ((v & 3) == 0) return v;
            if ((v & 2) != 0) return -1;
        }
        return -1;
    }

    private static boolean checkVL(int[] vChunk, int slot, int startVer) {
        VarHandle.loadLoadFence();
        return (int) INT_ARR.getAcquire(vChunk, slot) == startVer;
    }

    private static boolean upgradeVL(int[] vChunk, int slot, int startVer) {
        return INT_ARR.compareAndSet(vChunk, slot, startVer, startVer + 1);
    }

    private static int lockUnderParentLock(int[] vChunk, int slot) {
        for (;;) {
            int v = (int) INT_ARR.getAcquire(vChunk, slot);
            if ((v & 3) == 0 && INT_ARR.compareAndSet(vChunk, slot, v, v + 1)) {
                return v + 1;
            }
            Thread.onSpinWait();
        }
    }

    private static void unlockVL(int[] vChunk, int slot, int lockedVer) {
        INT_ARR.setRelease(vChunk, slot, lockedVer + 3);
    }

    private static void unlockObsoleteVL(int[] vChunk, int slot, int lockedVer) {
        INT_ARR.setRelease(vChunk, slot, lockedVer + 5);
    }

    private boolean checkParentVL(int pHandle, int[] pVChunk, int pSlot, int pv) {
        return (pHandle == HANDLE_ROOT) ? checkRootVL(pv) : checkVL(pVChunk, pSlot, pv);
    }

    private boolean upgradeParentVL(int pHandle, int[] pVChunk, int pSlot, int pv) {
        return (pHandle == HANDLE_ROOT) ? upgradeRootVL(pv) : upgradeVL(pVChunk, pSlot, pv);
    }

    private void unlockParentVL(int pHandle, int[] pVChunk, int pSlot, int lockedVer) {
        if (pHandle == HANDLE_ROOT) unlockRootVL(lockedVer);
        else unlockVL(pVChunk, pSlot, lockedVer);
    }

    /* ===================== Slab Dispatch & Node Operations ===================== */

    private SlabPool poolFor(int tag) {
        return switch (tag) {
            case TAG_NODE4 -> n4Pool;
            case TAG_NODE16 -> n16Pool;
            case TAG_NODE48 -> n48Pool;
            default -> n256Pool;
        };
    }

    private static int findChildSafe(int tag, byte[] slab, int base, int b) {
        if (tag == TAG_NODE4) {
            int cnt = ((int) INT_LE.get(slab, base + OFF_META)) >>> COUNT_SHIFT;
            int k = (int) INT_LE.get(slab, base + OFF_KEYS4);
            if (cnt > 0 && (k & 0xFF) == b) return (int) INT_LE.get(slab, base + 16);
            if (cnt > 1 && ((k >>> 8) & 0xFF) == b) return (int) INT_LE.get(slab, base + 20);
            if (cnt > 2 && ((k >>> 16) & 0xFF) == b) return (int) INT_LE.get(slab, base + 24);
            if (cnt > 3 && ((k >>> 24) & 0xFF) == b) return (int) INT_LE.get(slab, base + 28);
            return TAG_EMPTY;
        }
        if (tag == TAG_NODE16) {
            return ArenaArtMap.VECTOR_NODE16_ENABLED
                    ? VectorNode16Helper.findChildNode16(slab, base + 16, b)
                    : ArenaArtMap.findChildNode16Swar(slab, base + 16, b);
        }
        if (tag == TAG_NODE48) {
            int slot = slab[base + 24 + b] & 0xFF;
            return (slot != 0 && slot <= 48) ? (int) INT_LE.get(slab, base + 280 + ((slot - 1) << 2)) : TAG_EMPTY;
        }
        return (int) INT_LE.get(slab, base + 16 + (b << 2));
    }

    private void replaceChild(int pHandle, byte[] slab, int base, int b, int newChild) {
        if (pHandle == HANDLE_ROOT) {
            rootChild = newChild;
            return;
        }
        int tag = pHandle >>> TAG_SHIFT;
        if (tag == TAG_NODE4) {
            int k = (int) INT_LE.get(slab, base + OFF_KEYS4);
            if ((k & 0xFF) == b) INT_LE.set(slab, base + 16, newChild);
            else if (((k >>> 8) & 0xFF) == b) INT_LE.set(slab, base + 20, newChild);
            else if (((k >>> 16) & 0xFF) == b) INT_LE.set(slab, base + 24, newChild);
            else INT_LE.set(slab, base + 28, newChild);
        } else if (tag == TAG_NODE16) {
            int cnt = ((int) INT_LE.get(slab, base + OFF_META)) >>> COUNT_SHIFT;
            for (int i = 0; i < cnt; i++) {
                if ((slab[base + 16 + i] & 0xFF) == b) {
                    INT_LE.set(slab, base + 32 + (i << 2), newChild);
                    return;
                }
            }
        } else if (tag == TAG_NODE48) {
            int slot = slab[base + 24 + b] & 0xFF;
            if (slot != 0) INT_LE.set(slab, base + 280 + ((slot - 1) << 2), newChild);
        } else {
            INT_LE.set(slab, base + 16 + (b << 2), newChild);
        }
    }

    private static boolean isNodeFull(int tag, int cnt) {
        return switch (tag) {
            case TAG_NODE4 -> cnt >= 4;
            case TAG_NODE16 -> cnt >= 16;
            case TAG_NODE48 -> cnt >= 48;
            default -> false;
        };
    }

    private static boolean willShrinkOrCollapse(int tag, int cnt) {
        return switch (tag) {
            case TAG_NODE4 -> cnt <= 2;
            case TAG_NODE16 -> cnt - 1 <= SHRINK_16_TO_4;
            case TAG_NODE48 -> cnt - 1 <= SHRINK_48_TO_16;
            case TAG_NODE256 -> cnt - 1 <= SHRINK_256_TO_48;
            default -> false;
        };
    }

    private static void addChildInPlace(int tag, byte[] slab, int base, int b, int child) {
        int meta = (int) INT_LE.get(slab, base + OFF_META);
        int cnt = meta >>> COUNT_SHIFT;
        int pLen = meta & PLEN_MASK;
        if (tag == TAG_NODE4) {
            int k = (int) INT_LE.get(slab, base + OFF_KEYS4);
            int pos = 0;
            while (pos < cnt && ((k >>> (pos << 3)) & 0xFF) < b) pos++;
            int loMask = (pos == 0) ? 0 : (-1 >>> ((4 - pos) << 3));
            INT_LE.set(slab, base + OFF_KEYS4, (k & loMask) | (b << (pos << 3)) | ((k & ~loMask) << 8));
            for (int i = cnt; i > pos; i--) {
                INT_LE.set(slab, base + 16 + (i << 2), (int) INT_LE.get(slab, base + 16 + ((i - 1) << 2)));
            }
            INT_LE.set(slab, base + 16 + (pos << 2), child);
        } else if (tag == TAG_NODE16) {
            int pos = 0;
            while (pos < cnt && (slab[base + 16 + pos] & 0xFF) < b) pos++;
            if (pos < cnt) {
                System.arraycopy(slab, base + 16 + pos, slab, base + 16 + pos + 1, cnt - pos);
                System.arraycopy(slab, base + 32 + (pos << 2), slab, base + 32 + ((pos + 1) << 2), (cnt - pos) << 2);
            }
            slab[base + 16 + pos] = (byte) b;
            INT_LE.set(slab, base + 32 + (pos << 2), child);
        } else if (tag == TAG_NODE48) {
            long occ = (long) LONG_LE.get(slab, base + 16);
            int slot = Long.numberOfTrailingZeros((~occ) & 0x0000_FFFF_FFFF_FFFFL);
            INT_LE.set(slab, base + 280 + (slot << 2), child);
            slab[base + 24 + b] = (byte) (slot + 1);
            LONG_LE.set(slab, base + 16, occ | (1L << slot));
        } else {
            INT_LE.set(slab, base + 16 + (b << 2), child);
        }
        INT_LE.set(slab, base + OFF_META, ((cnt + 1) << COUNT_SHIFT) | pLen);
    }

    private int growNodeWithChild(int tag, byte[] src, int sBase, int b, int child) {
        int sMeta = (int) INT_LE.get(src, sBase + OFF_META);
        int pLen = sMeta & PLEN_MASK;
        long p8 = (long) LONG_LE.get(src, sBase + OFF_P8);
        if (tag == TAG_NODE4) {
            int id = n16Pool.alloc();
            int cIdx = id >>> N16_SHIFT; int slot = id & N16_MASK;
            byte[] dst = n16Pool.slabs[cIdx]; int dBase = slot * N16_STRIDE;
            int initV = n16Pool.beginInit(cIdx, slot, dst, dBase);
            LONG_LE.set(dst, dBase + OFF_P8, p8);
            INT_LE.set(dst, dBase + OFF_META, (4 << COUNT_SHIFT) | pLen);
            int k = (int) INT_LE.get(src, sBase + OFF_KEYS4);
            for (int i = 0; i < 4; i++) {
                dst[dBase + 16 + i] = (byte) ((k >>> (i << 3)) & 0xFF);
                INT_LE.set(dst, dBase + 32 + (i << 2), (int) INT_LE.get(src, sBase + 16 + (i << 2)));
            }
            addChildInPlace(TAG_NODE16, dst, dBase, b, child);
            n16Pool.finishInit(cIdx, slot, initV);
            return (TAG_NODE16 << TAG_SHIFT) | id;
        }
        if (tag == TAG_NODE16) {
            int id = n48Pool.alloc();
            int cIdx = id >>> N48_SHIFT; int slot = id & N48_MASK;
            byte[] dst = n48Pool.slabs[cIdx]; int dBase = slot * N48_STRIDE;
            int initV = n48Pool.beginInit(cIdx, slot, dst, dBase);
            LONG_LE.set(dst, dBase + OFF_P8, p8);
            INT_LE.set(dst, dBase + OFF_META, (16 << COUNT_SHIFT) | pLen);
            for (int i = 0; i < 16; i++) {
                int kb = src[sBase + 16 + i] & 0xFF;
                dst[dBase + 24 + kb] = (byte) (i + 1);
                INT_LE.set(dst, dBase + 280 + (i << 2), (int) INT_LE.get(src, sBase + 32 + (i << 2)));
            }
            LONG_LE.set(dst, dBase + 16, 0xFFFFL);
            addChildInPlace(TAG_NODE48, dst, dBase, b, child);
            n48Pool.finishInit(cIdx, slot, initV);
            return (TAG_NODE48 << TAG_SHIFT) | id;
        }
        int id = n256Pool.alloc();
        int cIdx = id >>> N256_SHIFT; int slot = id & N256_MASK;
        byte[] dst = n256Pool.slabs[cIdx]; int dBase = slot * N256_STRIDE;
        int initV = n256Pool.beginInit(cIdx, slot, dst, dBase);
        LONG_LE.set(dst, dBase + OFF_P8, p8);
        for (int i = 0; i < 256; i++) {
            int s = src[sBase + 24 + i] & 0xFF;
            if (s != 0) {
                INT_LE.set(dst, dBase + 16 + (i << 2), (int) INT_LE.get(src, sBase + 280 + ((s - 1) << 2)));
            }
        }
        INT_LE.set(dst, dBase + 16 + (b << 2), child);
        int sCnt = sMeta >>> COUNT_SHIFT;
        INT_LE.set(dst, dBase + OFF_META, ((sCnt + 1) << COUNT_SHIFT) | pLen);
        n256Pool.finishInit(cIdx, slot, initV);
        return (TAG_NODE256 << TAG_SHIFT) | id;
    }

    private static void removeChildInPlace(int tag, byte[] slab, int base, int b) {
        int meta = (int) INT_LE.get(slab, base + OFF_META);
        int cnt = meta >>> COUNT_SHIFT;
        int pLen = meta & PLEN_MASK;
        if (tag == TAG_NODE4) {
            int k = (int) INT_LE.get(slab, base + OFF_KEYS4);
            int pos = -1;
            for (int i = 0; i < cnt; i++) {
                if (((k >>> (i << 3)) & 0xFF) == b) { pos = i; break; }
            }
            if (pos < 0) return;
            for (int i = pos; i < cnt - 1; i++) {
                INT_LE.set(slab, base + 16 + (i << 2), (int) INT_LE.get(slab, base + 16 + ((i + 1) << 2)));
            }
            INT_LE.set(slab, base + 16 + ((cnt - 1) << 2), TAG_EMPTY);
            int loMask = (pos == 0) ? 0 : (-1 >>> ((4 - pos) << 3));
            int hiMask = (pos == 3) ? 0 : (-1 << ((pos + 1) << 3));
            INT_LE.set(slab, base + OFF_KEYS4, (k & loMask) | ((k & hiMask) >>> 8));
        } else if (tag == TAG_NODE16) {
            int pos = -1;
            for (int i = 0; i < cnt; i++) {
                if ((slab[base + 16 + i] & 0xFF) == b) { pos = i; break; }
            }
            if (pos < 0) return;
            int last = cnt - 1;
            if (pos < last) {
                System.arraycopy(slab, base + 16 + pos + 1, slab, base + 16 + pos, last - pos);
                System.arraycopy(slab, base + 32 + ((pos + 1) << 2), slab, base + 32 + (pos << 2), (last - pos) << 2);
            }
            slab[base + 16 + last] = 0;
            INT_LE.set(slab, base + 32 + (last << 2), TAG_EMPTY);
        } else if (tag == TAG_NODE48) {
            int slot = slab[base + 24 + b] & 0xFF;
            if (slot == 0) return;
            int idx = slot - 1;
            slab[base + 24 + b] = 0;
            INT_LE.set(slab, base + 280 + (idx << 2), TAG_EMPTY);
            long occ = (long) LONG_LE.get(slab, base + 16);
            LONG_LE.set(slab, base + 16, occ & ~(1L << idx));
        } else {
            INT_LE.set(slab, base + 16 + (b << 2), TAG_EMPTY);
        }
        INT_LE.set(slab, base + OFF_META, ((cnt - 1) << COUNT_SHIFT) | pLen);
    }

    private static int survivingSiblingNode4(byte[] slab, int base, int removedByte) {
        int k = (int) INT_LE.get(slab, base + OFF_KEYS4);
        return ((k & 0xFF) == removedByte)
                ? (int) INT_LE.get(slab, base + 20)
                : (int) INT_LE.get(slab, base + 16);
    }

    private int shrinkNodeWithout(int tag, byte[] src, int sBase, int b) {
        int sMeta = (int) INT_LE.get(src, sBase + OFF_META);
        int pLen = sMeta & PLEN_MASK;
        long p8 = (long) LONG_LE.get(src, sBase + OFF_P8);
        if (tag == TAG_NODE16) {
            int id = n4Pool.alloc();
            int cIdx = id >>> N4_SHIFT; int slot = id & N4_MASK;
            byte[] dst = n4Pool.slabs[cIdx]; int dBase = slot * N4_STRIDE;
            int initV = n4Pool.beginInit(cIdx, slot, dst, dBase);
            LONG_LE.set(dst, dBase + OFF_P8, p8);
            int cnt = sMeta >>> COUNT_SHIFT;
            int keys4 = 0; int p = 0;
            for (int i = 0; i < cnt; i++) {
                int kb = src[sBase + 16 + i] & 0xFF;
                if (kb != b) {
                    keys4 |= kb << (p << 3);
                    INT_LE.set(dst, dBase + 16 + (p << 2), (int) INT_LE.get(src, sBase + 32 + (i << 2)));
                    p++;
                }
            }
            INT_LE.set(dst, dBase + OFF_KEYS4, keys4);
            INT_LE.set(dst, dBase + OFF_META, (p << COUNT_SHIFT) | pLen);
            n4Pool.finishInit(cIdx, slot, initV);
            return (TAG_NODE4 << TAG_SHIFT) | id;
        }
        if (tag == TAG_NODE48) {
            int id = n16Pool.alloc();
            int cIdx = id >>> N16_SHIFT; int slot = id & N16_MASK;
            byte[] dst = n16Pool.slabs[cIdx]; int dBase = slot * N16_STRIDE;
            int initV = n16Pool.beginInit(cIdx, slot, dst, dBase);
            LONG_LE.set(dst, dBase + OFF_P8, p8);
            int p = 0;
            for (int kb = 0; kb < 256; kb++) {
                if (kb == b) continue;
                int s = src[sBase + 24 + kb] & 0xFF;
                if (s != 0) {
                    dst[dBase + 16 + p] = (byte) kb;
                    INT_LE.set(dst, dBase + 32 + (p << 2), (int) INT_LE.get(src, sBase + 280 + ((s - 1) << 2)));
                    p++;
                }
            }
            INT_LE.set(dst, dBase + OFF_META, (p << COUNT_SHIFT) | pLen);
            n16Pool.finishInit(cIdx, slot, initV);
            return (TAG_NODE16 << TAG_SHIFT) | id;
        }
        int id = n48Pool.alloc();
        int cIdx = id >>> N48_SHIFT; int slot = id & N48_MASK;
        byte[] dst = n48Pool.slabs[cIdx]; int dBase = slot * N48_STRIDE;
        int initV = n48Pool.beginInit(cIdx, slot, dst, dBase);
        LONG_LE.set(dst, dBase + OFF_P8, p8);
        int s = 0;
        for (int kb = 0; kb < 256; kb++) {
            if (kb == b) continue;
            int ch = (int) INT_LE.get(src, sBase + 16 + (kb << 2));
            if (ch != TAG_EMPTY) {
                dst[dBase + 24 + kb] = (byte) (s + 1);
                INT_LE.set(dst, dBase + 280 + (s << 2), ch);
                s++;
            }
        }
        LONG_LE.set(dst, dBase + 16, (1L << s) - 1L);
        INT_LE.set(dst, dBase + OFF_META, (s << COUNT_SHIFT) | pLen);
        n48Pool.finishInit(cIdx, slot, initV);
        return (TAG_NODE48 << TAG_SHIFT) | id;
    }

    private static int firstChildSafe(int tag, byte[] slab, int base) {
        if (tag == TAG_NODE4) {
            return (((int) INT_LE.get(slab, base + OFF_META)) >>> COUNT_SHIFT) > 0
                    ? (int) INT_LE.get(slab, base + 16) : TAG_EMPTY;
        }
        if (tag == TAG_NODE16) {
            return (((int) INT_LE.get(slab, base + OFF_META)) >>> COUNT_SHIFT) > 0
                    ? (int) INT_LE.get(slab, base + 32) : TAG_EMPTY;
        }
        if (tag == TAG_NODE48) {
            for (int i = 0; i < 256; i++) {
                int slot = slab[base + 24 + i] & 0xFF;
                if (slot != 0 && slot <= 48) return (int) INT_LE.get(slab, base + 280 + ((slot - 1) << 2));
            }
            return TAG_EMPTY;
        }
        for (int i = 0; i < 256; i++) {
            int ch = (int) INT_LE.get(slab, base + 16 + (i << 2));
            if (ch != TAG_EMPTY) return ch;
        }
        return TAG_EMPTY;
    }

    private static int lastChildSafe(int tag, byte[] slab, int base) {
        if (tag == TAG_NODE4) {
            int cnt = ((int) INT_LE.get(slab, base + OFF_META)) >>> COUNT_SHIFT;
            return (cnt > 0 && cnt <= 4) ? (int) INT_LE.get(slab, base + 16 + ((cnt - 1) << 2)) : TAG_EMPTY;
        }
        if (tag == TAG_NODE16) {
            int cnt = ((int) INT_LE.get(slab, base + OFF_META)) >>> COUNT_SHIFT;
            return (cnt > 0 && cnt <= 16) ? (int) INT_LE.get(slab, base + 32 + ((cnt - 1) << 2)) : TAG_EMPTY;
        }
        if (tag == TAG_NODE48) {
            for (int i = 255; i >= 0; i--) {
                int slot = slab[base + 24 + i] & 0xFF;
                if (slot != 0 && slot <= 48) return (int) INT_LE.get(slab, base + 280 + ((slot - 1) << 2));
            }
            return TAG_EMPTY;
        }
        for (int i = 255; i >= 0; i--) {
            int ch = (int) INT_LE.get(slab, base + 16 + (i << 2));
            if (ch != TAG_EMPTY) return ch;
        }
        return TAG_EMPTY;
    }

    private static int snapshotChildren(int tag, byte[] slab, int base, int[] out) {
        if (tag == TAG_NODE4) {
            int cnt = Math.min(((int) INT_LE.get(slab, base + OFF_META)) >>> COUNT_SHIFT, 4);
            for (int i = 0; i < cnt; i++) out[i] = (int) INT_LE.get(slab, base + 16 + (i << 2));
            return cnt;
        }
        if (tag == TAG_NODE16) {
            int cnt = Math.min(((int) INT_LE.get(slab, base + OFF_META)) >>> COUNT_SHIFT, 16);
            for (int i = 0; i < cnt; i++) out[i] = (int) INT_LE.get(slab, base + 32 + (i << 2));
            return cnt;
        }
        if (tag == TAG_NODE48) {
            int p = 0;
            for (int i = 0; i < 256; i++) {
                int slot = slab[base + 24 + i] & 0xFF;
                if (slot != 0 && slot <= 48) out[p++] = (int) INT_LE.get(slab, base + 280 + ((slot - 1) << 2));
            }
            return p;
        }
        int p = 0;
        for (int i = 0; i < 256; i++) {
            int ch = (int) INT_LE.get(slab, base + 16 + (i << 2));
            if (ch != TAG_EMPTY) out[p++] = ch;
        }
        return p;
    }

    @SuppressWarnings("unchecked")
    private K findAnyLeafKeySafe(int tag, byte[] slab, int base) {
        int cur = firstChildSafe(tag, slab, base);
        int hops = 0;
        while (cur != TAG_EMPTY && hops++ < 512) {
            int t = cur >>> TAG_SHIFT;
            int id = cur & ID_MASK;
            if (t == TAG_LEAF) {
                return (K) leafKV[id >>> LEAF_SHIFT][(id & LEAF_MASK) << 1];
            }
            SlabPool pool = poolFor(t);
            cur = firstChildSafe(t, pool.slabs[id >>> pool.shift], (id & pool.mask) * pool.stride);
        }
        return null;
    }

    private K findAnyLeafKeyUnderLock(int tag, byte[] slab, int base) {
        for (;;) {
            K k = findAnyLeafKeySafe(tag, slab, base);
            if (k != null) return k;
            Thread.onSpinWait();
        }
    }

    /* ===================== Thread-Safe Arena Slab Allocators (Zero-ABA Reuse) ===================== */

    private int allocLeaf(K key, V value) {
        int id = leafFreePool.pop();
        boolean recycled;
        if (id >= 0) {
            recycled = true;
        } else {
            synchronized (leafAllocLock) {
                id = leafNext++;
                recycled = false;
                int cIdx = id >>> LEAF_SHIFT;
                if (cIdx >= leafKV.length) {
                    int newCap = leafKV.length << 1;
                    leafKV = Arrays.copyOf(leafKV, newCap);
                    leafVer = Arrays.copyOf(leafVer, newCap);
                }
                if (leafKV[cIdx] == null) {
                    leafKV[cIdx] = new Object[LEAF_CHUNK << 1];
                    leafVer[cIdx] = new int[LEAF_CHUNK];
                }
            }
        }
        int cIdx = id >>> LEAF_SHIFT; int slot = id & LEAF_MASK;
        Object[] kv = leafKV[cIdx]; int[] vc = leafVer[cIdx];
        int ks = slot << 1;
        if (recycled) {
            int obsV = (int) INT_ARR.getAcquire(vc, slot);
            INT_ARR.setRelease(vc, slot, obsV + 1); // beginRealloc: LOCKED | OBSOLETE
            kv[ks] = key; kv[ks + 1] = value;
            INT_ARR.setRelease(vc, slot, obsV + 2); // finishRealloc: clean at ver + 2
        } else {
            kv[ks] = key; kv[ks + 1] = value;
            INT_ARR.setRelease(vc, slot, 0);
        }
        return (TAG_LEAF << TAG_SHIFT) | id;
    }

    private void freeLeafId(int id) {
        leafFreePool.push(id);
    }

    private int allocNode4Pair(long p8, int pLen, int b1, int ch1, int b2, int ch2) {
        int id = n4Pool.alloc();
        int cIdx = id >>> N4_SHIFT; int slot = id & N4_MASK;
        byte[] dst = n4Pool.slabs[cIdx]; int base = slot * N4_STRIDE;
        int initV = n4Pool.beginInit(cIdx, slot, dst, base);
        LONG_LE.set(dst, base + OFF_P8, p8);
        INT_LE.set(dst, base + OFF_META, (2 << COUNT_SHIFT) | pLen);
        if (b1 < b2) {
            INT_LE.set(dst, base + OFF_KEYS4, b1 | (b2 << 8));
            INT_LE.set(dst, base + 16, ch1);
            INT_LE.set(dst, base + 20, ch2);
        } else {
            INT_LE.set(dst, base + OFF_KEYS4, b2 | (b1 << 8));
            INT_LE.set(dst, base + 16, ch2);
            INT_LE.set(dst, base + 20, ch1);
        }
        n4Pool.finishInit(cIdx, slot, initV);
        return (TAG_NODE4 << TAG_SHIFT) | id;
    }

    private void freeNodeId(int tag, int id) {
        poolFor(tag).free(id);
    }

    private static final class FreeStripe {
        @SuppressWarnings("unused") long p0, p1, p2, p3, p4, p5, p6;
        @SuppressWarnings("unused") volatile int lock;
        int[] ids = new int[32];
        volatile int count;
        @SuppressWarnings("unused") long q0, q1, q2, q3, q4, q5, q6;

        void lock() {
            while (!STRIPE_LOCK.compareAndSet(this, 0, 1)) {
                Thread.onSpinWait();
            }
        }

        boolean tryLock() {
            return STRIPE_LOCK.compareAndSet(this, 0, 1);
        }

        void unlock() {
            STRIPE_LOCK.setRelease(this, 0);
        }

        void push(int id) {
            lock();
            int c = count;
            if (c == ids.length) {
                ids = Arrays.copyOf(ids, ids.length << 1);
            }
            ids[c] = id;
            count = c + 1;
            unlock();
        }

        int popLocal() {
            if (count == 0) return -1;
            lock();
            int c = count;
            if (c == 0) {
                unlock();
                return -1;
            }
            int id = ids[c - 1];
            count = c - 1;
            unlock();
            return id;
        }

        int trySteal() {
            if (count == 0 || !tryLock()) return -1;
            int c = count;
            if (c == 0) {
                unlock();
                return -1;
            }
            int id = ids[c - 1];
            count = c - 1;
            unlock();
            return id;
        }
    }

    private static final class FreeStripePool {
        private static final int STRIPE_COUNT = 16;
        private static final int STRIPE_MASK = STRIPE_COUNT - 1;
        private final Object[] stripes = new Object[STRIPE_COUNT];
        private volatile boolean anyFree;

        void push(int id) {
            int idx = ((int) Thread.currentThread().threadId()) & STRIPE_MASK;
            FreeStripe s = (FreeStripe) OBJ_ARR.getAcquire(stripes, idx);
            if (s == null) {
                FreeStripe created = new FreeStripe();
                if (OBJ_ARR.compareAndSet(stripes, idx, null, created)) {
                    s = created;
                } else {
                    s = (FreeStripe) OBJ_ARR.getAcquire(stripes, idx);
                }
            }
            s.push(id);
            if (!anyFree) anyFree = true;
        }

        int pop() {
            if (!anyFree) return -1;
            int idx = ((int) Thread.currentThread().threadId()) & STRIPE_MASK;
            FreeStripe local = (FreeStripe) OBJ_ARR.getAcquire(stripes, idx);
            if (local != null) {
                int id = local.popLocal();
                if (id >= 0) return id;
            }
            for (int k = 1; k < STRIPE_COUNT; k++) {
                FreeStripe other = (FreeStripe) OBJ_ARR.getAcquire(stripes, (idx + k) & STRIPE_MASK);
                if (other != null) {
                    int id = other.trySteal();
                    if (id >= 0) return id;
                }
            }
            return -1;
        }
    }

    private static final class SlabPool {
        final int shift;
        final int mask;
        final int chunkSize;
        final int stride;
        final int chunkBytes;
        volatile byte[][] slabs = new byte[16][];
        volatile int[][] vers = new int[16][];
        private int nextId;
        private final FreeStripePool freePool = new FreeStripePool();

        SlabPool(int shift, int stride) {
            this.shift = shift;
            this.chunkSize = 1 << shift;
            this.mask = chunkSize - 1;
            this.stride = stride;
            this.chunkBytes = chunkSize * stride;
        }

        int alloc() {
            int recycled = freePool.pop();
            if (recycled >= 0) {
                return recycled;
            }
            synchronized (this) {
                int id = nextId++;
                int cIdx = id >>> shift;
                if (cIdx >= slabs.length) {
                    int newCap = slabs.length << 1;
                    slabs = Arrays.copyOf(slabs, newCap);
                    vers = Arrays.copyOf(vers, newCap);
                }
                if (slabs[cIdx] == null) {
                    slabs[cIdx] = new byte[chunkBytes];
                    vers[cIdx] = new int[chunkSize];
                }
                return id;
            }
        }

        void free(int id) {
            freePool.push(id);
        }

        int beginInit(int cIdx, int slot, byte[] slab, int base) {
            int[] vc = vers[cIdx];
            int curV = (int) INT_ARR.getAcquire(vc, slot);
            if ((curV & 2) != 0) {
                int initV = curV + 1; // LOCKED | OBSOLETE
                INT_ARR.setRelease(vc, slot, initV);
                Arrays.fill(slab, base, base + stride, (byte) 0);
                return initV;
            }
            return 0;
        }

        void finishInit(int cIdx, int slot, int initV) {
            int[] vc = vers[cIdx];
            INT_ARR.setRelease(vc, slot, initV != 0 ? (initV + 1) : 0);
        }
    }

    /* ===================== Prefix & Key Encoding Helpers ===================== */

    private static boolean isFastAscii(String s) {
        int n = s.length();
        for (int i = 0; i < n; i++) {
            char c = s.charAt(i);
            if (c < 2 || c > 0x7F) return false;
        }
        return true;
    }

    private static boolean matchIntPrefix(int ordered, int depth, int pLen, long p8) {
        long w = Integer.toUnsignedLong(ordered) << (32 + (depth << 3));
        long mask = -1L << ((8 - pLen) << 3);
        return (w & mask) == p8;
    }

    private static boolean matchLongPrefix(long ordered, int depth, int pLen, long p8) {
        long w = ordered << (depth << 3);
        long mask = (pLen == 8) ? -1L : (-1L << ((8 - pLen) << 3));
        return (w & mask) == p8;
    }

    private static boolean matchAsciiPrefix8(String s, int depth, int pLen, long p8) {
        int check = Math.min(pLen, 8);
        for (int i = 0; i < check; i++) {
            if (s.charAt(depth + i) != (int) ((p8 >>> ((7 - i) << 3)) & 0xFFL)) return false;
        }
        return true;
    }

    private boolean matchGeneralPrefix8(K key, int depth, int pLen, long p8) {
        int check = Math.min(pLen, 8);
        long w = encoder.loadBE64(key, depth);
        long mask = (check == 8) ? -1L : (-1L << ((8 - check) << 3));
        return (w & mask) == p8;
    }

    private boolean matchPrefix8Dispatch(K key, int intOrd, long longOrd, String sKey, int sLen,
                                         int depth, int pLen, long p8) {
        if (keyKind == KIND_INT) return depth + pLen <= 4 && matchIntPrefix(intOrd, depth, pLen, p8);
        if (keyKind == KIND_LONG) return depth + pLen <= 8 && matchLongPrefix(longOrd, depth, pLen, p8);
        if (sKey != null) return depth + pLen <= sLen && matchAsciiPrefix8(sKey, depth, pLen, p8);
        return matchGeneralPrefix8(key, depth, pLen, p8);
    }

    private int byteAtDispatch(K key, int intOrd, long longOrd, String sKey, int sLen, int depth) {
        if (keyKind == KIND_INT) return (depth < 4) ? ((intOrd >>> ((3 - depth) << 3)) & 0xFF) : -1;
        if (keyKind == KIND_LONG) return (depth < 8) ? (int) ((longOrd >>> ((7 - depth) << 3)) & 0xFFL) : -1;
        if (sKey != null) return (depth < sLen) ? sKey.charAt(depth) : 0;
        return encoder.byteAt(key, depth);
    }

    private int keyByteAt(K key, int depth) {
        if (keyKind == KIND_INT) {
            int ord = ((Integer) key).intValue() ^ Integer.MIN_VALUE;
            return (depth < 4) ? ((ord >>> ((3 - depth) << 3)) & 0xFF) : 0;
        }
        if (keyKind == KIND_LONG) {
            long ord = ((Long) key).longValue() ^ Long.MIN_VALUE;
            return (depth < 8) ? (int) ((ord >>> ((7 - depth) << 3)) & 0xFFL) : 0;
        }
        if (keyKind == KIND_STRING && allFastKeys) {
            String s = (String) key;
            return (depth < s.length()) ? s.charAt(depth) : 0;
        }
        return encoder.byteAt(key, depth);
    }

    private int findPrefixMismatchSafe(int tag, byte[] slab, int base, int[] vChunk, int slot, int nv,
                                       K key, int intOrd, long longOrd, String sKey, int sLen, int depth, int pLen) {
        long p8 = (long) LONG_LE.get(slab, base + OFF_P8);
        int check8 = Math.min(pLen, 8);
        for (int i = 0; i < check8; i++) {
            int kb = byteAtDispatch(key, intOrd, longOrd, sKey, sLen, depth + i);
            int pb = (int) ((p8 >>> ((7 - i) << 3)) & 0xFFL);
            if (kb != pb) {
                return checkVL(vChunk, slot, nv) ? i : -2;
            }
        }
        if (pLen <= 8) return pLen;
        K sample = findAnyLeafKeySafe(tag, slab, base);
        if (sample == null || !checkVL(vChunk, slot, nv)) return -2;
        for (int i = 8; i < pLen; i++) {
            int kb = byteAtDispatch(key, intOrd, longOrd, sKey, sLen, depth + i);
            int pb = keyByteAt(sample, depth + i);
            if (kb != pb) {
                return checkVL(vChunk, slot, nv) ? i : -2;
            }
        }
        return pLen;
    }

    private int computeKeyLcp(K existingKey, K newKey, int intOrd, long longOrd,
                              String sKey, int sLen, int depth) {
        if (keyKind == KIND_INT) {
            int eOrd = ((Integer) existingKey).intValue() ^ Integer.MIN_VALUE;
            int xor = (eOrd ^ intOrd) << (depth << 3);
            return Integer.numberOfLeadingZeros(xor) >>> 3;
        }
        if (keyKind == KIND_LONG) {
            long eOrd = ((Long) existingKey).longValue() ^ Long.MIN_VALUE;
            long xor = (eOrd ^ longOrd) << (depth << 3);
            return Long.numberOfLeadingZeros(xor) >>> 3;
        }
        if (sKey != null) {
            String es = (String) existingKey;
            int max = Math.min(es.length(), sLen);
            int p = depth;
            while (p < max && es.charAt(p) == sKey.charAt(p)) p++;
            return p - depth;
        }
        int diffBit = encoder.firstDiffBit(existingKey, newKey);
        return (diffBit >>> 3) - depth;
    }

    private long extractPrefix8Dispatch(K key, int intOrd, long longOrd, String sKey, int sLen,
                                        int depth, int pLen) {
        int c = Math.min(pLen, 8);
        if (c == 0) return 0L;
        if (keyKind == KIND_INT) {
            long w = Integer.toUnsignedLong(intOrd) << (32 + (depth << 3));
            return w & (-1L << ((8 - c) << 3));
        }
        if (keyKind == KIND_LONG) {
            long w = longOrd << (depth << 3);
            return (c == 8) ? w : (w & (-1L << ((8 - c) << 3)));
        }
        if (sKey != null) {
            long res = 0L;
            for (int i = 0; i < c; i++) {
                int b = (depth + i < sLen) ? sKey.charAt(depth + i) : 0;
                res |= ((long) (b & 0xFF)) << ((7 - i) << 3);
            }
            return res;
        }
        long w = encoder.loadBE64(key, depth);
        return (c == 8) ? w : (w & (-1L << ((8 - c) << 3)));
    }

    private long extractKeyPrefix8(K key, int depth, int pLen) {
        int c = Math.min(pLen, 8);
        if (c == 0) return 0L;
        if (keyKind == KIND_INT) {
            int ord = ((Integer) key).intValue() ^ Integer.MIN_VALUE;
            long w = Integer.toUnsignedLong(ord) << (32 + (depth << 3));
            return w & (-1L << ((8 - c) << 3));
        }
        if (keyKind == KIND_LONG) {
            long ord = ((Long) key).longValue() ^ Long.MIN_VALUE;
            long w = ord << (depth << 3);
            return (c == 8) ? w : (w & (-1L << ((8 - c) << 3)));
        }
        if (keyKind == KIND_STRING && allFastKeys) {
            String s = (String) key;
            int len = s.length();
            long res = 0L;
            for (int i = 0; i < c; i++) {
                int b = (depth + i < len) ? s.charAt(depth + i) : 0;
                res |= ((long) (b & 0xFF)) << ((7 - i) << 3);
            }
            return res;
        }
        long w = encoder.loadBE64(key, depth);
        return (c == 8) ? w : (w & (-1L << ((8 - c) << 3)));
    }
}

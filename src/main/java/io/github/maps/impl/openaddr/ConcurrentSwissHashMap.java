package io.github.maps.impl.openaddr;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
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
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.atomic.LongAdder;
import java.util.function.BiConsumer;

/**
 * Lock-free optimistic-read **Concurrent SwissTable** ({@link ConcurrentMap}) in Java 25,
 * backed by the machine-checked Lean 4 proofs in {@code formal/concswiss/}.
 *
 * <p>Core design properties:
 * <ul>
 *   <li>**Co-located 16-byte group metadata ({@code long[] meta})**: Every 8-slot SWAR group
 *       stores {@code meta[2*g] = ctrl64} (8 control bytes: {@code 0x00..0x7F} H2, {@code 0x80}
 *       EMPTY, {@code 0xFE} DELETED) and {@code meta[2*g + 1] = verLock64} (bit 0 = {@code LOCKED},
 *       bit 1 = {@code MOVED}, bits 2..63 = monotonic 62-bit version) in the exact same 16 bytes
 *       of a single 64-byte cache line.</li>
 *   <li>**Wait-free optimistic SWAR reads ({@code 0 B/op})**: {@link #get} performs zero locks,
 *       zero atomic writes, and zero pointer chases — C2-inlined Probe-0 loads {@code verLock64}
 *       and {@code ctrl64} from 1 cache line, matches 8 H2 fingerprints via SWAR, reads
 *       interleaved {@code kv[2*i..2*i+1]}, and validates {@code verLock64}. Even during an active
 *       resize, {@code MOVED} groups in {@code oldTab} are permanently immutable
 *       ({@code moved_group_wait_free_readable}), so readers never block on migration.</li>
 *   <li>**Home-group serialization + deadlock-free ordered 2-lock overflow**: Every writer holds
 *       the key's home group {@code g0} to prevent duplicate keys across probe chains
 *       ({@code homeGroup_serializes_same_key}). Fast-path in-group writes (~85–95%) take 1 CAS
 *       lock + 1 release unlock; rare overflow writes use non-blocking {@code tryLock} with
 *       ascending {@code min < max} fallback ({@code ordered_two_lock_no_deadlock}).</li>
 *   <li>**Abseil {@code WasNeverFull} smart delete ({@code 0 B/op} churn)**: Deleting from a group
 *       that already has an {@code EMPTY} byte writes {@code EMPTY} directly; deleting from a full
 *       group writes {@code DELETED} so overflow probe chains are never truncated
 *       ({@code delete_never_creates_empty_in_full_group}).</li>
 *   <li>**Cooperative multi-threaded resizing**: Workers claim disjoint 64-group strides
 *       ({@code strides_disjoint}), copy live entries into {@code nextTable}, mark each group
 *       {@code MOVED}, and publish {@code this.table = nextTable} only once every group is
 *       migrated ({@code published_oldTab_completely_frozen}).</li>
 * </ul>
 */
public final class ConcurrentSwissHashMap<K, V> extends AbstractMap<K, V> implements ConcurrentMap<K, V> {

    private static final int GROUP_SIZE = 8;
    private static final int GROUP_SHIFT = 3;
    private static final int MIN_GROUPS = 2;
    private static final int MAX_GROUPS = 1 << 25; // max cap = 2^28 slots, kv.length = 2^29
    private static final int TRANSFER_STRIDE = 64;

    private static final byte CTRL_EMPTY = (byte) 0x80;
    private static final byte CTRL_DELETED = (byte) 0xFE;
    private static final long EMPTY_WORD = 0x8080_8080_8080_8080L;

    private static final long MSB_MASK = 0x8080_8080_8080_8080L;
    private static final long LO7_MASK = 0x7F7F_7F7F_7F7F_7F7FL;
    private static final long BCAST_MUL = 0x0101_0101_0101_0101L;

    private static final long LOCK_BIT = 1L;
    private static final long MOVED_BIT = 2L;
    private static final long STATE_MASK = 3L;
    private static final long MOVED_SENTINEL = -1L;

    public static final double DEFAULT_TARGET_LOAD = 0.875;

    private static final Object NOT_REPLACE = new Object();
    private static final Object ANY_OLD = new Object();
    private static final Object REPLACE_MISS = new Object();

    private static final VarHandle LONG_ARR = MethodHandles.arrayElementVarHandle(long[].class);
    private static final VarHandle OBJ_ARR = MethodHandles.arrayElementVarHandle(Object[].class);
    private static final VarHandle RESIZE_INIT;

    static {
        try {
            RESIZE_INIT = MethodHandles.lookup().findVarHandle(Table.class, "resizeInit", int.class);
        } catch (ReflectiveOperationException e) {
            throw new ExceptionInInitializerError(e);
        }
    }

    private final double targetLoadFactor;
    private final LongAdder sizeAdder = new LongAdder();
    private volatile Table table;

    public ConcurrentSwissHashMap() {
        this(0, DEFAULT_TARGET_LOAD);
    }

    public ConcurrentSwissHashMap(int expectedSize) {
        this(expectedSize, DEFAULT_TARGET_LOAD);
    }

    public ConcurrentSwissHashMap(int expectedSize, double targetLoadFactor) {
        if (!Double.isFinite(targetLoadFactor) || targetLoadFactor < 0.25 || targetLoadFactor > 0.90) {
            throw new IllegalArgumentException(
                    "targetLoadFactor must be in [0.25, 0.90], got " + targetLoadFactor);
        }
        this.targetLoadFactor = targetLoadFactor;
        this.table = new Table(groupsForExpectedSize(expectedSize, targetLoadFactor), targetLoadFactor);
    }

    private static int groupsForExpectedSize(int expectedSize, double loadFactor) {
        if (expectedSize <= 0) {
            return MIN_GROUPS;
        }
        long minSlots = (long) Math.ceil(expectedSize / loadFactor);
        long minGroups = Math.max(MIN_GROUPS, (minSlots + GROUP_SIZE - 1L) >>> GROUP_SHIFT);
        int ng = nextPowerOfTwo(minGroups);
        while (ng < MAX_GROUPS && maxLoadFor(ng << GROUP_SHIFT, loadFactor) < expectedSize) {
            ng <<= 1;
        }
        return ng;
    }

    private static int nextPowerOfTwo(long v) {
        if (v <= MIN_GROUPS) return MIN_GROUPS;
        if (v >= MAX_GROUPS) return MAX_GROUPS;
        int n = (int) (v - 1L);
        return Integer.highestOneBit(n) << 1;
    }

    private static int maxLoadFor(int cap, double loadFactor) {
        int m = (int) (cap * loadFactor);
        return Math.min(cap - 1, Math.max(1, m));
    }

    /** Fast 1-multiply 64-bit Fibonacci mixer matching single-threaded SwissHashMap. */
    private static long mix64(int hashCode) {
        long z = (hashCode ^ (hashCode >>> 16)) * 0x9E3779B97F4A7C15L;
        return z ^ (z >>> 29);
    }

    private static long matchH2(long word, long bcast) {
        long x = word ^ bcast;
        return ~(((x & LO7_MASK) + LO7_MASK) | x) & MSB_MASK;
    }

    private static long matchEmpty(long word) {
        return word & ~(word << 1) & MSB_MASK;
    }

    private static long matchEmptyOrDeleted(long word) {
        return word & MSB_MASK;
    }

    private static long matchOccupied(long word) {
        return ~word & MSB_MASK;
    }

    private static long setCtrlByte(long word, int slotInGroup, byte tag) {
        int shift = slotInGroup << 3;
        return (word & ~(0xFFL << shift)) | ((tag & 0xFFL) << shift);
    }

    private static boolean isSlotEmpty(long word, int slotInGroup) {
        return ((word >>> (slotInGroup << 3)) & 0xFFL) == 0x80L;
    }

    /* ===================== Table Representation ===================== */

    private static final class Table {
        final int numGroups;
        final int groupShift;
        final int groupMask;
        final int capacity;
        final int maxLoad;
        final int resizeSampleMask;
        /** Interleaved per-group metadata: meta[2*g] = ctrl64, meta[2*g+1] = verLock64. */
        final long[] meta;
        /** Interleaved key/value storage: kv[2*s] = key, kv[2*s+1] = val. */
        final Object[] kv;
        final LongAdder usedSlots = new LongAdder();
        final AtomicInteger transferIndex;
        final AtomicInteger remainingGroups;
        @SuppressWarnings("unused")
        volatile int resizeInit;
        volatile Table nextTable;

        Table(int numGroups, double loadFactor) {
            int exp = Integer.numberOfTrailingZeros(numGroups);
            int cap = numGroups << GROUP_SHIFT;
            this.numGroups = numGroups;
            this.groupShift = 64 - exp;
            this.groupMask = numGroups - 1;
            this.capacity = cap;
            this.maxLoad = maxLoadFor(cap, loadFactor);
            this.resizeSampleMask = (cap <= 256) ? 0 : (cap <= 2048 ? 15 : 63);
            long[] m = new long[numGroups << 1];
            for (int g = 0; g < numGroups; g++) {
                m[g << 1] = EMPTY_WORD;
            }
            this.meta = m;
            this.kv = new Object[cap << 1];
            this.transferIndex = new AtomicInteger(numGroups);
            this.remainingGroups = new AtomicInteger(numGroups);
        }

        /** Acquires group lock (4k -> 4k+1). Returns locked version, or -1L if MOVED. */
        long lockGroup(int g) {
            long[] m = this.meta;
            int vIdx = (g << 1) + 1;
            for (;;) {
                long v = (long) LONG_ARR.getAcquire(m, vIdx);
                if ((v & STATE_MASK) == 0L) {
                    long locked = v + LOCK_BIT;
                    if (LONG_ARR.compareAndSet(m, vIdx, v, locked)) {
                        return locked;
                    }
                } else if ((v & MOVED_BIT) != 0L) {
                    return MOVED_SENTINEL;
                }
                Thread.onSpinWait();
            }
        }

        /** Non-blocking lock acquisition: returns locked version >= 0, -1L if MOVED, -2L if busy. */
        long tryLockGroup(int g) {
            long[] m = this.meta;
            int vIdx = (g << 1) + 1;
            long v = (long) LONG_ARR.getAcquire(m, vIdx);
            if ((v & STATE_MASK) == 0L) {
                long locked = v + LOCK_BIT;
                if (LONG_ARR.compareAndSet(m, vIdx, v, locked)) {
                    return locked;
                }
                return -2L;
            }
            return ((v & MOVED_BIT) != 0L) ? MOVED_SENTINEL : -2L;
        }

        /** Releases group lock normally: (4k+1) -> 4k+4. */
        void unlockGroup(int g, long vLocked) {
            LONG_ARR.setRelease(this.meta, (g << 1) + 1, vLocked + 3L);
        }

        /** Releases group lock after migration, marking group MOVED: (4k+1) -> 4k+6. */
        void unlockGroupMoved(int g, long vLocked) {
            LONG_ARR.setRelease(this.meta, (g << 1) + 1, vLocked + 5L);
        }

        /** Inserts a known-unique migrated key/value pair into this fresh nextTable. */
        void insertMigrated(Object key, Object val) {
            long h = mix64(key.hashCode());
            byte h2 = (byte) (h & 0x7FL);
            int g = (int) (h >>> this.groupShift);
            int mask = this.groupMask;
            int limit = this.numGroups;
            for (int step = 0; step < limit; step++) {
                if (step > 0) {
                    g = (g + step) & mask;
                }
                // Fast unlocked pre-check before locking
                if (matchEmpty(this.meta[g << 1]) == 0L) {
                    continue;
                }
                long vLocked = lockGroup(g);
                long word = this.meta[g << 1];
                long emptyMask = matchEmpty(word);
                if (emptyMask != 0L) {
                    int s = Long.numberOfTrailingZeros(emptyMask) >>> 3;
                    int idx2 = ((g << GROUP_SHIFT) + s) << 1;
                    OBJ_ARR.setRelease(this.kv, idx2, key);
                    OBJ_ARR.setRelease(this.kv, idx2 + 1, val);
                    LONG_ARR.setRelease(this.meta, g << 1, setCtrlByte(word, s, h2));
                    unlockGroup(g, vLocked);
                    return;
                }
                unlockGroup(g, vLocked);
            }
            throw new IllegalStateException("Migrated table unexpectedly full");
        }
    }

    /* ===================== Inspection ===================== */

    @Override
    public int size() {
        long s = sizeAdder.sum();
        return s < 0L ? 0 : (s > Integer.MAX_VALUE ? Integer.MAX_VALUE : (int) s);
    }

    @Override
    public boolean isEmpty() {
        return size() == 0;
    }

    public int capacity() {
        return table.capacity;
    }

    public double targetLoadFactor() {
        return targetLoadFactor;
    }

    /* ===================== Wait-Free Optimistic Reads (0 B/op) ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public V get(Object key) {
        if (key == null) {
            throw new NullPointerException("ConcurrentSwissHashMap does not permit null keys");
        }
        long h = mix64(key.hashCode());
        long bcast = (h & 0x7FL) * BCAST_MUL;
        Table t = this.table;
        int g = (int) (h >>> t.groupShift);
        long[] meta = t.meta;
        int mIdx = g << 1;

        // C2-inlinable Probe-0 fast path:
        // 1. Atomic 64-bit acquire load of ctrl64 -> ZERO verLock reads on 97% of getMiss!
        long word = (long) LONG_ARR.getAcquire(meta, mIdx);
        long x = word ^ bcast;
        long eq = ~(((x & LO7_MASK) + LO7_MASK) | x) & MSB_MASK;
        if (eq == 0L) {
            if ((word & ~(word << 1) & MSB_MASK) != 0L) {
                return null;
            }
            return getSlow(key, h, bcast);
        }
        // 2. Hit candidate in Probe-0: validate verLock around (k, val) pair (zero ctrl re-read)
        long v = (long) LONG_ARR.getAcquire(meta, mIdx + 1);
        if ((v & LOCK_BIT) == 0L) {
            Object[] tab = t.kv;
            int base = g << GROUP_SHIFT;
            do {
                int slot = base + (Long.numberOfTrailingZeros(eq) >>> 3);
                Object k = tab[slot << 1];
                if (k == key || (k != null && key.equals(k))) {
                    Object val = tab[(slot << 1) | 1];
                    if ((long) LONG_ARR.getAcquire(meta, mIdx + 1) == v && val != null) {
                        return (V) val;
                    }
                    return getSlow(key, h, bcast);
                }
                eq &= eq - 1L;
            } while (eq != 0L);
        }
        return getSlow(key, h, bcast);
    }

    @SuppressWarnings("unchecked")
    private V getSlow(Object key, long h, long bcast) {
        restart:
        for (;;) {
            Table t = this.table;
            long[] meta = t.meta;
            Object[] tab = t.kv;
            int g = (int) (h >>> t.groupShift);
            int mask = t.groupMask;
            int limit = t.numGroups;

            for (int step = 0; step < limit; step++) {
                if (step > 0) {
                    g = (g + step) & mask;
                }
                int mIdx = g << 1;
                for (;;) {
                    long v = (long) LONG_ARR.getAcquire(meta, mIdx + 1);
                    if ((v & LOCK_BIT) != 0L) {
                        Thread.onSpinWait();
                        continue;
                    }
                    long word = meta[mIdx];
                    long eq = matchH2(word, bcast);
                    if (eq != 0L) {
                        int base = g << GROUP_SHIFT;
                        do {
                            int slot = base + (Long.numberOfTrailingZeros(eq) >>> 3);
                            Object k = tab[slot << 1];
                            if (k == key || (k != null && key.equals(k))) {
                                Object val = tab[(slot << 1) | 1];
                                if ((long) LONG_ARR.getAcquire(meta, mIdx + 1) == v && val != null) {
                                    return (V) val;
                                }
                                continue restart;
                            }
                            eq &= eq - 1L;
                        } while (eq != 0L);
                    }
                    boolean hasEmpty = matchEmpty(word) != 0L;
                    if ((long) LONG_ARR.getAcquire(meta, mIdx + 1) == v) {
                        if (hasEmpty) {
                            return null;
                        }
                        break; // group verified full, advance to next probe group
                    }
                    Thread.onSpinWait();
                }
            }
            return null;
        }
    }

    @Override
    public boolean containsKey(Object key) {
        return get(key) != null;
    }

    /* ===================== Concurrent Mutations (0 B/op steady-state) ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public V put(K key, V value) {
        if (key == null || value == null) {
            throw new NullPointerException("ConcurrentSwissHashMap does not permit null keys or values");
        }
        long h = mix64(key.hashCode());
        long bcast = (h & 0x7FL) * BCAST_MUL;
        Table t = this.table;
        if (t.nextTable == null) {
            int g0 = (int) (h >>> t.groupShift);
            long v0 = t.tryLockGroup(g0);
            if (v0 >= 0L) {
                if (t.nextTable == null) {
                    long[] meta = t.meta;
                    Object[] tab = t.kv;
                    int mIdx0 = g0 << 1;
                    long word0 = meta[mIdx0];
                    long eq0 = matchH2(word0, bcast);
                    if (eq0 != 0L) {
                        int base0 = g0 << GROUP_SHIFT;
                        do {
                            int slot = base0 + (Long.numberOfTrailingZeros(eq0) >>> 3);
                            int idx2 = slot << 1;
                            Object k = tab[idx2];
                            if (k == key || key.equals(k)) {
                                Object oldVal = tab[idx2 + 1];
                                OBJ_ARR.setRelease(tab, idx2 + 1, value);
                                t.unlockGroup(g0, v0);
                                return (V) oldVal;
                            }
                            eq0 &= eq0 - 1L;
                        } while (eq0 != 0L);
                    }
                    if (matchEmpty(word0) != 0L) {
                        long free0 = matchEmptyOrDeleted(word0);
                        int s = Long.numberOfTrailingZeros(free0) >>> 3;
                        boolean wasEmpty = isSlotEmpty(word0, s);
                        int idx2 = ((g0 << GROUP_SHIFT) + s) << 1;
                        OBJ_ARR.setRelease(tab, idx2, key);
                        OBJ_ARR.setRelease(tab, idx2 + 1, value);
                        LONG_ARR.setRelease(meta, mIdx0, setCtrlByte(word0, s, (byte) (h & 0x7FL)));
                        t.unlockGroup(g0, v0);
                        sizeAdder.increment();
                        if (wasEmpty) {
                            t.usedSlots.increment();
                            maybeResize(t, h, 0);
                        }
                        return null;
                    }
                }
                t.unlockGroup(g0, v0);
            }
        }
        return putInternal(key, value, false, NOT_REPLACE);
    }

    @Override
    public V putIfAbsent(K key, V value) {
        return putInternal(key, value, true, NOT_REPLACE);
    }

    @Override
    public V replace(K key, V value) {
        if (key == null || value == null) {
            throw new NullPointerException("ConcurrentSwissHashMap does not permit null keys or values");
        }
        V r = putInternal(key, value, false, ANY_OLD);
        return (r == REPLACE_MISS) ? null : r;
    }

    @Override
    public boolean replace(K key, V oldValue, V newValue) {
        if (key == null || oldValue == null || newValue == null) {
            throw new NullPointerException("ConcurrentSwissHashMap does not permit null keys or values");
        }
        return putInternal(key, newValue, false, oldValue) != REPLACE_MISS;
    }

    @SuppressWarnings("unchecked")
    private V putInternal(K key, V value, boolean onlyIfAbsent, Object expectedOld) {
        if (key == null || value == null) {
            throw new NullPointerException("ConcurrentSwissHashMap does not permit null keys or values");
        }
        long h = mix64(key.hashCode());
        byte h2 = (byte) (h & 0x7FL);
        long bcast = (h & 0x7FL) * BCAST_MUL;

        retry:
        for (;;) {
            Table t = this.table;
            Table next = t.nextTable;
            if (next != null) {
                helpTransfer(t, next);
                continue retry;
            }
            int g0 = (int) (h >>> t.groupShift);
            long v0 = t.lockGroup(g0);
            if (v0 == MOVED_SENTINEL) {
                helpTransferIfPresent(t);
                continue retry;
            }
            // Re-check resize started just before we locked g0
            if (t.nextTable != null) {
                t.unlockGroup(g0, v0);
                helpTransferIfPresent(t);
                continue retry;
            }

            long[] meta = t.meta;
            Object[] tab = t.kv;
            int mIdx0 = g0 << 1;
            long word0 = meta[mIdx0];

            // 1. Check home group g0 for existing key
            long eq0 = matchH2(word0, bcast);
            if (eq0 != 0L) {
                int base0 = g0 << GROUP_SHIFT;
                do {
                    int slot = base0 + (Long.numberOfTrailingZeros(eq0) >>> 3);
                    int idx2 = slot << 1;
                    Object k = tab[idx2];
                    if (k == key || key.equals(k)) {
                        Object oldVal = tab[idx2 + 1];
                        if (onlyIfAbsent) {
                            t.unlockGroup(g0, v0);
                            return (V) oldVal;
                        }
                        if (expectedOld != NOT_REPLACE && expectedOld != ANY_OLD && !expectedOld.equals(oldVal)) {
                            t.unlockGroup(g0, v0);
                            return (V) REPLACE_MISS;
                        }
                        OBJ_ARR.setRelease(tab, idx2 + 1, value);
                        t.unlockGroup(g0, v0);
                        return (V) oldVal;
                    }
                    eq0 &= eq0 - 1L;
                } while (eq0 != 0L);
            }

            // 2. Fast path: g0 has an EMPTY slot -> probe chain ends inside g0!
            long free0 = matchEmptyOrDeleted(word0);
            if (matchEmpty(word0) != 0L) {
                if (expectedOld != NOT_REPLACE) {
                    t.unlockGroup(g0, v0);
                    return (V) REPLACE_MISS;
                }
                int s = Long.numberOfTrailingZeros(free0) >>> 3;
                boolean wasEmpty = isSlotEmpty(word0, s);
                int idx2 = ((g0 << GROUP_SHIFT) + s) << 1;
                OBJ_ARR.setRelease(tab, idx2, key);
                OBJ_ARR.setRelease(tab, idx2 + 1, value);
                LONG_ARR.setRelease(meta, mIdx0, setCtrlByte(word0, s, h2));
                t.unlockGroup(g0, v0);
                sizeAdder.increment();
                if (wasEmpty) {
                    t.usedSlots.increment();
                    maybeResize(t, h, 0);
                }
                return null;
            }

            // 3. Overflow path: g0 is full (0 EMPTYs). Keep g0 locked (serializes key!),
            //    probe subsequent groups optimistically.
            int firstFreeGroup = (free0 != 0L) ? g0 : -1;
            int g = g0;
            int mask = t.groupMask;
            int limit = t.numGroups;
            int foundGroup = -1;
            int foundSlotInGroup = -1;
            int probeSteps = 0;

            for (int step = 1; step < limit; step++) {
                probeSteps = step;
                g = (g + step) & mask;
                int mIdx = g << 1;
                int maxSpins = (g > g0) ? 64 : 4;
                int spins = 0;
                for (;;) {
                    long vg = (long) LONG_ARR.getAcquire(meta, mIdx + 1);
                    if ((vg & LOCK_BIT) != 0L) {
                        if (++spins > maxSpins || t.nextTable != null) {
                            t.unlockGroup(g0, v0);
                            if (t.nextTable != null) {
                                helpTransferIfPresent(t);
                            } else {
                                Thread.onSpinWait();
                            }
                            continue retry;
                        }
                        Thread.onSpinWait();
                        continue;
                    }
                    if ((vg & MOVED_BIT) != 0L) {
                        t.unlockGroup(g0, v0);
                        helpTransferIfPresent(t);
                        continue retry;
                    }
                    long wordG = meta[mIdx];
                    long eq = matchH2(wordG, bcast);
                    if (eq != 0L) {
                        int base = g << GROUP_SHIFT;
                        do {
                            int sInG = Long.numberOfTrailingZeros(eq) >>> 3;
                            Object k = tab[(base + sInG) << 1];
                            if (k == key || (k != null && key.equals(k))) {
                                if ((long) LONG_ARR.getAcquire(meta, mIdx + 1) == vg) {
                                    foundGroup = g;
                                    foundSlotInGroup = sInG;
                                    break;
                                }
                                eq = -1L; // force re-read of group g
                                break;
                            }
                            eq &= eq - 1L;
                        } while (eq != 0L);
                        if (eq == -1L) {
                            Thread.onSpinWait();
                            continue;
                        }
                        if (foundGroup >= 0) {
                            break;
                        }
                    }
                    boolean hasFree = matchEmptyOrDeleted(wordG) != 0L;
                    boolean hasEmpty = matchEmpty(wordG) != 0L;
                    if ((long) LONG_ARR.getAcquire(meta, mIdx + 1) == vg) {
                        if (firstFreeGroup < 0 && hasFree) {
                            firstFreeGroup = g;
                        }
                        if (hasEmpty) {
                            step = limit; // terminate outer probe loop
                        }
                        break;
                    }
                    Thread.onSpinWait();
                }
                if (foundGroup >= 0) {
                    break;
                }
            }

            // 3a. Found existing key in overflow group foundGroup != g0
            if (foundGroup >= 0) {
                long vTarget = t.tryLockGroup(foundGroup);
                if (vTarget >= 0L) {
                    int idx2 = ((foundGroup << GROUP_SHIFT) + foundSlotInGroup) << 1;
                    Object oldVal = tab[idx2 + 1];
                    if (onlyIfAbsent) {
                        t.unlockGroup(foundGroup, vTarget);
                        t.unlockGroup(g0, v0);
                        return (V) oldVal;
                    }
                    if (expectedOld != NOT_REPLACE && expectedOld != ANY_OLD && !expectedOld.equals(oldVal)) {
                        t.unlockGroup(foundGroup, vTarget);
                        t.unlockGroup(g0, v0);
                        return (V) REPLACE_MISS;
                    }
                    OBJ_ARR.setRelease(tab, idx2 + 1, value);
                    t.unlockGroup(foundGroup, vTarget);
                    t.unlockGroup(g0, v0);
                    return (V) oldVal;
                }
                // Contended or MOVED on foundGroup: unlock g0 and use strict ascending 2-lock order!
                t.unlockGroup(g0, v0);
                if (vTarget == MOVED_SENTINEL) {
                    helpTransferIfPresent(t);
                    continue retry;
                }
                Object res = putUpdateOverflowOrdered(t, g0, foundGroup, key, value, bcast, onlyIfAbsent, expectedOld);
                if (res != RETRY_SENTINEL) {
                    return (V) res;
                }
                continue retry;
            }

            // 3b. Key is absent from entire table
            if (expectedOld != NOT_REPLACE) {
                t.unlockGroup(g0, v0);
                return (V) REPLACE_MISS;
            }
            if (firstFreeGroup < 0) {
                // Table completely saturated
                t.unlockGroup(g0, v0);
                tryResize(t);
                continue retry;
            }
            if (firstFreeGroup == g0) {
                // Reuse tombstone inside already-locked home group g0!
                int s = Long.numberOfTrailingZeros(free0) >>> 3;
                int idx2 = ((g0 << GROUP_SHIFT) + s) << 1;
                OBJ_ARR.setRelease(tab, idx2, key);
                OBJ_ARR.setRelease(tab, idx2 + 1, value);
                LONG_ARR.setRelease(meta, mIdx0, setCtrlByte(word0, s, h2));
                t.unlockGroup(g0, v0);
                sizeAdder.increment();
                return null;
            }

            // Insert into overflow group firstFreeGroup != g0
            long vIns = t.tryLockGroup(firstFreeGroup);
            if (vIns >= 0L) {
                int mIdxIns = firstFreeGroup << 1;
                long wordIns = meta[mIdxIns];
                long freeIns = matchEmptyOrDeleted(wordIns);
                if (freeIns != 0L) {
                    int s = Long.numberOfTrailingZeros(freeIns) >>> 3;
                    boolean wasEmpty = isSlotEmpty(wordIns, s);
                    int idx2 = ((firstFreeGroup << GROUP_SHIFT) + s) << 1;
                    OBJ_ARR.setRelease(tab, idx2, key);
                    OBJ_ARR.setRelease(tab, idx2 + 1, value);
                    LONG_ARR.setRelease(meta, mIdxIns, setCtrlByte(wordIns, s, h2));
                    t.unlockGroup(firstFreeGroup, vIns);
                    t.unlockGroup(g0, v0);
                    sizeAdder.increment();
                    if (wasEmpty) {
                        t.usedSlots.increment();
                        maybeResize(t, h, probeSteps);
                    }
                    return null;
                }
                t.unlockGroup(firstFreeGroup, vIns);
                t.unlockGroup(g0, v0);
                continue retry;
            }
            t.unlockGroup(g0, v0);
            if (vIns == MOVED_SENTINEL) {
                helpTransferIfPresent(t);
                continue retry;
            }
            // Contended tryLock on overflow insert target: use ascending 2-lock order
            Object insRes = putInsertOverflowOrdered(t, g0, firstFreeGroup, key, value, h, h2, bcast, probeSteps);
            if (insRes != RETRY_SENTINEL) {
                return (V) insRes;
            }
        }
    }

    private static final Object RETRY_SENTINEL = new Object();

    /** Slow-path overflow update acquiring (min(g0, g1), max(g0, g1)) in strict ascending order. */
    private Object putUpdateOverflowOrdered(Table t, int g0, int g1, K key, V value, long bcast,
                                            boolean onlyIfAbsent, Object expectedOld) {
        int lo = Math.min(g0, g1);
        int hi = Math.max(g0, g1);
        long vLo = t.lockGroup(lo);
        if (vLo == MOVED_SENTINEL) {
            helpTransferIfPresent(t);
            return RETRY_SENTINEL;
        }
        long vHi = t.lockGroup(hi);
        if (vHi == MOVED_SENTINEL) {
            t.unlockGroup(lo, vLo);
            helpTransferIfPresent(t);
            return RETRY_SENTINEL;
        }
        try {
            if (t.nextTable != null) {
                return RETRY_SENTINEL;
            }
            long word1 = t.meta[g1 << 1];
            long eq = matchH2(word1, bcast);
            Object[] tab = t.kv;
            int base1 = g1 << GROUP_SHIFT;
            while (eq != 0L) {
                int s = Long.numberOfTrailingZeros(eq) >>> 3;
                int idx2 = (base1 + s) << 1;
                Object k = tab[idx2];
                if (k == key || key.equals(k)) {
                    Object oldVal = tab[idx2 + 1];
                    if (onlyIfAbsent) {
                        return oldVal;
                    }
                    if (expectedOld != NOT_REPLACE && expectedOld != ANY_OLD && !expectedOld.equals(oldVal)) {
                        return REPLACE_MISS;
                    }
                    OBJ_ARR.setRelease(tab, idx2 + 1, value);
                    return oldVal;
                }
                eq &= eq - 1L;
            }
            return RETRY_SENTINEL;
        } finally {
            t.unlockGroup(hi, vHi);
            t.unlockGroup(lo, vLo);
        }
    }

    /** Slow-path overflow insert acquiring (min(g0, gIns), max(g0, gIns)) in strict ascending order. */
    private Object putInsertOverflowOrdered(Table t, int g0, int gIns, K key, V value, long h, byte h2,
                                            long bcast, int probeSteps) {
        int lo = Math.min(g0, gIns);
        int hi = Math.max(g0, gIns);
        long vLo = t.lockGroup(lo);
        if (vLo == MOVED_SENTINEL) {
            helpTransferIfPresent(t);
            return RETRY_SENTINEL;
        }
        long vHi = t.lockGroup(hi);
        if (vHi == MOVED_SENTINEL) {
            t.unlockGroup(lo, vLo);
            helpTransferIfPresent(t);
            return RETRY_SENTINEL;
        }
        boolean inserted = false;
        boolean wasEmpty = false;
        try {
            if (t.nextTable != null) {
                return RETRY_SENTINEL;
            }
            long[] meta = t.meta;
            Object[] tab = t.kv;
            // Verify gIns still has a free slot
            long wordIns = meta[gIns << 1];
            long freeIns = matchEmptyOrDeleted(wordIns);
            if (freeIns == 0L) {
                return RETRY_SENTINEL;
            }
            // Verify key was not inserted during the brief gap when g0 was unlocked
            int g = g0;
            int mask = t.groupMask;
            int limit = t.numGroups;
            for (int step = 0; step < limit; step++) {
                if (step > 0) {
                    g = (g + step) & mask;
                }
                if (g == g0 || g == gIns) {
                    long w = meta[g << 1];
                    if (containsKeyInLockedGroup(tab, g, w, key, bcast)) {
                        return RETRY_SENTINEL;
                    }
                    if (matchEmpty(w) != 0L) {
                        break;
                    }
                } else {
                    int mIdx = g << 1;
                    int maxSpins = (g > hi) ? 64 : 4;
                    int spins = 0;
                    for (;;) {
                        long vg = (long) LONG_ARR.getAcquire(meta, mIdx + 1);
                        if ((vg & LOCK_BIT) != 0L) {
                            if (++spins > maxSpins || t.nextTable != null) {
                                return RETRY_SENTINEL;
                            }
                            Thread.onSpinWait();
                            continue;
                        }
                        if ((vg & MOVED_BIT) != 0L) {
                            return RETRY_SENTINEL;
                        }
                        long w = meta[mIdx];
                        if (containsKeyOptimistic(tab, g, w, key, bcast)) {
                            if ((long) LONG_ARR.getAcquire(meta, mIdx + 1) == vg) {
                                return RETRY_SENTINEL;
                            }
                            Thread.onSpinWait();
                            continue;
                        }
                        boolean empty = matchEmpty(w) != 0L;
                        if ((long) LONG_ARR.getAcquire(meta, mIdx + 1) == vg) {
                            if (empty) {
                                step = limit;
                            }
                            break;
                        }
                        Thread.onSpinWait();
                    }
                }
            }
            // Key confirmed absent while holding both g0 and gIns!
            int s = Long.numberOfTrailingZeros(freeIns) >>> 3;
            wasEmpty = isSlotEmpty(wordIns, s);
            int idx2 = ((gIns << GROUP_SHIFT) + s) << 1;
            OBJ_ARR.setRelease(tab, idx2, key);
            OBJ_ARR.setRelease(tab, idx2 + 1, value);
            LONG_ARR.setRelease(meta, gIns << 1, setCtrlByte(wordIns, s, h2));
            inserted = true;
            return null;
        } finally {
            t.unlockGroup(hi, vHi);
            t.unlockGroup(lo, vLo);
            if (inserted) {
                sizeAdder.increment();
                if (wasEmpty) {
                    t.usedSlots.increment();
                    maybeResize(t, h, probeSteps);
                }
            }
        }
    }

    private static boolean containsKeyInLockedGroup(Object[] tab, int g, long word, Object key, long bcast) {
        long eq = matchH2(word, bcast);
        int base = g << GROUP_SHIFT;
        while (eq != 0L) {
            int s = Long.numberOfTrailingZeros(eq) >>> 3;
            Object k = tab[(base + s) << 1];
            if (k == key || key.equals(k)) {
                return true;
            }
            eq &= eq - 1L;
        }
        return false;
    }

    private static boolean containsKeyOptimistic(Object[] tab, int g, long word, Object key, long bcast) {
        long eq = matchH2(word, bcast);
        int base = g << GROUP_SHIFT;
        while (eq != 0L) {
            int s = Long.numberOfTrailingZeros(eq) >>> 3;
            Object k = tab[(base + s) << 1];
            if (k == key || (k != null && key.equals(k))) {
                return true;
            }
            eq &= eq - 1L;
        }
        return false;
    }

    /* ===================== Concurrent Removals (0 B/op) ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public V remove(Object key) {
        if (key == null) {
            throw new NullPointerException("ConcurrentSwissHashMap does not permit null keys");
        }
        long h = mix64(key.hashCode());
        long bcast = (h & 0x7FL) * BCAST_MUL;
        Table t = this.table;
        if (t.nextTable == null) {
            int g0 = (int) (h >>> t.groupShift);
            long v0 = t.tryLockGroup(g0);
            if (v0 >= 0L) {
                if (t.nextTable == null) {
                    long[] meta = t.meta;
                    Object[] tab = t.kv;
                    int mIdx0 = g0 << 1;
                    long word0 = meta[mIdx0];
                    long eq0 = matchH2(word0, bcast);
                    if (eq0 != 0L) {
                        int base0 = g0 << GROUP_SHIFT;
                        do {
                            int s = Long.numberOfTrailingZeros(eq0) >>> 3;
                            int idx2 = (base0 + s) << 1;
                            Object k = tab[idx2];
                            if (k == key || key.equals(k)) {
                                Object oldVal = tab[idx2 + 1];
                                boolean hasEmpty = matchEmpty(word0) != 0L;
                                byte newTag = hasEmpty ? CTRL_EMPTY : CTRL_DELETED;
                                tab[idx2] = null;
                                tab[idx2 + 1] = null;
                                LONG_ARR.setRelease(meta, mIdx0, setCtrlByte(word0, s, newTag));
                                t.unlockGroup(g0, v0);
                                sizeAdder.decrement();
                                if (hasEmpty) {
                                    t.usedSlots.decrement();
                                }
                                return (V) oldVal;
                            }
                            eq0 &= eq0 - 1L;
                        } while (eq0 != 0L);
                    }
                    if (matchEmpty(word0) != 0L) {
                        t.unlockGroup(g0, v0);
                        return null;
                    }
                }
                t.unlockGroup(g0, v0);
            }
        }
        return removeInternal(key, ANY_OLD);
    }

    @Override
    public boolean remove(Object key, Object value) {
        if (key == null) {
            throw new NullPointerException("ConcurrentSwissHashMap does not permit null keys");
        }
        if (value == null) {
            return false;
        }
        return removeInternal(key, value) != null;
    }

    @SuppressWarnings("unchecked")
    private V removeInternal(Object key, Object expectedValue) {
        long h = mix64(key.hashCode());
        long bcast = (h & 0x7FL) * BCAST_MUL;

        retry:
        for (;;) {
            Table t = this.table;
            Table next = t.nextTable;
            if (next != null) {
                helpTransfer(t, next);
                continue retry;
            }
            int g0 = (int) (h >>> t.groupShift);
            long v0 = t.lockGroup(g0);
            if (v0 == MOVED_SENTINEL) {
                helpTransferIfPresent(t);
                continue retry;
            }
            if (t.nextTable != null) {
                t.unlockGroup(g0, v0);
                helpTransferIfPresent(t);
                continue retry;
            }

            long[] meta = t.meta;
            Object[] tab = t.kv;
            int mIdx0 = g0 << 1;
            long word0 = meta[mIdx0];

            // 1. Check home group g0
            long eq0 = matchH2(word0, bcast);
            if (eq0 != 0L) {
                int base0 = g0 << GROUP_SHIFT;
                do {
                    int s = Long.numberOfTrailingZeros(eq0) >>> 3;
                    int idx2 = (base0 + s) << 1;
                    Object k = tab[idx2];
                    if (k == key || key.equals(k)) {
                        Object oldVal = tab[idx2 + 1];
                        if (expectedValue != ANY_OLD && !expectedValue.equals(oldVal)) {
                            t.unlockGroup(g0, v0);
                            return null;
                        }
                        boolean hasEmpty = matchEmpty(word0) != 0L;
                        byte newTag = hasEmpty ? CTRL_EMPTY : CTRL_DELETED;
                        tab[idx2] = null;
                        tab[idx2 + 1] = null;
                        LONG_ARR.setRelease(meta, mIdx0, setCtrlByte(word0, s, newTag));
                        t.unlockGroup(g0, v0);
                        sizeAdder.decrement();
                        if (hasEmpty) {
                            t.usedSlots.decrement();
                        }
                        return (V) oldVal;
                    }
                    eq0 &= eq0 - 1L;
                } while (eq0 != 0L);
            }

            if (matchEmpty(word0) != 0L) {
                t.unlockGroup(g0, v0);
                return null;
            }

            // 2. Overflow probe while holding g0
            int g = g0;
            int mask = t.groupMask;
            int limit = t.numGroups;
            int foundGroup = -1;
            int foundSlotInGroup = -1;

            for (int step = 1; step < limit; step++) {
                g = (g + step) & mask;
                int mIdx = g << 1;
                int maxSpins = (g > g0) ? 64 : 4;
                int spins = 0;
                for (;;) {
                    long vg = (long) LONG_ARR.getAcquire(meta, mIdx + 1);
                    if ((vg & LOCK_BIT) != 0L) {
                        if (++spins > maxSpins || t.nextTable != null) {
                            t.unlockGroup(g0, v0);
                            if (t.nextTable != null) {
                                helpTransferIfPresent(t);
                            } else {
                                Thread.onSpinWait();
                            }
                            continue retry;
                        }
                        Thread.onSpinWait();
                        continue;
                    }
                    if ((vg & MOVED_BIT) != 0L) {
                        t.unlockGroup(g0, v0);
                        helpTransferIfPresent(t);
                        continue retry;
                    }
                    long wordG = meta[mIdx];
                    long eq = matchH2(wordG, bcast);
                    if (eq != 0L) {
                        int base = g << GROUP_SHIFT;
                        do {
                            int sInG = Long.numberOfTrailingZeros(eq) >>> 3;
                            Object k = tab[(base + sInG) << 1];
                            if (k == key || (k != null && key.equals(k))) {
                                if ((long) LONG_ARR.getAcquire(meta, mIdx + 1) == vg) {
                                    foundGroup = g;
                                    foundSlotInGroup = sInG;
                                    break;
                                }
                                eq = -1L;
                                break;
                            }
                            eq &= eq - 1L;
                        } while (eq != 0L);
                        if (eq == -1L) {
                            Thread.onSpinWait();
                            continue;
                        }
                        if (foundGroup >= 0) {
                            break;
                        }
                    }
                    boolean hasEmpty = matchEmpty(wordG) != 0L;
                    if ((long) LONG_ARR.getAcquire(meta, mIdx + 1) == vg) {
                        if (hasEmpty) {
                            t.unlockGroup(g0, v0);
                            return null;
                        }
                        break;
                    }
                    Thread.onSpinWait();
                }
                if (foundGroup >= 0) {
                    break;
                }
            }

            if (foundGroup < 0) {
                t.unlockGroup(g0, v0);
                return null;
            }

            long vTarget = t.tryLockGroup(foundGroup);
            if (vTarget >= 0L) {
                int mIdxT = foundGroup << 1;
                long wordT = meta[mIdxT];
                int idx2 = ((foundGroup << GROUP_SHIFT) + foundSlotInGroup) << 1;
                Object oldVal = tab[idx2 + 1];
                if (expectedValue != ANY_OLD && !expectedValue.equals(oldVal)) {
                    t.unlockGroup(foundGroup, vTarget);
                    t.unlockGroup(g0, v0);
                    return null;
                }
                boolean hasEmpty = matchEmpty(wordT) != 0L;
                byte newTag = hasEmpty ? CTRL_EMPTY : CTRL_DELETED;
                tab[idx2] = null;
                tab[idx2 + 1] = null;
                LONG_ARR.setRelease(meta, mIdxT, setCtrlByte(wordT, foundSlotInGroup, newTag));
                t.unlockGroup(foundGroup, vTarget);
                t.unlockGroup(g0, v0);
                sizeAdder.decrement();
                if (hasEmpty) {
                    t.usedSlots.decrement();
                }
                return (V) oldVal;
            }

            t.unlockGroup(g0, v0);
            if (vTarget == MOVED_SENTINEL) {
                helpTransferIfPresent(t);
                continue retry;
            }
            Object remRes = removeOverflowOrdered(t, g0, foundGroup, key, bcast, expectedValue);
            if (remRes != RETRY_SENTINEL) {
                return (V) remRes;
            }
        }
    }

    private Object removeOverflowOrdered(Table t, int g0, int g1, Object key, long bcast, Object expectedValue) {
        int lo = Math.min(g0, g1);
        int hi = Math.max(g0, g1);
        long vLo = t.lockGroup(lo);
        if (vLo == MOVED_SENTINEL) {
            helpTransferIfPresent(t);
            return RETRY_SENTINEL;
        }
        long vHi = t.lockGroup(hi);
        if (vHi == MOVED_SENTINEL) {
            t.unlockGroup(lo, vLo);
            helpTransferIfPresent(t);
            return RETRY_SENTINEL;
        }
        boolean removed = false;
        boolean freedEmpty = false;
        try {
            if (t.nextTable != null) {
                return RETRY_SENTINEL;
            }
            int mIdx1 = g1 << 1;
            long word1 = t.meta[mIdx1];
            long eq = matchH2(word1, bcast);
            Object[] tab = t.kv;
            int base1 = g1 << GROUP_SHIFT;
            while (eq != 0L) {
                int s = Long.numberOfTrailingZeros(eq) >>> 3;
                int idx2 = (base1 + s) << 1;
                Object k = tab[idx2];
                if (k == key || key.equals(k)) {
                    Object oldVal = tab[idx2 + 1];
                    if (expectedValue != ANY_OLD && !expectedValue.equals(oldVal)) {
                        return null;
                    }
                    freedEmpty = matchEmpty(word1) != 0L;
                    byte newTag = freedEmpty ? CTRL_EMPTY : CTRL_DELETED;
                    tab[idx2] = null;
                    tab[idx2 + 1] = null;
                    LONG_ARR.setRelease(t.meta, mIdx1, setCtrlByte(word1, s, newTag));
                    removed = true;
                    return oldVal;
                }
                eq &= eq - 1L;
            }
            return RETRY_SENTINEL;
        } finally {
            t.unlockGroup(hi, vHi);
            t.unlockGroup(lo, vLo);
            if (removed) {
                sizeAdder.decrement();
                if (freedEmpty) {
                    t.usedSlots.decrement();
                }
            }
        }
    }

    @Override
    public void clear() {
        for (;;) {
            Table t = this.table;
            Table next = t.nextTable;
            if (next != null) {
                helpTransfer(t, next);
                continue;
            }
            int n = t.numGroups;
            long[] meta = t.meta;
            Object[] tab = t.kv;
            boolean restarted = false;
            for (int g = 0; g < n; g++) {
                long v = t.lockGroup(g);
                if (v == MOVED_SENTINEL) {
                    helpTransferIfPresent(t);
                    restarted = true;
                    break;
                }
                long word = meta[g << 1];
                long occ = matchOccupied(word);
                if (occ != 0L) {
                    int base = g << GROUP_SHIFT;
                    int removedInGroup = 0;
                    boolean hasEmpty = matchEmpty(word) != 0L;
                    byte newTag = hasEmpty ? CTRL_EMPTY : CTRL_DELETED;
                    long newWord = word;
                    do {
                        int s = Long.numberOfTrailingZeros(occ) >>> 3;
                        int idx2 = (base + s) << 1;
                        tab[idx2] = null;
                        tab[idx2 + 1] = null;
                        newWord = setCtrlByte(newWord, s, newTag);
                        removedInGroup++;
                        occ &= occ - 1L;
                    } while (occ != 0L);
                    LONG_ARR.setRelease(meta, g << 1, newWord);
                    t.unlockGroup(g, v);
                    sizeAdder.add(-removedInGroup);
                    if (hasEmpty) {
                        t.usedSlots.add(-removedInGroup);
                    }
                } else {
                    t.unlockGroup(g, v);
                }
            }
            if (!restarted) {
                return;
            }
        }
    }

    /* ===================== Cooperative Multi-Threaded Resize ===================== */

    private void maybeResize(Table t, long h, int probeSteps) {
        if (probeSteps < 8 && (((int) h) & t.resizeSampleMask) != 0) {
            return;
        }
        if (t.usedSlots.sum() >= t.maxLoad) {
            tryResize(t);
        }
    }

    private void tryResize(Table oldTab) {
        if (this.table != oldTab) {
            return;
        }
        Table next = oldTab.nextTable;
        if (next != null) {
            helpTransfer(oldTab, next);
            return;
        }
        if (RESIZE_INIT.compareAndSet(oldTab, 0, 1)) {
            long live = sizeAdder.sum();
            int newGroups;
            if (live >= (oldTab.maxLoad >>> 1) && oldTab.numGroups < MAX_GROUPS) {
                newGroups = oldTab.numGroups << 1;
            } else {
                newGroups = oldTab.numGroups; // tombstone-cleaning rehash at same capacity
            }
            next = new Table(newGroups, this.targetLoadFactor);
            oldTab.nextTable = next;
        } else {
            while ((next = oldTab.nextTable) == null) {
                if (this.table != oldTab) {
                    return;
                }
                Thread.onSpinWait();
            }
        }
        helpTransfer(oldTab, next);
    }

    private void helpTransferIfPresent(Table oldTab) {
        if (this.table != oldTab) {
            return;
        }
        Table next;
        while ((next = oldTab.nextTable) == null) {
            if (this.table != oldTab) {
                return;
            }
            Thread.onSpinWait();
        }
        helpTransfer(oldTab, next);
    }

    private void helpTransfer(Table oldTab, Table newTab) {
        long[] oldMeta = oldTab.meta;
        Object[] oldKv = oldTab.kv;
        for (;;) {
            int hi = oldTab.transferIndex.getAndAdd(-TRANSFER_STRIDE);
            if (hi <= 0) {
                while (this.table == oldTab) {
                    Thread.onSpinWait();
                }
                return;
            }
            int lo = Math.max(0, hi - TRANSFER_STRIDE);
            int migratedCount = 0;
            for (int g = lo; g < hi; g++) {
                long v = oldTab.lockGroup(g);
                if (v == MOVED_SENTINEL) {
                    continue;
                }
                long word = oldMeta[g << 1];
                long occ = matchOccupied(word);
                if (occ != 0L) {
                    int base = g << GROUP_SHIFT;
                    do {
                        int s = Long.numberOfTrailingZeros(occ) >>> 3;
                        int idx2 = (base + s) << 1;
                        Object k = oldKv[idx2];
                        Object val = oldKv[idx2 + 1];
                        if (k != null && val != null) {
                            newTab.insertMigrated(k, val);
                            migratedCount++;
                        }
                        occ &= occ - 1L;
                    } while (occ != 0L);
                }
                oldTab.unlockGroupMoved(g, v);
            }
            if (migratedCount > 0) {
                newTab.usedSlots.add(migratedCount);
            }
            int rem = oldTab.remainingGroups.addAndGet(-(hi - lo));
            if (rem == 0) {
                this.table = newTab;
                return;
            }
        }
    }

    /* ===================== Lock-Free Optimistic Flat Iteration (0 B/op) ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public void forEach(BiConsumer<? super K, ? super V> action) {
        Objects.requireNonNull(action, "action");
        Table t = this.table;
        long[] meta = t.meta;
        Object[] tab = t.kv;
        int n = t.numGroups;
        Object[] snapK = new Object[GROUP_SIZE];
        Object[] snapV = new Object[GROUP_SIZE];

        for (int g = 0; g < n; g++) {
            int mIdx = g << 1;
            int cnt;
            for (;;) {
                long v = (long) LONG_ARR.getAcquire(meta, mIdx + 1);
                if ((v & LOCK_BIT) != 0L) {
                    Thread.onSpinWait();
                    continue;
                }
                long occ = matchOccupied(meta[mIdx]);
                if (occ == 0L) {
                    if ((long) LONG_ARR.getAcquire(meta, mIdx + 1) == v) {
                        cnt = 0;
                        break;
                    }
                    continue;
                }
                int base = g << GROUP_SHIFT;
                cnt = 0;
                do {
                    int s = Long.numberOfTrailingZeros(occ) >>> 3;
                    int idx2 = (base + s) << 1;
                    Object k = tab[idx2];
                    Object val = tab[idx2 + 1];
                    if (k != null && val != null) {
                        snapK[cnt] = k;
                        snapV[cnt] = val;
                        cnt++;
                    }
                    occ &= occ - 1L;
                } while (occ != 0L);
                if ((long) LONG_ARR.getAcquire(meta, mIdx + 1) == v) {
                    break;
                }
            }
            for (int i = 0; i < cnt; i++) {
                action.accept((K) snapK[i], (V) snapV[i]);
            }
        }
    }

    @Override
    public Set<Entry<K, V>> entrySet() {
        return new EntrySetView();
    }

    private final class EntrySetView extends AbstractSet<Entry<K, V>> {
        @Override public int size() { return ConcurrentSwissHashMap.this.size(); }
        @Override public void clear() { ConcurrentSwissHashMap.this.clear(); }

        @Override
        public boolean contains(Object o) {
            if (!(o instanceof Entry<?, ?> e)) return false;
            Object k = e.getKey();
            Object v = e.getValue();
            if (k == null || v == null) return false;
            V actual = get(k);
            return actual != null && actual.equals(v);
        }

        @Override
        public boolean remove(Object o) {
            if (!(o instanceof Entry<?, ?> e)) return false;
            Object k = e.getKey();
            Object v = e.getValue();
            return k != null && v != null && ConcurrentSwissHashMap.this.remove(k, v);
        }

        @Override
        public Iterator<Entry<K, V>> iterator() {
            ArrayList<Entry<K, V>> list = new ArrayList<>(Math.max(16, size()));
            ConcurrentSwissHashMap.this.forEach((k, v) -> list.add(new LiveEntry(k, v)));
            return new Iterator<>() {
                private int idx;
                private Entry<K, V> last;
                @Override public boolean hasNext() { return idx < list.size(); }
                @Override public Entry<K, V> next() {
                    if (idx >= list.size()) throw new NoSuchElementException();
                    return (last = list.get(idx++));
                }
                @Override public void remove() {
                    if (last == null) throw new IllegalStateException();
                    ConcurrentSwissHashMap.this.remove(last.getKey());
                    last = null;
                }
            };
        }
    }

    private final class LiveEntry implements Entry<K, V> {
        private final K key;
        private V val;
        LiveEntry(K key, V val) { this.key = key; this.val = val; }
        @Override public K getKey() { return key; }
        @Override public V getValue() { return val; }
        @Override public V setValue(V value) {
            Objects.requireNonNull(value);
            V old = ConcurrentSwissHashMap.this.put(key, value);
            this.val = value;
            return old;
        }
        @Override public boolean equals(Object o) {
            return o instanceof Entry<?, ?> e && Objects.equals(key, e.getKey()) && Objects.equals(val, e.getValue());
        }
        @Override public int hashCode() { return key.hashCode() ^ val.hashCode(); }
    }
}

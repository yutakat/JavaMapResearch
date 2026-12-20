package io.github.maps.impl.openaddr;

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
 * **SwissTable** ({@code absl::flat_hash_map}) implementation of {@link java.util.Map} following
 * Kulukundis (CppCon 2017), backed by the machine-checked Lean 4 proofs in
 * {@code formal/openaddr/OpenAddr/Swiss.lean}.
 *
 * <p>Core design properties:
 * <ul>
 *   <li>**Single-level power-of-2 8-slot SWAR groups** ({@code GROUP_SIZE = 8}): 8 contiguous
 *       1-byte control tags are loaded in a single aligned 64-bit {@link VarHandle} read with
 *       zero auxiliary level/metadata arrays (only 3 heap objects total: map, {@code kv[]},
 *       {@code ctrl[]}). Benchmarks show 8-slot SWAR outperforms 16-slot {@code 2x64-bit} SWAR
 *       across every scale (1k..1M) on JVM because it cuts 7-bit H2 false-positive boxed-key
 *       DRAM chases in half and keeps {@link #get} compact for C2 inlining.</li>
 *   <li>**7-bit H2 tags + MSB sentinels** ({@code swiss_h2_disjoint_sentinels}): occupied slots
 *       store {@code 0x00..0x7F} (MSB = 0), {@code CTRL_EMPTY = 0x80} ({@code -128}), and
 *       {@code CTRL_DELETED = 0xFE} ({@code -2}). This enables 1-op {@code matchEmptyOrDeleted}
 *       ({@code word & 0x8080...L}), 3-op borrow-free {@code matchEmpty}
 *       ({@code word & ~(word << 1) & 0x8080...L}), and 2-op {@code matchOccupied}
 *       ({@code ~word & 0x8080...L}).</li>
 *   <li>**Group-aligned triangular probing** ({@code g = (g + step) & groupMask; step++}),
 *       proven bijective on every power-of-2 group count ({@code triangular_injective}).</li>
 *   <li>**Abseil smart deletion** ({@code swiss_smartDelete_preserves_wf}): writes
 *       {@code CTRL_EMPTY} directly (and decrements {@code occupiedAndDeleted}) whenever the
 *       target group already contains an {@code EMPTY} slot, avoiding tombstone accumulation.</li>
 *   <li>**C2-inlinable Probe-0 fast path**: {@link #get} unrolls Probe 0 inline (1 hash multiply,
 *       1 64-bit {@code ctrl} load, immediate {@code matchEmpty} early-exit) and delegates rare
 *       {@code step >= 1} probes to {@link #getSlow}.</li>
 * </ul>
 */
public final class SwissHashMap<K, V> extends AbstractMap<K, V> {

    private static final int GROUP_SIZE = 8;
    private static final int GROUP_SHIFT = 3;
    private static final int MIN_GROUPS = 2; // exp >= 1, so groupShift = 64 - exp in [38, 63]
    private static final int MAX_GROUPS = 1 << 26; // max cap = 2^29 slots, kv.length = 2^30

    /** Control byte for a never-occupied (or smart-cleared) empty slot: {@code 0x80 = -128}. */
    private static final byte CTRL_EMPTY = (byte) 0x80;
    /** Control byte for a tombstone in a full group: {@code 0xFE = -2}. */
    private static final byte CTRL_DELETED = (byte) 0xFE;

    private static final long MSB_MASK = 0x8080_8080_8080_8080L;
    private static final long LO7_MASK = 0x7F7F_7F7F_7F7F_7F7FL;
    private static final long BCAST_MUL = 0x0101_0101_0101_0101L;

    /** Standard Abseil SwissTable maximum load factor: {@code 7 / 8 = 0.875}. */
    public static final double DEFAULT_TARGET_LOAD = 0.875;

    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private final double targetLoadFactor;

    /** Flat interleaved key/value storage: kv[2*s] = key, kv[2*s+1] = val. */
    private Object[] kv;
    /** 1-byte SWAR control tags per slot (0x00..0x7F=H2, 0x80=EMPTY, 0xFE=DELETED). */
    private byte[] ctrl;
    /** {@code 64 - log2(numGroups)}, in {@code [38, 63]} for shift-only Fibonacci H1 indexing. */
    private int groupShift;
    /** {@code numGroups - 1} (exact power of 2 minus 1). */
    private int groupMask;
    /** Total slot count ({@code numGroups << 3}). */
    private int capacity;
    /** Maximum {@code occupiedAndDeleted} before rehash/growth ({@code < capacity}). */
    private int maxLoad;
    /** Live key-value entry count. */
    private int size;
    /** Live entries plus {@code CTRL_DELETED} tombstones ({@code capacity - emptyCount}). */
    private int occupiedAndDeleted;

    public SwissHashMap() {
        this(0, DEFAULT_TARGET_LOAD);
    }

    public SwissHashMap(int expectedSize) {
        this(expectedSize, DEFAULT_TARGET_LOAD);
    }

    /**
     * Creates a {@code SwissHashMap} with a custom {@code targetLoadFactor} in {@code [0.25, 0.90]}.
     */
    public SwissHashMap(int expectedSize, double targetLoadFactor) {
        if (!Double.isFinite(targetLoadFactor) || targetLoadFactor < 0.25 || targetLoadFactor > 0.90) {
            throw new IllegalArgumentException(
                    "targetLoadFactor must be in [0.25, 0.90], got " + targetLoadFactor);
        }
        this.targetLoadFactor = targetLoadFactor;
        initLayout(groupsForExpectedSize(expectedSize, targetLoadFactor));
    }

    public static <K, V> SwissHashMap<K, V> fromArrays(K[] keys, V[] values) {
        return fromArrays(keys, values, DEFAULT_TARGET_LOAD);
    }

    public static <K, V> SwissHashMap<K, V> fromArrays(K[] keys, V[] values, double targetLoadFactor) {
        if (keys.length != values.length) {
            throw new IllegalArgumentException("keys and values length mismatch");
        }
        SwissHashMap<K, V> map = new SwissHashMap<>(keys.length, targetLoadFactor);
        for (int i = 0; i < keys.length; i++) {
            map.put(keys[i], values[i]);
        }
        return map;
    }

    public static <K, V> SwissHashMap<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
        return fromEntryArray(entries, DEFAULT_TARGET_LOAD);
    }

    public static <K, V> SwissHashMap<K, V> fromEntryArray(Map.Entry<K, V>[] entries, double targetLoadFactor) {
        SwissHashMap<K, V> map = new SwissHashMap<>(entries.length, targetLoadFactor);
        for (Map.Entry<K, V> e : entries) {
            map.put(e.getKey(), e.getValue());
        }
        return map;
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
        if (v <= MIN_GROUPS) {
            return MIN_GROUPS;
        }
        if (v >= MAX_GROUPS) {
            return MAX_GROUPS;
        }
        int n = (int) (v - 1L);
        return Integer.highestOneBit(n) << 1;
    }

    private static int maxLoadFor(int cap, double loadFactor) {
        int m = (int) (cap * loadFactor);
        return Math.min(cap - 1, Math.max(1, m));
    }

    private void initLayout(int numGroups) {
        int exp = Integer.numberOfTrailingZeros(numGroups);
        int cap = numGroups << GROUP_SHIFT;
        this.groupShift = 64 - exp;
        this.groupMask = numGroups - 1;
        this.capacity = cap;
        this.maxLoad = maxLoadFor(cap, this.targetLoadFactor);
        this.kv = new Object[cap << 1];
        byte[] ct = new byte[cap];
        Arrays.fill(ct, CTRL_EMPTY);
        this.ctrl = ct;
        this.size = 0;
        this.occupiedAndDeleted = 0;
    }

    /**
     * Fast 1-multiply 64-bit Fibonacci mixer: top {@code exp} bits select the initial group
     * ({@code h >>> groupShift}) and low 7 bits ({@code h & 0x7FL}) give an independent H2 tag.
     */
    private static long mix64(int hashCode) {
        long z = (hashCode ^ (hashCode >>> 16)) * 0x9E3779B97F4A7C15L;
        return z ^ (z >>> 29);
    }

    @Override
    public int size() {
        return size;
    }

    @Override
    public boolean isEmpty() {
        return size == 0;
    }

    public int capacity() {
        return capacity;
    }

    public int numGroups() {
        return groupMask + 1;
    }

    public double targetLoadFactor() {
        return targetLoadFactor;
    }

    public int deletedCount() {
        return occupiedAndDeleted - size;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V get(Object key) {
        if (size == 0 || key == null) {
            return null;
        }
        long h = mix64(key.hashCode());
        int g = (int) (h >>> this.groupShift);
        long bcast = (h & 0x7FL) * BCAST_MUL;

        // C2-inlinable Probe-0 fast path (1 aligned 64-bit ctrl load, zero extra arrays)
        byte[] ct = this.ctrl;
        int base = g << GROUP_SHIFT;
        long word = (long) LONG_LE.get(ct, base);
        long x = word ^ bcast;
        long eq = ~(((x & LO7_MASK) + LO7_MASK) | x) & MSB_MASK;
        if (eq != 0L) {
            Object[] tab = this.kv;
            do {
                int slot = base + (Long.numberOfTrailingZeros(eq) >>> 3);
                Object k = tab[slot << 1];
                if (k == key || key.equals(k)) {
                    return (V) tab[(slot << 1) | 1];
                }
                eq &= eq - 1L;
            } while (eq != 0L);
        }
        // 3-op borrow-free matchEmpty (verified by swiss_matchEmpty_spec)
        if ((word & ~(word << 1) & MSB_MASK) != 0L) {
            return null;
        }
        return getSlow(key, g, bcast);
    }

    @SuppressWarnings("unchecked")
    private V getSlow(Object key, int g, long bcast) {
        byte[] ct = this.ctrl;
        Object[] tab = this.kv;
        int mask = this.groupMask;
        int limit = mask + 1;

        for (int step = 1; step < limit; step++) {
            g = (g + step) & mask;
            int base = g << GROUP_SHIFT;
            long word = (long) LONG_LE.get(ct, base);
            long x = word ^ bcast;
            long eq = ~(((x & LO7_MASK) + LO7_MASK) | x) & MSB_MASK;
            if (eq != 0L) {
                do {
                    int slot = base + (Long.numberOfTrailingZeros(eq) >>> 3);
                    Object k = tab[slot << 1];
                    if (k == key || key.equals(k)) {
                        return (V) tab[(slot << 1) | 1];
                    }
                    eq &= eq - 1L;
                } while (eq != 0L);
            }
            if ((word & ~(word << 1) & MSB_MASK) != 0L) {
                return null;
            }
        }
        return null;
    }

    @Override
    public boolean containsKey(Object key) {
        if (size == 0 || key == null) {
            return false;
        }
        return findSlot(key, mix64(key.hashCode())) >= 0;
    }

    private int findSlot(Object key, long h) {
        byte[] ct = this.ctrl;
        Object[] tab = this.kv;
        int mask = this.groupMask;
        int limit = mask + 1;
        int g = (int) (h >>> this.groupShift);
        long bcast = (h & 0x7FL) * BCAST_MUL;

        for (int step = 1; step <= limit; step++) {
            int base = g << GROUP_SHIFT;
            long word = (long) LONG_LE.get(ct, base);
            long x = word ^ bcast;
            long eq = ~(((x & LO7_MASK) + LO7_MASK) | x) & MSB_MASK;
            if (eq != 0L) {
                do {
                    int slot = base + (Long.numberOfTrailingZeros(eq) >>> 3);
                    Object k = tab[slot << 1];
                    if (k == key || key.equals(k)) {
                        return slot;
                    }
                    eq &= eq - 1L;
                } while (eq != 0L);
            }
            if ((word & ~(word << 1) & MSB_MASK) != 0L) {
                return -1;
            }
            g = (g + step) & mask;
        }
        return -1;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V put(K key, V value) {
        Objects.requireNonNull(key, "SwissHashMap does not support null keys");
        long h = mix64(key.hashCode());
        byte h2 = (byte) (h & 0x7FL);
        long bcast = (h2 & 0xFFL) * BCAST_MUL;

        byte[] ct = this.ctrl;
        Object[] tab = this.kv;
        int mask = this.groupMask;
        int limit = mask + 1;
        int g = (int) (h >>> this.groupShift);
        int firstAvail = -1;

        for (int step = 1; step <= limit; step++) {
            int base = g << GROUP_SHIFT;
            long word = (long) LONG_LE.get(ct, base);
            long x = word ^ bcast;
            long eq = ~(((x & LO7_MASK) + LO7_MASK) | x) & MSB_MASK;
            if (eq != 0L) {
                do {
                    int slot = base + (Long.numberOfTrailingZeros(eq) >>> 3);
                    Object k = tab[slot << 1];
                    if (k == key || key.equals(k)) {
                        int vi = (slot << 1) | 1;
                        V old = (V) tab[vi];
                        tab[vi] = value;
                        return old;
                    }
                    eq &= eq - 1L;
                } while (eq != 0L);
            }
            if (firstAvail < 0) {
                // 1-op matchEmptyOrDeleted (verified by swiss_matchEmptyOrDeleted_spec)
                long avail = word & MSB_MASK;
                if (avail != 0L) {
                    firstAvail = base + (Long.numberOfTrailingZeros(avail) >>> 3);
                }
            }
            if ((word & ~(word << 1) & MSB_MASK) != 0L) {
                break;
            }
            g = (g + step) & mask;
        }

        // Reuse an existing DELETED slot without consuming growthLeft (occupiedAndDeleted unchanged)
        if (firstAvail >= 0 && ct[firstAvail] == CTRL_DELETED) {
            int idx = firstAvail << 1;
            tab[idx] = key;
            tab[idx | 1] = value;
            ct[firstAvail] = h2;
            size++;
            return null;
        }

        // Consuming an EMPTY slot: ensure at least (capacity - maxLoad) >= 1 EMPTY slots remain
        if (occupiedAndDeleted >= maxLoad || firstAvail < 0) {
            int curGroups = mask + 1;
            int deleted = occupiedAndDeleted - size;
            int newGroups;
            if (deleted > (capacity >>> 3)) {
                // Scrub tombstones in place without doubling capacity
                newGroups = curGroups;
            } else {
                if (curGroups >= MAX_GROUPS) {
                    throw new IllegalStateException("SwissHashMap reached maximum capacity");
                }
                newGroups = curGroups << 1;
            }
            rehash(newGroups);
            insertFresh(key, value, h);
            return null;
        }

        int idx = firstAvail << 1;
        tab[idx] = key;
        tab[idx | 1] = value;
        ct[firstAvail] = h2;
        size++;
        occupiedAndDeleted++;
        return null;
    }

    /** Fast insertion into a freshly rehashed table (known unique key, zero tombstones). */
    private void insertFresh(K key, V value, long h) {
        byte[] ct = this.ctrl;
        Object[] tab = this.kv;
        int mask = this.groupMask;
        int g = (int) (h >>> this.groupShift);
        byte h2 = (byte) (h & 0x7FL);

        for (int step = 1; ; step++) {
            int base = g << GROUP_SHIFT;
            long word = (long) LONG_LE.get(ct, base);
            long empty = word & MSB_MASK; // zero tombstones => MSB_MASK == matchEmpty
            if (empty != 0L) {
                int slot = base + (Long.numberOfTrailingZeros(empty) >>> 3);
                int idx = slot << 1;
                tab[idx] = key;
                tab[idx | 1] = value;
                ct[slot] = h2;
                size++;
                occupiedAndDeleted++;
                return;
            }
            g = (g + step) & mask;
        }
    }

    @Override
    @SuppressWarnings("unchecked")
    public V remove(Object key) {
        if (size == 0 || key == null) {
            return null;
        }
        long h = mix64(key.hashCode());
        long bcast = (h & 0x7FL) * BCAST_MUL;

        byte[] ct = this.ctrl;
        Object[] tab = this.kv;
        int mask = this.groupMask;
        int limit = mask + 1;
        int g = (int) (h >>> this.groupShift);

        for (int step = 1; step <= limit; step++) {
            int base = g << GROUP_SHIFT;
            long word = (long) LONG_LE.get(ct, base);
            long x = word ^ bcast;
            long eq = ~(((x & LO7_MASK) + LO7_MASK) | x) & MSB_MASK;
            if (eq != 0L) {
                do {
                    int slot = base + (Long.numberOfTrailingZeros(eq) >>> 3);
                    Object k = tab[slot << 1];
                    if (k == key || key.equals(k)) {
                        int idx = slot << 1;
                        V old = (V) tab[idx | 1];
                        tab[idx] = null;
                        tab[idx | 1] = null;
                        // Abseil smart deletion (verified by swiss_smartDelete_preserves_wf)
                        if ((word & ~(word << 1) & MSB_MASK) != 0L) {
                            ct[slot] = CTRL_EMPTY;
                            occupiedAndDeleted--;
                        } else {
                            ct[slot] = CTRL_DELETED;
                        }
                        size--;
                        return old;
                    }
                    eq &= eq - 1L;
                } while (eq != 0L);
            }
            if ((word & ~(word << 1) & MSB_MASK) != 0L) {
                return null;
            }
            g = (g + step) & mask;
        }
        return null;
    }

    @Override
    public void clear() {
        Arrays.fill(kv, null);
        Arrays.fill(ctrl, CTRL_EMPTY);
        size = 0;
        occupiedAndDeleted = 0;
    }

    @SuppressWarnings("unchecked")
    private void rehash(int newNumGroups) {
        Object[] oldKv = this.kv;
        byte[] oldCtrl = this.ctrl;
        int oldCap = oldCtrl.length;
        initLayout(newNumGroups);
        for (int base = 0; base < oldCap; base += GROUP_SIZE) {
            long occ = ~((long) LONG_LE.get(oldCtrl, base)) & MSB_MASK;
            while (occ != 0L) {
                int slot = base + (Long.numberOfTrailingZeros(occ) >>> 3);
                int idx = slot << 1;
                K k = (K) oldKv[idx];
                insertFresh(k, (V) oldKv[idx | 1], mix64(k.hashCode()));
                occ &= occ - 1L;
            }
        }
    }

    @Override
    @SuppressWarnings("unchecked")
    public void forEach(BiConsumer<? super K, ? super V> action) {
        Objects.requireNonNull(action);
        Object[] tab = this.kv;
        byte[] ct = this.ctrl;
        int cap = ct.length;
        for (int base = 0; base < cap; base += GROUP_SIZE) {
            long occ = ~((long) LONG_LE.get(ct, base)) & MSB_MASK;
            while (occ != 0L) {
                int slot = base + (Long.numberOfTrailingZeros(occ) >>> 3);
                int idx = slot << 1;
                action.accept((K) tab[idx], (V) tab[idx | 1]);
                occ &= occ - 1L;
            }
        }
    }

    @Override
    public Set<Map.Entry<K, V>> entrySet() {
        return new EntrySet();
    }

    private final class EntrySet extends AbstractSet<Map.Entry<K, V>> {
        @Override
        public int size() {
            return SwissHashMap.this.size;
        }

        @Override
        public void clear() {
            SwissHashMap.this.clear();
        }

        @Override
        public boolean contains(Object o) {
            if (!(o instanceof Map.Entry<?, ?> e)) {
                return false;
            }
            Object k = e.getKey();
            if (k == null) {
                return false;
            }
            int slot = SwissHashMap.this.findSlot(k, mix64(k.hashCode()));
            return slot >= 0 && Objects.equals(SwissHashMap.this.kv[(slot << 1) | 1], e.getValue());
        }

        @Override
        public boolean remove(Object o) {
            if (!(o instanceof Map.Entry<?, ?> e)) {
                return false;
            }
            Object k = e.getKey();
            if (k == null) {
                return false;
            }
            int slot = SwissHashMap.this.findSlot(k, mix64(k.hashCode()));
            if (slot >= 0 && Objects.equals(SwissHashMap.this.kv[(slot << 1) | 1], e.getValue())) {
                SwissHashMap.this.remove(k);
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
        private int slot;

        EntryIterator() {
            advance();
        }

        private void advance() {
            byte[] ct = SwissHashMap.this.ctrl;
            int cap = ct.length;
            while (slot < cap && ct[slot] < 0) {
                slot++;
            }
        }

        @Override
        public boolean hasNext() {
            return slot < SwissHashMap.this.ctrl.length;
        }

        @Override
        @SuppressWarnings("unchecked")
        public Map.Entry<K, V> next() {
            byte[] ct = SwissHashMap.this.ctrl;
            if (slot >= ct.length) {
                throw new NoSuchElementException();
            }
            int idx = slot << 1;
            K k = (K) SwissHashMap.this.kv[idx];
            V v = (V) SwissHashMap.this.kv[idx | 1];
            slot++;
            advance();
            return new SimpleEntry<>(k, v);
        }
    }
}

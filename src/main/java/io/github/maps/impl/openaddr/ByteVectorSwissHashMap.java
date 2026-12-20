package io.github.maps.impl.openaddr;

import jdk.incubator.vector.ByteVector;
import jdk.incubator.vector.VectorOperators;
import jdk.incubator.vector.VectorSpecies;

import java.lang.foreign.Arena;
import java.lang.foreign.MemorySegment;
import java.lang.foreign.ValueLayout;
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
 * **SSE2/AVX2 16-Slot 7-Bit-H2 Vector SwissTable** ({@link ByteVector#SPECIES_128}, 16 B/group)
 * backed by a **64-byte cache-line-aligned {@link MemorySegment}** — authentic Abseil
 * {@code absl::flat_hash_map} SIMD port serving as an A/B control against
 * {@link VectorSwissHashMap} (15-bit H2 {@code ShortVector.SPECIES_256}) and
 * {@link SwissHashMap} (8-slot 64-bit SWAR).
 */
public final class ByteVectorSwissHashMap<K, V> extends AbstractMap<K, V> {

    private static final int GROUP_SIZE = 16;
    private static final int GROUP_SHIFT = 4;
    private static final int MIN_GROUPS = 2;
    private static final int MAX_GROUPS = 1 << 25;
    private static final long CACHE_LINE_ALIGN = 64L;

    private static final byte CTRL_EMPTY = (byte) 0x80;
    private static final byte CTRL_DELETED = (byte) 0xFE;

    private static final VectorSpecies<Byte> SPECIES = ByteVector.SPECIES_128;
    private static final ByteOrder NATIVE_ORDER = ByteOrder.nativeOrder();
    private static final ByteVector EMPTY_VEC = ByteVector.broadcast(SPECIES, CTRL_EMPTY);

    public static final double DEFAULT_TARGET_LOAD = 0.875;

    private final double targetLoadFactor;

    private Object[] kv;
    private MemorySegment ctrl;
    private int groupShift;
    private int groupMask;
    private int capacity;
    private int maxLoad;
    private int size;
    private int occupiedAndDeleted;

    public ByteVectorSwissHashMap() {
        this(0, DEFAULT_TARGET_LOAD);
    }

    public ByteVectorSwissHashMap(int expectedSize) {
        this(expectedSize, DEFAULT_TARGET_LOAD);
    }

    public ByteVectorSwissHashMap(int expectedSize, double targetLoadFactor) {
        if (!Double.isFinite(targetLoadFactor) || targetLoadFactor < 0.25 || targetLoadFactor > 0.90) {
            throw new IllegalArgumentException(
                    "targetLoadFactor must be in [0.25, 0.90], got " + targetLoadFactor);
        }
        this.targetLoadFactor = targetLoadFactor;
        initLayout(groupsForExpectedSize(expectedSize, targetLoadFactor));
    }

    public static <K, V> ByteVectorSwissHashMap<K, V> fromArrays(K[] keys, V[] values) {
        return fromArrays(keys, values, DEFAULT_TARGET_LOAD);
    }

    public static <K, V> ByteVectorSwissHashMap<K, V> fromArrays(K[] keys, V[] values, double targetLoadFactor) {
        if (keys.length != values.length) {
            throw new IllegalArgumentException("keys and values length mismatch");
        }
        ByteVectorSwissHashMap<K, V> map = new ByteVectorSwissHashMap<>(keys.length, targetLoadFactor);
        for (int i = 0; i < keys.length; i++) {
            map.put(keys[i], values[i]);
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
        MemorySegment seg = Arena.ofAuto().allocate(cap, CACHE_LINE_ALIGN);
        seg.fill(CTRL_EMPTY);
        this.ctrl = seg;
        this.size = 0;
        this.occupiedAndDeleted = 0;
    }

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

    public long offHeapCtrlBytes() {
        return ctrl.byteSize();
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
        byte h2 = (byte) (h & 0x7FL);

        MemorySegment ct = this.ctrl;
        int base = g << GROUP_SHIFT;
        ByteVector v = ByteVector.fromMemorySegment(SPECIES, ct, base, NATIVE_ORDER);
        long eq = v.eq(h2).toLong();
        if (eq != 0L) {
            Object[] tab = this.kv;
            do {
                int slot = base + Long.numberOfTrailingZeros(eq);
                Object k = tab[slot << 1];
                if (k == key || key.equals(k)) {
                    return (V) tab[(slot << 1) | 1];
                }
                eq &= eq - 1L;
            } while (eq != 0L);
        }
        if (v.eq(EMPTY_VEC).anyTrue()) {
            return null;
        }
        return getSlow(key, g, h2);
    }

    @SuppressWarnings("unchecked")
    private V getSlow(Object key, int g, byte h2) {
        MemorySegment ct = this.ctrl;
        Object[] tab = this.kv;
        int mask = this.groupMask;
        int limit = mask + 1;

        for (int step = 1; step < limit; step++) {
            g = (g + step) & mask;
            int base = g << GROUP_SHIFT;
            ByteVector v = ByteVector.fromMemorySegment(SPECIES, ct, base, NATIVE_ORDER);
            long eq = v.eq(h2).toLong();
            while (eq != 0L) {
                int slot = base + Long.numberOfTrailingZeros(eq);
                Object k = tab[slot << 1];
                if (k == key || key.equals(k)) {
                    return (V) tab[(slot << 1) | 1];
                }
                eq &= eq - 1L;
            }
            if (v.eq(EMPTY_VEC).anyTrue()) {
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
        MemorySegment ct = this.ctrl;
        Object[] tab = this.kv;
        int mask = this.groupMask;
        int limit = mask + 1;
        int g = (int) (h >>> this.groupShift);
        byte h2 = (byte) (h & 0x7FL);

        for (int step = 1; step <= limit; step++) {
            int base = g << GROUP_SHIFT;
            ByteVector v = ByteVector.fromMemorySegment(SPECIES, ct, base, NATIVE_ORDER);
            long eq = v.eq(h2).toLong();
            while (eq != 0L) {
                int slot = base + Long.numberOfTrailingZeros(eq);
                Object k = tab[slot << 1];
                if (k == key || key.equals(k)) {
                    return slot;
                }
                eq &= eq - 1L;
            }
            if (v.eq(EMPTY_VEC).anyTrue()) {
                return -1;
            }
            g = (g + step) & mask;
        }
        return -1;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V put(K key, V value) {
        Objects.requireNonNull(key, "ByteVectorSwissHashMap does not support null keys");
        long h = mix64(key.hashCode());
        byte h2 = (byte) (h & 0x7FL);

        MemorySegment ct = this.ctrl;
        Object[] tab = this.kv;
        int mask = this.groupMask;
        int limit = mask + 1;
        int g = (int) (h >>> this.groupShift);
        int firstAvail = -1;

        for (int step = 1; step <= limit; step++) {
            int base = g << GROUP_SHIFT;
            ByteVector v = ByteVector.fromMemorySegment(SPECIES, ct, base, NATIVE_ORDER);
            long eq = v.eq(h2).toLong();
            while (eq != 0L) {
                int slot = base + Long.numberOfTrailingZeros(eq);
                Object k = tab[slot << 1];
                if (k == key || key.equals(k)) {
                    int vi = (slot << 1) | 1;
                    V old = (V) tab[vi];
                    tab[vi] = value;
                    return old;
                }
                eq &= eq - 1L;
            }
            if (firstAvail < 0) {
                long avail = v.lt((byte) 0).toLong();
                if (avail != 0L) {
                    firstAvail = base + Long.numberOfTrailingZeros(avail);
                }
            }
            if (v.eq(EMPTY_VEC).anyTrue()) {
                break;
            }
            g = (g + step) & mask;
        }

        if (firstAvail >= 0 && ct.get(ValueLayout.JAVA_BYTE, firstAvail) == CTRL_DELETED) {
            int idx = firstAvail << 1;
            tab[idx] = key;
            tab[idx | 1] = value;
            ct.set(ValueLayout.JAVA_BYTE, firstAvail, h2);
            size++;
            return null;
        }

        if (occupiedAndDeleted >= maxLoad || firstAvail < 0) {
            int curGroups = mask + 1;
            int deleted = occupiedAndDeleted - size;
            int newGroups;
            if (deleted > (capacity >>> 3)) {
                newGroups = curGroups;
            } else {
                if (curGroups >= MAX_GROUPS) {
                    throw new IllegalStateException("ByteVectorSwissHashMap reached maximum capacity");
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
        ct.set(ValueLayout.JAVA_BYTE, firstAvail, h2);
        size++;
        occupiedAndDeleted++;
        return null;
    }

    private void insertFresh(K key, V value, long h) {
        MemorySegment ct = this.ctrl;
        Object[] tab = this.kv;
        int mask = this.groupMask;
        int g = (int) (h >>> this.groupShift);
        byte h2 = (byte) (h & 0x7FL);

        for (int step = 1; ; step++) {
            int base = g << GROUP_SHIFT;
            ByteVector v = ByteVector.fromMemorySegment(SPECIES, ct, base, NATIVE_ORDER);
            long avail = v.lt((byte) 0).toLong();
            if (avail != 0L) {
                int slot = base + Long.numberOfTrailingZeros(avail);
                int idx = slot << 1;
                tab[idx] = key;
                tab[idx | 1] = value;
                ct.set(ValueLayout.JAVA_BYTE, slot, h2);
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
        byte h2 = (byte) (h & 0x7FL);

        MemorySegment ct = this.ctrl;
        Object[] tab = this.kv;
        int mask = this.groupMask;
        int limit = mask + 1;
        int g = (int) (h >>> this.groupShift);

        for (int step = 1; step <= limit; step++) {
            int base = g << GROUP_SHIFT;
            ByteVector v = ByteVector.fromMemorySegment(SPECIES, ct, base, NATIVE_ORDER);
            long eq = v.eq(h2).toLong();
            while (eq != 0L) {
                int slot = base + Long.numberOfTrailingZeros(eq);
                Object k = tab[slot << 1];
                if (k == key || key.equals(k)) {
                    int idx = slot << 1;
                    V old = (V) tab[idx | 1];
                    tab[idx] = null;
                    tab[idx | 1] = null;
                    if (v.eq(EMPTY_VEC).anyTrue()) {
                        ct.set(ValueLayout.JAVA_BYTE, slot, CTRL_EMPTY);
                        occupiedAndDeleted--;
                    } else {
                        ct.set(ValueLayout.JAVA_BYTE, slot, CTRL_DELETED);
                    }
                    size--;
                    return old;
                }
                eq &= eq - 1L;
            }
            if (v.eq(EMPTY_VEC).anyTrue()) {
                return null;
            }
            g = (g + step) & mask;
        }
        return null;
    }

    @Override
    public void clear() {
        Arrays.fill(kv, null);
        ctrl.fill(CTRL_EMPTY);
        size = 0;
        occupiedAndDeleted = 0;
    }

    @SuppressWarnings("unchecked")
    private void rehash(int newNumGroups) {
        Object[] oldKv = this.kv;
        MemorySegment oldCtrl = this.ctrl;
        int oldCap = this.capacity;
        initLayout(newNumGroups);
        for (int base = 0; base < oldCap; base += GROUP_SIZE) {
            ByteVector v = ByteVector.fromMemorySegment(SPECIES, oldCtrl, base, NATIVE_ORDER);
            long occ = v.compare(VectorOperators.GE, (byte) 0).toLong();
            while (occ != 0L) {
                int slot = base + Long.numberOfTrailingZeros(occ);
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
        MemorySegment ct = this.ctrl;
        int cap = this.capacity;
        for (int base = 0; base < cap; base += GROUP_SIZE) {
            ByteVector v = ByteVector.fromMemorySegment(SPECIES, ct, base, NATIVE_ORDER);
            long occ = v.compare(VectorOperators.GE, (byte) 0).toLong();
            while (occ != 0L) {
                int slot = base + Long.numberOfTrailingZeros(occ);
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
            return ByteVectorSwissHashMap.this.size;
        }

        @Override
        public void clear() {
            ByteVectorSwissHashMap.this.clear();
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
            int slot = ByteVectorSwissHashMap.this.findSlot(k, mix64(k.hashCode()));
            return slot >= 0 && Objects.equals(ByteVectorSwissHashMap.this.kv[(slot << 1) | 1], e.getValue());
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
            int slot = ByteVectorSwissHashMap.this.findSlot(k, mix64(k.hashCode()));
            if (slot >= 0 && Objects.equals(ByteVectorSwissHashMap.this.kv[(slot << 1) | 1], e.getValue())) {
                ByteVectorSwissHashMap.this.remove(k);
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
            MemorySegment ct = ByteVectorSwissHashMap.this.ctrl;
            int cap = ByteVectorSwissHashMap.this.capacity;
            while (slot < cap && ct.get(ValueLayout.JAVA_BYTE, slot) < 0) {
                slot++;
            }
        }

        @Override
        public boolean hasNext() {
            return slot < ByteVectorSwissHashMap.this.capacity;
        }

        @Override
        @SuppressWarnings("unchecked")
        public Map.Entry<K, V> next() {
            if (slot >= ByteVectorSwissHashMap.this.capacity) {
                throw new NoSuchElementException();
            }
            int idx = slot << 1;
            K k = (K) ByteVectorSwissHashMap.this.kv[idx];
            V v = (V) ByteVectorSwissHashMap.this.kv[idx | 1];
            slot++;
            advance();
            return new SimpleEntry<>(k, v);
        }
    }
}

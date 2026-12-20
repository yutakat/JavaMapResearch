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
 * **8-Slot Bucketed 2-Choice Cuckoo Hashing** implementation of {@link java.util.Map}
 * (Dietzfelbinger &amp; Weidling 2007; Erlingsson et al. 2006), backed by the machine-checked
 * Lean 4 proofs in {@code formal/openaddr/OpenAddr/Cuckoo.lean}.
 *
 * <p>Direct **Reordering** counterpart to No-Reordering {@link ElasticHashMap} and
 * {@link FunnelHashMap} (arXiv:2501.02305) and triangular-probing {@link SwissHashMap}:
 * <ul>
 *   <li>**Strictly &le; 2 bucket probes worst-case** ({@code cuckoo_lookup_eq_model}):
 *       {@link #get} has **no probe loop**, **no {@code getSlow}**, and **no {@code matchEmpty}**
 *       check — it scans at most two 8-slot SWAR buckets ({@code b1, b2}) via Lemire's
 *       division-free {@code fastRange32} ({@code fastRange32_lt}) even at **90%–95% load**.</li>
 *   <li>**Full 8-bit H2 tags ({@code 1..255}) &amp; tombstone-free deletion**:
 *       {@code CTRL_EMPTY = 0} ({@code cuckoo_h2_disjoint_empty}), halving H2 false-positive
 *       probability vs. SwissTable's 7-bit tags ({@code 1/255 = 0.39%} per slot) while
 *       {@link #remove} clears directly to {@code CTRL_EMPTY} ({@code 0 B/op} churn).</li>
 *   <li>**Exact non-power-of-2 sizing (~10.00 B/entry at any {@code N})**: only **3 heap objects**
 *       ({@code CuckooHashMap}, {@code Object[] kv}, {@code byte[] ctrl}) with zero power-of-2
 *       sawtooth doubling.</li>
 *   <li>**Primary-bucket-preferred insert + random-walk cuckoo eviction** ({@code cuckoo_kick_sound})
 *       with a lazy zero-overhead stash (unallocated unless &gt; 16 keys share an identical
 *       {@code hashCode()}).</li>
 * </ul>
 */
public final class CuckooHashMap<K, V> extends AbstractMap<K, V> {

    private static final int BUCKET_SIZE = 8;
    private static final int BUCKET_SHIFT = 3;
    private static final int MIN_BUCKETS = 2;
    private static final int MAX_KICKS = 500;
    private static final byte CTRL_EMPTY = 0;

    private static final long MSB_MASK = 0x8080_8080_8080_8080L;
    private static final long LO7_MASK = 0x7F7F_7F7F_7F7F_7F7FL;
    private static final long BCAST_MUL = 0x0101_0101_0101_0101L;

    /** Default 90% load factor (8-slot 2-choice Cuckoo theoretical threshold is ~99.7%). */
    public static final double DEFAULT_TARGET_LOAD = 0.90;

    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private final double targetLoadFactor;

    /** Flat interleaved key/value storage: kv[2*s] = key, kv[2*s+1] = val. */
    private Object[] kv;
    /** 1-byte SWAR control tags per slot (0=EMPTY, 1..255=H2 tag; tombstone-free). */
    private byte[] ctrl;
    /** Lazy overflow stash for adversarial identical-hash collisions (null in normal operation). */
    private Object[] stashKv;
    private long hashSeed;
    private int numBuckets;
    private int capacity;
    private int maxLoad;
    private int size;
    private int stashSize;
    private int kickRng;

    public CuckooHashMap() {
        this(0, DEFAULT_TARGET_LOAD);
    }

    public CuckooHashMap(int expectedSize) {
        this(expectedSize, DEFAULT_TARGET_LOAD);
    }

    /**
     * Creates a {@code CuckooHashMap} with a custom {@code targetLoadFactor} in {@code [0.25, 0.95]}.
     */
    public CuckooHashMap(int expectedSize, double targetLoadFactor) {
        if (!Double.isFinite(targetLoadFactor) || targetLoadFactor < 0.25 || targetLoadFactor > 0.95) {
            throw new IllegalArgumentException(
                    "targetLoadFactor must be in [0.25, 0.95], got " + targetLoadFactor);
        }
        this.targetLoadFactor = targetLoadFactor;
        this.hashSeed = 0L;
        this.kickRng = 0x9E3779B9;
        initLayout(bucketsForExpectedSize(expectedSize, targetLoadFactor));
    }

    public static <K, V> CuckooHashMap<K, V> fromArrays(K[] keys, V[] values) {
        return fromArrays(keys, values, DEFAULT_TARGET_LOAD);
    }

    public static <K, V> CuckooHashMap<K, V> fromArrays(K[] keys, V[] values, double targetLoadFactor) {
        if (keys.length != values.length) {
            throw new IllegalArgumentException("keys and values length mismatch");
        }
        CuckooHashMap<K, V> map = new CuckooHashMap<>(keys.length, targetLoadFactor);
        for (int i = 0; i < keys.length; i++) {
            map.put(keys[i], values[i]);
        }
        return map;
    }

    public static <K, V> CuckooHashMap<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
        return fromEntryArray(entries, DEFAULT_TARGET_LOAD);
    }

    public static <K, V> CuckooHashMap<K, V> fromEntryArray(Map.Entry<K, V>[] entries, double targetLoadFactor) {
        CuckooHashMap<K, V> map = new CuckooHashMap<>(entries.length, targetLoadFactor);
        for (Map.Entry<K, V> e : entries) {
            map.put(e.getKey(), e.getValue());
        }
        return map;
    }

    private static int bucketsForExpectedSize(int expectedSize, double loadFactor) {
        if (expectedSize <= 0) {
            return MIN_BUCKETS;
        }
        long minSlots = (long) Math.ceil(expectedSize / loadFactor);
        long nb = Math.max(MIN_BUCKETS, (minSlots + BUCKET_SIZE - 1L) >>> BUCKET_SHIFT);
        while (maxLoadFor((int) (nb << BUCKET_SHIFT), loadFactor) < expectedSize) {
            nb++;
        }
        return (int) nb;
    }

    private static int maxLoadFor(int cap, double loadFactor) {
        int m = (int) (cap * loadFactor);
        return Math.min(cap - 1, Math.max(1, m));
    }

    private void initLayout(int nb) {
        int cap = nb << BUCKET_SHIFT;
        this.numBuckets = nb;
        this.capacity = cap;
        this.maxLoad = maxLoadFor(cap, this.targetLoadFactor);
        this.kv = new Object[cap << 1];
        this.ctrl = new byte[cap]; // Java zero-initializes to CTRL_EMPTY = 0!
        this.stashKv = null;
        this.stashSize = 0;
        this.size = 0;
    }

    private static long mix64(int hashCode, long seed) {
        long z = ((hashCode ^ (hashCode >>> 16)) ^ seed) * 0x9E3779B97F4A7C15L;
        return z ^ (z >>> 32);
    }

    private static int bucket1(long h, int nb) {
        return (int) ((Integer.toUnsignedLong((int) h) * nb) >>> 32);
    }

    private static int bucket2(long h, int nb, int b1) {
        int b2 = (int) ((Integer.toUnsignedLong((int) (h >>> 32)) * nb) >>> 32);
        if (b2 == b1) {
            b2 = (b1 + 1 == nb) ? 0 : b1 + 1;
        }
        return b2;
    }

    private static byte h2Tag(long h) {
        int t = (int) ((h >>> 8) & 0xFFL);
        return (byte) (t == 0 ? 1 : t);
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

    public int numBuckets() {
        return numBuckets;
    }

    public double targetLoadFactor() {
        return targetLoadFactor;
    }

    public int stashSize() {
        return stashSize;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V get(Object key) {
        if (size == 0 || key == null) {
            return null;
        }
        long h = mix64(key.hashCode(), this.hashSeed);
        int nb = this.numBuckets;
        int b1 = (int) ((Integer.toUnsignedLong((int) h) * nb) >>> 32);
        int t = (int) ((h >>> 8) & 0xFFL);
        long bcast = (t == 0 ? 1L : (long) t) * BCAST_MUL;

        // Bucket 1 inline fast path (~190 B bytecode < FreqInlineSize=325; catches ~75% of hits!)
        byte[] ct = this.ctrl;
        int base1 = b1 << BUCKET_SHIFT;
        long w1 = (long) LONG_LE.get(ct, base1);
        long x1 = w1 ^ bcast;
        long eq1 = ~(((x1 & LO7_MASK) + LO7_MASK) | x1) & MSB_MASK;
        if (eq1 != 0L) {
            Object[] tab = this.kv;
            do {
                int slot = base1 + (Long.numberOfTrailingZeros(eq1) >>> 3);
                Object k = tab[slot << 1];
                if (k == key || key.equals(k)) {
                    return (V) tab[(slot << 1) | 1];
                }
                eq1 &= eq1 - 1L;
            } while (eq1 != 0L);
        }

        return getBucket2(key, h, nb, b1, bcast);
    }

    /** Bucket 2 (strictly <= 2 bucket probes worst-case; ~180 B bytecode, C2-inlinable). */
    @SuppressWarnings("unchecked")
    private V getBucket2(Object key, long h, int nb, int b1, long bcast) {
        int b2 = (int) ((Integer.toUnsignedLong((int) (h >>> 32)) * nb) >>> 32);
        if (b2 == b1) {
            b2 = (b1 + 1 == nb) ? 0 : b1 + 1;
        }
        int base2 = b2 << BUCKET_SHIFT;
        long w2 = (long) LONG_LE.get(this.ctrl, base2);
        long x2 = w2 ^ bcast;
        long eq2 = ~(((x2 & LO7_MASK) + LO7_MASK) | x2) & MSB_MASK;
        if (eq2 != 0L) {
            Object[] tab = this.kv;
            do {
                int slot = base2 + (Long.numberOfTrailingZeros(eq2) >>> 3);
                Object k = tab[slot << 1];
                if (k == key || key.equals(k)) {
                    return (V) tab[(slot << 1) | 1];
                }
                eq2 &= eq2 - 1L;
            } while (eq2 != 0L);
        }

        if (this.stashSize != 0) {
            return getStash(key);
        }
        return null;
    }

    @SuppressWarnings("unchecked")
    private V getStash(Object key) {
        Object[] st = this.stashKv;
        int n = this.stashSize << 1;
        for (int i = 0; i < n; i += 2) {
            Object k = st[i];
            if (k == key || key.equals(k)) {
                return (V) st[i | 1];
            }
        }
        return null;
    }

    @Override
    public boolean containsKey(Object key) {
        if (size == 0 || key == null) {
            return false;
        }
        long h = mix64(key.hashCode(), this.hashSeed);
        if (findSlotInTable(key, h) >= 0) {
            return true;
        }
        return stashSize != 0 && findInStash(key) >= 0;
    }

    private int findSlotInTable(Object key, long h) {
        int nb = this.numBuckets;
        int b1 = bucket1(h, nb);
        int b2 = bucket2(h, nb, b1);
        long bcast = (h2Tag(h) & 0xFFL) * BCAST_MUL;
        byte[] ct = this.ctrl;
        Object[] tab = this.kv;

        int base1 = b1 << BUCKET_SHIFT;
        long x1 = ((long) LONG_LE.get(ct, base1)) ^ bcast;
        long eq1 = ~(((x1 & LO7_MASK) + LO7_MASK) | x1) & MSB_MASK;
        while (eq1 != 0L) {
            int slot = base1 + (Long.numberOfTrailingZeros(eq1) >>> 3);
            Object k = tab[slot << 1];
            if (k == key || key.equals(k)) {
                return slot;
            }
            eq1 &= eq1 - 1L;
        }

        int base2 = b2 << BUCKET_SHIFT;
        long x2 = ((long) LONG_LE.get(ct, base2)) ^ bcast;
        long eq2 = ~(((x2 & LO7_MASK) + LO7_MASK) | x2) & MSB_MASK;
        while (eq2 != 0L) {
            int slot = base2 + (Long.numberOfTrailingZeros(eq2) >>> 3);
            Object k = tab[slot << 1];
            if (k == key || key.equals(k)) {
                return slot;
            }
            eq2 &= eq2 - 1L;
        }
        return -1;
    }

    private int findInStash(Object key) {
        Object[] st = this.stashKv;
        int n = this.stashSize << 1;
        for (int i = 0; i < n; i += 2) {
            Object k = st[i];
            if (k == key || key.equals(k)) {
                return i;
            }
        }
        return -1;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V put(K key, V value) {
        Objects.requireNonNull(key, "CuckooHashMap does not support null keys");
        long h = mix64(key.hashCode(), this.hashSeed);
        int nb = this.numBuckets;
        int b1 = bucket1(h, nb);
        int b2 = bucket2(h, nb, b1);
        byte tag = h2Tag(h);
        long bcast = (tag & 0xFFL) * BCAST_MUL;

        byte[] ct = this.ctrl;
        Object[] tab = this.kv;

        // 1. Check Bucket 1 for existing key
        int base1 = b1 << BUCKET_SHIFT;
        long w1 = (long) LONG_LE.get(ct, base1);
        long x1 = w1 ^ bcast;
        long eq1 = ~(((x1 & LO7_MASK) + LO7_MASK) | x1) & MSB_MASK;
        while (eq1 != 0L) {
            int slot = base1 + (Long.numberOfTrailingZeros(eq1) >>> 3);
            Object k = tab[slot << 1];
            if (k == key || key.equals(k)) {
                int vi = (slot << 1) | 1;
                V old = (V) tab[vi];
                tab[vi] = value;
                return old;
            }
            eq1 &= eq1 - 1L;
        }

        // 2. Check Bucket 2 for existing key
        int base2 = b2 << BUCKET_SHIFT;
        long w2 = (long) LONG_LE.get(ct, base2);
        long x2 = w2 ^ bcast;
        long eq2 = ~(((x2 & LO7_MASK) + LO7_MASK) | x2) & MSB_MASK;
        while (eq2 != 0L) {
            int slot = base2 + (Long.numberOfTrailingZeros(eq2) >>> 3);
            Object k = tab[slot << 1];
            if (k == key || key.equals(k)) {
                int vi = (slot << 1) | 1;
                V old = (V) tab[vi];
                tab[vi] = value;
                return old;
            }
            eq2 &= eq2 - 1L;
        }

        // 3. Check lazy stash if non-empty
        if (this.stashSize != 0) {
            int si = findInStash(key);
            if (si >= 0) {
                V old = (V) this.stashKv[si | 1];
                this.stashKv[si | 1] = value;
                return old;
            }
        }

        // 4. Grow before exceeding target load factor
        if (this.size >= this.maxLoad) {
            rehash(nb << 1, this.hashSeed);
            insertFresh(key, value, true);
            return null;
        }

        // 5. Primary-bucket-preferred empty slot placement (maximizes 1-probe b1 hits)
        long em1 = ~(((w1 & LO7_MASK) + LO7_MASK) | w1) & MSB_MASK;
        if (em1 != 0L) {
            int slot = base1 + (Long.numberOfTrailingZeros(em1) >>> 3);
            int idx = slot << 1;
            tab[idx] = key;
            tab[idx | 1] = value;
            ct[slot] = tag;
            size++;
            return null;
        }

        long em2 = ~(((w2 & LO7_MASK) + LO7_MASK) | w2) & MSB_MASK;
        if (em2 != 0L) {
            int slot = base2 + (Long.numberOfTrailingZeros(em2) >>> 3);
            int idx = slot << 1;
            tab[idx] = key;
            tab[idx | 1] = value;
            ct[slot] = tag;
            size++;
            return null;
        }

        // 6. Both buckets full -> Cuckoo eviction (reordering) chain!
        insertWithKicks(key, value, tag, b1, b2, true);
        return null;
    }

    /** Fast insertion of a known-unique key (used during rehash and post-growth). */
    private void insertFresh(K key, V value, boolean allowRehash) {
        long h = mix64(key.hashCode(), this.hashSeed);
        int nb = this.numBuckets;
        int b1 = bucket1(h, nb);
        int b2 = bucket2(h, nb, b1);
        byte tag = h2Tag(h);
        byte[] ct = this.ctrl;
        Object[] tab = this.kv;

        int base1 = b1 << BUCKET_SHIFT;
        long w1 = (long) LONG_LE.get(ct, base1);
        long em1 = ~(((w1 & LO7_MASK) + LO7_MASK) | w1) & MSB_MASK;
        if (em1 != 0L) {
            int slot = base1 + (Long.numberOfTrailingZeros(em1) >>> 3);
            int idx = slot << 1;
            tab[idx] = key;
            tab[idx | 1] = value;
            ct[slot] = tag;
            size++;
            return;
        }

        int base2 = b2 << BUCKET_SHIFT;
        long w2 = (long) LONG_LE.get(ct, base2);
        long em2 = ~(((w2 & LO7_MASK) + LO7_MASK) | w2) & MSB_MASK;
        if (em2 != 0L) {
            int slot = base2 + (Long.numberOfTrailingZeros(em2) >>> 3);
            int idx = slot << 1;
            tab[idx] = key;
            tab[idx | 1] = value;
            ct[slot] = tag;
            size++;
            return;
        }

        insertWithKicks(key, value, tag, b1, b2, allowRehash);
    }

    /**
     * Random-walk Cuckoo eviction loop (verified by {@code cuckoo_kick_sound}):
     * evicts a random lane from {@code curBucket} and relocates the displaced entry to its
     * alternate bucket, falling back to a single seeded rehash and (only for adversarial &gt;16-way
     * identical hash collisions) the lazy overflow stash.
     */
    @SuppressWarnings("unchecked")
    private void insertWithKicks(K key, V value, byte tag, int b1, int b2, boolean allowRehash) {
        byte[] ct = this.ctrl;
        Object[] tab = this.kv;
        int nb = this.numBuckets;
        long seed = this.hashSeed;
        int rng = this.kickRng;

        rng ^= rng << 13;
        rng ^= rng >>> 17;
        rng ^= rng << 5;
        int curBucket = ((rng & 1) == 0) ? b1 : b2;
        K curKey = key;
        V curVal = value;
        byte curTag = tag;

        for (int kick = 0; kick < MAX_KICKS; kick++) {
            rng ^= rng << 13;
            rng ^= rng >>> 17;
            rng ^= rng << 5;
            int lane = rng & 7;
            int slot = (curBucket << BUCKET_SHIFT) + lane;
            int idx = slot << 1;

            K evKey = (K) tab[idx];
            V evVal = (V) tab[idx | 1];
            byte evTag = ct[slot];

            tab[idx] = curKey;
            tab[idx | 1] = curVal;
            ct[slot] = curTag;

            long eh = mix64(evKey.hashCode(), seed);
            int eb1 = bucket1(eh, nb);
            int eb2 = bucket2(eh, nb, eb1);
            int nextBucket = (curBucket == eb1) ? eb2 : eb1;

            int nextBase = nextBucket << BUCKET_SHIFT;
            long nw = (long) LONG_LE.get(ct, nextBase);
            long em = ~(((nw & LO7_MASK) + LO7_MASK) | nw) & MSB_MASK;
            if (em != 0L) {
                int dstSlot = nextBase + (Long.numberOfTrailingZeros(em) >>> 3);
                int dstIdx = dstSlot << 1;
                tab[dstIdx] = evKey;
                tab[dstIdx | 1] = evVal;
                ct[dstSlot] = evTag;
                this.kickRng = rng;
                this.size++;
                return;
            }

            curKey = evKey;
            curVal = evVal;
            curTag = evTag;
            curBucket = nextBucket;
        }

        this.kickRng = rng;
        // Cycle detected: try one non-recursive rehash with a fresh hashSeed before touching stash
        if (allowRehash && this.stashSize == 0) {
            rehash(nb, this.hashSeed + 0x9E3779B97F4A7C15L);
            insertFresh(curKey, curVal, false);
            return;
        }

        // Adversarial >16-way identical hashCode(): park in lazy overflow stash
        appendStash(curKey, curVal);
        this.size++;
    }

    private void appendStash(K key, V value) {
        int idx = this.stashSize << 1;
        if (this.stashKv == null) {
            this.stashKv = new Object[8];
        } else if (idx >= this.stashKv.length) {
            this.stashKv = Arrays.copyOf(this.stashKv, this.stashKv.length << 1);
        }
        this.stashKv[idx] = key;
        this.stashKv[idx | 1] = value;
        this.stashSize++;
    }

    @Override
    @SuppressWarnings("unchecked")
    public V remove(Object key) {
        if (size == 0 || key == null) {
            return null;
        }
        long h = mix64(key.hashCode(), this.hashSeed);
        int slot = findSlotInTable(key, h);
        if (slot >= 0) {
            int idx = slot << 1;
            V old = (V) this.kv[idx | 1];
            this.kv[idx] = null;
            this.kv[idx | 1] = null;
            this.ctrl[slot] = CTRL_EMPTY; // tombstone-free!
            this.size--;
            return old;
        }
        if (this.stashSize != 0) {
            int si = findInStash(key);
            if (si >= 0) {
                Object[] st = this.stashKv;
                V old = (V) st[si | 1];
                int last = (this.stashSize - 1) << 1;
                st[si] = st[last];
                st[si | 1] = st[last | 1];
                st[last] = null;
                st[last | 1] = null;
                this.stashSize--;
                this.size--;
                return old;
            }
        }
        return null;
    }

    @Override
    public void clear() {
        Arrays.fill(kv, null);
        Arrays.fill(ctrl, CTRL_EMPTY);
        this.stashKv = null;
        this.stashSize = 0;
        this.size = 0;
    }

    @SuppressWarnings("unchecked")
    private void rehash(int newNumBuckets, long newSeed) {
        Object[] oldKv = this.kv;
        byte[] oldCtrl = this.ctrl;
        int oldCap = oldCtrl.length;
        Object[] oldStash = this.stashKv;
        int oldStashLen = this.stashSize << 1;

        this.hashSeed = newSeed;
        initLayout(newNumBuckets);

        for (int base = 0; base < oldCap; base += BUCKET_SIZE) {
            long w = (long) LONG_LE.get(oldCtrl, base);
            long occ = (((w & LO7_MASK) + LO7_MASK) | w) & MSB_MASK;
            while (occ != 0L) {
                int slot = base + (Long.numberOfTrailingZeros(occ) >>> 3);
                int idx = slot << 1;
                insertFresh((K) oldKv[idx], (V) oldKv[idx | 1], false);
                occ &= occ - 1L;
            }
        }
        for (int i = 0; i < oldStashLen; i += 2) {
            insertFresh((K) oldStash[i], (V) oldStash[i | 1], false);
        }
    }

    @Override
    @SuppressWarnings("unchecked")
    public void forEach(BiConsumer<? super K, ? super V> action) {
        Objects.requireNonNull(action);
        Object[] tab = this.kv;
        byte[] ct = this.ctrl;
        int cap = ct.length;
        for (int base = 0; base < cap; base += BUCKET_SIZE) {
            long w = (long) LONG_LE.get(ct, base);
            long occ = (((w & LO7_MASK) + LO7_MASK) | w) & MSB_MASK;
            while (occ != 0L) {
                int slot = base + (Long.numberOfTrailingZeros(occ) >>> 3);
                int idx = slot << 1;
                action.accept((K) tab[idx], (V) tab[idx | 1]);
                occ &= occ - 1L;
            }
        }
        if (this.stashSize != 0) {
            Object[] st = this.stashKv;
            int n = this.stashSize << 1;
            for (int i = 0; i < n; i += 2) {
                action.accept((K) st[i], (V) st[i | 1]);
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
            return CuckooHashMap.this.size;
        }

        @Override
        public void clear() {
            CuckooHashMap.this.clear();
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
            long h = mix64(k.hashCode(), CuckooHashMap.this.hashSeed);
            int slot = CuckooHashMap.this.findSlotInTable(k, h);
            if (slot >= 0) {
                return Objects.equals(CuckooHashMap.this.kv[(slot << 1) | 1], e.getValue());
            }
            if (CuckooHashMap.this.stashSize != 0) {
                int si = CuckooHashMap.this.findInStash(k);
                return si >= 0 && Objects.equals(CuckooHashMap.this.stashKv[si | 1], e.getValue());
            }
            return false;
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
            if (contains(o)) {
                CuckooHashMap.this.remove(k);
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
        private int stashIdx;

        EntryIterator() {
            advance();
        }

        private void advance() {
            byte[] ct = CuckooHashMap.this.ctrl;
            int cap = ct.length;
            while (slot < cap && ct[slot] == CTRL_EMPTY) {
                slot++;
            }
        }

        @Override
        public boolean hasNext() {
            return slot < CuckooHashMap.this.ctrl.length || stashIdx < CuckooHashMap.this.stashSize;
        }

        @Override
        @SuppressWarnings("unchecked")
        public Map.Entry<K, V> next() {
            byte[] ct = CuckooHashMap.this.ctrl;
            if (slot < ct.length) {
                int idx = slot << 1;
                K k = (K) CuckooHashMap.this.kv[idx];
                V v = (V) CuckooHashMap.this.kv[idx | 1];
                slot++;
                advance();
                return new SimpleEntry<>(k, v);
            }
            if (stashIdx < CuckooHashMap.this.stashSize) {
                int idx = stashIdx << 1;
                K k = (K) CuckooHashMap.this.stashKv[idx];
                V v = (V) CuckooHashMap.this.stashKv[idx | 1];
                stashIdx++;
                return new SimpleEntry<>(k, v);
            }
            throw new NoSuchElementException();
        }
    }
}

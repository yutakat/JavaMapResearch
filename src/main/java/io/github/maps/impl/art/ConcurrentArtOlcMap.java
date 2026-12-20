package io.github.maps.impl.art;

import io.github.maps.impl.art.OlcArtNode.InnerNode;
import io.github.maps.impl.art.OlcArtNode.Leaf;
import io.github.maps.impl.art.OlcArtNode.Node16;
import io.github.maps.impl.art.OlcArtNode.Node256;
import io.github.maps.impl.art.OlcArtNode.Node4;
import io.github.maps.impl.art.OlcArtNode.Node48;
import io.github.maps.impl.art.OlcArtNode.RootHolder;
import io.github.maps.impl.hot.KeyEncoder;

import java.util.AbstractMap;
import java.util.AbstractSet;
import java.util.ArrayList;
import java.util.Iterator;
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.Set;
import java.util.concurrent.ConcurrentMap;
import java.util.concurrent.atomic.LongAdder;
import java.util.function.BiConsumer;

/**
 * Concurrent ordered {@link ConcurrentMap} backed by an Adaptive Radix Tree with
 * <b>Optimistic Lock Coupling (ART-OLC)</b> (Leis, Scheibner, Kemper &amp; Neumann, DaMoN 2016),
 * formally verified in {@code formal/artolc/}.
 *
 * <p>Key concurrency &amp; performance properties (designed to outperform
 * {@link java.util.concurrent.ConcurrentSkipListMap}):
 * <ul>
 *   <li><b>100% lock-free optimistic reads</b> ({@link #get}, {@link #containsKey},
 *       {@link #firstKey}, {@link #lastKey}, {@link #floorKey}, {@link #ceilingKey}):
 *       zero atomic RMWs, zero locks, {@code 0 B/op} allocation on hot paths.</li>
 *   <li><b>100% lock-free in-place value updates</b> ({@link #put} on existing keys,
 *       {@link #replace}): direct CAS on {@link Leaf#value} with absorbing {@code TOMBSTONE}
 *       removal linearizability (verified in {@code formal/artolc/ArtOlc/LeafProtocol.lean}).</li>
 *   <li><b>Deadlock-free fine-grained structural writes</b>: strict top-down OLC node locking
 *       (at most 2–3 nodes locked on split/grow/shrink/collapse), permanent {@code OBSOLETE} bit
 *       on replaced nodes (GC handles safe reclamation with zero epoch overhead), and
 *       {@link LongAdder} contention-free {@link #size()}.</li>
 *   <li><b>Zero-allocation fast paths</b> for {@code Integer}, {@code Long}, and printable ASCII
 *       {@code String} keys, with automatic lossless transition to escaped UTF-8 via
 *       {@link KeyEncoder#STRING} for general Unicode / embedded NUL strings.</li>
 * </ul>
 *
 * <p>Like {@link java.util.concurrent.ConcurrentSkipListMap}, {@code null} keys and {@code null}
 * values are not permitted.
 */
public final class ConcurrentArtOlcMap<K, V> extends AbstractMap<K, V> implements ConcurrentMap<K, V> {

    private static final byte KIND_GENERIC = 0;
    private static final byte KIND_INT = 1;
    private static final byte KIND_LONG = 2;
    private static final byte KIND_STRING = 3;

    private static final Object ANY_EXPECTED = new Object();
    private static final Object COND_MISMATCH = new Object();
    private static final Object NOT_FOUND = new Object();

    private final KeyEncoder<K> encoder;
    private final byte keyKind;
    private final RootHolder rootHolder = new RootHolder();
    private final LongAdder sizeAdder = new LongAdder();
    private volatile boolean allFastKeys = true;

    public ConcurrentArtOlcMap(KeyEncoder<K> encoder) {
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

    public static <V> ConcurrentArtOlcMap<Integer, V> forIntegers() {
        return new ConcurrentArtOlcMap<>(KeyEncoder.INTEGER);
    }

    public static <V> ConcurrentArtOlcMap<Long, V> forLongs() {
        return new ConcurrentArtOlcMap<>(KeyEncoder.LONG);
    }

    public static <V> ConcurrentArtOlcMap<String, V> forStrings() {
        return new ConcurrentArtOlcMap<>(KeyEncoder.STRING);
    }

    @Override
    public int size() {
        long s = sizeAdder.sum();
        return s < 0L ? 0 : (s > Integer.MAX_VALUE ? Integer.MAX_VALUE : (int) s);
    }

    @Override
    public boolean isEmpty() {
        return rootHolder.child == null && size() == 0;
    }

    /* ===================== Lock-Free Optimistic Point Lookups (0 B/op) ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public V get(Object key) {
        if (key == null) {
            throw new NullPointerException("ConcurrentArtOlcMap does not permit null keys");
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
            InnerNode parent = rootHolder;
            long pv = parent.readLockOrRestart();
            if (pv < 0L) {
                Thread.onSpinWait();
                continue;
            }
            Object cur = rootHolder.child;
            if (cur == null) {
                if (parent.checkOrRestart(pv)) return null;
                continue;
            }
            int depth = 0;
            for (;;) {
                if (cur instanceof Leaf<?, ?> leaf) {
                    Object val = leaf.getValueAcquire();
                    if (!parent.checkOrRestart(pv) || val == OlcArtNode.TOMBSTONE) {
                        continue restart;
                    }
                    return ((Integer) leaf.key).intValue() == keyVal ? (V) val : null;
                }
                InnerNode node = (InnerNode) cur;
                long nv = node.readLockOrRestart();
                if (nv < 0L || !parent.checkOrRestart(pv)) {
                    Thread.onSpinWait();
                    continue restart;
                }
                int pLen = node.prefixLen;
                if (pLen > 0) {
                    long p8 = node.prefix8;
                    if (depth + pLen > 4 || !matchIntPrefix(ordered, depth, pLen, p8)) {
                        if (!node.checkOrRestart(nv)) continue restart;
                        return null;
                    }
                    depth += pLen;
                }
                if (depth >= 4) {
                    if (!node.checkOrRestart(nv)) continue restart;
                    return null;
                }
                int b = (ordered >>> ((3 - depth) << 3)) & 0xFF;
                Object next = node.findChildSafe(b);
                if (next == null) {
                    if (!node.checkOrRestart(nv)) continue restart;
                    return null;
                }
                parent = node;
                pv = nv;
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
            InnerNode parent = rootHolder;
            long pv = parent.readLockOrRestart();
            if (pv < 0L) {
                Thread.onSpinWait();
                continue;
            }
            Object cur = rootHolder.child;
            if (cur == null) {
                if (parent.checkOrRestart(pv)) return null;
                continue;
            }
            int depth = 0;
            for (;;) {
                if (cur instanceof Leaf<?, ?> leaf) {
                    Object val = leaf.getValueAcquire();
                    if (!parent.checkOrRestart(pv) || val == OlcArtNode.TOMBSTONE) {
                        continue restart;
                    }
                    return ((Long) leaf.key).longValue() == keyVal ? (V) val : null;
                }
                InnerNode node = (InnerNode) cur;
                long nv = node.readLockOrRestart();
                if (nv < 0L || !parent.checkOrRestart(pv)) {
                    Thread.onSpinWait();
                    continue restart;
                }
                int pLen = node.prefixLen;
                if (pLen > 0) {
                    long p8 = node.prefix8;
                    if (depth + pLen > 8 || !matchLongPrefix(ordered, depth, pLen, p8)) {
                        if (!node.checkOrRestart(nv)) continue restart;
                        return null;
                    }
                    depth += pLen;
                }
                if (depth >= 8) {
                    if (!node.checkOrRestart(nv)) continue restart;
                    return null;
                }
                int b = (int) ((ordered >>> ((7 - depth) << 3)) & 0xFFL);
                Object next = node.findChildSafe(b);
                if (next == null) {
                    if (!node.checkOrRestart(nv)) continue restart;
                    return null;
                }
                parent = node;
                pv = nv;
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
            InnerNode parent = rootHolder;
            long pv = parent.readLockOrRestart();
            if (pv < 0L) {
                Thread.onSpinWait();
                continue;
            }
            Object cur = rootHolder.child;
            if (cur == null) {
                if (parent.checkOrRestart(pv)) return null;
                continue;
            }
            int depth = 0;
            for (;;) {
                if (cur instanceof Leaf<?, ?> leaf) {
                    Object val = leaf.getValueAcquire();
                    if (!parent.checkOrRestart(pv) || val == OlcArtNode.TOMBSTONE) {
                        continue restart;
                    }
                    return s.equals(leaf.key) ? (V) val : null;
                }
                InnerNode node = (InnerNode) cur;
                long nv = node.readLockOrRestart();
                if (nv < 0L || !parent.checkOrRestart(pv)) {
                    Thread.onSpinWait();
                    continue restart;
                }
                int pLen = node.prefixLen;
                if (pLen > 0) {
                    long p8 = node.prefix8;
                    if (depth + pLen > sLen || !matchAsciiPrefix8(s, depth, pLen, p8)) {
                        if (!node.checkOrRestart(nv)) continue restart;
                        return null;
                    }
                    depth += pLen;
                }
                int b = (depth < sLen) ? s.charAt(depth) : 0;
                Object next = node.findChildSafe(b);
                if (next == null) {
                    if (!node.checkOrRestart(nv)) continue restart;
                    return null;
                }
                parent = node;
                pv = nv;
                cur = next;
                depth++;
            }
        }
    }

    @SuppressWarnings("unchecked")
    private V getGeneral(K key) {
        restart:
        for (;;) {
            InnerNode parent = rootHolder;
            long pv = parent.readLockOrRestart();
            if (pv < 0L) {
                Thread.onSpinWait();
                continue;
            }
            Object cur = rootHolder.child;
            if (cur == null) {
                if (parent.checkOrRestart(pv)) return null;
                continue;
            }
            int depth = 0;
            for (;;) {
                if (cur instanceof Leaf<?, ?> leaf) {
                    Object val = leaf.getValueAcquire();
                    if (!parent.checkOrRestart(pv) || val == OlcArtNode.TOMBSTONE) {
                        continue restart;
                    }
                    return key.equals(leaf.key) ? (V) val : null;
                }
                InnerNode node = (InnerNode) cur;
                long nv = node.readLockOrRestart();
                if (nv < 0L || !parent.checkOrRestart(pv)) {
                    Thread.onSpinWait();
                    continue restart;
                }
                int pLen = node.prefixLen;
                if (pLen > 0) {
                    long p8 = node.prefix8;
                    if (!matchGeneralPrefix8(key, depth, pLen, p8)) {
                        if (!node.checkOrRestart(nv)) continue restart;
                        return null;
                    }
                    depth += pLen;
                }
                int b = encoder.byteAt(key, depth);
                Object next = node.findChildSafe(b);
                if (next == null) {
                    if (!node.checkOrRestart(nv)) continue restart;
                    return null;
                }
                parent = node;
                pv = nv;
                cur = next;
                depth++;
            }
        }
    }

    /* ===================== ConcurrentMap Mutations ===================== */

    @Override
    @SuppressWarnings("unchecked")
    public V put(K key, V value) {
        Objects.requireNonNull(key, "key");
        Objects.requireNonNull(value, "value");
        // Fast optimistic path for existing-key updates (avoids full >8B prefix scan on URL updates!)
        Object fast = tryFastUpdateExisting(key, value);
        if (fast != NOT_FOUND) {
            return (V) fast;
        }
        return putInternal(key, value, false);
    }

    /**
     * Lock-free optimistic fast-path for {@link #put} on existing keys: uses the exact same
     * optimistic {@code prefix8} descent as {@link #get} and updates {@link Leaf#value} via CAS.
     * Returns {@link #NOT_FOUND} if the key is absent (or prefix mismatches), falling back to full
     * {@link #putInternal}.
     */
    private Object tryFastUpdateExisting(K key, V value) {
        if (keyKind == KIND_INT) {
            int keyVal = ((Integer) key).intValue();
            int ordered = keyVal ^ Integer.MIN_VALUE;
            restart:
            for (;;) {
                InnerNode parent = rootHolder;
                long pv = parent.readLockOrRestart();
                if (pv < 0L) { Thread.onSpinWait(); continue; }
                Object cur = rootHolder.child;
                if (cur == null) {
                    if (parent.checkOrRestart(pv)) return NOT_FOUND;
                    continue;
                }
                int depth = 0;
                for (;;) {
                    if (cur instanceof Leaf<?, ?> leaf) {
                        if (((Integer) leaf.key).intValue() != keyVal) {
                            if (!parent.checkOrRestart(pv)) continue restart;
                            return NOT_FOUND;
                        }
                        for (;;) {
                            Object old = leaf.getValueAcquire();
                            if (old == OlcArtNode.TOMBSTONE) continue restart;
                            if (leaf.casValue(old, value)) return old;
                        }
                    }
                    InnerNode node = (InnerNode) cur;
                    long nv = node.readLockOrRestart();
                    if (nv < 0L || !parent.checkOrRestart(pv)) { Thread.onSpinWait(); continue restart; }
                    int pLen = node.prefixLen;
                    if (pLen > 0) {
                        if (depth + pLen > 4 || !matchIntPrefix(ordered, depth, pLen, node.prefix8)) {
                            if (!node.checkOrRestart(nv)) continue restart;
                            return NOT_FOUND;
                        }
                        depth += pLen;
                    }
                    if (depth >= 4) {
                        if (!node.checkOrRestart(nv)) continue restart;
                        return NOT_FOUND;
                    }
                    Object next = node.findChildSafe((ordered >>> ((3 - depth) << 3)) & 0xFF);
                    if (next == null) {
                        if (!node.checkOrRestart(nv)) continue restart;
                        return NOT_FOUND;
                    }
                    parent = node; pv = nv; cur = next; depth++;
                }
            }
        }
        if (keyKind == KIND_STRING && allFastKeys && isFastAscii((String) key)) {
            String s = (String) key;
            int sLen = s.length();
            restart:
            for (;;) {
                InnerNode parent = rootHolder;
                long pv = parent.readLockOrRestart();
                if (pv < 0L) { Thread.onSpinWait(); continue; }
                Object cur = rootHolder.child;
                if (cur == null) {
                    if (parent.checkOrRestart(pv)) return NOT_FOUND;
                    continue;
                }
                int depth = 0;
                for (;;) {
                    if (cur instanceof Leaf<?, ?> leaf) {
                        if (!s.equals(leaf.key)) {
                            if (!parent.checkOrRestart(pv)) continue restart;
                            return NOT_FOUND;
                        }
                        for (;;) {
                            Object old = leaf.getValueAcquire();
                            if (old == OlcArtNode.TOMBSTONE) continue restart;
                            if (leaf.casValue(old, value)) return old;
                        }
                    }
                    InnerNode node = (InnerNode) cur;
                    long nv = node.readLockOrRestart();
                    if (nv < 0L || !parent.checkOrRestart(pv)) { Thread.onSpinWait(); continue restart; }
                    int pLen = node.prefixLen;
                    if (pLen > 0) {
                        if (depth + pLen > sLen || !matchAsciiPrefix8(s, depth, pLen, node.prefix8)) {
                            if (!node.checkOrRestart(nv)) continue restart;
                            return NOT_FOUND;
                        }
                        depth += pLen;
                    }
                    Object next = node.findChildSafe((depth < sLen) ? s.charAt(depth) : 0);
                    if (next == null) {
                        if (!node.checkOrRestart(nv)) continue restart;
                        return NOT_FOUND;
                    }
                    parent = node; pv = nv; cur = next; depth++;
                }
            }
        }
        return NOT_FOUND;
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

    /** 100% lock-free replace: OLC descent to Leaf + atomic CAS on {@link Leaf#value}. */
    private Object replaceLoop(K key, Object expectedOld, V newValue) {
        int intOrd = (keyKind == KIND_INT) ? (((Integer) key).intValue() ^ Integer.MIN_VALUE) : 0;
        long longOrd = (keyKind == KIND_LONG) ? (((Long) key).longValue() ^ Long.MIN_VALUE) : 0L;
        boolean fastStr = (keyKind == KIND_STRING && allFastKeys && isFastAscii((String) key));
        String sKey = fastStr ? (String) key : null;
        int sLen = fastStr ? sKey.length() : 0;

        restart:
        for (;;) {
            if (fastStr && !allFastKeys) {
                fastStr = false;
                sKey = null;
            }
            InnerNode parent = rootHolder;
            long pv = parent.readLockOrRestart();
            if (pv < 0L) { Thread.onSpinWait(); continue; }
            Object cur = rootHolder.child;
            if (cur == null) {
                if (parent.checkOrRestart(pv)) return (expectedOld == ANY_EXPECTED) ? null : COND_MISMATCH;
                continue;
            }
            int depth = 0;
            for (;;) {
                if (cur instanceof Leaf<?, ?> leaf) {
                    if (!key.equals(leaf.key)) {
                        if (!parent.checkOrRestart(pv)) continue restart;
                        return (expectedOld == ANY_EXPECTED) ? null : COND_MISMATCH;
                    }
                    for (;;) {
                        Object old = leaf.getValueAcquire();
                        if (old == OlcArtNode.TOMBSTONE) {
                            continue restart;
                        }
                        if (expectedOld != ANY_EXPECTED && !expectedOld.equals(old)) {
                            if (!parent.checkOrRestart(pv)) continue restart;
                            return COND_MISMATCH;
                        }
                        if (leaf.casValue(old, newValue)) {
                            return old;
                        }
                    }
                }
                InnerNode node = (InnerNode) cur;
                long nv = node.readLockOrRestart();
                if (nv < 0L || !parent.checkOrRestart(pv)) {
                    Thread.onSpinWait();
                    continue restart;
                }
                int pLen = node.prefixLen;
                if (pLen > 0) {
                    long p8 = node.prefix8;
                    if (!matchPrefix8Dispatch(key, intOrd, longOrd, sKey, sLen, depth, pLen, p8)) {
                        if (!node.checkOrRestart(nv)) continue restart;
                        return (expectedOld == ANY_EXPECTED) ? null : COND_MISMATCH;
                    }
                    depth += pLen;
                }
                int b = byteAtDispatch(key, intOrd, longOrd, sKey, sLen, depth);
                if (b < 0) {
                    if (!node.checkOrRestart(nv)) continue restart;
                    return (expectedOld == ANY_EXPECTED) ? null : COND_MISMATCH;
                }
                Object next = node.findChildSafe(b);
                if (next == null) {
                    if (!node.checkOrRestart(nv)) continue restart;
                    return (expectedOld == ANY_EXPECTED) ? null : COND_MISMATCH;
                }
                parent = node;
                pv = nv;
                cur = next;
                depth++;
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
            if (fastStr && !allFastKeys) {
                fastStr = false;
                sKey = null;
            }
            InnerNode parent = rootHolder;
            long pv = parent.readLockOrRestart();
            if (pv < 0L) {
                Thread.onSpinWait();
                continue;
            }
            Object cur = rootHolder.child;
            if (cur == null) {
                if (!parent.upgradeToWriteLockOrRestart(pv)) {
                    Thread.onSpinWait();
                    continue;
                }
                rootHolder.child = new Leaf<>(key, value);
                parent.writeUnlock(pv + 1L);
                sizeAdder.increment();
                return null;
            }

            int parentByte = 0;
            int depth = 0;
            for (;;) {
                if (cur instanceof Leaf<?, ?> rawLeaf) {
                    Leaf<K, V> leaf = (Leaf<K, V>) rawLeaf;
                    if (key.equals(leaf.key)) {
                        for (;;) {
                            Object old = leaf.getValueAcquire();
                            if (old == OlcArtNode.TOMBSTONE) {
                                continue restart;
                            }
                            if (onlyIfAbsent) {
                                if (!parent.checkOrRestart(pv)) continue restart;
                                return (V) old;
                            }
                            if (leaf.casValue(old, value)) {
                                return (V) old;
                            }
                        }
                    }
                    // Different key -> split Leaf with a new Node4 under parent write lock
                    if (!parent.upgradeToWriteLockOrRestart(pv)) {
                        Thread.onSpinWait();
                        continue restart;
                    }
                    if (fastStr && !allFastKeys) {
                        parent.writeUnlock(pv + 1L);
                        continue restart;
                    }
                    int lcp = computeKeyLcp(leaf.key, key, intOrd, longOrd, sKey, sLen, depth);
                    int bOld = keyByteAt(leaf.key, depth + lcp);
                    int bNew = byteAtDispatch(key, intOrd, longOrd, sKey, sLen, depth + lcp);
                    long p8 = extractPrefix8Dispatch(key, intOrd, longOrd, sKey, sLen, depth, lcp);
                    Node4 n4 = Node4.ofPair(p8, lcp, bOld, leaf, bNew, new Leaf<>(key, value));
                    parent.replaceChild(parentByte, n4);
                    parent.writeUnlock(pv + 1L);
                    sizeAdder.increment();
                    return null;
                }

                InnerNode node = (InnerNode) cur;
                long nv = node.readLockOrRestart();
                if (nv < 0L || !parent.checkOrRestart(pv)) {
                    Thread.onSpinWait();
                    continue restart;
                }

                int pLen = node.prefixLen;
                if (pLen > 0) {
                    int mismatch = findPrefixMismatchSafe(node, nv, key, intOrd, longOrd, sKey, sLen, depth, pLen);
                    if (mismatch == -2) {
                        continue restart;
                    }
                    if (mismatch < pLen) {
                        Leaf<K, V> sample = findAnyLeafSafe(node);
                        if (sample == null || !node.checkOrRestart(nv)) {
                            continue restart;
                        }
                        if (!parent.upgradeToWriteLockOrRestart(pv)) {
                            Thread.onSpinWait();
                            continue restart;
                        }
                        if (!node.upgradeToWriteLockOrRestart(nv)) {
                            parent.writeUnlock(pv + 1L);
                            Thread.onSpinWait();
                            continue restart;
                        }
                        if (fastStr && !allFastKeys) {
                            node.writeUnlock(nv + 1L);
                            parent.writeUnlock(pv + 1L);
                            continue restart;
                        }
                        int bOld = keyByteAt(sample.key, depth + mismatch);
                        int bNew = byteAtDispatch(key, intOrd, longOrd, sKey, sLen, depth + mismatch);
                        long newP8 = extractPrefix8Dispatch(key, intOrd, longOrd, sKey, sLen, depth, mismatch);
                        int remLen = pLen - mismatch - 1;
                        node.prefixLen = remLen;
                        node.prefix8 = extractKeyPrefix8(sample.key, depth + mismatch + 1, remLen);
                        Node4 splitNode = Node4.ofPair(newP8, mismatch, bOld, node, bNew, new Leaf<>(key, value));
                        parent.replaceChild(parentByte, splitNode);
                        node.writeUnlock(nv + 1L);
                        parent.writeUnlock(pv + 1L);
                        sizeAdder.increment();
                        return null;
                    }
                    depth += pLen;
                }

                int b = byteAtDispatch(key, intOrd, longOrd, sKey, sLen, depth);
                Object next = node.findChildSafe(b);
                if (next == null) {
                    boolean full = isNodeFull(node);
                    if (!full) {
                        if (!node.upgradeToWriteLockOrRestart(nv)) {
                            Thread.onSpinWait();
                            continue restart;
                        }
                        addChildInPlace(node, b, new Leaf<>(key, value));
                        node.writeUnlock(nv + 1L);
                        sizeAdder.increment();
                        return null;
                    }
                    // Node is full -> grow under top-down (parent, node) locks and mark old node OBSOLETE
                    if (!parent.upgradeToWriteLockOrRestart(pv)) {
                        Thread.onSpinWait();
                        continue restart;
                    }
                    if (!node.upgradeToWriteLockOrRestart(nv)) {
                        parent.writeUnlock(pv + 1L);
                        Thread.onSpinWait();
                        continue restart;
                    }
                    InnerNode grown = growNodeWithChild(node, b, new Leaf<>(key, value));
                    parent.replaceChild(parentByte, grown);
                    node.writeUnlockObsolete(nv + 1L);
                    parent.writeUnlock(pv + 1L);
                    sizeAdder.increment();
                    return null;
                }

                parent = node;
                pv = nv;
                parentByte = b;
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
            if (fastStr && !allFastKeys) {
                fastStr = false;
                sKey = null;
            }
            InnerNode gp = null;
            long gpv = 0L;
            int gpByte = 0;

            InnerNode parent = rootHolder;
            long pv = parent.readLockOrRestart();
            if (pv < 0L) {
                Thread.onSpinWait();
                continue;
            }
            Object cur = rootHolder.child;
            if (cur == null) {
                if (parent.checkOrRestart(pv)) return null;
                continue;
            }

            int pByte = 0;
            int depth = 0;
            for (;;) {
                if (cur instanceof Leaf<?, ?> rawLeaf) {
                    Leaf<K, V> leaf = (Leaf<K, V>) rawLeaf;
                    if (!key.equals(leaf.key)) {
                        if (!parent.checkOrRestart(pv)) continue restart;
                        return null;
                    }
                    if (parent == rootHolder) {
                        if (!parent.upgradeToWriteLockOrRestart(pv)) {
                            Thread.onSpinWait();
                            continue restart;
                        }
                        if (expectedVal != ANY_EXPECTED && !expectedVal.equals(leaf.getValueAcquire())) {
                            parent.writeUnlock(pv + 1L);
                            return COND_MISMATCH;
                        }
                        Object old = leaf.getAndSetTombstone();
                        if (old == OlcArtNode.TOMBSTONE) {
                            parent.writeUnlock(pv + 1L);
                            continue restart;
                        }
                        rootHolder.child = null;
                        parent.writeUnlock(pv + 1L);
                        sizeAdder.decrement();
                        return old;
                    }

                    int pCnt = parent.count;
                    boolean needsStructural = willShrinkOrCollapse(parent, pCnt);
                    if (!needsStructural) {
                        if (!parent.upgradeToWriteLockOrRestart(pv)) {
                            Thread.onSpinWait();
                            continue restart;
                        }
                        if (expectedVal != ANY_EXPECTED && !expectedVal.equals(leaf.getValueAcquire())) {
                            parent.writeUnlock(pv + 1L);
                            return COND_MISMATCH;
                        }
                        Object old = leaf.getAndSetTombstone();
                        if (old == OlcArtNode.TOMBSTONE) {
                            parent.writeUnlock(pv + 1L);
                            continue restart;
                        }
                        removeChildInPlace(parent, pByte);
                        parent.writeUnlock(pv + 1L);
                        sizeAdder.decrement();
                        return old;
                    }

                    // Shrink or collapse -> strictly top-down lock order: gp FIRST, then parent
                    if (!gp.upgradeToWriteLockOrRestart(gpv)) {
                        Thread.onSpinWait();
                        continue restart;
                    }
                    if (!parent.upgradeToWriteLockOrRestart(pv)) {
                        gp.writeUnlock(gpv + 1L);
                        Thread.onSpinWait();
                        continue restart;
                    }
                    if (expectedVal != ANY_EXPECTED && !expectedVal.equals(leaf.getValueAcquire())) {
                        parent.writeUnlock(pv + 1L);
                        gp.writeUnlock(gpv + 1L);
                        return COND_MISMATCH;
                    }
                    Object old = leaf.getAndSetTombstone();
                    if (old == OlcArtNode.TOMBSTONE) {
                        parent.writeUnlock(pv + 1L);
                        gp.writeUnlock(gpv + 1L);
                        continue restart;
                    }

                    if (parent.kind == OlcArtNode.KIND_4 && parent.count == 2) {
                        Node4 n4 = (Node4) parent;
                        int[] sibByte = new int[1];
                        Object sibling = n4.survivingSibling(pByte, sibByte);
                        if (sibling instanceof InnerNode sibNode) {
                            long svLocked = sibNode.lockChildUnderParentLock();
                            int parentDepth = depth - 1 - n4.prefixLen;
                            int combinedLen = n4.prefixLen + 1 + sibNode.prefixLen;
                            Leaf<K, V> any = findAnyLeafUnderLock(sibNode);
                            sibNode.prefixLen = combinedLen;
                            sibNode.prefix8 = extractKeyPrefix8(any.key, parentDepth, combinedLen);
                            gp.replaceChild(gpByte, sibNode);
                            sibNode.writeUnlock(svLocked);
                        } else {
                            gp.replaceChild(gpByte, sibling);
                        }
                    } else if (parent.kind == OlcArtNode.KIND_4 && parent.count <= 1) {
                        gp.replaceChild(gpByte, null);
                    } else {
                        InnerNode shrunk = shrinkNodeWithout(parent, pByte);
                        gp.replaceChild(gpByte, shrunk);
                    }
                    parent.writeUnlockObsolete(pv + 1L);
                    gp.writeUnlock(gpv + 1L);
                    sizeAdder.decrement();
                    return old;
                }

                InnerNode node = (InnerNode) cur;
                long nv = node.readLockOrRestart();
                if (nv < 0L || !parent.checkOrRestart(pv)) {
                    Thread.onSpinWait();
                    continue restart;
                }
                int pLen = node.prefixLen;
                if (pLen > 0) {
                    long p8 = node.prefix8;
                    if (!matchPrefix8Dispatch(key, intOrd, longOrd, sKey, sLen, depth, pLen, p8)) {
                        if (!node.checkOrRestart(nv)) continue restart;
                        return null;
                    }
                    depth += pLen;
                }
                int b = byteAtDispatch(key, intOrd, longOrd, sKey, sLen, depth);
                if (b < 0) {
                    if (!node.checkOrRestart(nv)) continue restart;
                    return null;
                }
                Object next = node.findChildSafe(b);
                if (next == null) {
                    if (!node.checkOrRestart(nv)) continue restart;
                    return null;
                }

                gp = parent;
                gpv = pv;
                gpByte = pByte;
                parent = node;
                pv = nv;
                pByte = b;
                cur = next;
                depth++;
            }
        }
    }

    @Override
    public void clear() {
        for (;;) {
            long pv = rootHolder.readLockOrRestart();
            if (pv < 0L) {
                Thread.onSpinWait();
                continue;
            }
            if (!rootHolder.upgradeToWriteLockOrRestart(pv)) {
                Thread.onSpinWait();
                continue;
            }
            rootHolder.child = null;
            sizeAdder.reset();
            rootHolder.writeUnlock(pv + 1L);
            return;
        }
    }

    /* ===================== Lock-Free Ordered Operations ===================== */

    /** Returns the least key currently in the map, or throws {@link NoSuchElementException} if empty. */
    @SuppressWarnings("unchecked")
    public K firstKey() {
        restart:
        for (;;) {
            InnerNode parent = rootHolder;
            long pv = parent.readLockOrRestart();
            if (pv < 0L) { Thread.onSpinWait(); continue; }
            Object cur = rootHolder.child;
            if (cur == null) {
                if (parent.checkOrRestart(pv)) throw new NoSuchElementException();
                continue;
            }
            for (;;) {
                if (cur instanceof Leaf<?, ?> leaf) {
                    Object val = leaf.getValueAcquire();
                    if (!parent.checkOrRestart(pv) || val == OlcArtNode.TOMBSTONE) continue restart;
                    return (K) leaf.key;
                }
                InnerNode node = (InnerNode) cur;
                long nv = node.readLockOrRestart();
                if (nv < 0L || !parent.checkOrRestart(pv)) { Thread.onSpinWait(); continue restart; }
                Object next = node.firstChildSafe();
                if (next == null) {
                    if (!node.checkOrRestart(nv)) continue restart;
                    throw new NoSuchElementException();
                }
                parent = node;
                pv = nv;
                cur = next;
            }
        }
    }

    /** Returns the greatest key currently in the map, or throws {@link NoSuchElementException} if empty. */
    @SuppressWarnings("unchecked")
    public K lastKey() {
        restart:
        for (;;) {
            InnerNode parent = rootHolder;
            long pv = parent.readLockOrRestart();
            if (pv < 0L) { Thread.onSpinWait(); continue; }
            Object cur = rootHolder.child;
            if (cur == null) {
                if (parent.checkOrRestart(pv)) throw new NoSuchElementException();
                continue;
            }
            for (;;) {
                if (cur instanceof Leaf<?, ?> leaf) {
                    Object val = leaf.getValueAcquire();
                    if (!parent.checkOrRestart(pv) || val == OlcArtNode.TOMBSTONE) continue restart;
                    return (K) leaf.key;
                }
                InnerNode node = (InnerNode) cur;
                long nv = node.readLockOrRestart();
                if (nv < 0L || !parent.checkOrRestart(pv)) { Thread.onSpinWait(); continue restart; }
                Object next = node.lastChildSafe();
                if (next == null) {
                    if (!node.checkOrRestart(nv)) continue restart;
                    throw new NoSuchElementException();
                }
                parent = node;
                pv = nv;
                cur = next;
            }
        }
    }

    /** Returns the greatest key {@code <= target}, or {@code null} if none exists. */
    @SuppressWarnings("unchecked")
    public K floorKey(K target) {
        Objects.requireNonNull(target, "target");
        int[] outByte = new int[1];
        restart:
        for (;;) {
            InnerNode parent = rootHolder;
            long pv = parent.readLockOrRestart();
            if (pv < 0L) { Thread.onSpinWait(); continue; }
            Object cur = rootHolder.child;
            if (cur == null) {
                if (parent.checkOrRestart(pv)) return null;
                continue;
            }
            InnerNode fbNode = null;
            long fbVer = 0L;
            Object fbChild = null;

            int depth = 0;
            for (;;) {
                if (cur instanceof Leaf<?, ?> leaf) {
                    Object val = leaf.getValueAcquire();
                    if (!parent.checkOrRestart(pv) || val == OlcArtNode.TOMBSTONE) continue restart;
                    if (encoder.compare((K) leaf.key, target) <= 0) {
                        return (K) leaf.key;
                    }
                    if (fbChild == null) return null;
                    K res = maxLeafOptimistic(fbNode, fbVer, fbChild);
                    if (res == null) continue restart;
                    return res;
                }
                InnerNode node = (InnerNode) cur;
                long nv = node.readLockOrRestart();
                if (nv < 0L || !parent.checkOrRestart(pv)) { Thread.onSpinWait(); continue restart; }
                int pLen = node.prefixLen;
                if (pLen > 0) {
                    Leaf<K, V> sample = findAnyLeafSafe(node);
                    if (sample == null || !node.checkOrRestart(nv)) continue restart;
                    int cmp = compareKeySlice(sample.key, target, depth, pLen);
                    if (cmp < 0) {
                        K res = maxLeafOptimistic(parent, pv, node);
                        if (res == null) continue restart;
                        return res;
                    }
                    if (cmp > 0) {
                        if (fbChild == null) {
                            if (!node.checkOrRestart(nv)) continue restart;
                            return null;
                        }
                        K res = maxLeafOptimistic(fbNode, fbVer, fbChild);
                        if (res == null) continue restart;
                        return res;
                    }
                    depth += pLen;
                }
                int b = encoder.byteAt(target, depth);
                Object exact = node.findChildSafe(b);
                if (b > 0) {
                    Object pred = node.floorChildSafe(b - 1, outByte);
                    if (pred != null) {
                        fbNode = node;
                        fbVer = nv;
                        fbChild = pred;
                    }
                }
                if (exact != null) {
                    parent = node;
                    pv = nv;
                    cur = exact;
                    depth++;
                } else {
                    if (!node.checkOrRestart(nv)) continue restart;
                    if (fbChild == null) return null;
                    K res = maxLeafOptimistic(fbNode, fbVer, fbChild);
                    if (res == null) continue restart;
                    return res;
                }
            }
        }
    }

    /** Returns the least key {@code >= target}, or {@code null} if none exists. */
    @SuppressWarnings("unchecked")
    public K ceilingKey(K target) {
        Objects.requireNonNull(target, "target");
        int[] outByte = new int[1];
        restart:
        for (;;) {
            InnerNode parent = rootHolder;
            long pv = parent.readLockOrRestart();
            if (pv < 0L) { Thread.onSpinWait(); continue; }
            Object cur = rootHolder.child;
            if (cur == null) {
                if (parent.checkOrRestart(pv)) return null;
                continue;
            }
            InnerNode fbNode = null;
            long fbVer = 0L;
            Object fbChild = null;

            int depth = 0;
            for (;;) {
                if (cur instanceof Leaf<?, ?> leaf) {
                    Object val = leaf.getValueAcquire();
                    if (!parent.checkOrRestart(pv) || val == OlcArtNode.TOMBSTONE) continue restart;
                    if (encoder.compare((K) leaf.key, target) >= 0) {
                        return (K) leaf.key;
                    }
                    if (fbChild == null) return null;
                    K res = minLeafOptimistic(fbNode, fbVer, fbChild);
                    if (res == null) continue restart;
                    return res;
                }
                InnerNode node = (InnerNode) cur;
                long nv = node.readLockOrRestart();
                if (nv < 0L || !parent.checkOrRestart(pv)) { Thread.onSpinWait(); continue restart; }
                int pLen = node.prefixLen;
                if (pLen > 0) {
                    Leaf<K, V> sample = findAnyLeafSafe(node);
                    if (sample == null || !node.checkOrRestart(nv)) continue restart;
                    int cmp = compareKeySlice(sample.key, target, depth, pLen);
                    if (cmp > 0) {
                        K res = minLeafOptimistic(parent, pv, node);
                        if (res == null) continue restart;
                        return res;
                    }
                    if (cmp < 0) {
                        if (fbChild == null) {
                            if (!node.checkOrRestart(nv)) continue restart;
                            return null;
                        }
                        K res = minLeafOptimistic(fbNode, fbVer, fbChild);
                        if (res == null) continue restart;
                        return res;
                    }
                    depth += pLen;
                }
                int b = encoder.byteAt(target, depth);
                Object exact = node.findChildSafe(b);
                if (b < 255) {
                    Object succ = node.ceilChildSafe(b + 1, outByte);
                    if (succ != null) {
                        fbNode = node;
                        fbVer = nv;
                        fbChild = succ;
                    }
                }
                if (exact != null) {
                    parent = node;
                    pv = nv;
                    cur = exact;
                    depth++;
                } else {
                    if (!node.checkOrRestart(nv)) continue restart;
                    if (fbChild == null) return null;
                    K res = minLeafOptimistic(fbNode, fbVer, fbChild);
                    if (res == null) continue restart;
                    return res;
                }
            }
        }
    }

    @SuppressWarnings("unchecked")
    private K maxLeafOptimistic(InnerNode parent, long pv, Object cur) {
        for (;;) {
            if (cur instanceof Leaf<?, ?> leaf) {
                Object val = leaf.getValueAcquire();
                if (!parent.checkOrRestart(pv) || val == OlcArtNode.TOMBSTONE) return null;
                return (K) leaf.key;
            }
            InnerNode node = (InnerNode) cur;
            long nv = node.readLockOrRestart();
            if (nv < 0L || !parent.checkOrRestart(pv)) return null;
            Object next = node.lastChildSafe();
            if (next == null) return null;
            parent = node;
            pv = nv;
            cur = next;
        }
    }

    @SuppressWarnings("unchecked")
    private K minLeafOptimistic(InnerNode parent, long pv, Object cur) {
        for (;;) {
            if (cur instanceof Leaf<?, ?> leaf) {
                Object val = leaf.getValueAcquire();
                if (!parent.checkOrRestart(pv) || val == OlcArtNode.TOMBSTONE) return null;
                return (K) leaf.key;
            }
            InnerNode node = (InnerNode) cur;
            long nv = node.readLockOrRestart();
            if (nv < 0L || !parent.checkOrRestart(pv)) return null;
            Object next = node.firstChildSafe();
            if (next == null) return null;
            parent = node;
            pv = nv;
            cur = next;
        }
    }

    /* ===================== Weakly-Consistent Sorted forEach & EntrySet ===================== */

    @Override
    public void forEach(BiConsumer<? super K, ? super V> action) {
        Objects.requireNonNull(action);
        Object root = rootHolder.child;
        if (root != null) {
            // Flat reusable snapshot stack (avoids per-node int[]/Object[] allocation during DFS!)
            Object[] stack = new Object[512];
            int[] scratchKeys = new int[256];
            Object[] scratchChildren = new Object[256];
            int top = 0;
            stack[top++] = root;
            while (top > 0) {
                Object cur = stack[--top];
                if (cur instanceof Leaf<?, ?> leaf) {
                    Object val = leaf.getValueAcquire();
                    if (val != OlcArtNode.TOMBSTONE) {
                        @SuppressWarnings("unchecked")
                        K k = (K) leaf.key;
                        @SuppressWarnings("unchecked")
                        V v = (V) val;
                        action.accept(k, v);
                    }
                    continue;
                }
                InnerNode node = (InnerNode) cur;
                int cnt;
                for (;;) {
                    long nv = node.readLockOrRestart();
                    if (nv < 0L) {
                        if (node.isObsoleteAcquire()) {
                            cnt = 0;
                            break;
                        }
                        Thread.onSpinWait();
                        continue;
                    }
                    cnt = node.snapshotChildren(scratchKeys, scratchChildren);
                    if (node.checkOrRestart(nv)) {
                        break;
                    }
                    Thread.onSpinWait();
                }
                if (top + cnt > stack.length) {
                    stack = java.util.Arrays.copyOf(stack, Math.max(stack.length << 1, top + cnt));
                }
                // Push in reverse order so ascending lexicographic order is popped first
                for (int i = cnt - 1; i >= 0; i--) {
                    Object ch = scratchChildren[i];
                    if (ch != null) {
                        stack[top++] = ch;
                    }
                }
            }
        }
    }

    @Override
    public Set<Map.Entry<K, V>> entrySet() {
        return new AbstractSet<>() {
            @Override
            public int size() {
                return ConcurrentArtOlcMap.this.size();
            }

            @Override
            public void clear() {
                ConcurrentArtOlcMap.this.clear();
            }

            @Override
            public boolean contains(Object o) {
                if (!(o instanceof Map.Entry<?, ?> e) || e.getKey() == null || e.getValue() == null) {
                    return false;
                }
                return e.getValue().equals(ConcurrentArtOlcMap.this.get(e.getKey()));
            }

            @Override
            public boolean remove(Object o) {
                if (!(o instanceof Map.Entry<?, ?> e) || e.getKey() == null || e.getValue() == null) {
                    return false;
                }
                return ConcurrentArtOlcMap.this.remove(e.getKey(), e.getValue());
            }

            @Override
            public Iterator<Map.Entry<K, V>> iterator() {
                ArrayList<Map.Entry<K, V>> snap = new ArrayList<>(Math.max(16, ConcurrentArtOlcMap.this.size()));
                ConcurrentArtOlcMap.this.forEach((k, v) -> snap.add(new SimpleEntry<>(k, v)));
                return snap.iterator();
            }
        };
    }

    /* ===================== Node Structural Helpers ===================== */

    private static boolean isNodeFull(InnerNode node) {
        return switch (node.kind) {
            case OlcArtNode.KIND_4 -> node.count >= 4;
            case OlcArtNode.KIND_16 -> node.count >= 16;
            case OlcArtNode.KIND_48 -> node.count >= 48;
            default -> false;
        };
    }

    private static void addChildInPlace(InnerNode node, int b, Object child) {
        switch (node.kind) {
            case OlcArtNode.KIND_4 -> ((Node4) node).addChildInPlace(b, child);
            case OlcArtNode.KIND_16 -> ((Node16) node).addChildInPlace(b, child);
            case OlcArtNode.KIND_48 -> ((Node48) node).addChildInPlace(b, child);
            default -> ((Node256) node).addChildInPlace(b, child);
        }
    }

    private static InnerNode growNodeWithChild(InnerNode node, int b, Object child) {
        return switch (node.kind) {
            case OlcArtNode.KIND_4 -> ((Node4) node).growWithChild(b, child);
            case OlcArtNode.KIND_16 -> ((Node16) node).growWithChild(b, child);
            default -> ((Node48) node).growWithChild(b, child);
        };
    }

    private static boolean willShrinkOrCollapse(InnerNode node, int count) {
        return switch (node.kind) {
            case OlcArtNode.KIND_4 -> count <= 2;
            case OlcArtNode.KIND_16 -> count - 1 <= OlcArtNode.SHRINK_16_TO_4;
            case OlcArtNode.KIND_48 -> count - 1 <= OlcArtNode.SHRINK_48_TO_16;
            case OlcArtNode.KIND_256 -> count - 1 <= OlcArtNode.SHRINK_256_TO_48;
            default -> false;
        };
    }

    private static void removeChildInPlace(InnerNode node, int b) {
        switch (node.kind) {
            case OlcArtNode.KIND_4 -> ((Node4) node).removeChildInPlace(b);
            case OlcArtNode.KIND_16 -> ((Node16) node).removeChildInPlace(b);
            case OlcArtNode.KIND_48 -> ((Node48) node).removeChildInPlace(b);
            default -> ((Node256) node).removeChildInPlace(b);
        }
    }

    private static InnerNode shrinkNodeWithout(InnerNode node, int b) {
        return switch (node.kind) {
            case OlcArtNode.KIND_16 -> ((Node16) node).shrinkWithout(b);
            case OlcArtNode.KIND_48 -> ((Node48) node).shrinkWithout(b);
            default -> ((Node256) node).shrinkWithout(b);
        };
    }

    @SuppressWarnings("unchecked")
    private Leaf<K, V> findAnyLeafSafe(InnerNode start) {
        Object cur = start.firstChildSafe();
        int hops = 0;
        while (cur != null && hops++ < 512) {
            if (cur instanceof Leaf<?, ?> leaf) {
                return (Leaf<K, V>) leaf;
            }
            cur = ((InnerNode) cur).firstChildSafe();
        }
        return null;
    }

    private Leaf<K, V> findAnyLeafUnderLock(InnerNode lockedStart) {
        for (;;) {
            Leaf<K, V> leaf = findAnyLeafSafe(lockedStart);
            if (leaf != null) {
                return leaf;
            }
            Thread.onSpinWait();
        }
    }

    /* ===================== Prefix & Byte Encoding Helpers (0 B/op) ===================== */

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
            if (s.charAt(depth + i) != (int) ((p8 >>> ((7 - i) << 3)) & 0xFFL)) {
                return false;
            }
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

    private int findPrefixMismatchSafe(InnerNode node, long nv, K key, int intOrd, long longOrd,
                                       String sKey, int sLen, int depth, int pLen) {
        long p8 = node.prefix8;
        int check8 = Math.min(pLen, 8);
        for (int i = 0; i < check8; i++) {
            int kb = byteAtDispatch(key, intOrd, longOrd, sKey, sLen, depth + i);
            int pb = (int) ((p8 >>> ((7 - i) << 3)) & 0xFFL);
            if (kb != pb) {
                return node.checkOrRestart(nv) ? i : -2;
            }
        }
        if (pLen <= 8) {
            return pLen;
        }
        Leaf<K, V> sample = findAnyLeafSafe(node);
        if (sample == null || !node.checkOrRestart(nv)) {
            return -2;
        }
        for (int i = 8; i < pLen; i++) {
            int kb = byteAtDispatch(key, intOrd, longOrd, sKey, sLen, depth + i);
            int pb = keyByteAt(sample.key, depth + i);
            if (kb != pb) {
                return node.checkOrRestart(nv) ? i : -2;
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
            int eLen = es.length();
            int max = Math.min(eLen, sLen);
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

    private int compareKeySlice(K a, K b, int depth, int len) {
        for (int i = 0; i < len; i++) {
            int ab = encoder.byteAt(a, depth + i);
            int bb = encoder.byteAt(b, depth + i);
            if (ab != bb) return ab - bb;
        }
        return 0;
    }
}

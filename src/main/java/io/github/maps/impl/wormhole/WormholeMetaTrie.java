package io.github.maps.impl.wormhole;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.util.Arrays;

/**
 * Package-private internal structures for {@link WormholeMap}:
 * <ul>
 *   <li>{@link Leaf}: doubly-linked 64-entry sorted leaf with parallel {@code byte[] tags} and
 *       zero-false-positive 8-way SWAR lookup ({@code formal/wormhole/Wormhole/Bitmap256.lean}).</li>
 *   <li>{@link MetaNode}: 48-byte (0 B padding) MetaTrie hash-table entry with inline 16-byte
 *       big-endian prefix registers {@code (p0, p1)} ({@code formal/wormhole/Wormhole/Prefix16.lean}),
 *       eliminating {@code leftmost -> anchorBytes} pointer chasing on every probe of length &le; 16,
 *       while falling back to shared {@code leftmost.anchorBytes} for prefixes &gt; 16 bytes
 *       ({@code leftmost_prefix_bytes}), plus lazy 4&times;64-bit child bitmap ({@code Bitmap256}).</li>
 *   <li>{@link MetaTrieHT}: flat open-addressed power-of-2 prefix hash table with backward-shift
 *       deletion, monomorphic {@code route8}/{@code route16} fast paths ({@code longestPrefixLenCapped_eq},
 *       {@code metaTrieRoute_eq_targetLeafIdx}), and O(L) incremental split/merge updates
 *       ({@code metaTrieInsertGet_matches}, {@code metaTrieDeleteGet_matches}).</li>
 * </ul>
 */
final class WormholeMetaTrie {

    static final byte[] EMPTY_ANCHOR = new byte[0];

    private WormholeMetaTrie() {}

    /**
     * Sorted leaf node (40 B shallow, 0 B padding with compressed OOPs).
     */
    static final class Leaf {
        static final int MAX_LEAF_SIZE = 64;
        static final int MERGE_THRESHOLD = 32;
        static final int SPLIT_NEW_CAP = 48;

        private static final VarHandle LONG_LE =
                MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

        byte[] anchorBytes;
        Object[] keys;
        Object[] vals;
        byte[] tags;
        Leaf prev;
        Leaf next;
        int size;

        Leaf(byte[] anchorBytes, int capacity) {
            this.anchorBytes = anchorBytes;
            this.keys = new Object[capacity];
            this.vals = new Object[capacity];
            this.tags = new byte[capacity];
            this.size = 0;
        }

        static int roundUpCap(int needed) {
            if (needed <= 8) {
                return 8;
            }
            if (needed <= 16) {
                return 16;
            }
            if (needed <= 32) {
                return 32;
            }
            if (needed <= 48) {
                return 48;
            }
            return MAX_LEAF_SIZE;
        }

        /**
         * Zero-false-positive 8-way SWAR scan over {@code tags[0..size)} using the exact
         * borrow-free formula verified in {@code Wormhole.swarEqByte8_correct} (2x unrolled for ILP).
         */
        int findIndexSwar(Object key, byte tag) {
            long bcast = (tag & 0xFFL) * 0x0101_0101_0101_0101L;
            byte[] t = this.tags;
            Object[] ks = this.keys;
            int limit = (this.size + 7) & ~7;
            int off = 0;
            for (; off + 16 <= limit; off += 16) {
                long x0 = ((long) LONG_LE.get(t, off)) ^ bcast;
                long x1 = ((long) LONG_LE.get(t, off + 8)) ^ bcast;
                long eq0 = ~(((x0 & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | x0)
                        & 0x8080_8080_8080_8080L;
                long eq1 = ~(((x1 & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | x1)
                        & 0x8080_8080_8080_8080L;
                if ((eq0 | eq1) != 0L) {
                    while (eq0 != 0L) {
                        int idx = off + (Long.numberOfTrailingZeros(eq0) >>> 3);
                        if (key.equals(ks[idx])) {
                            return idx;
                        }
                        eq0 &= eq0 - 1L;
                    }
                    while (eq1 != 0L) {
                        int idx = off + 8 + (Long.numberOfTrailingZeros(eq1) >>> 3);
                        if (key.equals(ks[idx])) {
                            return idx;
                        }
                        eq1 &= eq1 - 1L;
                    }
                }
            }
            if (off < limit) {
                long x = ((long) LONG_LE.get(t, off)) ^ bcast;
                long eq = ~(((x & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | x)
                        & 0x8080_8080_8080_8080L;
                while (eq != 0L) {
                    int idx = off + (Long.numberOfTrailingZeros(eq) >>> 3);
                    if (key.equals(ks[idx])) {
                        return idx;
                    }
                    eq &= eq - 1L;
                }
            }
            return -1;
        }

        @SuppressWarnings("unchecked")
        <K> int findInsertionPoint(K key, WormholeKeyEncoder<K> enc) {
            Object[] ks = this.keys;
            int lo = 0;
            int hi = this.size;
            while (lo < hi) {
                int mid = (lo + hi) >>> 1;
                if (enc.compare((K) ks[mid], key) < 0) {
                    lo = mid + 1;
                } else {
                    hi = mid;
                }
            }
            return lo;
        }

        void ensureCapacity(int minCap) {
            if (keys.length >= minCap) {
                return;
            }
            int newCap = roundUpCap(minCap);
            keys = Arrays.copyOf(keys, newCap);
            vals = Arrays.copyOf(vals, newCap);
            tags = Arrays.copyOf(tags, newCap);
        }

        void insertAt(int pos, Object key, Object val, byte tag) {
            int n = this.size;
            ensureCapacity(n + 1);
            int move = n - pos;
            if (move > 0) {
                System.arraycopy(keys, pos, keys, pos + 1, move);
                System.arraycopy(vals, pos, vals, pos + 1, move);
                System.arraycopy(tags, pos, tags, pos + 1, move);
            }
            keys[pos] = key;
            vals[pos] = val;
            tags[pos] = tag;
            this.size = n + 1;
        }

        void removeAt(int pos) {
            int newSize = this.size - 1;
            int move = newSize - pos;
            if (move > 0) {
                System.arraycopy(keys, pos + 1, keys, pos, move);
                System.arraycopy(vals, pos + 1, vals, pos, move);
                System.arraycopy(tags, pos + 1, tags, pos, move);
            }
            keys[newSize] = null;
            vals[newSize] = null;
            tags[newSize] = 0;
            this.size = newSize;
        }

        @SuppressWarnings("unchecked")
        <K> Leaf splitAndInsert(int pos, K key, Object val, byte tag, WormholeKeyEncoder<K> enc) {
            final int leftSize = MAX_LEAF_SIZE >>> 1; // 32
            final int rightSize = MAX_LEAF_SIZE - leftSize + 1; // 33
            Leaf right = new Leaf(EMPTY_ANCHOR, SPLIT_NEW_CAP);
            if (pos < leftSize) {
                System.arraycopy(keys, leftSize - 1, right.keys, 0, rightSize);
                System.arraycopy(vals, leftSize - 1, right.vals, 0, rightSize);
                System.arraycopy(tags, leftSize - 1, right.tags, 0, rightSize);
                int move = (leftSize - 1) - pos;
                if (move > 0) {
                    System.arraycopy(keys, pos, keys, pos + 1, move);
                    System.arraycopy(vals, pos, vals, pos + 1, move);
                    System.arraycopy(tags, pos, tags, pos + 1, move);
                }
                keys[pos] = key;
                vals[pos] = val;
                tags[pos] = tag;
            } else {
                int rPos = pos - leftSize;
                if (rPos > 0) {
                    System.arraycopy(keys, leftSize, right.keys, 0, rPos);
                    System.arraycopy(vals, leftSize, right.vals, 0, rPos);
                    System.arraycopy(tags, leftSize, right.tags, 0, rPos);
                }
                right.keys[rPos] = key;
                right.vals[rPos] = val;
                right.tags[rPos] = tag;
                int tail = MAX_LEAF_SIZE - pos;
                if (tail > 0) {
                    System.arraycopy(keys, pos, right.keys, rPos + 1, tail);
                    System.arraycopy(vals, pos, right.vals, rPos + 1, tail);
                    System.arraycopy(tags, pos, right.tags, rPos + 1, tail);
                }
            }
            Arrays.fill(keys, leftSize, MAX_LEAF_SIZE, null);
            Arrays.fill(vals, leftSize, MAX_LEAF_SIZE, null);
            Arrays.fill(tags, leftSize, MAX_LEAF_SIZE, (byte) 0);
            this.size = leftSize;
            right.size = rightSize;
            right.anchorBytes = enc.shortestAnchor((K) keys[leftSize - 1], (K) right.keys[0]);

            Leaf oldNext = this.next;
            right.prev = this;
            right.next = oldNext;
            if (oldNext != null) {
                oldNext.prev = right;
            }
            this.next = right;
            return right;
        }

        void mergeFrom(Leaf right) {
            int rn = right.size;
            if (rn > 0) {
                ensureCapacity(this.size + rn);
                System.arraycopy(right.keys, 0, keys, this.size, rn);
                System.arraycopy(right.vals, 0, vals, this.size, rn);
                System.arraycopy(right.tags, 0, tags, this.size, rn);
                this.size += rn;
            }
            Leaf after = right.next;
            this.next = after;
            if (after != null) {
                after.prev = this;
            }
        }
    }

    /**
     * Compact 80-byte MetaTrie prefix node with inline 16-byte prefix registers AND inline 256-bit
     * child bitmap (zero {@code long[4]} heap indirection on every {@code prevSetBit} lookup):
     * <ul>
     *   <li>Header: 12 B</li>
     *   <li>{@code p0} (8 B), {@code p1} (8 B): inline 16-byte big-endian prefix ({@code Prefix16})</li>
     *   <li>{@code bm0..bm3} (32 B): inline 256-bit child-byte bitmap ({@code Bitmap256})</li>
     *   <li>{@code leftmost} (4 B), {@code rightmost} (4 B), {@code hash} (4 B), {@code meta} (4 B)</li>
     * </ul>
     */
    static final class MetaNode {
        private static final int IS_ANCHOR_BIT = 0x8000_0000;
        private static final int PREFIX_LEN_MASK = 0x7FFF_FFFF;

        final long p0;
        final long p1;
        long bm0;
        long bm1;
        long bm2;
        long bm3;
        Leaf leftmost;
        Leaf rightmost;
        final int hash;
        int meta;

        MetaNode(long p0, long p1, Leaf leftmost, Leaf rightmost, int hash, int prefixLen, boolean isAnchor) {
            this.p0 = p0;
            this.p1 = p1;
            this.leftmost = leftmost;
            this.rightmost = rightmost;
            this.hash = hash;
            this.meta = prefixLen | (isAnchor ? IS_ANCHOR_BIT : 0);
        }

        int prefixLen() {
            return meta & PREFIX_LEN_MASK;
        }

        boolean isAnchor() {
            return (meta & IS_ANCHOR_BIT) != 0;
        }

        void setAnchor(boolean anchor) {
            if (anchor) {
                meta |= IS_ANCHOR_BIT;
            } else {
                meta &= PREFIX_LEN_MASK;
            }
        }

        void setBit(int b) {
            long bit = 1L << (b & 63);
            switch (b >>> 6) {
                case 0 -> bm0 |= bit;
                case 1 -> bm1 |= bit;
                case 2 -> bm2 |= bit;
                default -> bm3 |= bit;
            }
        }

        void clearBit(int b) {
            long mask = ~(1L << (b & 63));
            switch (b >>> 6) {
                case 0 -> bm0 &= mask;
                case 1 -> bm1 &= mask;
                case 2 -> bm2 &= mask;
                default -> bm3 &= mask;
            }
        }

        /**
         * Returns the largest set byte {@code c < b}, or {@code -1} if none exists.
         * Zero heap indirection, zero array bounds checks, hardware LZCNT only.
         * Exact match with {@code Bitmap256.prevSetBit} in Lean 4.
         */
        int prevSetBit(int b) {
            if (b == 0) {
                return -1;
            }
            int w = b >>> 6;
            long mask = (b & 63) == 0 ? 0L : ((1L << (b & 63)) - 1L);
            if (w == 0) {
                long m = bm0 & mask;
                return m != 0L ? (63 - Long.numberOfLeadingZeros(m)) : -1;
            }
            if (w == 1) {
                long m = bm1 & mask;
                if (m != 0L) {
                    return 64 | (63 - Long.numberOfLeadingZeros(m));
                }
                return bm0 != 0L ? (63 - Long.numberOfLeadingZeros(bm0)) : -1;
            }
            if (w == 2) {
                long m = bm2 & mask;
                if (m != 0L) {
                    return 128 | (63 - Long.numberOfLeadingZeros(m));
                }
                if (bm1 != 0L) {
                    return 64 | (63 - Long.numberOfLeadingZeros(bm1));
                }
                return bm0 != 0L ? (63 - Long.numberOfLeadingZeros(bm0)) : -1;
            }
            long m = bm3 & mask;
            if (m != 0L) {
                return 192 | (63 - Long.numberOfLeadingZeros(m));
            }
            if (bm2 != 0L) {
                return 128 | (63 - Long.numberOfLeadingZeros(bm2));
            }
            if (bm1 != 0L) {
                return 64 | (63 - Long.numberOfLeadingZeros(bm1));
            }
            return bm0 != 0L ? (63 - Long.numberOfLeadingZeros(bm0)) : -1;
        }
    }


    /**
     * Flat open-addressed MetaTrie hash table with linear probing (load factor &le; 0.5)
     * and tombstone-free backward-shift deletion.
     */
    static final class MetaTrieHT {
        private MetaNode[] table;
        final MetaNode root;
        private int size;
        private int threshold;
        int maxAnchorLen;
        private long anchorLenSum;
        private int nonRootAnchors;
        private int hintLen;

        MetaTrieHT(Leaf head, int expectedMetaNodes) {
            int cap = tableSizeFor(expectedMetaNodes);
            this.table = new MetaNode[cap];
            this.threshold = cap >>> 1;
            int rootHash = WormholeKeyEncoder.hashPrefix8(0L, 0);
            this.root = new MetaNode(0L, 0L, head, head, rootHash, 0, true);
            this.maxAnchorLen = 0;
            this.anchorLenSum = 0L;
            this.nonRootAnchors = 0;
            this.hintLen = 0;
            putNew(this.root);
        }

        private static int tableSizeFor(int expectedNodes) {
            int needed = Math.max(16, expectedNodes << 1);
            int highest = Integer.highestOneBit(needed - 1);
            return Math.max(16, highest << 1);
        }

        /**
         * Monomorphic fast path for keys whose prefixes fit in 8 bytes ({@code INTEGER}, {@code LONG},
         * and short {@code STRING} anchors with {@code maxAnchorLen < 8}).
         * Zero virtual calls, zero {@code leftmost} / {@code anchorBytes} / {@code bitmap} dereferences!
         */
        Leaf route8(long k0, int keyLen) {
            MetaNode[] tab = this.table;
            int mask = tab.length - 1;
            int lo = 0;
            int hi = Math.min(keyLen, maxAnchorLen);
            MetaNode best = root;
            int hint = this.hintLen;
            if (hint > 0 && hint <= hi) {
                long mp0 = (hint == 8) ? k0 : (k0 & (-1L << ((8 - hint) << 3)));
                int h = WormholeKeyEncoder.hashPrefix8(mp0, hint);
                MetaNode m = getNode8(tab, mask, mp0, hint, h);
                if (m != null) {
                    lo = hint;
                    best = m;
                } else {
                    hi = hint - 1;
                }
            }
            while (lo < hi) {
                int mid = (lo + hi + 1) >>> 1;
                long mp0 = (mid == 8) ? k0 : (k0 & (-1L << ((8 - mid) << 3)));
                int h = WormholeKeyEncoder.hashPrefix8(mp0, mid);
                MetaNode m = getNode8(tab, mask, mp0, mid, h);
                if (m != null) {
                    lo = mid;
                    best = m;
                } else {
                    hi = mid - 1;
                }
            }
            if (lo < keyLen) {
                int nextByte = (int) ((k0 >>> ((7 - lo) << 3)) & 0xFFL);
                int prevByte = best.prevSetBit(nextByte);
                if (prevByte >= 0) {
                    long cp0 = best.p0 | ((long) prevByte << ((7 - lo) << 3));
                    int clen = lo + 1;
                    int ch = WormholeKeyEncoder.hashPrefix8(cp0, clen);
                    MetaNode child = getNode8(tab, mask, cp0, clen, ch);
                    return child.rightmost;
                }
            }
            return best.isAnchor() ? best.leftmost : best.leftmost.prev;
        }

        /**
         * Monomorphic fast path for keys with {@code 8 <= maxAnchorLen < 16} (e.g. {@code STRING}
         * datasets with shared prefixes). Starts with a read-only speculative probe at mean anchor
         * depth {@code hintLen}, cutting average probes from 4 to 2!
         */
        Leaf route16(long k0, long k1, int keyLen) {
            MetaNode[] tab = this.table;
            int mask = tab.length - 1;
            int lo = 0;
            int hi = Math.min(keyLen, maxAnchorLen);
            MetaNode best = root;
            int hint = this.hintLen;
            if (hint > 0 && hint <= hi) {
                MetaNode m;
                if (hint <= 8) {
                    long mp0 = (hint == 8) ? k0 : (k0 & (-1L << ((8 - hint) << 3)));
                    int h = WormholeKeyEncoder.hashPrefix8(mp0, hint);
                    m = getNode8(tab, mask, mp0, hint, h);
                } else {
                    long mp1 = (hint == 16) ? k1 : (k1 & (-1L << ((16 - hint) << 3)));
                    int h = WormholeKeyEncoder.hashPrefix16(k0, mp1, hint);
                    m = getNode16(tab, mask, k0, mp1, hint, h);
                }
                if (m != null) {
                    lo = hint;
                    best = m;
                } else {
                    hi = hint - 1;
                }
            }
            while (lo < hi) {
                int mid = (lo + hi + 1) >>> 1;
                MetaNode m;
                if (mid <= 8) {
                    long mp0 = (mid == 8) ? k0 : (k0 & (-1L << ((8 - mid) << 3)));
                    int h = WormholeKeyEncoder.hashPrefix8(mp0, mid);
                    m = getNode8(tab, mask, mp0, mid, h);
                } else {
                    long mp1 = (mid == 16) ? k1 : (k1 & (-1L << ((16 - mid) << 3)));
                    int h = WormholeKeyEncoder.hashPrefix16(k0, mp1, mid);
                    m = getNode16(tab, mask, k0, mp1, mid, h);
                }
                if (m != null) {
                    lo = mid;
                    best = m;
                } else {
                    hi = mid - 1;
                }
            }
            if (lo < keyLen) {
                int nextByte = (lo < 8)
                        ? (int) ((k0 >>> ((7 - lo) << 3)) & 0xFFL)
                        : (int) ((k1 >>> ((15 - lo) << 3)) & 0xFFL);
                int prevByte = best.prevSetBit(nextByte);
                if (prevByte >= 0) {
                    int clen = lo + 1;
                    MetaNode child;
                    if (lo < 8) {
                        long cp0 = best.p0 | ((long) prevByte << ((7 - lo) << 3));
                        int ch = WormholeKeyEncoder.hashPrefix8(cp0, clen);
                        child = getNode8(tab, mask, cp0, clen, ch);
                    } else {
                        long cp1 = best.p1 | ((long) prevByte << ((15 - lo) << 3));
                        int ch = WormholeKeyEncoder.hashPrefix16(best.p0, cp1, clen);
                        child = getNode16(tab, mask, best.p0, cp1, clen, ch);
                    }
                    return child.rightmost;
                }
            }
            return best.isAnchor() ? best.leftmost : best.leftmost.prev;
        }

        /**
         * Zero-allocation fast path for long ASCII strings ({@code maxAnchorLen >= 16}, e.g., URLs).
         * Combines speculative {@code hintLen} probing with incremental FNV continuation from
         * {@code (lo, accAtLo)} so binary-search steps after a {@code hintLen} hit only hash the
         * narrow suffix {@code [lo, mid)} and the final sibling jump costs a single multiply.
         */
        Leaf routeLongAscii(String s, int keyLen, long k0, long k1, int h16) {
            MetaNode[] tab = this.table;
            int mask = tab.length - 1;
            int lo = 0;
            int hi = Math.min(keyLen, maxAnchorLen);
            MetaNode best = root;
            int accAtLo = h16;

            int hint = this.hintLen;
            if (hint > 0 && hint <= hi) {
                MetaNode m;
                int hintAcc = h16;
                if (hint <= 8) {
                    long mp0 = (hint == 8) ? k0 : (k0 & (-1L << ((8 - hint) << 3)));
                    m = getNode8(tab, mask, mp0, hint, WormholeKeyEncoder.hashPrefix8(mp0, hint));
                } else if (hint <= 16) {
                    long mp1 = (hint == 16) ? k1 : (k1 & (-1L << ((16 - hint) << 3)));
                    m = getNode16(tab, mask, k0, mp1, hint, WormholeKeyEncoder.hashPrefix16(k0, mp1, hint));
                } else {
                    for (int i = 16; i < hint; i++) {
                        hintAcc = (hintAcc ^ s.charAt(i)) * WormholeKeyEncoder.FNV_PRIME;
                    }
                    int h = WormholeKeyEncoder.mix32(hintAcc ^ hint);
                    m = getNodeLongAscii(tab, mask, s, k0, k1, hint, h);
                }
                if (m != null) {
                    lo = hint;
                    best = m;
                    if (hint >= 16) {
                        accAtLo = hintAcc;
                    }
                } else {
                    hi = hint - 1;
                }
            }

            while (lo < hi) {
                int mid = (lo + hi + 1) >>> 1;
                MetaNode m;
                int midAcc = h16;
                if (mid <= 8) {
                    long mp0 = (mid == 8) ? k0 : (k0 & (-1L << ((8 - mid) << 3)));
                    m = getNode8(tab, mask, mp0, mid, WormholeKeyEncoder.hashPrefix8(mp0, mid));
                } else if (mid <= 16) {
                    long mp1 = (mid == 16) ? k1 : (k1 & (-1L << ((16 - mid) << 3)));
                    m = getNode16(tab, mask, k0, mp1, mid, WormholeKeyEncoder.hashPrefix16(k0, mp1, mid));
                } else {
                    int start = (lo >= 16) ? lo : 16;
                    midAcc = (lo >= 16) ? accAtLo : h16;
                    for (int i = start; i < mid; i++) {
                        midAcc = (midAcc ^ s.charAt(i)) * WormholeKeyEncoder.FNV_PRIME;
                    }
                    int h = WormholeKeyEncoder.mix32(midAcc ^ mid);
                    m = getNodeLongAscii(tab, mask, s, k0, k1, mid, h);
                }
                if (m != null) {
                    lo = mid;
                    best = m;
                    if (mid >= 16) {
                        accAtLo = midAcc;
                    }
                } else {
                    hi = mid - 1;
                }
            }

            if (lo < keyLen) {
                int nextByte = s.charAt(lo);
                int prevByte = best.prevSetBit(nextByte);
                if (prevByte >= 0) {
                    int clen = lo + 1;
                    MetaNode child;
                    if (lo < 8) {
                        long cp0 = best.p0 | ((long) prevByte << ((7 - lo) << 3));
                        child = getNode8(tab, mask, cp0, clen, WormholeKeyEncoder.hashPrefix8(cp0, clen));
                    } else if (lo < 16) {
                        long cp1 = best.p1 | ((long) prevByte << ((15 - lo) << 3));
                        child = getNode16(tab, mask, best.p0, cp1, clen,
                                WormholeKeyEncoder.hashPrefix16(best.p0, cp1, clen));
                    } else {
                        int ch = WormholeKeyEncoder.mix32(((accAtLo ^ prevByte) * WormholeKeyEncoder.FNV_PRIME) ^ clen);
                        child = getChildLongAscii(tab, mask, best, lo, prevByte, ch);
                    }
                    return child.rightmost;
                }
            }
            return best.isAnchor() ? best.leftmost : best.leftmost.prev;
        }

        private static MetaNode getNodeLongAscii(
                MetaNode[] tab, int mask, String s, long k0, long k1, int len, int hash) {
            int slot = hash & mask;
            MetaNode node;
            while ((node = tab[slot]) != null) {
                if (node.hash == hash && node.prefixLen() == len && node.p0 == k0 && node.p1 == k1) {
                    byte[] anchor = node.leftmost.anchorBytes;
                    boolean eq = true;
                    for (int i = len - 1; i >= 16; i--) {
                        if ((anchor[i] & 0xFF) != s.charAt(i)) {
                            eq = false;
                            break;
                        }
                    }
                    if (eq) {
                        return node;
                    }
                }
                slot = (slot + 1) & mask;
            }
            return null;
        }

        private static MetaNode getChildLongAscii(
                MetaNode[] tab, int mask, MetaNode parent, int parentLen, int childByte, int childHash) {
            int childLen = parentLen + 1;
            byte[] parentAnchor = parent.leftmost.anchorBytes;
            int slot = childHash & mask;
            MetaNode node;
            while ((node = tab[slot]) != null) {
                if (node.hash == childHash && node.prefixLen() == childLen
                        && node.p0 == parent.p0 && node.p1 == parent.p1) {
                    byte[] cand = node.leftmost.anchorBytes;
                    if ((cand[parentLen] & 0xFF) == childByte
                            && Arrays.equals(cand, 16, parentLen, parentAnchor, 16, parentLen)) {
                        return node;
                    }
                }
                slot = (slot + 1) & mask;
            }
            throw new IllegalStateException("Wormhole MetaTrie invariant violation: bitmap child missing");
        }

        /**
         * General fallback for non-ASCII UTF-8 strings or anchors longer than 16 bytes.
         */
        <K> Leaf routeGeneral(K key, WormholeKeyEncoder<K> enc) {
            int keyLen = enc.encodedLength(key);
            int lo = 0;
            int hi = Math.min(keyLen, maxAnchorLen);
            MetaNode best = root;
            while (lo < hi) {
                int mid = (lo + hi + 1) >>> 1;
                MetaNode m = getPrefixGeneral(key, mid, enc);
                if (m != null) {
                    lo = mid;
                    best = m;
                } else {
                    hi = mid - 1;
                }
            }
            if (lo < keyLen) {
                int nextByte = enc.byteAt(key, lo);
                int prevByte = best.prevSetBit(nextByte);
                if (prevByte >= 0) {
                    MetaNode child = getChildGeneral(best, lo, prevByte);
                    return child.rightmost;
                }
            }
            return best.isAnchor() ? best.leftmost : best.leftmost.prev;
        }

        private static MetaNode getNode8(MetaNode[] tab, int mask, long p0, int len, int hash) {
            int slot = hash & mask;
            MetaNode node;
            while ((node = tab[slot]) != null) {
                if (node.hash == hash && node.prefixLen() == len && node.p0 == p0) {
                    return node;
                }
                slot = (slot + 1) & mask;
            }
            return null;
        }

        private static MetaNode getNode16(MetaNode[] tab, int mask, long p0, long p1, int len, int hash) {
            int slot = hash & mask;
            MetaNode node;
            while ((node = tab[slot]) != null) {
                if (node.hash == hash && node.prefixLen() == len && node.p0 == p0 && node.p1 == p1) {
                    return node;
                }
                slot = (slot + 1) & mask;
            }
            return null;
        }

        private <K> MetaNode getPrefixGeneral(K key, int prefixLen, WormholeKeyEncoder<K> enc) {
            int hash = enc.prefixHash(key, prefixLen);
            MetaNode[] tab = this.table;
            int mask = tab.length - 1;
            int slot = hash & mask;
            MetaNode node;
            while ((node = tab[slot]) != null) {
                if (node.hash == hash
                        && node.prefixLen() == prefixLen
                        && enc.equalsPrefix(key, node.leftmost.anchorBytes, prefixLen)) {
                    return node;
                }
                slot = (slot + 1) & mask;
            }
            return null;
        }

        private MetaNode getChildGeneral(MetaNode parent, int parentLen, int childByte) {
            MetaNode[] tab = this.table;
            int mask = tab.length - 1;
            int childLen = parentLen + 1;
            if (parentLen < 8) {
                long cp0 = parent.p0 | ((long) childByte << ((7 - parentLen) << 3));
                int ch = WormholeKeyEncoder.hashPrefix8(cp0, childLen);
                MetaNode child = getNode8(tab, mask, cp0, childLen, ch);
                if (child != null) {
                    return child;
                }
            } else if (parentLen < 16) {
                long cp1 = parent.p1 | ((long) childByte << ((15 - parentLen) << 3));
                int ch = WormholeKeyEncoder.hashPrefix16(parent.p0, cp1, childLen);
                MetaNode child = getNode16(tab, mask, parent.p0, cp1, childLen, ch);
                if (child != null) {
                    return child;
                }
            } else {
                byte[] parentAnchor = parent.leftmost.anchorBytes;
                int h = WormholeKeyEncoder.hashPrefix16(parent.p0, parent.p1, 16);
                for (int i = 16; i < parentLen; i++) {
                    h = (h ^ (parentAnchor[i] & 0xFF)) * WormholeKeyEncoder.FNV_PRIME;
                }
                h = (h ^ childByte) * WormholeKeyEncoder.FNV_PRIME;
                int childHash = WormholeKeyEncoder.mix32(h ^ childLen);
                int slot = childHash & mask;
                MetaNode node;
                while ((node = tab[slot]) != null) {
                    if (node.hash == childHash && node.prefixLen() == childLen
                            && node.p0 == parent.p0 && node.p1 == parent.p1) {
                        byte[] cand = node.leftmost.anchorBytes;
                        if ((cand[parentLen] & 0xFF) == childByte
                                && Arrays.equals(cand, 16, parentLen, parentAnchor, 16, parentLen)) {
                            return node;
                        }
                    }
                    slot = (slot + 1) & mask;
                }
            }
            throw new IllegalStateException("Wormhole MetaTrie invariant violation: bitmap child missing");
        }

        private MetaNode getByBytes(byte[] anchor, int prefixLen, long p0, long p1, int hash) {
            MetaNode[] tab = this.table;
            int mask = tab.length - 1;
            if (prefixLen <= 8) {
                return getNode8(tab, mask, p0, prefixLen, hash);
            }
            if (prefixLen <= 16) {
                return getNode16(tab, mask, p0, p1, prefixLen, hash);
            }
            int slot = hash & mask;
            MetaNode node;
            while ((node = tab[slot]) != null) {
                if (node.hash == hash && node.prefixLen() == prefixLen
                        && node.p0 == p0 && node.p1 == p1
                        && Arrays.equals(anchor, 16, prefixLen, node.leftmost.anchorBytes, 16, prefixLen)) {
                    return node;
                }
                slot = (slot + 1) & mask;
            }
            return null;
        }

        private void putNew(MetaNode node) {
            if (size >= threshold) {
                resize();
            }
            MetaNode[] tab = this.table;
            int mask = tab.length - 1;
            int slot = node.hash & mask;
            while (tab[slot] != null) {
                slot = (slot + 1) & mask;
            }
            tab[slot] = node;
            size++;
        }

        private void resize() {
            MetaNode[] oldTab = this.table;
            int newCap = oldTab.length << 1;
            MetaNode[] newTab = new MetaNode[newCap];
            int mask = newCap - 1;
            for (MetaNode node : oldTab) {
                if (node != null) {
                    int slot = node.hash & mask;
                    while (newTab[slot] != null) {
                        slot = (slot + 1) & mask;
                    }
                    newTab[slot] = node;
                }
            }
            this.table = newTab;
            this.threshold = newCap >>> 1;
        }

        private void deleteByBytes(byte[] anchor, int prefixLen, long p0, long p1, int hash) {
            MetaNode[] tab = this.table;
            int mask = tab.length - 1;
            int slot = hash & mask;
            MetaNode node;
            while ((node = tab[slot]) != null) {
                if (node.hash == hash && node.prefixLen() == prefixLen
                        && node.p0 == p0 && node.p1 == p1
                        && (prefixLen <= 16 || Arrays.equals(anchor, 16, prefixLen, node.leftmost.anchorBytes, 16, prefixLen))) {
                    int hole = slot;
                    int cur = (hole + 1) & mask;
                    MetaNode moved;
                    while ((moved = tab[cur]) != null) {
                        int ideal = moved.hash & mask;
                        if (((cur - ideal) & mask) >= ((cur - hole) & mask)) {
                            tab[hole] = moved;
                            hole = cur;
                        }
                        cur = (cur + 1) & mask;
                    }
                    tab[hole] = null;
                    size--;
                    return;
                }
                slot = (slot + 1) & mask;
            }
        }
        /**
         * O(L) incremental split update after linking {@code right} immediately after {@code left}.
         * Exact mirror of {@code Wormhole.metaTrieInsertGet_matches}.
         */
        void insertAnchor(Leaf left, Leaf right, byte[] newAnchor) {
            Leaf oldNext = right.next;
            int anchorLen = newAnchor.length;
            if (anchorLen > maxAnchorLen) {
                maxAnchorLen = anchorLen;
            }
            anchorLenSum += anchorLen;
            nonRootAnchors++;
            int mean = (int) (anchorLenSum / nonRootAnchors);
            hintLen = Math.max(1, mean - 1);
            long fullP0 = WormholeKeyEncoder.packBytesBE64(newAnchor, 0, anchorLen);
            long fullP1 = anchorLen > 8 ? WormholeKeyEncoder.packBytesBE64(newAnchor, 8, anchorLen) : 0L;
            int longHashAcc = 0;

            for (int len = 0; len <= anchorLen; len++) {
                long p0;
                long p1;
                int hash;
                if (len == 0) {
                    p0 = 0L;
                    p1 = 0L;
                    hash = root.hash;
                } else if (len <= 8) {
                    p0 = (len == 8) ? fullP0 : (fullP0 & (-1L << ((8 - len) << 3)));
                    p1 = 0L;
                    hash = WormholeKeyEncoder.hashPrefix8(p0, len);
                } else if (len <= 16) {
                    p0 = fullP0;
                    p1 = (len == 16) ? fullP1 : (fullP1 & (-1L << ((16 - len) << 3)));
                    hash = WormholeKeyEncoder.hashPrefix16(p0, p1, len);
                    if (len == 16) {
                        longHashAcc = hash;
                    }
                } else {
                    p0 = fullP0;
                    p1 = fullP1;
                    longHashAcc = (longHashAcc ^ (newAnchor[len - 1] & 0xFF)) * WormholeKeyEncoder.FNV_PRIME;
                    hash = WormholeKeyEncoder.mix32(longHashAcc ^ len);
                }

                MetaNode u = (len == 0) ? root : getByBytes(newAnchor, len, p0, p1, hash);
                if (u == null) {
                    u = new MetaNode(p0, p1, right, right, hash, len, len == anchorLen);
                    if (len < anchorLen) {
                        u.setBit(newAnchor[len] & 0xFF);
                    }
                    putNew(u);
                } else {
                    if (u.rightmost == left) {
                        u.rightmost = right;
                    }
                    if (oldNext != null && u.leftmost == oldNext) {
                        u.leftmost = right;
                    }
                    if (len == anchorLen) {
                        u.setAnchor(true);
                    }
                    if (len < anchorLen) {
                        u.setBit(newAnchor[len] & 0xFF);
                    }
                }
            }
        }

        /**
         * O(L) incremental merge update after merging {@code right} into {@code left}
         * (with {@code oldNext} being {@code right}'s former next sibling).
         * Exact mirror of {@code Wormhole.metaTrieDeleteGet_matches}.
         */
        void deleteAnchor(Leaf left, Leaf right, Leaf oldNext, byte[] oldAnchor) {
            int anchorLen = oldAnchor.length;
            anchorLenSum -= anchorLen;
            nonRootAnchors--;
            hintLen = nonRootAnchors > 0 ? Math.max(1, (int) (anchorLenSum / nonRootAnchors) - 1) : 0;
            long fullP0 = WormholeKeyEncoder.packBytesBE64(oldAnchor, 0, anchorLen);
            long fullP1 = anchorLen > 8 ? WormholeKeyEncoder.packBytesBE64(oldAnchor, 8, anchorLen) : 0L;
            int longHashAcc = 0;
            MetaNode parent = null;

            for (int len = 0; len <= anchorLen; len++) {
                long p0;
                long p1;
                int hash;
                if (len == 0) {
                    p0 = 0L;
                    p1 = 0L;
                    hash = root.hash;
                } else if (len <= 8) {
                    p0 = (len == 8) ? fullP0 : (fullP0 & (-1L << ((8 - len) << 3)));
                    p1 = 0L;
                    hash = WormholeKeyEncoder.hashPrefix8(p0, len);
                } else if (len <= 16) {
                    p0 = fullP0;
                    p1 = (len == 16) ? fullP1 : (fullP1 & (-1L << ((16 - len) << 3)));
                    hash = WormholeKeyEncoder.hashPrefix16(p0, p1, len);
                    if (len == 16) {
                        longHashAcc = hash;
                    }
                } else {
                    p0 = fullP0;
                    p1 = fullP1;
                    longHashAcc = (longHashAcc ^ (oldAnchor[len - 1] & 0xFF)) * WormholeKeyEncoder.FNV_PRIME;
                    hash = WormholeKeyEncoder.mix32(longHashAcc ^ len);
                }

                MetaNode u = (len == 0) ? root : getByBytes(oldAnchor, len, p0, p1, hash);
                if (u.leftmost == right && u.rightmost == right) {
                    parent.clearBit(oldAnchor[len - 1] & 0xFF);
                    deleteByBytes(oldAnchor, len, p0, p1, hash);
                    for (int l = len + 1; l <= anchorLen; l++) {
                        long dp0;
                        long dp1;
                        int dhash;
                        if (l <= 8) {
                            dp0 = (l == 8) ? fullP0 : (fullP0 & (-1L << ((8 - l) << 3)));
                            dp1 = 0L;
                            dhash = WormholeKeyEncoder.hashPrefix8(dp0, l);
                        } else if (l <= 16) {
                            dp0 = fullP0;
                            dp1 = (l == 16) ? fullP1 : (fullP1 & (-1L << ((16 - l) << 3)));
                            dhash = WormholeKeyEncoder.hashPrefix16(dp0, dp1, l);
                            if (l == 16) {
                                longHashAcc = dhash;
                            }
                        } else {
                            dp0 = fullP0;
                            dp1 = fullP1;
                            longHashAcc = (longHashAcc ^ (oldAnchor[l - 1] & 0xFF)) * WormholeKeyEncoder.FNV_PRIME;
                            dhash = WormholeKeyEncoder.mix32(longHashAcc ^ l);
                        }
                        deleteByBytes(oldAnchor, l, dp0, dp1, dhash);
                    }
                    return;
                }
                if (u.leftmost == right) {
                    u.leftmost = oldNext;
                }
                if (u.rightmost == right) {
                    u.rightmost = left;
                }
                if (len == anchorLen) {
                    u.setAnchor(false);
                }
                parent = u;
            }
        }
    }
}

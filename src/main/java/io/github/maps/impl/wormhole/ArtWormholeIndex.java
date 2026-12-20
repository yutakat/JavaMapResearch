package io.github.maps.impl.wormhole;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.util.Arrays;

/**
 * Arena-packed Wormhole Leaf Arena + Path-Compressed Anchor ART ({@code ArtWormholeIndex}).
 *
 * <p>Implements the formally verified architecture from {@code formal/artwormhole/}:
 * <ul>
 *   <li><b>Doubly-linked 64-entry contiguous leaves</b> packed in chunked {@code Object[][]} /
 *       {@code byte[][]} slabs ({@code 88 B/leaf} including 64-byte SWAR {@code L_TAGS} and
 *       per-leaf {@code L_LCP} at offset 20) with O(1) intrusive free-list recycling.</li>
 *   <li><b>Path-compressed Anchor ART</b> ({@code Node4}/{@code Node16}/{@code Node48}/{@code Node256}
 *       with 256-bit {@code bm0..bm3} bitmaps on {@code Node48}/{@code Node256}) over only
 *       {@code ~N/50} leaf anchors, executing zero-backtracking {@code floorLeaf} proven exact in
 *       {@code ArtWormhole.AnchorArt.floorAnchor_root_spec}.</li>
 * </ul>
 */
final class ArtWormholeIndex {

    static final int MAX_LEAF_SIZE = 64;
    static final int MERGE_THRESHOLD = 32;

    static final VarHandle INT_LE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
    static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    // Leaf slab geometry: 64 leaves/chunk (4096 entries/chunk); 88 B per leaf
    static final int LEAF_SHIFT = 6;
    static final int LEAF_CHUNK = 1 << LEAF_SHIFT;
    static final int LEAF_MASK = LEAF_CHUNK - 1;
    static final int LEAF_STRIDE = 88;
    // Leaf slab field offsets
    static final int L_PREV = 0;
    static final int L_NEXT = 4;
    static final int L_SIZE = 8;
    static final int L_ANCHOR_OFF = 12;
    static final int L_ANCHOR_LEN = 16;
    static final int L_LCP = 20;   // Per-leaf common prefix length (verified in LexOrder.lean)
    static final int L_TAGS = 24;  // 64 bytes (8-byte aligned SWAR tags)

    // Leaf arenas
    Object[][] leafKeys;
    Object[][] leafVals;
    byte[][] leafSlab;
    int leafNext;
    int leafFree = -1;

    // Contiguous anchor byte arena (padded with +8 trailing bytes for safe reads)
    byte[] anchorArena;
    int anchorPos;

    // Anchor ART root (null if empty; AnchorLeaf if 1 leaf; InnerNode if >= 2 leaves)
    Object artRoot;

    ArtWormholeIndex() {
    }

    /* ===================== Leaf Arena Operations ===================== */

    int allocLeaf(int initialLeaf0Cap) {
        if (leafFree >= 0) {
            int id = leafFree;
            byte[] slab = leafSlab[id >>> LEAF_SHIFT];
            int base = (id & LEAF_MASK) * LEAF_STRIDE;
            leafFree = (int) INT_LE.get(slab, base + L_PREV);
            Arrays.fill(slab, base, base + LEAF_STRIDE, (byte) 0);
            INT_LE.set(slab, base + L_PREV, -1);
            INT_LE.set(slab, base + L_NEXT, -1);
            return id;
        }
        int id = leafNext++;
        int chunkIdx = id >>> LEAF_SHIFT;
        int local = id & LEAF_MASK;
        if (leafSlab == null) {
            leafSlab = new byte[4][];
            leafKeys = new Object[4][];
            leafVals = new Object[4][];
            leafSlab[0] = new byte[LEAF_STRIDE];
            int cap0 = roundUpLeaf0Cap(initialLeaf0Cap);
            leafKeys[0] = new Object[cap0];
            leafVals[0] = new Object[cap0];
        } else if (chunkIdx == 0) {
            int curLeaves = leafSlab[0].length / LEAF_STRIDE;
            if (local >= curLeaves) {
                int newLeaves = Math.min(LEAF_CHUNK, Math.max(2, curLeaves << 2));
                leafSlab[0] = Arrays.copyOf(leafSlab[0], newLeaves * LEAF_STRIDE);
                int newEntryCap = newLeaves << 6;
                leafKeys[0] = Arrays.copyOf(leafKeys[0], newEntryCap);
                leafVals[0] = Arrays.copyOf(leafVals[0], newEntryCap);
            }
        } else {
            if (chunkIdx >= leafSlab.length) {
                int newLen = leafSlab.length << 1;
                leafSlab = Arrays.copyOf(leafSlab, newLen);
                leafKeys = Arrays.copyOf(leafKeys, newLen);
                leafVals = Arrays.copyOf(leafVals, newLen);
            }
            if (leafSlab[chunkIdx] == null) {
                leafSlab[chunkIdx] = new byte[LEAF_CHUNK * LEAF_STRIDE];
                leafKeys[chunkIdx] = new Object[LEAF_CHUNK << 6];
                leafVals[chunkIdx] = new Object[LEAF_CHUNK << 6];
            }
        }
        byte[] slab = leafSlab[chunkIdx];
        int base = local * LEAF_STRIDE;
        INT_LE.set(slab, base + L_PREV, -1);
        INT_LE.set(slab, base + L_NEXT, -1);
        return id;
    }

    void preallocateLeaves(int leafCount) {
        if (leafCount <= 0) {
            return;
        }
        int chunks = (leafCount + LEAF_CHUNK - 1) >>> LEAF_SHIFT;
        leafSlab = new byte[Math.max(4, chunks)][];
        leafKeys = new Object[Math.max(4, chunks)][];
        leafVals = new Object[Math.max(4, chunks)][];
        for (int c = 0; c < chunks; c++) {
            int inChunk = (c == chunks - 1) ? (leafCount - (c << LEAF_SHIFT)) : LEAF_CHUNK;
            int alloc = (c == 0 && leafCount < LEAF_CHUNK) ? inChunk : LEAF_CHUNK;
            leafSlab[c] = new byte[alloc * LEAF_STRIDE];
            leafKeys[c] = new Object[alloc << 6];
            leafVals[c] = new Object[alloc << 6];
        }
    }

    void ensureLeaf0Capacity(int minEntries) {
        int curCap = leafKeys[0].length;
        if (minEntries <= curCap) {
            return;
        }
        int newCap = Math.min(MAX_LEAF_SIZE, Math.max(curCap << 1, roundUpLeaf0Cap(minEntries)));
        leafKeys[0] = Arrays.copyOf(leafKeys[0], newCap);
        leafVals[0] = Arrays.copyOf(leafVals[0], newCap);
    }

    private static int roundUpLeaf0Cap(int n) {
        if (n <= 4) return 4;
        if (n <= 8) return 8;
        if (n <= 16) return 16;
        if (n <= 32) return 32;
        return MAX_LEAF_SIZE;
    }

    void freeLeaf(int id) {
        int chunkIdx = id >>> LEAF_SHIFT;
        int local = id & LEAF_MASK;
        int kBase = local << 6;
        Arrays.fill(leafKeys[chunkIdx], kBase, kBase + MAX_LEAF_SIZE, null);
        Arrays.fill(leafVals[chunkIdx], kBase, kBase + MAX_LEAF_SIZE, null);
        byte[] slab = leafSlab[chunkIdx];
        int base = local * LEAF_STRIDE;
        INT_LE.set(slab, base + L_PREV, leafFree);
        INT_LE.set(slab, base + L_NEXT, -1);
        INT_LE.set(slab, base + L_SIZE, 0);
        leafFree = id;
    }

    int getLeafPrev(int id) {
        return (int) INT_LE.get(leafSlab[id >>> LEAF_SHIFT], (id & LEAF_MASK) * LEAF_STRIDE + L_PREV);
    }

    void setLeafPrev(int id, int prev) {
        INT_LE.set(leafSlab[id >>> LEAF_SHIFT], (id & LEAF_MASK) * LEAF_STRIDE + L_PREV, prev);
    }

    int getLeafNext(int id) {
        return (int) INT_LE.get(leafSlab[id >>> LEAF_SHIFT], (id & LEAF_MASK) * LEAF_STRIDE + L_NEXT);
    }

    void setLeafNext(int id, int next) {
        INT_LE.set(leafSlab[id >>> LEAF_SHIFT], (id & LEAF_MASK) * LEAF_STRIDE + L_NEXT, next);
    }

    int getLeafSize(int id) {
        return (int) INT_LE.get(leafSlab[id >>> LEAF_SHIFT], (id & LEAF_MASK) * LEAF_STRIDE + L_SIZE);
    }

    void setLeafSize(int id, int sz) {
        INT_LE.set(leafSlab[id >>> LEAF_SHIFT], (id & LEAF_MASK) * LEAF_STRIDE + L_SIZE, sz);
    }

    int getLeafAnchorOff(int id) {
        return (int) INT_LE.get(leafSlab[id >>> LEAF_SHIFT], (id & LEAF_MASK) * LEAF_STRIDE + L_ANCHOR_OFF);
    }

    int getLeafAnchorLen(int id) {
        return (int) INT_LE.get(leafSlab[id >>> LEAF_SHIFT], (id & LEAF_MASK) * LEAF_STRIDE + L_ANCHOR_LEN);
    }

    int getLeafLcp(int id) {
        return (int) INT_LE.get(leafSlab[id >>> LEAF_SHIFT], (id & LEAF_MASK) * LEAF_STRIDE + L_LCP);
    }

    void setLeafLcp(int id, int lcp) {
        INT_LE.set(leafSlab[id >>> LEAF_SHIFT], (id & LEAF_MASK) * LEAF_STRIDE + L_LCP, lcp);
    }

    int setLeafAnchor(int id, byte[] anchor) {
        int len = anchor.length;
        int off = 0;
        if (len > 0) {
            if (anchorArena == null) {
                anchorArena = new byte[Math.max(256, len + 16)];
            } else if (anchorPos + len + 8 > anchorArena.length) {
                anchorArena = Arrays.copyOf(anchorArena, Math.max(anchorArena.length << 1, anchorPos + len + 16));
            }
            off = anchorPos;
            System.arraycopy(anchor, 0, anchorArena, off, len);
            anchorPos += len;
        }
        byte[] slab = leafSlab[id >>> LEAF_SHIFT];
        int base = (id & LEAF_MASK) * LEAF_STRIDE;
        INT_LE.set(slab, base + L_ANCHOR_OFF, off);
        INT_LE.set(slab, base + L_ANCHOR_LEN, len);
        return off;
    }

    /* ===================== Anchor ART Node Hierarchy ===================== */

    static final class AnchorLeaf {
        final int leafId;
        final int anchorOff;
        final int anchorLen;

        AnchorLeaf(int leafId, int anchorOff, int anchorLen) {
            this.leafId = leafId;
            this.anchorOff = anchorOff;
            this.anchorLen = anchorLen;
        }
    }

    abstract static class InnerNode {
        int prefOff;
        int prefLen;
        long pref8;       // First min(prefLen, 8) prefix bytes big-endian for fast compare
        int endLeafId = -1; // >= 0 if an anchor ends right after this node's prefix

        void setPrefix(byte[] arena, int off, int len) {
            this.prefOff = off;
            this.prefLen = len;
            long p = 0L;
            int lim = Math.min(len, 8);
            for (int i = 0; i < lim; i++) {
                p = (p << 8) | (arena[off + i] & 0xFFL);
            }
            this.pref8 = p << ((8 - lim) << 3);
        }

        abstract int childCount();
        abstract Object findExact(int b);
        /** Returns child strictly less than {@code b}, or {@code null} if none. */
        abstract Object findPrevChild(int b);
        abstract Object leftmostChild();
        abstract Object rightmostChild();
        abstract InnerNode putChild(int b, Object child);
        abstract InnerNode removeChild(int b);
        abstract Object onlyRemainingChild();
        abstract int onlyRemainingByte();
    }

    static final class Node4 extends InnerNode {
        int keys; // Up to 4 sorted unsigned bytes packed in bytes 0..3 (LE: byte i at shift i*8)
        Object c0, c1, c2, c3;
        byte count;

        private int keyAt(int i) {
            return (keys >>> (i << 3)) & 0xFF;
        }

        private Object childAt(int i) {
            return switch (i) {
                case 0 -> c0;
                case 1 -> c1;
                case 2 -> c2;
                default -> c3;
            };
        }

        private void setChildAt(int i, Object v) {
            switch (i) {
                case 0 -> c0 = v;
                case 1 -> c1 = v;
                case 2 -> c2 = v;
                default -> c3 = v;
            }
        }

        @Override int childCount() { return count; }

        @Override
        Object findExact(int b) {
            int n = count;
            int ks = keys;
            if (n > 0 && (ks & 0xFF) == b) return c0;
            if (n > 1 && ((ks >>> 8) & 0xFF) == b) return c1;
            if (n > 2 && ((ks >>> 16) & 0xFF) == b) return c2;
            if (n > 3 && ((ks >>> 24) & 0xFF) == b) return c3;
            return null;
        }

        @Override
        Object findPrevChild(int b) {
            int n = count;
            int ks = keys;
            Object prev = null;
            if (n > 0 && (ks & 0xFF) < b) prev = c0; else return prev;
            if (n > 1 && ((ks >>> 8) & 0xFF) < b) prev = c1; else return prev;
            if (n > 2 && ((ks >>> 16) & 0xFF) < b) prev = c2; else return prev;
            if (n > 3 && ((ks >>> 24) & 0xFF) < b) prev = c3;
            return prev;
        }

        @Override Object leftmostChild() { return count > 0 ? c0 : null; }
        @Override Object rightmostChild() { return count > 0 ? childAt(count - 1) : null; }
        @Override Object onlyRemainingChild() { return c0; }
        @Override int onlyRemainingByte() { return keys & 0xFF; }

        @Override
        InnerNode putChild(int b, Object child) {
            int n = count;
            for (int i = 0; i < n; i++) {
                int k = keyAt(i);
                if (k == b) {
                    setChildAt(i, child);
                    return this;
                }
                if (b < k) {
                    if (n == 4) {
                        return growTo16().putChild(b, child);
                    }
                    for (int j = n; j > i; j--) {
                        setChildAt(j, childAt(j - 1));
                    }
                    setChildAt(i, child);
                    int lowMask = (i == 0) ? 0 : ((1 << (i << 3)) - 1);
                    int low = keys & lowMask;
                    int high = (keys & ~lowMask) << 8;
                    keys = low | (b << (i << 3)) | high;
                    count = (byte) (n + 1);
                    return this;
                }
            }
            if (n == 4) {
                return growTo16().putChild(b, child);
            }
            setChildAt(n, child);
            keys |= (b << (n << 3));
            count = (byte) (n + 1);
            return this;
        }

        @Override
        InnerNode removeChild(int b) {
            int n = count;
            for (int i = 0; i < n; i++) {
                if (keyAt(i) == b) {
                    for (int j = i; j < n - 1; j++) {
                        setChildAt(j, childAt(j + 1));
                    }
                    setChildAt(n - 1, null);
                    int lowMask = (i == 0) ? 0 : ((1 << (i << 3)) - 1);
                    int low = keys & lowMask;
                    int high = (i == 3) ? 0 : ((keys >>> 8) & ~lowMask);
                    keys = low | high;
                    count = (byte) (n - 1);
                    return this;
                }
            }
            return this;
        }

        private Node16 growTo16() {
            Node16 n16 = new Node16();
            n16.copyHeaderFrom(this);
            n16.keys[0] = (byte) (keys & 0xFF);
            n16.keys[1] = (byte) ((keys >>> 8) & 0xFF);
            n16.keys[2] = (byte) ((keys >>> 16) & 0xFF);
            n16.keys[3] = (byte) ((keys >>> 24) & 0xFF);
            n16.children[0] = c0;
            n16.children[1] = c1;
            n16.children[2] = c2;
            n16.children[3] = c3;
            n16.count = 4;
            return n16;
        }
    }

    static final class Node16 extends InnerNode {
        final byte[] keys = new byte[16];
        final Object[] children = new Object[16];
        byte count;

        void copyHeaderFrom(InnerNode src) {
            this.prefOff = src.prefOff;
            this.prefLen = src.prefLen;
            this.pref8 = src.pref8;
            this.endLeafId = src.endLeafId;
        }

        @Override int childCount() { return count; }

        @Override
        Object findExact(int b) {
            int lo = 0;
            int hi = count - 1;
            byte[] ks = this.keys;
            while (lo <= hi) {
                int mid = (lo + hi) >>> 1;
                int k = ks[mid] & 0xFF;
                if (k < b) lo = mid + 1;
                else if (k > b) hi = mid - 1;
                else return children[mid];
            }
            return null;
        }

        @Override
        Object findPrevChild(int b) {
            int lo = 0;
            int hi = count;
            byte[] ks = this.keys;
            while (lo < hi) {
                int mid = (lo + hi) >>> 1;
                if ((ks[mid] & 0xFF) < b) lo = mid + 1;
                else hi = mid;
            }
            return lo > 0 ? children[lo - 1] : null;
        }

        @Override Object leftmostChild() { return count > 0 ? children[0] : null; }
        @Override Object rightmostChild() { return count > 0 ? children[count - 1] : null; }
        @Override Object onlyRemainingChild() { return children[0]; }
        @Override int onlyRemainingByte() { return keys[0] & 0xFF; }

        @Override
        InnerNode putChild(int b, Object child) {
            int n = count;
            int pos = 0;
            while (pos < n) {
                int k = keys[pos] & 0xFF;
                if (k == b) {
                    children[pos] = child;
                    return this;
                }
                if (b < k) break;
                pos++;
            }
            if (n == 16) {
                return growTo48().putChild(b, child);
            }
            System.arraycopy(keys, pos, keys, pos + 1, n - pos);
            System.arraycopy(children, pos, children, pos + 1, n - pos);
            keys[pos] = (byte) b;
            children[pos] = child;
            count = (byte) (n + 1);
            return this;
        }

        @Override
        InnerNode removeChild(int b) {
            int n = count;
            for (int i = 0; i < n; i++) {
                if ((keys[i] & 0xFF) == b) {
                    System.arraycopy(keys, i + 1, keys, i, n - i - 1);
                    System.arraycopy(children, i + 1, children, i, n - i - 1);
                    children[n - 1] = null;
                    count = (byte) (n - 1);
                    if (count <= 3) {
                        return shrinkTo4();
                    }
                    return this;
                }
            }
            return this;
        }

        private Node4 shrinkTo4() {
            Node4 n4 = new Node4();
            n4.prefOff = prefOff;
            n4.prefLen = prefLen;
            n4.pref8 = pref8;
            n4.endLeafId = endLeafId;
            int ks = 0;
            for (int i = 0; i < count; i++) {
                ks |= (keys[i] & 0xFF) << (i << 3);
                switch (i) {
                    case 0 -> n4.c0 = children[0];
                    case 1 -> n4.c1 = children[1];
                    case 2 -> n4.c2 = children[2];
                    default -> n4.c3 = children[3];
                }
            }
            n4.keys = ks;
            n4.count = count;
            return n4;
        }

        private Node48 growTo48() {
            Node48 n48 = new Node48();
            n48.prefOff = prefOff;
            n48.prefLen = prefLen;
            n48.pref8 = pref8;
            n48.endLeafId = endLeafId;
            for (int i = 0; i < 16; i++) {
                int kb = keys[i] & 0xFF;
                n48.index[kb] = (byte) (i + 1);
                n48.children[i] = children[i];
                n48.setBit(kb);
            }
            n48.count = 16;
            return n48;
        }
    }

    abstract static class BitmapNode extends InnerNode {
        long bm0, bm1, bm2, bm3;

        void setBit(int b) {
            long m = 1L << (b & 63);
            switch (b >>> 6) {
                case 0 -> bm0 |= m;
                case 1 -> bm1 |= m;
                case 2 -> bm2 |= m;
                default -> bm3 |= m;
            }
        }

        void clearBit(int b) {
            long m = ~(1L << (b & 63));
            switch (b >>> 6) {
                case 0 -> bm0 &= m;
                case 1 -> bm1 &= m;
                case 2 -> bm2 &= m;
                default -> bm3 &= m;
            }
        }

        int firstBit() {
            if (bm0 != 0L) return Long.numberOfTrailingZeros(bm0);
            if (bm1 != 0L) return 64 + Long.numberOfTrailingZeros(bm1);
            if (bm2 != 0L) return 128 + Long.numberOfTrailingZeros(bm2);
            if (bm3 != 0L) return 192 + Long.numberOfTrailingZeros(bm3);
            return -1;
        }

        int lastBit() {
            if (bm3 != 0L) return 192 + (63 - Long.numberOfLeadingZeros(bm3));
            if (bm2 != 0L) return 128 + (63 - Long.numberOfLeadingZeros(bm2));
            if (bm1 != 0L) return 64 + (63 - Long.numberOfLeadingZeros(bm1));
            if (bm0 != 0L) return 63 - Long.numberOfLeadingZeros(bm0);
            return -1;
        }

        /** Greatest set bit strictly less than {@code b}, or {@code -1} if none. */
        int prevBit(int b) {
            if (b <= 0) return -1;
            int w = b >>> 6;
            int bit = b & 63;
            long mask = (bit == 0) ? 0L : ((1L << bit) - 1L);
            if (w == 3) {
                long v = bm3 & mask;
                if (v != 0L) return 192 + (63 - Long.numberOfLeadingZeros(v));
                if (bm2 != 0L) return 128 + (63 - Long.numberOfLeadingZeros(bm2));
                if (bm1 != 0L) return 64 + (63 - Long.numberOfLeadingZeros(bm1));
                if (bm0 != 0L) return 63 - Long.numberOfLeadingZeros(bm0);
                return -1;
            }
            if (w == 2) {
                long v = bm2 & mask;
                if (v != 0L) return 128 + (63 - Long.numberOfLeadingZeros(v));
                if (bm1 != 0L) return 64 + (63 - Long.numberOfLeadingZeros(bm1));
                if (bm0 != 0L) return 63 - Long.numberOfLeadingZeros(bm0);
                return -1;
            }
            if (w == 1) {
                long v = bm1 & mask;
                if (v != 0L) return 64 + (63 - Long.numberOfLeadingZeros(v));
                if (bm0 != 0L) return 63 - Long.numberOfLeadingZeros(bm0);
                return -1;
            }
            long v = bm0 & mask;
            return v != 0L ? (63 - Long.numberOfLeadingZeros(v)) : -1;
        }
    }

    static final class Node48 extends BitmapNode {
        final byte[] index = new byte[256]; // 1..48; 0 = empty
        final Object[] children = new Object[48];
        byte count;

        @Override int childCount() { return count; }

        @Override
        Object findExact(int b) {
            int idx = index[b] & 0xFF;
            return idx != 0 ? children[idx - 1] : null;
        }

        @Override
        Object findPrevChild(int b) {
            int pb = prevBit(b);
            return pb >= 0 ? children[(index[pb] & 0xFF) - 1] : null;
        }

        @Override
        Object leftmostChild() {
            int fb = firstBit();
            return fb >= 0 ? children[(index[fb] & 0xFF) - 1] : null;
        }

        @Override
        Object rightmostChild() {
            int lb = lastBit();
            return lb >= 0 ? children[(index[lb] & 0xFF) - 1] : null;
        }

        @Override Object onlyRemainingChild() { return leftmostChild(); }
        @Override int onlyRemainingByte() { return firstBit(); }

        @Override
        InnerNode putChild(int b, Object child) {
            int idx = index[b] & 0xFF;
            if (idx != 0) {
                children[idx - 1] = child;
                return this;
            }
            if (count == 48) {
                return growTo256().putChild(b, child);
            }
            int slot = 0;
            while (children[slot] != null) slot++;
            children[slot] = child;
            index[b] = (byte) (slot + 1);
            setBit(b);
            count++;
            return this;
        }

        @Override
        InnerNode removeChild(int b) {
            int idx = index[b] & 0xFF;
            if (idx == 0) return this;
            children[idx - 1] = null;
            index[b] = 0;
            clearBit(b);
            count--;
            if (count <= 12) {
                return shrinkTo16();
            }
            return this;
        }

        private Node16 shrinkTo16() {
            Node16 n16 = new Node16();
            n16.copyHeaderFrom(this);
            int p = 0;
            for (int b = 0; b < 256; b++) {
                int idx = index[b] & 0xFF;
                if (idx != 0) {
                    n16.keys[p] = (byte) b;
                    n16.children[p] = children[idx - 1];
                    p++;
                }
            }
            n16.count = (byte) p;
            return n16;
        }

        private Node256 growTo256() {
            Node256 n256 = new Node256();
            n256.prefOff = prefOff;
            n256.prefLen = prefLen;
            n256.pref8 = pref8;
            n256.endLeafId = endLeafId;
            n256.bm0 = bm0;
            n256.bm1 = bm1;
            n256.bm2 = bm2;
            n256.bm3 = bm3;
            for (int b = 0; b < 256; b++) {
                int idx = index[b] & 0xFF;
                if (idx != 0) {
                    n256.children[b] = children[idx - 1];
                }
            }
            n256.count = count;
            return n256;
        }
    }

    static final class Node256 extends BitmapNode {
        final Object[] children = new Object[256];
        short count;

        @Override int childCount() { return count; }
        @Override Object findExact(int b) { return children[b]; }

        @Override
        Object findPrevChild(int b) {
            int pb = prevBit(b);
            return pb >= 0 ? children[pb] : null;
        }

        @Override
        Object leftmostChild() {
            int fb = firstBit();
            return fb >= 0 ? children[fb] : null;
        }

        @Override
        Object rightmostChild() {
            int lb = lastBit();
            return lb >= 0 ? children[lb] : null;
        }

        @Override Object onlyRemainingChild() { return leftmostChild(); }
        @Override int onlyRemainingByte() { return firstBit(); }

        @Override
        InnerNode putChild(int b, Object child) {
            if (children[b] == null) {
                setBit(b);
                count++;
            }
            children[b] = child;
            return this;
        }

        @Override
        InnerNode removeChild(int b) {
            if (children[b] == null) return this;
            children[b] = null;
            clearBit(b);
            count--;
            if (count <= 36) {
                return shrinkTo48();
            }
            return this;
        }

        private Node48 shrinkTo48() {
            Node48 n48 = new Node48();
            n48.prefOff = prefOff;
            n48.prefLen = prefLen;
            n48.pref8 = pref8;
            n48.endLeafId = endLeafId;
            n48.bm0 = bm0;
            n48.bm1 = bm1;
            n48.bm2 = bm2;
            n48.bm3 = bm3;
            int p = 0;
            for (int b = 0; b < 256; b++) {
                if (children[b] != null) {
                    n48.children[p] = children[b];
                    n48.index[b] = (byte) (p + 1);
                    p++;
                }
            }
            n48.count = (byte) p;
            return n48;
        }
    }

    /* ===================== Anchor ART Mutations (Insert / Delete) ===================== */

    void insertAnchor(int leafId, int anchorOff, int anchorLen) {
        AnchorLeaf newLeaf = new AnchorLeaf(leafId, anchorOff, anchorLen);
        if (artRoot == null) {
            artRoot = newLeaf;
            return;
        }
        artRoot = insertNode(artRoot, newLeaf, 0);
    }

    private Object insertNode(Object cur, AnchorLeaf leaf, int depth) {
        byte[] arena = this.anchorArena;
        if (cur instanceof AnchorLeaf existing) {
            int remA = existing.anchorLen - depth;
            int remB = leaf.anchorLen - depth;
            int lim = Math.min(remA, remB);
            int lcp = 0;
            while (lcp < lim && arena[existing.anchorOff + depth + lcp] == arena[leaf.anchorOff + depth + lcp]) {
                lcp++;
            }
            if (lcp == remA && lcp == remB) {
                return leaf; // Replace leafId for identical anchor
            }
            Node4 inner = new Node4();
            inner.setPrefix(arena, leaf.anchorOff + depth, lcp);
            int nd = depth + lcp;
            if (nd == existing.anchorLen) {
                inner.endLeafId = existing.leafId;
            } else {
                inner.putChild(arena[existing.anchorOff + nd] & 0xFF, existing);
            }
            if (nd == leaf.anchorLen) {
                inner.endLeafId = leaf.leafId;
            } else {
                inner.putChild(arena[leaf.anchorOff + nd] & 0xFF, leaf);
            }
            return inner;
        }

        InnerNode node = (InnerNode) cur;
        int pLen = node.prefLen;
        int rem = leaf.anchorLen - depth;
        int lim = Math.min(pLen, rem);
        int lcp = 0;
        while (lcp < lim && arena[node.prefOff + lcp] == arena[leaf.anchorOff + depth + lcp]) {
            lcp++;
        }
        if (lcp < pLen) {
            // Split node's compressed prefix at lcp
            Node4 split = new Node4();
            split.setPrefix(arena, node.prefOff, lcp);
            int oldByte = arena[node.prefOff + lcp] & 0xFF;
            node.setPrefix(arena, node.prefOff + lcp + 1, pLen - lcp - 1);
            split.putChild(oldByte, node);
            int nd = depth + lcp;
            if (nd == leaf.anchorLen) {
                split.endLeafId = leaf.leafId;
            } else {
                split.putChild(arena[leaf.anchorOff + nd] & 0xFF, leaf);
            }
            return split;
        }

        int nd = depth + pLen;
        if (nd == leaf.anchorLen) {
            node.endLeafId = leaf.leafId;
            return node;
        }
        int b = arena[leaf.anchorOff + nd] & 0xFF;
        Object child = node.findExact(b);
        if (child == null) {
            return node.putChild(b, leaf);
        }
        Object updated = insertNode(child, leaf, nd + 1);
        if (updated != child) {
            return node.putChild(b, updated);
        }
        return node;
    }

    void deleteAnchor(int anchorOff, int anchorLen) {
        if (artRoot == null) {
            return;
        }
        artRoot = deleteNode(artRoot, anchorOff, anchorLen, 0);
    }

    private Object deleteNode(Object cur, int aOff, int aLen, int depth) {
        if (cur instanceof AnchorLeaf existing) {
            if (existing.anchorLen == aLen && bytesEqual(anchorArena, existing.anchorOff, aOff, aLen)) {
                return null;
            }
            return cur;
        }
        InnerNode node = (InnerNode) cur;
        int pLen = node.prefLen;
        if (aLen - depth < pLen || !bytesEqual(anchorArena, node.prefOff, aOff + depth, pLen)) {
            return cur;
        }
        int nd = depth + pLen;
        if (nd == aLen) {
            node.endLeafId = -1;
            return collapseIfSingleton(node);
        }
        int b = anchorArena[aOff + nd] & 0xFF;
        Object child = node.findExact(b);
        if (child == null) {
            return cur;
        }
        Object updated = deleteNode(child, aOff, aLen, nd + 1);
        if (updated == null) {
            node = node.removeChild(b);
            return collapseIfSingleton(node);
        }
        if (updated != child) {
            return node.putChild(b, updated);
        }
        return node;
    }

    private Object collapseIfSingleton(InnerNode node) {
        int cc = node.childCount();
        if (cc == 0) {
            if (node.endLeafId >= 0) {
                int lid = node.endLeafId;
                return new AnchorLeaf(lid, getLeafAnchorOff(lid), getLeafAnchorLen(lid));
            }
            return null;
        }
        if (cc == 1 && node.endLeafId < 0) {
            Object only = node.onlyRemainingChild();
            if (only instanceof AnchorLeaf) {
                return only;
            }
            // Merge node's prefix + edge byte + child's prefix!
            InnerNode child = (InnerNode) only;
            int edgeByte = node.onlyRemainingByte();
            int mergedLen = node.prefLen + 1 + child.prefLen;
            // Any AnchorLeaf inside child's subtree has the exact merged bytes at depth,
            // or simply copy into anchorArena if needed — even better: locate leftmost AnchorLeaf!
            int lid = leftmostLeafId(child);
            int leafAnchorOff = getLeafAnchorOff(lid);
            // Wait: we don't know `depth` of `node`, so find merged bytes by copying node.pref + edgeByte + child.pref!
            int newOff = appendMergedPrefix(node.prefOff, node.prefLen, edgeByte, child.prefOff, child.prefLen);
            child.setPrefix(anchorArena, newOff, mergedLen);
            return child;
        }
        return node;
    }

    private int appendMergedPrefix(int off1, int len1, int edgeByte, int off2, int len2) {
        int total = len1 + 1 + len2;
        if (anchorPos + total + 8 > anchorArena.length) {
            anchorArena = Arrays.copyOf(anchorArena, Math.max(anchorArena.length << 1, anchorPos + total + 16));
        }
        int start = anchorPos;
        if (len1 > 0) {
            System.arraycopy(anchorArena, off1, anchorArena, start, len1);
        }
        anchorArena[start + len1] = (byte) edgeByte;
        if (len2 > 0) {
            System.arraycopy(anchorArena, off2, anchorArena, start + len1 + 1, len2);
        }
        anchorPos += total;
        return start;
    }

    private static boolean bytesEqual(byte[] arena, int off1, int off2, int len) {
        for (int i = 0; i < len; i++) {
            if (arena[off1 + i] != arena[off2 + i]) return false;
        }
        return true;
    }

    /* ===================== Zero-Backtracking floorLeaf Routing ===================== */

    private int leftmostLeafId(Object node) {
        while (node instanceof InnerNode in) {
            if (in.endLeafId >= 0) {
                return in.endLeafId;
            }
            node = in.leftmostChild();
        }
        return ((AnchorLeaf) node).leafId;
    }

    private int rightmostLeafId(Object node) {
        while (node instanceof InnerNode in) {
            Object rc = in.rightmostChild();
            if (rc == null) {
                return in.endLeafId;
            }
            node = rc;
        }
        return ((AnchorLeaf) node).leafId;
    }

    /** Zero-allocation floorLeaf for 32-bit unsigned big-endian encoded integers (`val ^ MIN_VALUE`). */
    int floorLeafInt(int enc) {
        Object cur = artRoot;
        int depth = 0;
        byte[] arena = this.anchorArena;
        while (cur instanceof InnerNode in) {
            int pLen = in.prefLen;
            if (pLen > 0) {
                int cmp = compareIntPrefix(enc, depth, in.pref8, pLen);
                if (cmp < 0) return getLeafPrev(leftmostLeafId(in));
                if (cmp > 0) return rightmostLeafId(in);
                depth += pLen;
            }
            if (depth == 4) {
                return (in.endLeafId >= 0) ? in.endLeafId : getLeafPrev(leftmostLeafId(in));
            }
            int b = (enc >>> (24 - (depth << 3))) & 0xFF;
            Object next = in.findExact(b);
            if (next != null) {
                cur = next;
                depth++;
                continue;
            }
            Object prev = in.findPrevChild(b);
            if (prev != null) return rightmostLeafId(prev);
            if (in.endLeafId >= 0) return in.endLeafId;
            return getLeafPrev(leftmostLeafId(in));
        }
        AnchorLeaf leaf = (AnchorLeaf) cur;
        int cmp = compareIntWithArena(enc, arena, leaf.anchorOff, leaf.anchorLen);
        return (cmp >= 0) ? leaf.leafId : getLeafPrev(leaf.leafId);
    }

    private static int compareIntPrefix(int enc, int depth, long pref8, int pLen) {
        // Pack remaining bytes of enc starting at `depth` in top bits of a 64-bit word
        int avail = 4 - depth;
        int lim = Math.min(avail, pLen);
        long qTop = (((long) enc) << (32 + (depth << 3)));
        int shift = (8 - lim) << 3;
        long qMasked = qTop >>> shift;
        long pMasked = pref8 >>> shift;
        if (qMasked != pMasked) {
            return Long.compareUnsigned(qMasked, pMasked);
        }
        return (avail < pLen) ? -1 : 0;
    }

    private static int compareIntWithArena(int enc, byte[] arena, int off, int alen) {
        int lim = Math.min(4, alen);
        for (int i = 0; i < lim; i++) {
            int qb = (enc >>> (24 - (i << 3))) & 0xFF;
            int ab = arena[off + i] & 0xFF;
            if (qb != ab) return qb - ab;
        }
        return 4 - alen;
    }

    /** Zero-allocation floorLeaf for 64-bit unsigned big-endian encoded longs (`val ^ MIN_VALUE`). */
    int floorLeafLong(long enc) {
        Object cur = artRoot;
        int depth = 0;
        byte[] arena = this.anchorArena;
        while (cur instanceof InnerNode in) {
            int pLen = in.prefLen;
            if (pLen > 0) {
                int avail = 8 - depth;
                int lim = Math.min(avail, pLen);
                long qTop = enc << (depth << 3);
                int shift = (8 - lim) << 3;
                long qm = qTop >>> shift;
                long pm = in.pref8 >>> shift;
                if (qm != pm) {
                    return Long.compareUnsigned(qm, pm) < 0
                            ? getLeafPrev(leftmostLeafId(in))
                            : rightmostLeafId(in);
                }
                if (avail < pLen) return getLeafPrev(leftmostLeafId(in));
                depth += pLen;
            }
            if (depth == 8) {
                return (in.endLeafId >= 0) ? in.endLeafId : getLeafPrev(leftmostLeafId(in));
            }
            int b = (int) ((enc >>> (56 - (depth << 3))) & 0xFFL);
            Object next = in.findExact(b);
            if (next != null) {
                cur = next;
                depth++;
                continue;
            }
            Object prev = in.findPrevChild(b);
            if (prev != null) return rightmostLeafId(prev);
            if (in.endLeafId >= 0) return in.endLeafId;
            return getLeafPrev(leftmostLeafId(in));
        }
        AnchorLeaf leaf = (AnchorLeaf) cur;
        int lim = Math.min(8, leaf.anchorLen);
        for (int i = 0; i < lim; i++) {
            int qb = (int) ((enc >>> (56 - (i << 3))) & 0xFFL);
            int ab = arena[leaf.anchorOff + i] & 0xFF;
            if (qb != ab) return qb > ab ? leaf.leafId : getLeafPrev(leaf.leafId);
        }
        return (8 >= leaf.anchorLen) ? leaf.leafId : getLeafPrev(leaf.leafId);
    }

    /** Zero-allocation floorLeaf for fast-ASCII Strings (1 char == 1 byte in [0..127]). */
    int floorLeafAscii(String s) {
        int slen = s.length();
        Object cur = artRoot;
        int depth = 0;
        byte[] arena = this.anchorArena;
        while (cur instanceof InnerNode in) {
            int pLen = in.prefLen;
            if (pLen > 0) {
                int cmp = compareAsciiPrefix(s, slen, depth, arena, in.prefOff, pLen);
                if (cmp < 0) return getLeafPrev(leftmostLeafId(in));
                if (cmp > 0) return rightmostLeafId(in);
                depth += pLen;
            }
            if (depth == slen) {
                return (in.endLeafId >= 0) ? in.endLeafId : getLeafPrev(leftmostLeafId(in));
            }
            int b = s.charAt(depth);
            if (b > 0x7F) {
                return rightmostLeafId(in);
            }
            Object next = in.findExact(b);
            if (next != null) {
                cur = next;
                depth++;
                continue;
            }
            Object prev = in.findPrevChild(b);
            if (prev != null) return rightmostLeafId(prev);
            if (in.endLeafId >= 0) return in.endLeafId;
            return getLeafPrev(leftmostLeafId(in));
        }
        AnchorLeaf leaf = (AnchorLeaf) cur;
        int cmp = compareAsciiWithArena(s, slen, depth, arena, leaf.anchorOff, leaf.anchorLen);
        return (cmp >= 0) ? leaf.leafId : getLeafPrev(leaf.leafId);
    }

    private static int compareAsciiPrefix(String s, int slen, int depth, byte[] arena, int pOff, int pLen) {
        int lim = Math.min(slen - depth, pLen);
        for (int i = 0; i < lim; i++) {
            int qb = s.charAt(depth + i);
            int pb = arena[pOff + i] & 0xFF;
            if (qb != pb) return qb - pb;
        }
        return (slen - depth < pLen) ? -1 : 0;
    }

    private static int compareAsciiWithArena(String s, int slen, int depth, byte[] arena, int aOff, int aLen) {
        // Bytes [0..depth) already matched along the path from root!
        int lim = Math.min(slen, aLen);
        for (int i = depth; i < lim; i++) {
            int qb = s.charAt(i);
            int ab = arena[aOff + i] & 0xFF;
            if (qb != ab) return qb - ab;
        }
        return slen - aLen;
    }

    /** General floorLeaf on encoded {@code byte[]} (UTF-8 / custom key encoders). */
    int floorLeafBytes(byte[] key) {
        int klen = key.length;
        Object cur = artRoot;
        int depth = 0;
        byte[] arena = this.anchorArena;
        while (cur instanceof InnerNode in) {
            int pLen = in.prefLen;
            if (pLen > 0) {
                int lim = Math.min(klen - depth, pLen);
                for (int i = 0; i < lim; i++) {
                    int qb = key[depth + i] & 0xFF;
                    int pb = arena[in.prefOff + i] & 0xFF;
                    if (qb != pb) {
                        return qb < pb ? getLeafPrev(leftmostLeafId(in)) : rightmostLeafId(in);
                    }
                }
                if (klen - depth < pLen) return getLeafPrev(leftmostLeafId(in));
                depth += pLen;
            }
            if (depth == klen) {
                return (in.endLeafId >= 0) ? in.endLeafId : getLeafPrev(leftmostLeafId(in));
            }
            int b = key[depth] & 0xFF;
            Object next = in.findExact(b);
            if (next != null) {
                cur = next;
                depth++;
                continue;
            }
            Object prev = in.findPrevChild(b);
            if (prev != null) return rightmostLeafId(prev);
            if (in.endLeafId >= 0) return in.endLeafId;
            return getLeafPrev(leftmostLeafId(in));
        }
        AnchorLeaf leaf = (AnchorLeaf) cur;
        int lim = Math.min(klen, leaf.anchorLen);
        for (int i = depth; i < lim; i++) {
            int qb = key[i] & 0xFF;
            int ab = arena[leaf.anchorOff + i] & 0xFF;
            if (qb != ab) return qb > ab ? leaf.leafId : getLeafPrev(leaf.leafId);
        }
        return (klen >= leaf.anchorLen) ? leaf.leafId : getLeafPrev(leaf.leafId);
    }

    /* ===================== SWAR Leaf Lookup & LCP-Accelerated Leaf Ops ===================== */

    private static final long SWAR_ONES = 0x0101_0101_0101_0101L;
    private static final long SWAR_HIGH = 0x8080_8080_8080_8080L;

    /**
     * 8-way SWAR tag scan across the 64-byte leaf {@code L_TAGS} array (at most 8 {@code long}
     * loads in 1 cache line). Only calls {@code equals} on the rare tag match (1 on hit, ~0 on miss).
     */
    int findIndexSwar(int leafId, Object key, byte tag) {
        int cIdx = leafId >>> LEAF_SHIFT;
        int local = leafId & LEAF_MASK;
        byte[] slab = leafSlab[cIdx];
        int base = local * LEAF_STRIDE;
        int sz = (int) INT_LE.get(slab, base + L_SIZE);
        if (sz == 0) {
            return -1;
        }
        int tBase = base + L_TAGS;
        int kBase = local << 6;
        Object[] ks = leafKeys[cIdx];
        long tagMask = (tag & 0xFFL) * SWAR_ONES;
        int fullWords = (sz + 7) >>> 3;
        for (int w = 0; w < fullWords; w++) {
            long word = (long) LONG_LE.get(slab, tBase + (w << 3));
            long x = word ^ tagMask;
            long m = (x - SWAR_ONES) & ~x & SWAR_HIGH;
            while (m != 0L) {
                int lane = Long.numberOfTrailingZeros(m) >>> 3;
                m &= m - 1L;
                int slot = (w << 3) + lane;
                if (slot < sz) {
                    Object cand = ks[kBase + slot];
                    if (cand == key || cand.equals(key)) {
                        return slot;
                    }
                }
            }
        }
        return -1;
    }

    /**
     * Binary search for sorted insertion point inside a leaf. For fast-ASCII strings with
     * {@code leafLcp > 0}, applies the Lean-proven {@code take_eq_of_le_le} /
     * {@code lexCmp_drop_of_take_eq} shortcut: checks {@code [0..leafLcp)} ONCE, then compares
     * only suffixes starting at {@code leafLcp}.
     */
    @SuppressWarnings("unchecked")
    <K> int findInsertionPoint(int leafId, K key, WormholeKeyEncoder<K> enc, boolean fastAsciiString) {
        int cIdx = leafId >>> LEAF_SHIFT;
        int local = leafId & LEAF_MASK;
        byte[] slab = leafSlab[cIdx];
        int base = local * LEAF_STRIDE;
        int sz = (int) INT_LE.get(slab, base + L_SIZE);
        if (sz == 0) {
            return 0;
        }
        int kBase = local << 6;
        Object[] ks = leafKeys[cIdx];
        if (fastAsciiString) {
            String q = (String) key;
            int lcp = (int) INT_LE.get(slab, base + L_LCP);
            if (lcp > 0) {
                String k0 = (String) ks[kBase];
                int qlen = q.length();
                int lim = Math.min(qlen, lcp);
                for (int i = 0; i < lim; i++) {
                    int diff = q.charAt(i) - k0.charAt(i);
                    if (diff != 0) {
                        return diff < 0 ? 0 : sz;
                    }
                }
                if (qlen < lcp) {
                    return 0;
                }
                int lo = 0;
                int hi = sz;
                while (lo < hi) {
                    int mid = (lo + hi) >>> 1;
                    if (compareStringFrom((String) ks[kBase + mid], q, lcp) < 0) {
                        lo = mid + 1;
                    } else {
                        hi = mid;
                    }
                }
                return lo;
            }
        }
        int lo = 0;
        int hi = sz;
        while (lo < hi) {
            int mid = (lo + hi) >>> 1;
            if (enc.compare((K) ks[kBase + mid], key) < 0) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        return lo;
    }

    private static int compareStringFrom(String a, String b, int from) {
        int alen = a.length();
        int blen = b.length();
        int lim = Math.min(alen, blen);
        for (int i = from; i < lim; i++) {
            int diff = a.charAt(i) - b.charAt(i);
            if (diff != 0) return diff;
        }
        return alen - blen;
    }

    static int computeStringLcp(String a, String b) {
        int lim = Math.min(a.length(), b.length());
        int i = 0;
        while (i < lim && a.charAt(i) == b.charAt(i)) {
            i++;
        }
        return i;
    }

    void recomputeLeafLcp(int leafId, boolean fastAsciiString) {
        if (!fastAsciiString) {
            return;
        }
        int cIdx = leafId >>> LEAF_SHIFT;
        int local = leafId & LEAF_MASK;
        byte[] slab = leafSlab[cIdx];
        int base = local * LEAF_STRIDE;
        int sz = (int) INT_LE.get(slab, base + L_SIZE);
        if (sz <= 1) {
            INT_LE.set(slab, base + L_LCP, 0);
            return;
        }
        int kBase = local << 6;
        Object[] ks = leafKeys[cIdx];
        int lcp = computeStringLcp((String) ks[kBase], (String) ks[kBase + sz - 1]);
        INT_LE.set(slab, base + L_LCP, lcp);
    }

    void leafInsertAt(int leafId, int pos, Object key, Object val, byte tag, boolean fastAsciiString) {
        if (leafId == 0) {
            int curSz = getLeafSize(0);
            if (curSz + 1 > leafKeys[0].length) {
                ensureLeaf0Capacity(curSz + 1);
            }
        }
        int cIdx = leafId >>> LEAF_SHIFT;
        int local = leafId & LEAF_MASK;
        byte[] slab = leafSlab[cIdx];
        int base = local * LEAF_STRIDE;
        int sz = (int) INT_LE.get(slab, base + L_SIZE);
        int kBase = local << 6;
        int tBase = base + L_TAGS;
        Object[] ks = leafKeys[cIdx];
        Object[] vs = leafVals[cIdx];
        int tail = sz - pos;
        if (tail > 0) {
            System.arraycopy(ks, kBase + pos, ks, kBase + pos + 1, tail);
            System.arraycopy(vs, kBase + pos, vs, kBase + pos + 1, tail);
            System.arraycopy(slab, tBase + pos, slab, tBase + pos + 1, tail);
        }
        ks[kBase + pos] = key;
        vs[kBase + pos] = val;
        slab[tBase + pos] = tag;
        int newSz = sz + 1;
        INT_LE.set(slab, base + L_SIZE, newSz);
        if (fastAsciiString && (pos == 0 || pos == sz)) {
            recomputeLeafLcp(leafId, true);
        }
    }

    Object leafDeleteAt(int leafId, int idx, boolean fastAsciiString) {
        int cIdx = leafId >>> LEAF_SHIFT;
        int local = leafId & LEAF_MASK;
        byte[] slab = leafSlab[cIdx];
        int base = local * LEAF_STRIDE;
        int sz = (int) INT_LE.get(slab, base + L_SIZE);
        int kBase = local << 6;
        int tBase = base + L_TAGS;
        Object[] ks = leafKeys[cIdx];
        Object[] vs = leafVals[cIdx];
        Object oldVal = vs[kBase + idx];
        int tail = sz - idx - 1;
        if (tail > 0) {
            System.arraycopy(ks, kBase + idx + 1, ks, kBase + idx, tail);
            System.arraycopy(vs, kBase + idx + 1, vs, kBase + idx, tail);
            System.arraycopy(slab, tBase + idx + 1, slab, tBase + idx, tail);
        }
        int newSz = sz - 1;
        ks[kBase + newSz] = null;
        vs[kBase + newSz] = null;
        slab[tBase + newSz] = 0;
        INT_LE.set(slab, base + L_SIZE, newSz);
        if (fastAsciiString && (idx == 0 || idx == newSz)) {
            recomputeLeafLcp(leafId, true);
        }
        return oldVal;
    }

    /**
     * Splits a full (64-entry) leaf at midpoint, inserts {@code (key, val)} at {@code pos}, links
     * the new right sibling into the doubly-linked list, and returns {@code rightId}.
     * Follows {@code LeafPartition.splitHead_preserves_chainWF}.
     */
    @SuppressWarnings("unchecked")
    <K> int splitAndInsert(int leftId, int pos, K key, Object val, byte tag,
                           WormholeKeyEncoder<K> enc, boolean fastAsciiString) {
        int rightId = allocLeaf(MAX_LEAF_SIZE);
        if (leftId == 0 && leafKeys[0].length < MAX_LEAF_SIZE) {
            ensureLeaf0Capacity(MAX_LEAF_SIZE);
        }

        int lChunk = leftId >>> LEAF_SHIFT;
        int lLocal = leftId & LEAF_MASK;
        byte[] lSlab = leafSlab[lChunk];
        int lBase = lLocal * LEAF_STRIDE;
        int lKBase = lLocal << 6;
        int lTBase = lBase + L_TAGS;
        Object[] lKs = leafKeys[lChunk];
        Object[] lVs = leafVals[lChunk];

        int rChunk = rightId >>> LEAF_SHIFT;
        int rLocal = rightId & LEAF_MASK;
        byte[] rSlab = leafSlab[rChunk];
        int rBase = rLocal * LEAF_STRIDE;
        int rKBase = rLocal << 6;
        int rTBase = rBase + L_TAGS;
        Object[] rKs = leafKeys[rChunk];
        Object[] rVs = leafVals[rChunk];

        // Total 65 entries: left gets 32 (or 33 if pos <= 32), right gets remainder
        int mid = MAX_LEAF_SIZE >>> 1; // 32
        int rightCount = MAX_LEAF_SIZE - mid; // 32
        System.arraycopy(lKs, lKBase + mid, rKs, rKBase, rightCount);
        System.arraycopy(lVs, lKBase + mid, rVs, rKBase, rightCount);
        System.arraycopy(lSlab, lTBase + mid, rSlab, rTBase, rightCount);
        Arrays.fill(lKs, lKBase + mid, lKBase + MAX_LEAF_SIZE, null);
        Arrays.fill(lVs, lKBase + mid, lKBase + MAX_LEAF_SIZE, null);
        Arrays.fill(lSlab, lTBase + mid, lTBase + MAX_LEAF_SIZE, (byte) 0);
        INT_LE.set(lSlab, lBase + L_SIZE, mid);
        INT_LE.set(rSlab, rBase + L_SIZE, rightCount);

        if (pos <= mid) {
            leafInsertAt(leftId, pos, key, val, tag, false);
        } else {
            leafInsertAt(rightId, pos - mid, key, val, tag, false);
        }

        // Link doubly-linked list: left <-> right <-> oldNext
        int oldNext = (int) INT_LE.get(lSlab, lBase + L_NEXT);
        INT_LE.set(rSlab, rBase + L_PREV, leftId);
        INT_LE.set(rSlab, rBase + L_NEXT, oldNext);
        INT_LE.set(lSlab, lBase + L_NEXT, rightId);
        if (oldNext >= 0) {
            setLeafPrev(oldNext, rightId);
        }

        recomputeLeafLcp(leftId, fastAsciiString);
        recomputeLeafLcp(rightId, fastAsciiString);

        // Compute shortest distinguishing anchor between left.maxKey and right.minKey
        int lSz = getLeafSize(leftId);
        K leftMax = (K) leafKeys[lChunk][lKBase + lSz - 1];
        K rightMin = (K) leafKeys[rChunk][rKBase];
        byte[] sep = enc.shortestAnchor(leftMax, rightMin);
        int aOff = setLeafAnchor(rightId, sep);
        insertAnchor(rightId, aOff, sep.length);
        return rightId;
    }

    /**
     * Merges {@code rightId} into {@code leftId}, removes {@code rightId}'s anchor from the Anchor
     * ART, unlinks and frees {@code rightId}. Follows {@code LeafPartition.mergeHead_preserves_chainWF}.
     */
    void mergeIntoLeft(int leftId, int rightId, boolean fastAsciiString) {
        int rAOff = getLeafAnchorOff(rightId);
        int rALen = getLeafAnchorLen(rightId);
        deleteAnchor(rAOff, rALen);

        int lChunk = leftId >>> LEAF_SHIFT;
        int lLocal = leftId & LEAF_MASK;
        byte[] lSlab = leafSlab[lChunk];
        int lBase = lLocal * LEAF_STRIDE;
        int lSz = (int) INT_LE.get(lSlab, lBase + L_SIZE);
        int lKBase = lLocal << 6;
        int lTBase = lBase + L_TAGS;

        int rChunk = rightId >>> LEAF_SHIFT;
        int rLocal = rightId & LEAF_MASK;
        byte[] rSlab = leafSlab[rChunk];
        int rBase = rLocal * LEAF_STRIDE;
        int rSz = (int) INT_LE.get(rSlab, rBase + L_SIZE);
        int rKBase = rLocal << 6;
        int rTBase = rBase + L_TAGS;

        if (rSz > 0) {
            System.arraycopy(leafKeys[rChunk], rKBase, leafKeys[lChunk], lKBase + lSz, rSz);
            System.arraycopy(leafVals[rChunk], rKBase, leafVals[lChunk], lKBase + lSz, rSz);
            System.arraycopy(rSlab, rTBase, lSlab, lTBase + lSz, rSz);
            INT_LE.set(lSlab, lBase + L_SIZE, lSz + rSz);
        }

        int after = (int) INT_LE.get(rSlab, rBase + L_NEXT);
        INT_LE.set(lSlab, lBase + L_NEXT, after);
        if (after >= 0) {
            setLeafPrev(after, leftId);
        }

        recomputeLeafLcp(leftId, fastAsciiString);
        freeLeaf(rightId);
    }
}

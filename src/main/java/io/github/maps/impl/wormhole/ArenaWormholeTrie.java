package io.github.maps.impl.wormhole;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.util.Arrays;

/**
 * Arena-packed internal structures for {@link ArenaWormholeMap}:
 * <ul>
 *   <li><b>Leaf Arena</b>: chunked {@code Object[][] leafKeys}, {@code Object[][] leafVals},
 *       {@code byte[][] leafSlab} ({@code 88 B/leaf}: prev, next, size, anchorOff, anchorLen,
 *       pad, 64-byte SWAR {@code tags}), and a single flat {@code byte[] anchorArena} (zero
 *       per-anchor {@code byte[]} headers).</li>
 *   <li><b>GC-Invisible {@code MetaTrieHT}</b>: primitive {@code int[] table} storing 32-bit tagged
 *       handles ({@code (mtag << 29) | id}) pointing into 3 typed {@code byte[][]} slabs:
 *       {@code Meta8} ({@code 32 B}, {@code prefixLen <= 8}, {@code <= 4} children),
 *       {@code Meta16} ({@code 40 B}, {@code prefixLen > 8}, {@code <= 4} children), and
 *       {@code MetaFull} ({@code 64 B}, full 256-bit {@code bm0..bm3} child bitmap).</li>
 * </ul>
 *
 * <p>All freed leaves and {@code MetaNode}s are recycled via O(1) intrusive free-lists inside
 * the slab bytes, keeping steady-state {@code removeAndReinsert} churn at {@code 0 B/op}.
 */
final class ArenaWormholeTrie {

    static final int MAX_LEAF_SIZE = 64;
    static final int MERGE_THRESHOLD = 32;

    static final VarHandle INT_LE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
    static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    // Leaf slab geometry: 64 leaves/chunk (4096 entries/chunk); 88 B per leaf in leafSlab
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
    static final int L_TAGS = 24; // 64 bytes (8-byte aligned)

    // MetaNode tagged handle encoding
    private static final int MTAG_SHIFT = 29;
    private static final int MID_MASK = (1 << MTAG_SHIFT) - 1;
    private static final int MTAG_EMPTY = 0;
    private static final int MTAG_META8 = 1;  // 32 B: hash(4), meta(4), lm(4), rm(4), p0(8), childBytes(4), pad(4)
    private static final int MTAG_META16 = 2; // 40 B: hash(4), meta(4), lm(4), rm(4), p0(8), p1(8), childBytes(4), pad(4)
    private static final int MTAG_FULL = 3;   // 64 B: hash(4), meta(4), lm(4), rm(4), p0(8), p1(8), bm0..bm3(32)

    private static final int M8_SHIFT = 8; // 256 nodes/chunk = 8 KiB
    private static final int M8_CHUNK = 1 << M8_SHIFT;
    private static final int M8_MASK = M8_CHUNK - 1;
    private static final int M8_STRIDE = 32;

    private static final int M16_SHIFT = 8; // 256 nodes/chunk = 10 KiB
    private static final int M16_CHUNK = 1 << M16_SHIFT;
    private static final int M16_MASK = M16_CHUNK - 1;
    private static final int M16_STRIDE = 40;

    private static final int MF_SHIFT = 7; // 128 nodes/chunk = 8 KiB
    private static final int MF_CHUNK = 1 << MF_SHIFT;
    private static final int MF_MASK = MF_CHUNK - 1;
    private static final int MF_STRIDE = 64;

    // Common MetaNode header offsets (shared by Meta8, Meta16, MetaFull!)
    private static final int M_HASH = 0;
    private static final int M_META = 4;
    private static final int M_LEFT = 8;
    private static final int M_RIGHT = 12;
    private static final int M_P0 = 16;
    private static final int M_P1 = 24;         // Meta16 & MetaFull
    private static final int M8_CHILDREN = 24;  // Meta8
    private static final int M16_CHILDREN = 32; // Meta16
    private static final int MF_BM0 = 32;       // MetaFull (32 bytes: bm0..bm3)

    private static final int IS_ANCHOR_BIT = 0x8000_0000;
    private static final int SMALL_CNT_SHIFT = 28;
    private static final int SMALL_CNT_MASK = 0x7000_0000;
    private static final int PREFIX_LEN_MASK = 0x0FFF_FFFF;

    // Leaf arenas
    Object[][] leafKeys;
    Object[][] leafVals;
    byte[][] leafSlab;
    int leafNext;
    int leafFree = -1;
    byte[] anchorArena;
    int anchorPos;

    // MetaTrieHT (lazily initialized when leafCount >= 2)
    int[] table;
    int rootHandle;
    int metaSize;
    int threshold;
    int maxAnchorLen;
    private long anchorLenSum;
    private int nonRootAnchors;
    int hintLen;

    private byte[][] meta8s;
    private int m8Next;
    private int m8Free = -1;

    private byte[][] meta16s;
    private int m16Next;
    private int m16Free = -1;

    private byte[][] metaFulls;
    private int mfNext;
    private int mfFree = -1;

    ArenaWormholeTrie() {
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
            } else {
                int curLeaves = leafSlab[chunkIdx].length / LEAF_STRIDE;
                if (local >= curLeaves) {
                    leafSlab[chunkIdx] = Arrays.copyOf(leafSlab[chunkIdx], LEAF_CHUNK * LEAF_STRIDE);
                    leafKeys[chunkIdx] = Arrays.copyOf(leafKeys[chunkIdx], LEAF_CHUNK << 6);
                    leafVals[chunkIdx] = Arrays.copyOf(leafVals[chunkIdx], LEAF_CHUNK << 6);
                }
            }
        }
        byte[] slab = leafSlab[chunkIdx];
        int base = local * LEAF_STRIDE;
        INT_LE.set(slab, base + L_PREV, -1);
        INT_LE.set(slab, base + L_NEXT, -1);
        return id;
    }

    void ensureLeaf0Capacity(int needed) {
        if (leafKeys[0].length >= needed) {
            return;
        }
        int newCap = roundUpLeaf0Cap(needed);
        leafKeys[0] = Arrays.copyOf(leafKeys[0], newCap);
        leafVals[0] = Arrays.copyOf(leafVals[0], newCap);
    }

    private static int roundUpLeaf0Cap(int needed) {
        if (needed <= 8) return 8;
        if (needed <= 16) return 16;
        if (needed <= 32) return 32;
        return MAX_LEAF_SIZE;
    }

    void freeLeaf(int id) {
        int chunkIdx = id >>> LEAF_SHIFT;
        int local = id & LEAF_MASK;
        byte[] slab = leafSlab[chunkIdx];
        int base = local * LEAF_STRIDE;
        int sz = (int) INT_LE.get(slab, base + L_SIZE);
        if (sz > 0) {
            int entryOff = local << 6;
            Arrays.fill(leafKeys[chunkIdx], entryOff, entryOff + sz, null);
            Arrays.fill(leafVals[chunkIdx], entryOff, entryOff + sz, null);
        }
        int aOff = (int) INT_LE.get(slab, base + L_ANCHOR_OFF);
        int aLen = (int) INT_LE.get(slab, base + L_ANCHOR_LEN);
        if (aLen > 0 && aOff + aLen == anchorPos) {
            anchorPos = aOff;
        }
        INT_LE.set(slab, base + L_PREV, leafFree);
        leafFree = id;
    }

    int appendAnchor(byte[] anchor) {
        int len = anchor.length;
        if (len == 0) {
            return 0;
        }
        int needed = anchorPos + len;
        if (anchorArena == null) {
            anchorArena = new byte[Math.max(256, needed)];
        } else if (needed > anchorArena.length) {
            int grown = anchorArena.length + (anchorArena.length >>> 1);
            anchorArena = Arrays.copyOf(anchorArena, Math.max(needed, grown));
        }
        int off = anchorPos;
        System.arraycopy(anchor, 0, anchorArena, off, len);
        anchorPos = needed;
        return off;
    }

    void setLeafAnchor(int leafId, int anchorOff, int anchorLen) {
        byte[] slab = leafSlab[leafId >>> LEAF_SHIFT];
        int base = (leafId & LEAF_MASK) * LEAF_STRIDE;
        INT_LE.set(slab, base + L_ANCHOR_OFF, anchorOff);
        INT_LE.set(slab, base + L_ANCHOR_LEN, anchorLen);
    }

    int leafPrev(int leafId) {
        return (int) INT_LE.get(leafSlab[leafId >>> LEAF_SHIFT], (leafId & LEAF_MASK) * LEAF_STRIDE + L_PREV);
    }

    int leafNext(int leafId) {
        return (int) INT_LE.get(leafSlab[leafId >>> LEAF_SHIFT], (leafId & LEAF_MASK) * LEAF_STRIDE + L_NEXT);
    }

    void setLeafPrev(int leafId, int prevId) {
        INT_LE.set(leafSlab[leafId >>> LEAF_SHIFT], (leafId & LEAF_MASK) * LEAF_STRIDE + L_PREV, prevId);
    }

    void setLeafNext(int leafId, int nextId) {
        INT_LE.set(leafSlab[leafId >>> LEAF_SHIFT], (leafId & LEAF_MASK) * LEAF_STRIDE + L_NEXT, nextId);
    }

    int leafSize(int leafId) {
        return (int) INT_LE.get(leafSlab[leafId >>> LEAF_SHIFT], (leafId & LEAF_MASK) * LEAF_STRIDE + L_SIZE);
    }

    void setLeafSize(int leafId, int sz) {
        INT_LE.set(leafSlab[leafId >>> LEAF_SHIFT], (leafId & LEAF_MASK) * LEAF_STRIDE + L_SIZE, sz);
    }

    int leafAnchorOff(int leafId) {
        return (int) INT_LE.get(leafSlab[leafId >>> LEAF_SHIFT], (leafId & LEAF_MASK) * LEAF_STRIDE + L_ANCHOR_OFF);
    }

    int leafAnchorLen(int leafId) {
        return (int) INT_LE.get(leafSlab[leafId >>> LEAF_SHIFT], (leafId & LEAF_MASK) * LEAF_STRIDE + L_ANCHOR_LEN);
    }

    /**
     * Zero-false-positive 8-way SWAR scan over leaf {@code tags[0..size)} (2x unrolled).
     */
    int findIndexSwar(int leafId, Object key, byte tag) {
        int chunkIdx = leafId >>> LEAF_SHIFT;
        int local = leafId & LEAF_MASK;
        byte[] slab = leafSlab[chunkIdx];
        int base = local * LEAF_STRIDE;
        int limit = (((int) INT_LE.get(slab, base + L_SIZE)) + 7) & ~7;
        Object[] ks = leafKeys[chunkIdx];
        int kBase = local << 6;
        int tBase = base + L_TAGS;
        long bcast = (tag & 0xFFL) * 0x0101_0101_0101_0101L;
        int off = 0;
        for (; off + 16 <= limit; off += 16) {
            long eq0 = swarZeroBytes(((long) LONG_LE.get(slab, tBase + off)) ^ bcast);
            long eq1 = swarZeroBytes(((long) LONG_LE.get(slab, tBase + off + 8)) ^ bcast);
            if ((eq0 | eq1) != 0L) {
                int hit = matchSwarMask(eq0, ks, kBase + off, off, key);
                if (hit >= 0) return hit;
                hit = matchSwarMask(eq1, ks, kBase + off + 8, off + 8, key);
                if (hit >= 0) return hit;
            }
        }
        if (off < limit) {
            long eq = swarZeroBytes(((long) LONG_LE.get(slab, tBase + off)) ^ bcast);
            if (eq != 0L) {
                return matchSwarMask(eq, ks, kBase + off, off, key);
            }
        }
        return -1;
    }

    private static long swarZeroBytes(long x) {
        return ~(((x & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | x)
                & 0x8080_8080_8080_8080L;
    }

    private static int matchSwarMask(long eq, Object[] ks, int kOff, int baseIdx, Object key) {
        while (eq != 0L) {
            int lane = Long.numberOfTrailingZeros(eq) >>> 3;
            if (key.equals(ks[kOff + lane])) {
                return baseIdx + lane;
            }
            eq &= eq - 1L;
        }
        return -1;
    }

    @SuppressWarnings("unchecked")
    <K> int findInsertionPoint(int leafId, K key, WormholeKeyEncoder<K> enc) {
        int chunkIdx = leafId >>> LEAF_SHIFT;
        int local = leafId & LEAF_MASK;
        Object[] ks = leafKeys[chunkIdx];
        int kBase = local << 6;
        int lo = 0;
        int hi = (int) INT_LE.get(leafSlab[chunkIdx], local * LEAF_STRIDE + L_SIZE);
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

    void leafInsertAt(int leafId, int pos, Object key, Object val, byte tag) {
        int chunkIdx = leafId >>> LEAF_SHIFT;
        int local = leafId & LEAF_MASK;
        byte[] slab = leafSlab[chunkIdx];
        int base = local * LEAF_STRIDE;
        int n = (int) INT_LE.get(slab, base + L_SIZE);
        if (leafId == 0 && leafNext == 1) {
            ensureLeaf0Capacity(n + 1);
        }
        Object[] ks = leafKeys[chunkIdx];
        Object[] vs = leafVals[chunkIdx];
        int kBase = local << 6;
        int tBase = base + L_TAGS;
        int move = n - pos;
        if (move > 0) {
            System.arraycopy(ks, kBase + pos, ks, kBase + pos + 1, move);
            System.arraycopy(vs, kBase + pos, vs, kBase + pos + 1, move);
            System.arraycopy(slab, tBase + pos, slab, tBase + pos + 1, move);
        }
        ks[kBase + pos] = key;
        vs[kBase + pos] = val;
        slab[tBase + pos] = tag;
        INT_LE.set(slab, base + L_SIZE, n + 1);
    }

    void leafRemoveAt(int leafId, int pos) {
        int chunkIdx = leafId >>> LEAF_SHIFT;
        int local = leafId & LEAF_MASK;
        byte[] slab = leafSlab[chunkIdx];
        int base = local * LEAF_STRIDE;
        int newSize = ((int) INT_LE.get(slab, base + L_SIZE)) - 1;
        Object[] ks = leafKeys[chunkIdx];
        Object[] vs = leafVals[chunkIdx];
        int kBase = local << 6;
        int tBase = base + L_TAGS;
        int move = newSize - pos;
        if (move > 0) {
            System.arraycopy(ks, kBase + pos + 1, ks, kBase + pos, move);
            System.arraycopy(vs, kBase + pos + 1, vs, kBase + pos, move);
            System.arraycopy(slab, tBase + pos + 1, slab, tBase + pos, move);
        }
        ks[kBase + newSize] = null;
        vs[kBase + newSize] = null;
        slab[tBase + newSize] = 0;
        INT_LE.set(slab, base + L_SIZE, newSize);
    }

    @SuppressWarnings("unchecked")
    <K> int splitAndInsert(int leftId, int pos, K key, Object val, byte tag, WormholeKeyEncoder<K> enc) {
        final int leftSize = MAX_LEAF_SIZE >>> 1; // 32
        final int rightSize = MAX_LEAF_SIZE - leftSize + 1; // 33
        int rightId = allocLeaf(MAX_LEAF_SIZE);

        int lChunk = leftId >>> LEAF_SHIFT;
        int lLocal = leftId & LEAF_MASK;
        int rChunk = rightId >>> LEAF_SHIFT;
        int rLocal = rightId & LEAF_MASK;

        byte[] lSlab = leafSlab[lChunk];
        byte[] rSlab = leafSlab[rChunk];
        int lBase = lLocal * LEAF_STRIDE;
        int rBase = rLocal * LEAF_STRIDE;
        Object[] lks = leafKeys[lChunk];
        Object[] lvs = leafVals[lChunk];
        Object[] rks = leafKeys[rChunk];
        Object[] rvs = leafVals[rChunk];
        int lKBase = lLocal << 6;
        int rKBase = rLocal << 6;
        int lTBase = lBase + L_TAGS;
        int rTBase = rBase + L_TAGS;

        if (pos < leftSize) {
            System.arraycopy(lks, lKBase + leftSize - 1, rks, rKBase, rightSize);
            System.arraycopy(lvs, lKBase + leftSize - 1, rvs, rKBase, rightSize);
            System.arraycopy(lSlab, lTBase + leftSize - 1, rSlab, rTBase, rightSize);
            int move = (leftSize - 1) - pos;
            if (move > 0) {
                System.arraycopy(lks, lKBase + pos, lks, lKBase + pos + 1, move);
                System.arraycopy(lvs, lKBase + pos, lvs, lKBase + pos + 1, move);
                System.arraycopy(lSlab, lTBase + pos, lSlab, lTBase + pos + 1, move);
            }
            lks[lKBase + pos] = key;
            lvs[lKBase + pos] = val;
            lSlab[lTBase + pos] = tag;
        } else {
            int rPos = pos - leftSize;
            if (rPos > 0) {
                System.arraycopy(lks, lKBase + leftSize, rks, rKBase, rPos);
                System.arraycopy(lvs, lKBase + leftSize, rvs, rKBase, rPos);
                System.arraycopy(lSlab, lTBase + leftSize, rSlab, rTBase, rPos);
            }
            rks[rKBase + rPos] = key;
            rvs[rKBase + rPos] = val;
            rSlab[rTBase + rPos] = tag;
            int tail = MAX_LEAF_SIZE - pos;
            if (tail > 0) {
                System.arraycopy(lks, lKBase + pos, rks, rKBase + rPos + 1, tail);
                System.arraycopy(lvs, lKBase + pos, rvs, rKBase + rPos + 1, tail);
                System.arraycopy(lSlab, lTBase + pos, rSlab, rTBase + rPos + 1, tail);
            }
        }
        Arrays.fill(lks, lKBase + leftSize, lKBase + MAX_LEAF_SIZE, null);
        Arrays.fill(lvs, lKBase + leftSize, lKBase + MAX_LEAF_SIZE, null);
        Arrays.fill(lSlab, lTBase + leftSize, lTBase + MAX_LEAF_SIZE, (byte) 0);
        INT_LE.set(lSlab, lBase + L_SIZE, leftSize);
        INT_LE.set(rSlab, rBase + L_SIZE, rightSize);

        byte[] anchor = enc.shortestAnchor((K) lks[lKBase + leftSize - 1], (K) rks[rKBase]);
        int aOff = appendAnchor(anchor);
        INT_LE.set(rSlab, rBase + L_ANCHOR_OFF, aOff);
        INT_LE.set(rSlab, rBase + L_ANCHOR_LEN, anchor.length);

        int oldNext = (int) INT_LE.get(lSlab, lBase + L_NEXT);
        INT_LE.set(rSlab, rBase + L_PREV, leftId);
        INT_LE.set(rSlab, rBase + L_NEXT, oldNext);
        if (oldNext >= 0) {
            setLeafPrev(oldNext, rightId);
        }
        INT_LE.set(lSlab, lBase + L_NEXT, rightId);
        return rightId;
    }

    void mergeLeaves(int leftId, int rightId) {
        int lChunk = leftId >>> LEAF_SHIFT;
        int lLocal = leftId & LEAF_MASK;
        int rChunk = rightId >>> LEAF_SHIFT;
        int rLocal = rightId & LEAF_MASK;

        byte[] lSlab = leafSlab[lChunk];
        byte[] rSlab = leafSlab[rChunk];
        int lBase = lLocal * LEAF_STRIDE;
        int rBase = rLocal * LEAF_STRIDE;
        int ln = (int) INT_LE.get(lSlab, lBase + L_SIZE);
        int rn = (int) INT_LE.get(rSlab, rBase + L_SIZE);
        if (rn > 0) {
            int lKBase = lLocal << 6;
            int rKBase = rLocal << 6;
            System.arraycopy(leafKeys[rChunk], rKBase, leafKeys[lChunk], lKBase + ln, rn);
            System.arraycopy(leafVals[rChunk], rKBase, leafVals[lChunk], lKBase + ln, rn);
            System.arraycopy(rSlab, rBase + L_TAGS, lSlab, lBase + L_TAGS + ln, rn);
            INT_LE.set(lSlab, lBase + L_SIZE, ln + rn);
        }
        int after = (int) INT_LE.get(rSlab, rBase + L_NEXT);
        INT_LE.set(lSlab, lBase + L_NEXT, after);
        if (after >= 0) {
            setLeafPrev(after, leftId);
        }
        freeLeaf(rightId);
    }

    /* ===================== MetaTrieHT Initialization & Slabs ===================== */

    void initMetaTrie(int headLeafId, int expectedMetaNodes) {
        int cap = tableSizeFor(expectedMetaNodes);
        this.table = new int[cap];
        this.threshold = cap >>> 1;
        int rootHash = WormholeKeyEncoder.hashPrefix8(0L, 0);
        this.rootHandle = allocMeta8(0L, headLeafId, headLeafId, rootHash, 0, true);
        this.maxAnchorLen = 0;
        this.anchorLenSum = 0L;
        this.nonRootAnchors = 0;
        this.hintLen = 0;
        this.metaSize = 0;
        putNewHandle(this.rootHandle, rootHash);
    }

    private static int tableSizeFor(int expectedNodes) {
        int needed = Math.max(16, expectedNodes << 1);
        int highest = Integer.highestOneBit(needed - 1);
        return Math.max(16, highest << 1);
    }

    private int allocMeta8(long p0, int leftmost, int rightmost, int hash, int prefixLen, boolean isAnchor) {
        int id;
        if (m8Free >= 0) {
            id = m8Free;
            byte[] slab = meta8s[id >>> M8_SHIFT];
            m8Free = (int) INT_LE.get(slab, (id & M8_MASK) * M8_STRIDE);
        } else {
            id = m8Next++;
            int chunkIdx = id >>> M8_SHIFT;
            int local = id & M8_MASK;
            if (meta8s == null) {
                meta8s = new byte[4][];
                meta8s[0] = new byte[8 * M8_STRIDE];
            } else if (chunkIdx == 0) {
                int cap = meta8s[0].length / M8_STRIDE;
                if (local >= cap) {
                    int newCap = Math.min(M8_CHUNK, cap << 2);
                    meta8s[0] = Arrays.copyOf(meta8s[0], newCap * M8_STRIDE);
                }
            } else {
                if (chunkIdx >= meta8s.length) {
                    meta8s = Arrays.copyOf(meta8s, meta8s.length << 1);
                }
                if (meta8s[chunkIdx] == null) {
                    meta8s[chunkIdx] = new byte[M8_CHUNK * M8_STRIDE];
                }
            }
        }
        byte[] slab = meta8s[id >>> M8_SHIFT];
        int base = (id & M8_MASK) * M8_STRIDE;
        INT_LE.set(slab, base + M_HASH, hash);
        INT_LE.set(slab, base + M_META, prefixLen | (isAnchor ? IS_ANCHOR_BIT : 0));
        INT_LE.set(slab, base + M_LEFT, leftmost);
        INT_LE.set(slab, base + M_RIGHT, rightmost);
        LONG_LE.set(slab, base + M_P0, p0);
        INT_LE.set(slab, base + M8_CHILDREN, 0);
        return (MTAG_META8 << MTAG_SHIFT) | id;
    }

    private int allocMeta16(long p0, long p1, int leftmost, int rightmost, int hash, int prefixLen, boolean isAnchor) {
        int id;
        if (m16Free >= 0) {
            id = m16Free;
            byte[] slab = meta16s[id >>> M16_SHIFT];
            m16Free = (int) INT_LE.get(slab, (id & M16_MASK) * M16_STRIDE);
        } else {
            id = m16Next++;
            int chunkIdx = id >>> M16_SHIFT;
            int local = id & M16_MASK;
            if (meta16s == null) {
                meta16s = new byte[4][];
                meta16s[0] = new byte[8 * M16_STRIDE];
            } else if (chunkIdx == 0) {
                int cap = meta16s[0].length / M16_STRIDE;
                if (local >= cap) {
                    int newCap = Math.min(M16_CHUNK, cap << 2);
                    meta16s[0] = Arrays.copyOf(meta16s[0], newCap * M16_STRIDE);
                }
            } else {
                if (chunkIdx >= meta16s.length) {
                    meta16s = Arrays.copyOf(meta16s, meta16s.length << 1);
                }
                if (meta16s[chunkIdx] == null) {
                    meta16s[chunkIdx] = new byte[M16_CHUNK * M16_STRIDE];
                }
            }
        }
        byte[] slab = meta16s[id >>> M16_SHIFT];
        int base = (id & M16_MASK) * M16_STRIDE;
        INT_LE.set(slab, base + M_HASH, hash);
        INT_LE.set(slab, base + M_META, prefixLen | (isAnchor ? IS_ANCHOR_BIT : 0));
        INT_LE.set(slab, base + M_LEFT, leftmost);
        INT_LE.set(slab, base + M_RIGHT, rightmost);
        LONG_LE.set(slab, base + M_P0, p0);
        LONG_LE.set(slab, base + M_P1, p1);
        INT_LE.set(slab, base + M16_CHILDREN, 0);
        return (MTAG_META16 << MTAG_SHIFT) | id;
    }

    private int allocMetaFull(long p0, long p1, int leftmost, int rightmost, int hash, int prefixLen, boolean isAnchor) {
        int id;
        if (mfFree >= 0) {
            id = mfFree;
            byte[] slab = metaFulls[id >>> MF_SHIFT];
            mfFree = (int) INT_LE.get(slab, (id & MF_MASK) * MF_STRIDE);
        } else {
            id = mfNext++;
            int chunkIdx = id >>> MF_SHIFT;
            int local = id & MF_MASK;
            if (metaFulls == null) {
                metaFulls = new byte[4][];
                metaFulls[0] = new byte[4 * MF_STRIDE];
            } else if (chunkIdx == 0) {
                int cap = metaFulls[0].length / MF_STRIDE;
                if (local >= cap) {
                    int newCap = Math.min(MF_CHUNK, cap << 2);
                    metaFulls[0] = Arrays.copyOf(metaFulls[0], newCap * MF_STRIDE);
                }
            } else {
                if (chunkIdx >= metaFulls.length) {
                    metaFulls = Arrays.copyOf(metaFulls, metaFulls.length << 1);
                }
                if (metaFulls[chunkIdx] == null) {
                    metaFulls[chunkIdx] = new byte[MF_CHUNK * MF_STRIDE];
                }
            }
        }
        byte[] slab = metaFulls[id >>> MF_SHIFT];
        int base = (id & MF_MASK) * MF_STRIDE;
        INT_LE.set(slab, base + M_HASH, hash);
        INT_LE.set(slab, base + M_META, prefixLen | (isAnchor ? IS_ANCHOR_BIT : 0));
        INT_LE.set(slab, base + M_LEFT, leftmost);
        INT_LE.set(slab, base + M_RIGHT, rightmost);
        LONG_LE.set(slab, base + M_P0, p0);
        LONG_LE.set(slab, base + M_P1, p1);
        LONG_LE.set(slab, base + MF_BM0, 0L);
        LONG_LE.set(slab, base + MF_BM0 + 8, 0L);
        LONG_LE.set(slab, base + MF_BM0 + 16, 0L);
        LONG_LE.set(slab, base + MF_BM0 + 24, 0L);
        return (MTAG_FULL << MTAG_SHIFT) | id;
    }

    private void freeMeta(int handle) {
        int tag = handle >>> MTAG_SHIFT;
        int id = handle & MID_MASK;
        switch (tag) {
            case MTAG_META8 -> {
                INT_LE.set(meta8s[id >>> M8_SHIFT], (id & M8_MASK) * M8_STRIDE, m8Free);
                m8Free = id;
            }
            case MTAG_META16 -> {
                INT_LE.set(meta16s[id >>> M16_SHIFT], (id & M16_MASK) * M16_STRIDE, m16Free);
                m16Free = id;
            }
            default -> {
                INT_LE.set(metaFulls[id >>> MF_SHIFT], (id & MF_MASK) * MF_STRIDE, mfFree);
                mfFree = id;
            }
        }
    }

    private byte[] metaSlabOf(int handle) {
        int id = handle & MID_MASK;
        return switch (handle >>> MTAG_SHIFT) {
            case MTAG_META8 -> meta8s[id >>> M8_SHIFT];
            case MTAG_META16 -> meta16s[id >>> M16_SHIFT];
            default -> metaFulls[id >>> MF_SHIFT];
        };
    }

    private static int metaBaseOf(int handle) {
        int id = handle & MID_MASK;
        return switch (handle >>> MTAG_SHIFT) {
            case MTAG_META8 -> (id & M8_MASK) * M8_STRIDE;
            case MTAG_META16 -> (id & M16_MASK) * M16_STRIDE;
            default -> (id & MF_MASK) * MF_STRIDE;
        };
    }

    /* ===================== Child Byte Bitmap / Inline-4 Operations ===================== */

    private int setChildByte(int slot, int handle, int b) {
        int tag = handle >>> MTAG_SHIFT;
        int id = handle & MID_MASK;
        if (tag == MTAG_FULL) {
            setFullBit(metaFulls[id >>> MF_SHIFT], (id & MF_MASK) * MF_STRIDE, b);
            return handle;
        }
        byte[] slab = (tag == MTAG_META8) ? meta8s[id >>> M8_SHIFT] : meta16s[id >>> M16_SHIFT];
        int base = (tag == MTAG_META8) ? (id & M8_MASK) * M8_STRIDE : (id & M16_MASK) * M16_STRIDE;
        int chOff = (tag == MTAG_META8) ? M8_CHILDREN : M16_CHILDREN;
        int meta = (int) INT_LE.get(slab, base + M_META);
        int cnt = (meta >>> SMALL_CNT_SHIFT) & 7;
        int cb = (int) INT_LE.get(slab, base + chOff);
        for (int i = 0; i < cnt; i++) {
            int cur = (cb >>> (i << 3)) & 0xFF;
            if (cur == b) {
                return handle; // already present
            }
            if (cur > b) {
                if (cnt < 4) {
                    int loMask = (i == 0) ? 0 : (-1 >>> ((4 - i) << 3));
                    int newCb = (cb & loMask) | (b << (i << 3)) | ((cb & ~loMask) << 8);
                    INT_LE.set(slab, base + chOff, newCb);
                    INT_LE.set(slab, base + M_META, (meta & ~SMALL_CNT_MASK) | ((cnt + 1) << SMALL_CNT_SHIFT));
                    return handle;
                }
                break;
            }
        }
        if (cnt < 4) {
            int newCb = cb | (b << (cnt << 3));
            INT_LE.set(slab, base + chOff, newCb);
            INT_LE.set(slab, base + M_META, (meta & ~SMALL_CNT_MASK) | ((cnt + 1) << SMALL_CNT_SHIFT));
            return handle;
        }
        // Promote Meta8/Meta16 -> MetaFull in place at table[slot]!
        int hash = (int) INT_LE.get(slab, base + M_HASH);
        int leftmost = (int) INT_LE.get(slab, base + M_LEFT);
        int rightmost = (int) INT_LE.get(slab, base + M_RIGHT);
        long p0 = (long) LONG_LE.get(slab, base + M_P0);
        long p1 = (tag == MTAG_META8) ? 0L : (long) LONG_LE.get(slab, base + M_P1);
        int prefixLen = meta & PREFIX_LEN_MASK;
        boolean isAnchor = (meta & IS_ANCHOR_BIT) != 0;

        int fullHandle = allocMetaFull(p0, p1, leftmost, rightmost, hash, prefixLen, isAnchor);
        int fId = fullHandle & MID_MASK;
        byte[] fSlab = metaFulls[fId >>> MF_SHIFT];
        int fBase = (fId & MF_MASK) * MF_STRIDE;
        for (int i = 0; i < 4; i++) {
            setFullBit(fSlab, fBase, (cb >>> (i << 3)) & 0xFF);
        }
        setFullBit(fSlab, fBase, b);

        table[slot] = fullHandle;
        if (handle == rootHandle) {
            rootHandle = fullHandle;
        }
        freeMeta(handle);
        return fullHandle;
    }

    private void clearChildByte(int handle, int b) {
        int tag = handle >>> MTAG_SHIFT;
        int id = handle & MID_MASK;
        if (tag == MTAG_FULL) {
            byte[] slab = metaFulls[id >>> MF_SHIFT];
            int base = (id & MF_MASK) * MF_STRIDE;
            int wOff = base + MF_BM0 + ((b >>> 6) << 3);
            LONG_LE.set(slab, wOff, ((long) LONG_LE.get(slab, wOff)) & ~(1L << (b & 63)));
            return;
        }
        byte[] slab = (tag == MTAG_META8) ? meta8s[id >>> M8_SHIFT] : meta16s[id >>> M16_SHIFT];
        int base = (tag == MTAG_META8) ? (id & M8_MASK) * M8_STRIDE : (id & M16_MASK) * M16_STRIDE;
        int chOff = (tag == MTAG_META8) ? M8_CHILDREN : M16_CHILDREN;
        int meta = (int) INT_LE.get(slab, base + M_META);
        int cnt = (meta >>> SMALL_CNT_SHIFT) & 7;
        int cb = (int) INT_LE.get(slab, base + chOff);
        for (int i = 0; i < cnt; i++) {
            if (((cb >>> (i << 3)) & 0xFF) == b) {
                int loMask = (i == 0) ? 0 : (-1 >>> ((4 - i) << 3));
                int hiMask = (i == 3) ? 0 : (-1 << ((i + 1) << 3));
                INT_LE.set(slab, base + chOff, (cb & loMask) | ((cb & hiMask) >>> 8));
                INT_LE.set(slab, base + M_META, (meta & ~SMALL_CNT_MASK) | ((cnt - 1) << SMALL_CNT_SHIFT));
                return;
            }
        }
    }

    private static void setFullBit(byte[] slab, int base, int b) {
        int wOff = base + MF_BM0 + ((b >>> 6) << 3);
        LONG_LE.set(slab, wOff, ((long) LONG_LE.get(slab, wOff)) | (1L << (b & 63)));
    }

    private int prevSetBit(int handle, int b) {
        if (b == 0) {
            return -1;
        }
        int tag = handle >>> MTAG_SHIFT;
        int id = handle & MID_MASK;
        if (tag != MTAG_FULL) {
            byte[] slab = (tag == MTAG_META8) ? meta8s[id >>> M8_SHIFT] : meta16s[id >>> M16_SHIFT];
            int base = (tag == MTAG_META8) ? (id & M8_MASK) * M8_STRIDE : (id & M16_MASK) * M16_STRIDE;
            int chOff = (tag == MTAG_META8) ? M8_CHILDREN : M16_CHILDREN;
            int cnt = (((int) INT_LE.get(slab, base + M_META)) >>> SMALL_CNT_SHIFT) & 7;
            int cb = (int) INT_LE.get(slab, base + chOff);
            for (int i = cnt - 1; i >= 0; i--) {
                int c = (cb >>> (i << 3)) & 0xFF;
                if (c < b) {
                    return c;
                }
            }
            return -1;
        }
        return prevSetBitFull(metaFulls[id >>> MF_SHIFT], (id & MF_MASK) * MF_STRIDE, b);
    }

    private static int prevSetBitFull(byte[] slab, int base, int b) {
        int w = b >>> 6;
        int bmBase = base + MF_BM0;
        int bit = b & 63;
        if (bit != 0) {
            long m = ((long) LONG_LE.get(slab, bmBase + (w << 3))) & ((1L << bit) - 1L);
            if (m != 0L) {
                return (w << 6) | (63 - Long.numberOfLeadingZeros(m));
            }
        }
        for (int i = w - 1; i >= 0; i--) {
            long word = (long) LONG_LE.get(slab, bmBase + (i << 3));
            if (word != 0L) {
                return (i << 6) | (63 - Long.numberOfLeadingZeros(word));
            }
        }
        return -1;
    }

    /* ===================== Hot-Path Routing (C2-Inlined) ===================== */

    int route8(long k0, int keyLen) {
        int[] tab = this.table;
        int mask = tab.length - 1;
        int lo = 0;
        int hi = Math.min(keyLen, maxAnchorLen);
        int best = rootHandle;
        int hint = this.hintLen;
        if (hint > 0 && hint <= hi) {
            int m = probe8(tab, mask, k0, hint);
            if (m != MTAG_EMPTY) {
                lo = hint;
                best = m;
            } else {
                hi = hint - 1;
            }
        }
        while (lo < hi) {
            int mid = (lo + hi + 1) >>> 1;
            int m = probe8(tab, mask, k0, mid);
            if (m != MTAG_EMPTY) {
                lo = mid;
                best = m;
            } else {
                hi = mid - 1;
            }
        }
        return finishRoute8(tab, mask, best, lo, k0, keyLen);
    }

    private int probe8(int[] tab, int mask, long k0, int len) {
        long mp0 = (len == 8) ? k0 : (k0 & (-1L << ((8 - len) << 3)));
        return getHandle8(tab, mask, mp0, len, WormholeKeyEncoder.hashPrefix8(mp0, len));
    }

    private int finishRoute8(int[] tab, int mask, int best, int lo, long k0, int keyLen) {
        if (lo < keyLen) {
            int nextByte = (int) ((k0 >>> ((7 - lo) << 3)) & 0xFFL);
            int prevByte = prevSetBit(best, nextByte);
            if (prevByte >= 0) {
                long bp0 = (long) LONG_LE.get(metaSlabOf(best), metaBaseOf(best) + M_P0);
                long cp0 = bp0 | ((long) prevByte << ((7 - lo) << 3));
                int clen = lo + 1;
                int child = getHandle8(tab, mask, cp0, clen, WormholeKeyEncoder.hashPrefix8(cp0, clen));
                return (int) INT_LE.get(metaSlabOf(child), metaBaseOf(child) + M_RIGHT);
            }
        }
        return finishRouteAtBest(best);
    }

    int route16(long k0, long k1, int keyLen) {
        int[] tab = this.table;
        int mask = tab.length - 1;
        int lo = 0;
        int hi = Math.min(keyLen, maxAnchorLen);
        int best = rootHandle;
        int hint = this.hintLen;
        if (hint > 0 && hint <= hi) {
            int m = probe16(tab, mask, k0, k1, hint);
            if (m != MTAG_EMPTY) {
                lo = hint;
                best = m;
            } else {
                hi = hint - 1;
            }
        }
        while (lo < hi) {
            int mid = (lo + hi + 1) >>> 1;
            int m = probe16(tab, mask, k0, k1, mid);
            if (m != MTAG_EMPTY) {
                lo = mid;
                best = m;
            } else {
                hi = mid - 1;
            }
        }
        return finishRoute16(tab, mask, best, lo, k0, k1, keyLen);
    }

    private int finishRoute16(int[] tab, int mask, int best, int lo, long k0, long k1, int keyLen) {
        if (lo < keyLen) {
            int nextByte = (lo < 8)
                    ? (int) ((k0 >>> ((7 - lo) << 3)) & 0xFFL)
                    : (int) ((k1 >>> ((15 - lo) << 3)) & 0xFFL);
            int prevByte = prevSetBit(best, nextByte);
            if (prevByte >= 0) {
                byte[] bSlab = metaSlabOf(best);
                int bBase = metaBaseOf(best);
                long bp0 = (long) LONG_LE.get(bSlab, bBase + M_P0);
                int clen = lo + 1;
                int child;
                if (lo < 8) {
                    long cp0 = bp0 | ((long) prevByte << ((7 - lo) << 3));
                    child = getHandle8(tab, mask, cp0, clen, WormholeKeyEncoder.hashPrefix8(cp0, clen));
                } else {
                    long bp1 = (best >>> MTAG_SHIFT == MTAG_META8) ? 0L : (long) LONG_LE.get(bSlab, bBase + M_P1);
                    long cp1 = bp1 | ((long) prevByte << ((15 - lo) << 3));
                    child = getHandle16(tab, mask, bp0, cp1, clen, WormholeKeyEncoder.hashPrefix16(bp0, cp1, clen));
                }
                return (int) INT_LE.get(metaSlabOf(child), metaBaseOf(child) + M_RIGHT);
            }
        }
        return finishRouteAtBest(best);
    }

    private int probe16(int[] tab, int mask, long k0, long k1, int len) {
        if (len <= 8) {
            long mp0 = (len == 8) ? k0 : (k0 & (-1L << ((8 - len) << 3)));
            return getHandle8(tab, mask, mp0, len, WormholeKeyEncoder.hashPrefix8(mp0, len));
        }
        long mp1 = (len == 16) ? k1 : (k1 & (-1L << ((16 - len) << 3)));
        return getHandle16(tab, mask, k0, mp1, len, WormholeKeyEncoder.hashPrefix16(k0, mp1, len));
    }

    int routeLongAscii(String s, int keyLen, long k0, long k1, int h16) {
        int[] tab = this.table;
        int mask = tab.length - 1;
        int lo = 0;
        int hi = Math.min(keyLen, maxAnchorLen);
        int best = rootHandle;
        int accAtLo = h16;

        int hint = this.hintLen;
        if (hint > 0 && hint <= hi) {
            int hintAcc = (hint <= 16) ? h16 : fnvAdvanceAscii(s, h16, 16, hint);
            int m = (hint <= 16)
                    ? probe16(tab, mask, k0, k1, hint)
                    : getHandleLongAscii(tab, mask, s, k0, k1, hint, WormholeKeyEncoder.mix32(hintAcc ^ hint));
            if (m != MTAG_EMPTY) {
                lo = hint;
                best = m;
                if (hint >= 16) accAtLo = hintAcc;
            } else {
                hi = hint - 1;
            }
        }

        while (lo < hi) {
            int mid = (lo + hi + 1) >>> 1;
            int midAcc = (mid <= 16) ? h16 : fnvAdvanceAscii(s, (lo >= 16) ? accAtLo : h16, (lo >= 16) ? lo : 16, mid);
            int m = (mid <= 16)
                    ? probe16(tab, mask, k0, k1, mid)
                    : getHandleLongAscii(tab, mask, s, k0, k1, mid, WormholeKeyEncoder.mix32(midAcc ^ mid));
            if (m != MTAG_EMPTY) {
                lo = mid;
                best = m;
                if (mid >= 16) accAtLo = midAcc;
            } else {
                hi = mid - 1;
            }
        }
        return finishRouteLongAscii(tab, mask, best, lo, accAtLo, s, keyLen);
    }

    private static int fnvAdvanceAscii(String s, int acc, int from, int to) {
        for (int i = from; i < to; i++) {
            acc = (acc ^ (s.charAt(i) & 0xFF)) * WormholeKeyEncoder.FNV_PRIME;
        }
        return acc;
    }

    private int finishRouteLongAscii(int[] tab, int mask, int best, int lo, int accAtLo, String s, int keyLen) {
        if (lo < keyLen) {
            int nextByte = s.charAt(lo) & 0xFF;
            int prevByte = prevSetBit(best, nextByte);
            if (prevByte >= 0) {
                int clen = lo + 1;
                byte[] bSlab = metaSlabOf(best);
                int bBase = metaBaseOf(best);
                long bp0 = (long) LONG_LE.get(bSlab, bBase + M_P0);
                int child;
                if (lo < 8) {
                    long cp0 = bp0 | ((long) prevByte << ((7 - lo) << 3));
                    child = getHandle8(tab, mask, cp0, clen, WormholeKeyEncoder.hashPrefix8(cp0, clen));
                } else if (lo < 16) {
                    long bp1 = (best >>> MTAG_SHIFT == MTAG_META8) ? 0L : (long) LONG_LE.get(bSlab, bBase + M_P1);
                    long cp1 = bp1 | ((long) prevByte << ((15 - lo) << 3));
                    child = getHandle16(tab, mask, bp0, cp1, clen, WormholeKeyEncoder.hashPrefix16(bp0, cp1, clen));
                } else {
                    int ch = WormholeKeyEncoder.mix32(((accAtLo ^ prevByte) * WormholeKeyEncoder.FNV_PRIME) ^ clen);
                    child = getChildLongAscii(tab, mask, best, lo, prevByte, ch);
                }
                return (int) INT_LE.get(metaSlabOf(child), metaBaseOf(child) + M_RIGHT);
            }
        }
        return finishRouteAtBest(best);
    }

    <K> int routeGeneral(K key, WormholeKeyEncoder<K> enc) {
        int keyLen = enc.encodedLength(key);
        int lo = 0;
        int hi = Math.min(keyLen, maxAnchorLen);
        int best = rootHandle;
        while (lo < hi) {
            int mid = (lo + hi + 1) >>> 1;
            int m = getHandleGeneral(key, mid, enc);
            if (m != MTAG_EMPTY) {
                lo = mid;
                best = m;
            } else {
                hi = mid - 1;
            }
        }
        if (lo < keyLen) {
            int nextByte = enc.byteAt(key, lo);
            int prevByte = prevSetBit(best, nextByte);
            if (prevByte >= 0) {
                int child = getChildGeneral(best, lo, prevByte);
                return (int) INT_LE.get(metaSlabOf(child), metaBaseOf(child) + M_RIGHT);
            }
        }
        return finishRouteAtBest(best);
    }

    private int finishRouteAtBest(int best) {
        byte[] slab = metaSlabOf(best);
        int base = metaBaseOf(best);
        int meta = (int) INT_LE.get(slab, base + M_META);
        int leftmost = (int) INT_LE.get(slab, base + M_LEFT);
        return (meta & IS_ANCHOR_BIT) != 0 ? leftmost : leafPrev(leftmost);
    }

    private int getHandle8(int[] tab, int mask, long p0, int len, int hash) {
        int slot = hash & mask;
        int h;
        while ((h = tab[slot]) != MTAG_EMPTY) {
            byte[] slab = metaSlabOf(h);
            int base = metaBaseOf(h);
            if ((int) INT_LE.get(slab, base + M_HASH) == hash
                    && (((int) INT_LE.get(slab, base + M_META)) & PREFIX_LEN_MASK) == len
                    && (long) LONG_LE.get(slab, base + M_P0) == p0) {
                return h;
            }
            slot = (slot + 1) & mask;
        }
        return MTAG_EMPTY;
    }

    private int getHandle16(int[] tab, int mask, long p0, long p1, int len, int hash) {
        int slot = hash & mask;
        int h;
        while ((h = tab[slot]) != MTAG_EMPTY) {
            int tag = h >>> MTAG_SHIFT;
            if (tag != MTAG_META8) {
                byte[] slab = metaSlabOf(h);
                int base = metaBaseOf(h);
                if ((int) INT_LE.get(slab, base + M_HASH) == hash
                        && (((int) INT_LE.get(slab, base + M_META)) & PREFIX_LEN_MASK) == len
                        && (long) LONG_LE.get(slab, base + M_P0) == p0
                        && (long) LONG_LE.get(slab, base + M_P1) == p1) {
                    return h;
                }
            }
            slot = (slot + 1) & mask;
        }
        return MTAG_EMPTY;
    }

    private int getHandleLongAscii(int[] tab, int mask, String s, long k0, long k1, int len, int hash) {
        int slot = hash & mask;
        int h;
        byte[] arena = this.anchorArena;
        while ((h = tab[slot]) != MTAG_EMPTY) {
            int tag = h >>> MTAG_SHIFT;
            if (tag != MTAG_META8) {
                byte[] slab = metaSlabOf(h);
                int base = metaBaseOf(h);
                if ((int) INT_LE.get(slab, base + M_HASH) == hash
                        && (((int) INT_LE.get(slab, base + M_META)) & PREFIX_LEN_MASK) == len
                        && (long) LONG_LE.get(slab, base + M_P0) == k0
                        && (long) LONG_LE.get(slab, base + M_P1) == k1) {
                    int aOff = leafAnchorOff((int) INT_LE.get(slab, base + M_LEFT));
                    boolean eq = true;
                    for (int i = len - 1; i >= 16; i--) {
                        if ((arena[aOff + i] & 0xFF) != (s.charAt(i) & 0xFF)) {
                            eq = false;
                            break;
                        }
                    }
                    if (eq) {
                        return h;
                    }
                }
            }
            slot = (slot + 1) & mask;
        }
        return MTAG_EMPTY;
    }

    private int getChildLongAscii(int[] tab, int mask, int parentHandle, int parentLen, int childByte, int childHash) {
        int childLen = parentLen + 1;
        byte[] pSlab = metaSlabOf(parentHandle);
        int pBase = metaBaseOf(parentHandle);
        long pp0 = (long) LONG_LE.get(pSlab, pBase + M_P0);
        long pp1 = (long) LONG_LE.get(pSlab, pBase + M_P1);
        int pAOff = leafAnchorOff((int) INT_LE.get(pSlab, pBase + M_LEFT));
        byte[] arena = this.anchorArena;
        int slot = childHash & mask;
        int h;
        while ((h = tab[slot]) != MTAG_EMPTY) {
            if ((h >>> MTAG_SHIFT) != MTAG_META8) {
                byte[] slab = metaSlabOf(h);
                int base = metaBaseOf(h);
                if ((int) INT_LE.get(slab, base + M_HASH) == childHash
                        && (((int) INT_LE.get(slab, base + M_META)) & PREFIX_LEN_MASK) == childLen
                        && (long) LONG_LE.get(slab, base + M_P0) == pp0
                        && (long) LONG_LE.get(slab, base + M_P1) == pp1) {
                    int cAOff = leafAnchorOff((int) INT_LE.get(slab, base + M_LEFT));
                    if ((arena[cAOff + parentLen] & 0xFF) == childByte
                            && Arrays.equals(arena, cAOff + 16, cAOff + parentLen, arena, pAOff + 16, pAOff + parentLen)) {
                        return h;
                    }
                }
            }
            slot = (slot + 1) & mask;
        }
        throw new IllegalStateException("ArenaWormhole invariant violation: bitmap child missing");
    }

    private <K> int getHandleGeneral(K key, int prefixLen, WormholeKeyEncoder<K> enc) {
        int hash = enc.prefixHash(key, prefixLen);
        int[] tab = this.table;
        int mask = tab.length - 1;
        int slot = hash & mask;
        int h;
        while ((h = tab[slot]) != MTAG_EMPTY) {
            byte[] slab = metaSlabOf(h);
            int base = metaBaseOf(h);
            if ((int) INT_LE.get(slab, base + M_HASH) == hash
                    && (((int) INT_LE.get(slab, base + M_META)) & PREFIX_LEN_MASK) == prefixLen) {
                int lm = (int) INT_LE.get(slab, base + M_LEFT);
                int aOff = leafAnchorOff(lm);
                boolean eq = true;
                for (int i = 0; i < prefixLen; i++) {
                    if (enc.byteAt(key, i) != (anchorArena[aOff + i] & 0xFF)) {
                        eq = false;
                        break;
                    }
                }
                if (eq) {
                    return h;
                }
            }
            slot = (slot + 1) & mask;
        }
        return MTAG_EMPTY;
    }

    private int getChildGeneral(int parentHandle, int parentLen, int childByte) {
        int[] tab = this.table;
        int mask = tab.length - 1;
        int childLen = parentLen + 1;
        byte[] pSlab = metaSlabOf(parentHandle);
        int pBase = metaBaseOf(parentHandle);
        long pp0 = (long) LONG_LE.get(pSlab, pBase + M_P0);
        if (parentLen < 8) {
            long cp0 = pp0 | ((long) childByte << ((7 - parentLen) << 3));
            return getHandle8(tab, mask, cp0, childLen, WormholeKeyEncoder.hashPrefix8(cp0, childLen));
        }
        long pp1 = (parentHandle >>> MTAG_SHIFT == MTAG_META8) ? 0L : (long) LONG_LE.get(pSlab, pBase + M_P1);
        if (parentLen < 16) {
            long cp1 = pp1 | ((long) childByte << ((15 - parentLen) << 3));
            return getHandle16(tab, mask, pp0, cp1, childLen, WormholeKeyEncoder.hashPrefix16(pp0, cp1, childLen));
        }
        int pAOff = leafAnchorOff((int) INT_LE.get(pSlab, pBase + M_LEFT));
        int h = WormholeKeyEncoder.hashPrefix16(pp0, pp1, 16);
        for (int i = 16; i < parentLen; i++) {
            h = (h ^ (anchorArena[pAOff + i] & 0xFF)) * WormholeKeyEncoder.FNV_PRIME;
        }
        h = (h ^ childByte) * WormholeKeyEncoder.FNV_PRIME;
        int childHash = WormholeKeyEncoder.mix32(h ^ childLen);
        return getChildLongAscii(tab, mask, parentHandle, parentLen, childByte, childHash);
    }

    /* ===================== Hash Table Mutation & Incremental Split/Merge ===================== */

    private int findSlotByAnchor(int anchorOff, int prefixLen, long p0, long p1, int hash) {
        int[] tab = this.table;
        int mask = tab.length - 1;
        int slot = hash & mask;
        int h;
        while ((h = tab[slot]) != MTAG_EMPTY) {
            byte[] slab = metaSlabOf(h);
            int base = metaBaseOf(h);
            if ((int) INT_LE.get(slab, base + M_HASH) == hash
                    && (((int) INT_LE.get(slab, base + M_META)) & PREFIX_LEN_MASK) == prefixLen
                    && (long) LONG_LE.get(slab, base + M_P0) == p0) {
                if (prefixLen <= 8) {
                    return slot;
                }
                if ((h >>> MTAG_SHIFT) != MTAG_META8 && (long) LONG_LE.get(slab, base + M_P1) == p1) {
                    if (prefixLen <= 16) {
                        return slot;
                    }
                    int lmOff = leafAnchorOff((int) INT_LE.get(slab, base + M_LEFT));
                    if (Arrays.equals(anchorArena, anchorOff + 16, anchorOff + prefixLen,
                            anchorArena, lmOff + 16, lmOff + prefixLen)) {
                        return slot;
                    }
                }
            }
            slot = (slot + 1) & mask;
        }
        return -1;
    }

    private int putNewHandle(int handle, int hash) {
        if (metaSize >= threshold) {
            resizeTable();
        }
        int[] tab = this.table;
        int mask = tab.length - 1;
        int slot = hash & mask;
        while (tab[slot] != MTAG_EMPTY) {
            slot = (slot + 1) & mask;
        }
        tab[slot] = handle;
        metaSize++;
        return slot;
    }

    private void resizeTable() {
        int[] oldTab = this.table;
        int newCap = oldTab.length << 1;
        int[] newTab = new int[newCap];
        int mask = newCap - 1;
        for (int h : oldTab) {
            if (h != MTAG_EMPTY) {
                int hash = (int) INT_LE.get(metaSlabOf(h), metaBaseOf(h) + M_HASH);
                int slot = hash & mask;
                while (newTab[slot] != MTAG_EMPTY) {
                    slot = (slot + 1) & mask;
                }
                newTab[slot] = h;
            }
        }
        this.table = newTab;
        this.threshold = newCap >>> 1;
    }

    private void deleteSlot(int slot) {
        int[] tab = this.table;
        int mask = tab.length - 1;
        int victim = tab[slot];
        int hole = slot;
        int cur = (hole + 1) & mask;
        int moved;
        while ((moved = tab[cur]) != MTAG_EMPTY) {
            int ideal = ((int) INT_LE.get(metaSlabOf(moved), metaBaseOf(moved) + M_HASH)) & mask;
            if (((cur - ideal) & mask) >= ((cur - hole) & mask)) {
                tab[hole] = moved;
                hole = cur;
            }
            cur = (cur + 1) & mask;
        }
        tab[hole] = MTAG_EMPTY;
        metaSize--;
        freeMeta(victim);
    }

    void insertAnchor(int leftId, int rightId, int anchorOff, int anchorLen) {
        int oldNext = leafNext(rightId);
        if (anchorLen > maxAnchorLen) {
            maxAnchorLen = anchorLen;
        }
        anchorLenSum += anchorLen;
        nonRootAnchors++;
        int mean = (int) (anchorLenSum / nonRootAnchors);
        hintLen = Math.max(1, mean - 1);

        long fullP0 = packArenaBE64(anchorArena, anchorOff, anchorLen);
        long fullP1 = anchorLen > 8 ? packArenaBE64(anchorArena, anchorOff + 8, anchorLen - 8) : 0L;
        int rootHash = (int) INT_LE.get(metaSlabOf(rootHandle), metaBaseOf(rootHandle) + M_HASH);
        int longHashAcc = 0;

        for (int len = 0; len <= anchorLen; len++) {
            long p0;
            long p1;
            int hash;
            if (len == 0) {
                p0 = 0L;
                p1 = 0L;
                hash = rootHash;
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
                longHashAcc = (longHashAcc ^ (anchorArena[anchorOff + len - 1] & 0xFF)) * WormholeKeyEncoder.FNV_PRIME;
                hash = WormholeKeyEncoder.mix32(longHashAcc ^ len);
            }

            int slot = findSlotByAnchor(anchorOff, len, p0, p1, hash);
            if (slot < 0) {
                int u = (len <= 8)
                        ? allocMeta8(p0, rightId, rightId, hash, len, len == anchorLen)
                        : allocMeta16(p0, p1, rightId, rightId, hash, len, len == anchorLen);
                int newSlot = putNewHandle(u, hash);
                if (len < anchorLen) {
                    setChildByte(newSlot, u, anchorArena[anchorOff + len] & 0xFF);
                }
            } else {
                int u = table[slot];
                byte[] uSlab = metaSlabOf(u);
                int uBase = metaBaseOf(u);
                if ((int) INT_LE.get(uSlab, uBase + M_RIGHT) == leftId) {
                    INT_LE.set(uSlab, uBase + M_RIGHT, rightId);
                }
                if (oldNext >= 0 && (int) INT_LE.get(uSlab, uBase + M_LEFT) == oldNext) {
                    INT_LE.set(uSlab, uBase + M_LEFT, rightId);
                }
                if (len == anchorLen) {
                    INT_LE.set(uSlab, uBase + M_META, ((int) INT_LE.get(uSlab, uBase + M_META)) | IS_ANCHOR_BIT);
                }
                if (len < anchorLen) {
                    setChildByte(slot, u, anchorArena[anchorOff + len] & 0xFF);
                }
            }
        }
    }

    void deleteAnchor(int leftId, int rightId, int oldNext, int anchorOff, int anchorLen) {
        anchorLenSum -= anchorLen;
        nonRootAnchors--;
        hintLen = nonRootAnchors > 0 ? Math.max(1, (int) (anchorLenSum / nonRootAnchors) - 1) : 0;

        long fullP0 = packArenaBE64(anchorArena, anchorOff, anchorLen);
        long fullP1 = anchorLen > 8 ? packArenaBE64(anchorArena, anchorOff + 8, anchorLen - 8) : 0L;
        int rootHash = (int) INT_LE.get(metaSlabOf(rootHandle), metaBaseOf(rootHandle) + M_HASH);
        int longHashAcc = 0;
        int parentHandle = MTAG_EMPTY;

        for (int len = 0; len <= anchorLen; len++) {
            long p0;
            long p1;
            int hash;
            if (len == 0) {
                p0 = 0L;
                p1 = 0L;
                hash = rootHash;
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
                longHashAcc = (longHashAcc ^ (anchorArena[anchorOff + len - 1] & 0xFF)) * WormholeKeyEncoder.FNV_PRIME;
                hash = WormholeKeyEncoder.mix32(longHashAcc ^ len);
            }

            int slot = findSlotByAnchor(anchorOff, len, p0, p1, hash);
            int u = table[slot];
            byte[] uSlab = metaSlabOf(u);
            int uBase = metaBaseOf(u);
            int lm = (int) INT_LE.get(uSlab, uBase + M_LEFT);
            int rm = (int) INT_LE.get(uSlab, uBase + M_RIGHT);
            if (lm == rightId && rm == rightId) {
                clearChildByte(parentHandle, anchorArena[anchorOff + len - 1] & 0xFF);
                deleteSlot(slot);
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
                        longHashAcc = (longHashAcc ^ (anchorArena[anchorOff + l - 1] & 0xFF)) * WormholeKeyEncoder.FNV_PRIME;
                        dhash = WormholeKeyEncoder.mix32(longHashAcc ^ l);
                    }
                    int dSlot = findSlotByAnchor(anchorOff, l, dp0, dp1, dhash);
                    if (dSlot >= 0) {
                        deleteSlot(dSlot);
                    }
                }
                return;
            }
            if (lm == rightId) {
                INT_LE.set(uSlab, uBase + M_LEFT, oldNext);
            }
            if (rm == rightId) {
                INT_LE.set(uSlab, uBase + M_RIGHT, leftId);
            }
            if (len == anchorLen) {
                INT_LE.set(uSlab, uBase + M_META, ((int) INT_LE.get(uSlab, uBase + M_META)) & ~IS_ANCHOR_BIT);
            }
            parentHandle = u;
        }
    }

    private static long packArenaBE64(byte[] arena, int off, int avail) {
        if (avail <= 0) {
            return 0L;
        }
        if (avail >= 8) {
            return ((arena[off] & 0xFFL) << 56)
                    | ((arena[off + 1] & 0xFFL) << 48)
                    | ((arena[off + 2] & 0xFFL) << 40)
                    | ((arena[off + 3] & 0xFFL) << 32)
                    | ((arena[off + 4] & 0xFFL) << 24)
                    | ((arena[off + 5] & 0xFFL) << 16)
                    | ((arena[off + 6] & 0xFFL) << 8)
                    | (arena[off + 7] & 0xFFL);
        }
        long w = 0L;
        for (int i = 0; i < avail; i++) {
            w |= (arena[off + i] & 0xFFL) << ((7 - i) << 3);
        }
        return w;
    }
}

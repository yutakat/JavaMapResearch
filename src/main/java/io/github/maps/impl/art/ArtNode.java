package io.github.maps.impl.art;

import java.util.function.BiConsumer;

/**
 * Adaptive Radix Tree (ART, Leis, Kemper &amp; Neumann, ICDE 2013) node hierarchy.
 *
 * <p>Implements the exact representations verified in {@code formal/art/Art/Node.lean} and
 * {@code formal/art/Art/Ops.lean}:
 * <ul>
 *   <li>{@link Leaf}: single key/value entry (24 B; no duplicate {@code byte[]} copy).</li>
 *   <li>{@link Node4}: inline packed {@code int keys} (4 unsigned bytes) + inline {@code c0..c3}
 *       child references (single 48 B heap object, zero child-array indirection).</li>
 *   <li>{@link Node16}: inline packed {@code long keys0, keys1} (16 sorted unsigned bytes) scanned
 *       via 2&times;64-bit SWAR + {@code Object[16]}.</li>
 *   <li>{@link Node48}: 1-based {@code byte[256] childIndex} ({@code 0 = absent}, {@code 1..48})
 *       + {@code Object[48]} + 48-bit {@code long freeMask} for O(1) slot allocation/freeing.</li>
 *   <li>{@link Node256}: O(1) direct-indexed {@code Object[256]}.</li>
 * </ul>
 *
 * <p>Every {@link InnerNode} stores hybrid/optimistic path compression inline:
 * {@code long prefix8} (up to 8 leading bytes packed big-endian, unused low bytes zeroed) +
 * {@code int prefixLen} (true compressed length, zero {@code byte[]} allocation).
 */
final class ArtNode {

    static final byte KIND_4 = 0;
    static final byte KIND_16 = 1;
    static final byte KIND_48 = 2;
    static final byte KIND_256 = 3;

    static final int SHRINK_16_TO_4 = 3;
    static final int SHRINK_48_TO_16 = 12;
    static final int SHRINK_256_TO_48 = 37;

    private static final long SWAR_ONES = 0x0101_0101_0101_0101L;
    private static final long SWAR_HIGHS = 0x8080_8080_8080_8080L;

    private ArtNode() {}

    static final class Leaf<K, V> {
        final K key;
        V value;

        Leaf(K key, V value) {
            this.key = key;
            this.value = value;
        }
    }

    abstract static class InnerNode {
        long prefix8;
        int prefixLen;
        short count;
        final byte kind;

        InnerNode(byte kind, long prefix8, int prefixLen) {
            this.kind = kind;
            this.prefix8 = prefix8;
            this.prefixLen = prefixLen;
        }
    }

    /**
     * 4-child adaptive node packed into a single 48-byte heap object (no child array).
     * Lanes {@code 0..count-1} in {@code keys} are strictly sorted unsigned bytes;
     * unused lanes {@code count..3} are {@code 0} with {@code null} child fields.
     */
    static final class Node4 extends InnerNode {
        int keys;
        Object c0;
        Object c1;
        Object c2;
        Object c3;

        Node4(long prefix8, int prefixLen) {
            super(KIND_4, prefix8, prefixLen);
        }

        static Node4 ofPair(long prefix8, int prefixLen, int b1, Object child1, int b2, Object child2) {
            Node4 n = new Node4(prefix8, prefixLen);
            n.count = 2;
            if (b1 < b2) {
                n.keys = b1 | (b2 << 8);
                n.c0 = child1;
                n.c1 = child2;
            } else {
                n.keys = b2 | (b1 << 8);
                n.c0 = child2;
                n.c1 = child1;
            }
            return n;
        }

        void setChildAt(int idx, Object child) {
            switch (idx) {
                case 0 -> c0 = child;
                case 1 -> c1 = child;
                case 2 -> c2 = child;
                default -> c3 = child;
            }
        }

        Object getChildAt(int idx) {
            return switch (idx) {
                case 0 -> c0;
                case 1 -> c1;
                case 2 -> c2;
                default -> c3;
            };
        }

        int keyAt(int idx) {
            return (keys >>> (idx << 3)) & 0xFF;
        }

        void replaceChild(int b, Object child) {
            int k = keys;
            if ((k & 0xFF) == b) {
                c0 = child;
            } else if (((k >>> 8) & 0xFF) == b) {
                c1 = child;
            } else if (((k >>> 16) & 0xFF) == b) {
                c2 = child;
            } else {
                c3 = child;
            }
        }

        InnerNode addChild(int b, Object child) {
            int cnt = count;
            if (cnt < 4) {
                int k = keys;
                int pos = 0;
                while (pos < cnt && ((k >>> (pos << 3)) & 0xFF) < b) {
                    pos++;
                }
                int loMask = (pos == 0) ? 0 : (-1 >>> ((4 - pos) << 3));
                keys = (k & loMask) | (b << (pos << 3)) | ((k & ~loMask) << 8);
                switch (pos) {
                    case 0 -> { c3 = c2; c2 = c1; c1 = c0; c0 = child; }
                    case 1 -> { c3 = c2; c2 = c1; c1 = child; }
                    case 2 -> { c3 = c2; c2 = child; }
                    default -> c3 = child;
                }
                count = (short) (cnt + 1);
                return this;
            }
            Node16 grown = new Node16(prefix8, prefixLen);
            grown.keys0 = Integer.toUnsignedLong(keys);
            grown.children[0] = c0;
            grown.children[1] = c1;
            grown.children[2] = c2;
            grown.children[3] = c3;
            grown.count = 4;
            return grown.addChild(b, child);
        }

        Object removeChild(int b) {
            int cnt = count;
            int k = keys;
            int pos = -1;
            for (int i = 0; i < cnt; i++) {
                if (((k >>> (i << 3)) & 0xFF) == b) {
                    pos = i;
                    break;
                }
            }
            if (pos < 0) {
                return this;
            }
            int loMask = (pos == 0) ? 0 : (-1 >>> ((4 - pos) << 3));
            int hiMask = (pos == 3) ? 0 : (-1 << ((pos + 1) << 3));
            keys = (k & loMask) | ((k & hiMask) >>> 8);
            switch (pos) {
                case 0 -> { c0 = c1; c1 = c2; c2 = c3; c3 = null; }
                case 1 -> { c1 = c2; c2 = c3; c3 = null; }
                case 2 -> { c2 = c3; c3 = null; }
                default -> c3 = null;
            }
            int newCnt = cnt - 1;
            count = (short) newCnt;
            if (newCnt == 0) {
                return null;
            }
            if (newCnt == 1) {
                // Path-collapsing delete: merge sole child with this node's compressed prefix!
                Object sole = c0;
                if (sole instanceof InnerNode child) {
                    int soleByte = keys & 0xFF;
                    int p = prefixLen;
                    if (p >= 8) {
                        child.prefix8 = prefix8;
                    } else {
                        long combined = prefix8 | (((long) soleByte) << ((7 - p) << 3));
                        if (p < 7) {
                            combined |= (child.prefix8 >>> ((p + 1) << 3));
                        }
                        child.prefix8 = combined;
                    }
                    child.prefixLen = p + 1 + child.prefixLen;
                }
                return sole;
            }
            return this;
        }
    }

    /**
     * 16-child adaptive node with inline sorted {@code long keys0, keys1} (SWAR-scanned) + {@code Object[16]}.
     * Unused lanes {@code count..15} are {@code 0} with {@code null} children.
     */
    static final class Node16 extends InnerNode {
        long keys0;
        long keys1;
        final Object[] children = new Object[16];

        Node16(long prefix8, int prefixLen) {
            super(KIND_16, prefix8, prefixLen);
        }

        int keyAt(int idx) {
            return idx < 8
                    ? (int) ((keys0 >>> (idx << 3)) & 0xFFL)
                    : (int) ((keys1 >>> ((idx - 8) << 3)) & 0xFFL);
        }

        int findPos(int b) {
            long broadcast = (b & 0xFFL) * SWAR_ONES;
            long x0 = keys0 ^ broadcast;
            long m0 = (x0 - SWAR_ONES) & ~x0 & SWAR_HIGHS;
            if (m0 != 0L) {
                int idx = Long.numberOfTrailingZeros(m0) >>> 3;
                return idx < count ? idx : -1;
            }
            long x1 = keys1 ^ broadcast;
            long m1 = (x1 - SWAR_ONES) & ~x1 & SWAR_HIGHS;
            if (m1 != 0L) {
                int idx = 8 + (Long.numberOfTrailingZeros(m1) >>> 3);
                return idx < count ? idx : -1;
            }
            return -1;
        }

        void replaceChild(int b, Object child) {
            int pos = findPos(b);
            if (pos >= 0) {
                children[pos] = child;
            }
        }

        InnerNode addChild(int b, Object child) {
            int cnt = count;
            if (cnt < 16) {
                int pos = 0;
                while (pos < cnt && keyAt(pos) < b) {
                    pos++;
                }
                if (pos < cnt) {
                    System.arraycopy(children, pos, children, pos + 1, cnt - pos);
                }
                children[pos] = child;
                if (pos < 8) {
                    keys1 = (keys1 << 8) | (keys0 >>> 56);
                    long loMask = (pos == 0) ? 0L : (-1L >>> ((8 - pos) << 3));
                    keys0 = (keys0 & loMask) | ((b & 0xFFL) << (pos << 3)) | ((keys0 & ~loMask) << 8);
                } else {
                    int p = pos - 8;
                    long loMask = (p == 0) ? 0L : (-1L >>> ((8 - p) << 3));
                    keys1 = (keys1 & loMask) | ((b & 0xFFL) << (p << 3)) | ((keys1 & ~loMask) << 8);
                }
                count = (short) (cnt + 1);
                return this;
            }
            Node48 grown = new Node48(prefix8, prefixLen);
            for (int i = 0; i < 16; i++) {
                int kb = keyAt(i);
                grown.childIndex[kb] = (byte) (i + 1);
                grown.children[i] = children[i];
            }
            grown.count = 16;
            grown.occupiedMask = 0xFFFFL;
            return grown.addChild(b, child);
        }

        InnerNode removeChild(int b) {
            int pos = findPos(b);
            if (pos < 0) {
                return this;
            }
            int cnt = count;
            int tail = cnt - pos - 1;
            if (tail > 0) {
                System.arraycopy(children, pos + 1, children, pos, tail);
            }
            children[cnt - 1] = null;
            if (pos < 8) {
                long loMask = (pos == 0) ? 0L : (-1L >>> ((8 - pos) << 3));
                long hiMask = (pos == 7) ? 0L : (-1L << ((pos + 1) << 3));
                keys0 = (keys0 & loMask) | ((keys0 & hiMask) >>> 8) | ((keys1 & 0xFFL) << 56);
                keys1 >>>= 8;
            } else {
                int p = pos - 8;
                long loMask = (p == 0) ? 0L : (-1L >>> ((8 - p) << 3));
                long hiMask = (p == 7) ? 0L : (-1L << ((p + 1) << 3));
                keys1 = (keys1 & loMask) | ((keys1 & hiMask) >>> 8);
            }
            int newCnt = cnt - 1;
            count = (short) newCnt;
            if (newCnt <= SHRINK_16_TO_4) {
                Node4 shrunk = new Node4(prefix8, prefixLen);
                shrunk.keys = (int) keys0;
                shrunk.count = (short) newCnt;
                if (newCnt > 0) shrunk.c0 = children[0];
                if (newCnt > 1) shrunk.c1 = children[1];
                if (newCnt > 2) shrunk.c2 = children[2];
                return shrunk;
            }
            return this;
        }
    }

    /**
     * 48-child adaptive node with 1-based {@code byte[256] childIndex} ({@code 0 = absent}) +
     * {@code Object[48]} + {@code long occupiedMask} for O(1) slot allocation and freeing.
     */
    static final class Node48 extends InnerNode {
        final byte[] childIndex = new byte[256];
        final Object[] children = new Object[48];
        long occupiedMask;

        Node48(long prefix8, int prefixLen) {
            super(KIND_48, prefix8, prefixLen);
        }

        void replaceChild(int b, Object child) {
            int idx = childIndex[b];
            if (idx != 0) {
                children[idx - 1] = child;
            }
        }

        InnerNode addChild(int b, Object child) {
            int cnt = count;
            if (cnt < 48) {
                int slot = Long.numberOfTrailingZeros(~occupiedMask);
                occupiedMask |= (1L << slot);
                childIndex[b] = (byte) (slot + 1);
                children[slot] = child;
                count = (short) (cnt + 1);
                return this;
            }
            Node256 grown = new Node256(prefix8, prefixLen);
            for (int kb = 0; kb < 256; kb++) {
                int idx = childIndex[kb];
                if (idx != 0) {
                    grown.children[kb] = children[idx - 1];
                }
            }
            grown.count = (short) cnt;
            return grown.addChild(b, child);
        }

        InnerNode removeChild(int b) {
            int idx = childIndex[b];
            if (idx == 0) {
                return this;
            }
            int slot = idx - 1;
            childIndex[b] = 0;
            children[slot] = null;
            occupiedMask &= ~(1L << slot);
            int newCnt = count - 1;
            count = (short) newCnt;
            if (newCnt <= SHRINK_48_TO_16) {
                Node16 shrunk = new Node16(prefix8, prefixLen);
                long k0 = 0L;
                long k1 = 0L;
                int pos = 0;
                for (int kb = 0; kb < 256; kb++) {
                    int ci = childIndex[kb];
                    if (ci != 0) {
                        if (pos < 8) {
                            k0 |= ((long) kb) << (pos << 3);
                        } else {
                            k1 |= ((long) kb) << ((pos - 8) << 3);
                        }
                        shrunk.children[pos++] = children[ci - 1];
                    }
                }
                shrunk.keys0 = k0;
                shrunk.keys1 = k1;
                shrunk.count = (short) pos;
                return shrunk;
            }
            return this;
        }
    }

    /** 256-child direct-indexed adaptive node. */
    static final class Node256 extends InnerNode {
        final Object[] children = new Object[256];

        Node256(long prefix8, int prefixLen) {
            super(KIND_256, prefix8, prefixLen);
        }

        void replaceChild(int b, Object child) {
            children[b] = child;
        }

        InnerNode addChild(int b, Object child) {
            if (children[b] == null) {
                count = (short) (count + 1);
            }
            children[b] = child;
            return this;
        }

        InnerNode removeChild(int b) {
            if (children[b] == null) {
                return this;
            }
            children[b] = null;
            int newCnt = count - 1;
            count = (short) newCnt;
            if (newCnt <= SHRINK_256_TO_48) {
                Node48 shrunk = new Node48(prefix8, prefixLen);
                int slot = 0;
                for (int kb = 0; kb < 256; kb++) {
                    Object ch = children[kb];
                    if (ch != null) {
                        shrunk.childIndex[kb] = (byte) (slot + 1);
                        shrunk.children[slot++] = ch;
                    }
                }
                shrunk.count = (short) slot;
                shrunk.occupiedMask = (slot == 64) ? -1L : ((1L << slot) - 1L);
                return shrunk;
            }
            return this;
        }
    }

    /**
     * Static, monomorphic child lookup avoiding megamorphic 4-way virtual dispatch.
     * Inlined cleanly by HotSpot C2 ({@code < 160} bytecode bytes).
     */
    static Object findChild(InnerNode node, int b) {
        switch (node.kind) {
            case KIND_4 -> {
                Node4 n = (Node4) node;
                int k = n.keys;
                if ((k & 0xFF) == b) return n.c0;
                if (((k >>> 8) & 0xFF) == b) return n.c1;
                if (((k >>> 16) & 0xFF) == b) return n.c2;
                if ((k >>> 24) == b) return n.c3;
                return null;
            }
            case KIND_16 -> {
                Node16 n = (Node16) node;
                long broadcast = (b & 0xFFL) * SWAR_ONES;
                long x0 = n.keys0 ^ broadcast;
                long m0 = (x0 - SWAR_ONES) & ~x0 & SWAR_HIGHS;
                if (m0 != 0L) {
                    return n.children[Long.numberOfTrailingZeros(m0) >>> 3];
                }
                long x1 = n.keys1 ^ broadcast;
                long m1 = (x1 - SWAR_ONES) & ~x1 & SWAR_HIGHS;
                if (m1 != 0L) {
                    return n.children[8 + (Long.numberOfTrailingZeros(m1) >>> 3)];
                }
                return null;
            }
            case KIND_48 -> {
                Node48 n = (Node48) node;
                int idx = n.childIndex[b];
                return idx != 0 ? n.children[idx - 1] : null;
            }
            default -> {
                return ((Node256) node).children[b];
            }
        }
    }

    static void replaceChild(InnerNode node, int b, Object child) {
        switch (node.kind) {
            case KIND_4 -> ((Node4) node).replaceChild(b, child);
            case KIND_16 -> ((Node16) node).replaceChild(b, child);
            case KIND_48 -> ((Node48) node).replaceChild(b, child);
            default -> ((Node256) node).replaceChild(b, child);
        }
    }

    static InnerNode addChild(InnerNode node, int b, Object child) {
        return switch (node.kind) {
            case KIND_4 -> ((Node4) node).addChild(b, child);
            case KIND_16 -> ((Node16) node).addChild(b, child);
            case KIND_48 -> ((Node48) node).addChild(b, child);
            default -> ((Node256) node).addChild(b, child);
        };
    }

    static Object removeChild(InnerNode node, int b) {
        return switch (node.kind) {
            case KIND_4 -> ((Node4) node).removeChild(b);
            case KIND_16 -> ((Node16) node).removeChild(b);
            case KIND_48 -> ((Node48) node).removeChild(b);
            default -> ((Node256) node).removeChild(b);
        };
    }

    /**
     * Returns any leaf from a non-empty subtree (used by hybrid path compression when {@code prefixLen > 8},
     * justified by {@code art_subtree_shares_prefix} in {@code formal/art/Art/Ops.lean}).
     */
    @SuppressWarnings("unchecked")
    static <K, V> Leaf<K, V> anyLeaf(Object node) {
        Object cur = node;
        while (cur instanceof InnerNode inner) {
            switch (inner.kind) {
                case KIND_4 -> cur = ((Node4) inner).c0;
                case KIND_16 -> cur = ((Node16) inner).children[0];
                case KIND_48 -> {
                    Node48 n48 = (Node48) inner;
                    int slot = Long.numberOfTrailingZeros(n48.occupiedMask);
                    cur = n48.children[slot];
                }
                default -> {
                    Object[] ch = ((Node256) inner).children;
                    Object next = null;
                    for (int i = 0; i < 256; i++) {
                        if (ch[i] != null) {
                            next = ch[i];
                            break;
                        }
                    }
                    cur = next;
                }
            }
        }
        return (Leaf<K, V>) cur;
    }

    /** Zero-allocation in-order traversal (exact ascending encoded byte order). */
    @SuppressWarnings("unchecked")
    static <K, V> void forEach(Object node, BiConsumer<? super K, ? super V> action) {
        if (node == null) {
            return;
        }
        if (node instanceof Leaf<?, ?> rawLeaf) {
            Leaf<K, V> leaf = (Leaf<K, V>) rawLeaf;
            action.accept(leaf.key, leaf.value);
            return;
        }
        InnerNode inner = (InnerNode) node;
        switch (inner.kind) {
            case KIND_4 -> {
                Node4 n = (Node4) inner;
                int cnt = n.count;
                if (cnt > 0) forEach(n.c0, action);
                if (cnt > 1) forEach(n.c1, action);
                if (cnt > 2) forEach(n.c2, action);
                if (cnt > 3) forEach(n.c3, action);
            }
            case KIND_16 -> {
                Node16 n = (Node16) inner;
                int cnt = n.count;
                Object[] ch = n.children;
                for (int i = 0; i < cnt; i++) {
                    forEach(ch[i], action);
                }
            }
            case KIND_48 -> {
                Node48 n = (Node48) inner;
                byte[] idx = n.childIndex;
                Object[] ch = n.children;
                for (int b = 0; b < 256; b++) {
                    int slot = idx[b];
                    if (slot != 0) {
                        forEach(ch[slot - 1], action);
                    }
                }
            }
            default -> {
                Object[] ch = ((Node256) inner).children;
                for (int b = 0; b < 256; b++) {
                    Object c = ch[b];
                    if (c != null) {
                        forEach(c, action);
                    }
                }
            }
        }
    }
}

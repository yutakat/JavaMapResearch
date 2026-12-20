package io.github.maps.impl.art;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;

/**
 * Optimistic Lock Coupling (OLC) Adaptive Radix Tree nodes (Leis, Scheibner, Kemper &amp; Neumann,
 * DaMoN 2016), implementing the bit-level {@code versionLock} and {@code Leaf.value} CAS/TOMBSTONE
 * protocols formally verified in {@code formal/artolc/}.
 *
 * <p>Every {@link InnerNode} carries a 64-bit {@code versionLock}:
 * <ul>
 *   <li>bit 0 ({@code 1L}): {@code LOCKED}</li>
 *   <li>bit 1 ({@code 2L}): {@code OBSOLETE} (permanently set when replaced by grow/shrink/collapse)</li>
 *   <li>bits 2..63 ({@code +4L}): monotonic version counter</li>
 * </ul>
 * All read methods ({@link InnerNode#findChildSafe}, {@link InnerNode#firstChildSafe}, etc.) are
 * guaranteed never to throw {@link ArrayIndexOutOfBoundsException} or {@link NullPointerException}
 * even during concurrent torn reads, allowing lock-free optimistic traversal validated by
 * {@link InnerNode#checkOrRestart(long)}.
 */
final class OlcArtNode {

    static final byte KIND_ROOT = -1;
    static final byte KIND_4 = 0;
    static final byte KIND_16 = 1;
    static final byte KIND_48 = 2;
    static final byte KIND_256 = 3;

    static final int SHRINK_16_TO_4 = 3;
    static final int SHRINK_48_TO_16 = 12;
    static final int SHRINK_256_TO_48 = 37;

    static final Object TOMBSTONE = new Object();

    private static final long LOCKED_OR_OBSOLETE = 3L;
    private static final long SWAR_ONES = 0x0101_0101_0101_0101L;
    private static final long SWAR_HIGHS = 0x8080_8080_8080_8080L;

    private static final VarHandle VL;
    private static final VarHandle LEAF_VAL;

    static {
        try {
            MethodHandles.Lookup l = MethodHandles.lookup();
            VL = l.findVarHandle(InnerNode.class, "versionLock", long.class);
            LEAF_VAL = l.findVarHandle(Leaf.class, "value", Object.class);
        } catch (ReflectiveOperationException e) {
            throw new ExceptionInInitializerError(e);
        }
    }

    private OlcArtNode() {}

    /**
     * Immutable-key leaf entry with atomic {@code value} supporting lock-free CAS updates
     * ({@code putUpdateExisting}) and absorbing {@link #TOMBSTONE} removal.
     */
    static final class Leaf<K, V> {
        final K key;
        @SuppressWarnings("unused")
        volatile Object value;

        Leaf(K key, V value) {
            this.key = key;
            this.value = value;
        }

        Object getValueAcquire() {
            return LEAF_VAL.getAcquire(this);
        }

        boolean casValue(Object expected, Object newVal) {
            return LEAF_VAL.compareAndSet(this, expected, newVal);
        }

        Object getAndSetTombstone() {
            return LEAF_VAL.getAndSet(this, TOMBSTONE);
        }
    }

    abstract static class InnerNode {
        @SuppressWarnings("unused")
        volatile long versionLock;
        long prefix8;
        int prefixLen;
        short count;
        final byte kind;

        InnerNode(byte kind, long prefix8, int prefixLen) {
            this.kind = kind;
            this.prefix8 = prefix8;
            this.prefixLen = prefixLen;
        }

        /** Returns {@code true} if this node has permanently transitioned to {@code OBSOLETE}. */
        boolean isObsoleteAcquire() {
            return (((long) VL.getAcquire(this)) & 2L) != 0L;
        }

        /**
         * Optimistically reads a clean (unlocked, non-obsolete) version word, spinning briefly
         * if transiently locked. Returns {@code -1L} if obsolete or still locked after brief spin.
         */
        long readLockOrRestart() {
            long v = (long) VL.getAcquire(this);
            if ((v & LOCKED_OR_OBSOLETE) == 0L) {
                return v;
            }
            if ((v & 2L) != 0L) {
                return -1L; // OBSOLETE -> must restart from root immediately
            }
            for (int i = 0; i < 8; i++) {
                Thread.onSpinWait();
                v = (long) VL.getAcquire(this);
                if ((v & LOCKED_OR_OBSOLETE) == 0L) {
                    return v;
                }
                if ((v & 2L) != 0L) {
                    return -1L;
                }
            }
            return -1L;
        }

        /**
         * Validates that no write has occurred since {@code startVer}, issuing a LoadLoad fence
         * to prevent C2 from hoisting version re-reads above child/prefix loads.
         */
        boolean checkOrRestart(long startVer) {
            VarHandle.loadLoadFence();
            return (long) VL.getAcquire(this) == startVer;
        }

        /** Atomically upgrades a clean {@code startVer} to a write lock ({@code startVer + 1L}). */
        boolean upgradeToWriteLockOrRestart(long startVer) {
            return VL.compareAndSet(this, startVer, startVer + 1L);
        }

        /**
         * Acquires write lock on a child node whose parent is ALREADY write-locked (so this node
         * cannot become obsolete). Returns the locked version word ({@code cleanVer + 1L}).
         */
        long lockChildUnderParentLock() {
            for (;;) {
                long v = (long) VL.getAcquire(this);
                if ((v & LOCKED_OR_OBSOLETE) == 0L && VL.compareAndSet(this, v, v + 1L)) {
                    return v + 1L;
                }
                Thread.onSpinWait();
            }
        }

        /** Releases write lock normally: clears LOCKED bit and increments version ({@code +3L}). */
        void writeUnlock(long lockedVer) {
            VL.setRelease(this, lockedVer + 3L);
        }

        /** Releases write lock and marks node permanently OBSOLETE ({@code +5L}). */
        void writeUnlockObsolete(long lockedVer) {
            VL.setRelease(this, lockedVer + 5L);
        }

        abstract Object findChildSafe(int b);

        abstract void replaceChild(int b, Object newChild);

        abstract Object firstChildSafe();

        abstract Object lastChildSafe();

        abstract Object floorChildSafe(int b, int[] outByte);

        abstract Object ceilChildSafe(int b, int[] outByte);

        abstract int snapshotChildren(int[] keysOut, Object[] childrenOut);
    }

    /** Sentinel root wrapper (depth -1) so root updates follow the exact OLC parent-child protocol. */
    static final class RootHolder extends InnerNode {
        Object child;

        RootHolder() {
            super(KIND_ROOT, 0L, 0);
        }

        @Override
        Object findChildSafe(int b) {
            return child;
        }

        @Override
        void replaceChild(int b, Object newChild) {
            this.child = newChild;
        }

        @Override
        Object firstChildSafe() {
            return child;
        }

        @Override
        Object lastChildSafe() {
            return child;
        }

        @Override
        Object floorChildSafe(int b, int[] outByte) {
            return child;
        }

        @Override
        Object ceilChildSafe(int b, int[] outByte) {
            return child;
        }

        @Override
        int snapshotChildren(int[] keysOut, Object[] childrenOut) {
            Object c = child;
            if (c == null) return 0;
            keysOut[0] = 0;
            childrenOut[0] = c;
            return 1;
        }
    }

    /** 4-child adaptive node with inline packed keys and inline child references (zero child array). */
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

        @Override
        Object findChildSafe(int b) {
            int cnt = count;
            int k = keys;
            if (cnt > 0 && (k & 0xFF) == b) return c0;
            if (cnt > 1 && ((k >>> 8) & 0xFF) == b) return c1;
            if (cnt > 2 && ((k >>> 16) & 0xFF) == b) return c2;
            if (cnt > 3 && ((k >>> 24) & 0xFF) == b) return c3;
            return null;
        }

        @Override
        void replaceChild(int b, Object child) {
            int k = keys;
            if ((k & 0xFF) == b) c0 = child;
            else if (((k >>> 8) & 0xFF) == b) c1 = child;
            else if (((k >>> 16) & 0xFF) == b) c2 = child;
            else c3 = child;
        }

        void addChildInPlace(int b, Object child) {
            int cnt = count;
            int k = keys;
            int pos = 0;
            while (pos < cnt && ((k >>> (pos << 3)) & 0xFF) < b) pos++;
            int loMask = (pos == 0) ? 0 : (-1 >>> ((4 - pos) << 3));
            keys = (k & loMask) | (b << (pos << 3)) | ((k & ~loMask) << 8);
            switch (pos) {
                case 0 -> { c3 = c2; c2 = c1; c1 = c0; c0 = child; }
                case 1 -> { c3 = c2; c2 = c1; c1 = child; }
                case 2 -> { c3 = c2; c2 = child; }
                default -> c3 = child;
            }
            count = (short) (cnt + 1);
        }

        Node16 growWithChild(int b, Object child) {
            Node16 grown = new Node16(prefix8, prefixLen);
            grown.keys0 = Integer.toUnsignedLong(keys);
            grown.children[0] = c0;
            grown.children[1] = c1;
            grown.children[2] = c2;
            grown.children[3] = c3;
            grown.count = 4;
            grown.addChildInPlace(b, child);
            return grown;
        }

        void removeChildInPlace(int b) {
            int cnt = count;
            int k = keys;
            int pos = -1;
            for (int i = 0; i < cnt; i++) {
                if (((k >>> (i << 3)) & 0xFF) == b) {
                    pos = i;
                    break;
                }
            }
            if (pos < 0) return;
            switch (pos) {
                case 0 -> { c0 = c1; c1 = c2; c2 = c3; c3 = null; }
                case 1 -> { c1 = c2; c2 = c3; c3 = null; }
                case 2 -> { c2 = c3; c3 = null; }
                default -> c3 = null;
            }
            int loMask = (pos == 0) ? 0 : (-1 >>> ((4 - pos) << 3));
            int hiMask = (pos == 3) ? 0 : (-1 << ((pos + 1) << 3));
            keys = (k & loMask) | ((k & hiMask) >>> 8);
            count = (short) (cnt - 1);
        }

        /** When {@code count == 2}, returns the surviving sibling and stores its byte in {@code outByte[0]}. */
        Object survivingSibling(int removedByte, int[] outByte) {
            int k = keys;
            if ((k & 0xFF) == removedByte) {
                outByte[0] = (k >>> 8) & 0xFF;
                return c1;
            }
            outByte[0] = k & 0xFF;
            return c0;
        }

        @Override
        Object firstChildSafe() {
            return count > 0 ? c0 : null;
        }

        @Override
        Object lastChildSafe() {
            int cnt = count;
            return switch (cnt) {
                case 1 -> c0;
                case 2 -> c1;
                case 3 -> c2;
                case 4 -> c3;
                default -> null;
            };
        }

        @Override
        Object floorChildSafe(int b, int[] outByte) {
            int cnt = Math.min(count, 4);
            int k = keys;
            int bestIdx = -1;
            int bestB = -1;
            for (int i = 0; i < cnt; i++) {
                int kb = (k >>> (i << 3)) & 0xFF;
                if (kb <= b) {
                    bestIdx = i;
                    bestB = kb;
                } else {
                    break;
                }
            }
            if (bestIdx < 0) return null;
            outByte[0] = bestB;
            return switch (bestIdx) {
                case 0 -> c0;
                case 1 -> c1;
                case 2 -> c2;
                default -> c3;
            };
        }

        @Override
        Object ceilChildSafe(int b, int[] outByte) {
            int cnt = Math.min(count, 4);
            int k = keys;
            for (int i = 0; i < cnt; i++) {
                int kb = (k >>> (i << 3)) & 0xFF;
                if (kb >= b) {
                    outByte[0] = kb;
                    return switch (i) {
                        case 0 -> c0;
                        case 1 -> c1;
                        case 2 -> c2;
                        default -> c3;
                    };
                }
            }
            return null;
        }

        @Override
        int snapshotChildren(int[] keysOut, Object[] childrenOut) {
            int cnt = Math.min(Math.max(count, 0), 4);
            int k = keys;
            if (cnt > 0) { keysOut[0] = k & 0xFF; childrenOut[0] = c0; }
            if (cnt > 1) { keysOut[1] = (k >>> 8) & 0xFF; childrenOut[1] = c1; }
            if (cnt > 2) { keysOut[2] = (k >>> 16) & 0xFF; childrenOut[2] = c2; }
            if (cnt > 3) { keysOut[3] = (k >>> 24) & 0xFF; childrenOut[3] = c3; }
            return cnt;
        }
    }

    /** 16-child node with 2x64-bit SWAR sorted keys and fixed-size {@code Object[16]} children. */
    static final class Node16 extends InnerNode {
        long keys0;
        long keys1;
        final Object[] children = new Object[16];

        Node16(long prefix8, int prefixLen) {
            super(KIND_16, prefix8, prefixLen);
        }

        @Override
        Object findChildSafe(int b) {
            int cnt = count;
            if (cnt <= 0) return null;
            if (cnt > 16) cnt = 16;
            long broad = b * SWAR_ONES;
            long x0 = keys0 ^ broad;
            long m0 = (x0 - SWAR_ONES) & ~x0 & SWAR_HIGHS;
            if (cnt < 8) {
                m0 &= (1L << (cnt << 3)) - 1L;
            }
            if (m0 != 0L) {
                return children[Long.numberOfTrailingZeros(m0) >>> 3];
            }
            if (cnt > 8) {
                long x1 = keys1 ^ broad;
                long m1 = (x1 - SWAR_ONES) & ~x1 & SWAR_HIGHS;
                if (cnt < 16) {
                    m1 &= (1L << ((cnt - 8) << 3)) - 1L;
                }
                if (m1 != 0L) {
                    return children[8 + (Long.numberOfTrailingZeros(m1) >>> 3)];
                }
            }
            return null;
        }

        private int keyAt(int idx) {
            return idx < 8
                    ? (int) ((keys0 >>> (idx << 3)) & 0xFFL)
                    : (int) ((keys1 >>> ((idx - 8) << 3)) & 0xFFL);
        }

        private void insertKeyAt(int pos, int b) {
            if (pos < 8) {
                int carry = (int) (keys0 >>> 56);
                long loMask = (pos == 0) ? 0L : (-1L >>> ((8 - pos) << 3));
                keys0 = (keys0 & loMask) | (((long) b) << (pos << 3)) | ((keys0 & ~loMask) << 8);
                keys1 = (keys1 << 8) | (carry & 0xFFL);
            } else {
                int p1 = pos - 8;
                long loMask = (p1 == 0) ? 0L : (-1L >>> ((8 - p1) << 3));
                keys1 = (keys1 & loMask) | (((long) b) << (p1 << 3)) | ((keys1 & ~loMask) << 8);
            }
        }

        private void deleteKeyAt(int pos) {
            if (pos < 8) {
                long loMask = (pos == 0) ? 0L : (-1L >>> ((8 - pos) << 3));
                long hiMask = (pos == 7) ? 0L : (-1L << ((pos + 1) << 3));
                long carry = (keys1 & 0xFFL) << 56;
                keys0 = (keys0 & loMask) | ((keys0 & hiMask) >>> 8) | carry;
                keys1 >>>= 8;
            } else {
                int p1 = pos - 8;
                long loMask = (p1 == 0) ? 0L : (-1L >>> ((8 - p1) << 3));
                long hiMask = (p1 == 7) ? 0L : (-1L << ((p1 + 1) << 3));
                keys1 = (keys1 & loMask) | ((keys1 & hiMask) >>> 8);
            }
        }

        @Override
        void replaceChild(int b, Object child) {
            int cnt = count;
            for (int i = 0; i < cnt; i++) {
                if (keyAt(i) == b) {
                    children[i] = child;
                    return;
                }
            }
        }

        void addChildInPlace(int b, Object child) {
            int cnt = count;
            int pos = 0;
            while (pos < cnt && keyAt(pos) < b) pos++;
            insertKeyAt(pos, b);
            if (pos < cnt) {
                System.arraycopy(children, pos, children, pos + 1, cnt - pos);
            }
            children[pos] = child;
            count = (short) (cnt + 1);
        }

        Node48 growWithChild(int b, Object child) {
            Node48 grown = new Node48(prefix8, prefixLen);
            for (int i = 0; i < 16; i++) {
                grown.addChildInPlace(keyAt(i), children[i]);
            }
            grown.addChildInPlace(b, child);
            return grown;
        }

        void removeChildInPlace(int b) {
            int cnt = count;
            int pos = -1;
            for (int i = 0; i < cnt; i++) {
                if (keyAt(i) == b) {
                    pos = i;
                    break;
                }
            }
            if (pos < 0) return;
            deleteKeyAt(pos);
            int tail = cnt - 1 - pos;
            if (tail > 0) {
                System.arraycopy(children, pos + 1, children, pos, tail);
            }
            children[cnt - 1] = null;
            count = (short) (cnt - 1);
        }

        Node4 shrinkWithout(int b) {
            Node4 n4 = new Node4(prefix8, prefixLen);
            int cnt = count;
            for (int i = 0; i < cnt; i++) {
                int kb = keyAt(i);
                if (kb != b) {
                    n4.addChildInPlace(kb, children[i]);
                }
            }
            return n4;
        }

        @Override
        Object firstChildSafe() {
            return count > 0 ? children[0] : null;
        }

        @Override
        Object lastChildSafe() {
            int cnt = count;
            return (cnt > 0 && cnt <= 16) ? children[cnt - 1] : null;
        }

        @Override
        Object floorChildSafe(int b, int[] outByte) {
            int cnt = Math.min(Math.max(count, 0), 16);
            int bestIdx = -1;
            int bestB = -1;
            for (int i = 0; i < cnt; i++) {
                int kb = keyAt(i);
                if (kb <= b) {
                    bestIdx = i;
                    bestB = kb;
                } else {
                    break;
                }
            }
            if (bestIdx < 0) return null;
            outByte[0] = bestB;
            return children[bestIdx];
        }

        @Override
        Object ceilChildSafe(int b, int[] outByte) {
            int cnt = Math.min(Math.max(count, 0), 16);
            for (int i = 0; i < cnt; i++) {
                int kb = keyAt(i);
                if (kb >= b) {
                    outByte[0] = kb;
                    return children[i];
                }
            }
            return null;
        }

        @Override
        int snapshotChildren(int[] keysOut, Object[] childrenOut) {
            int cnt = Math.min(Math.max(count, 0), 16);
            for (int i = 0; i < cnt; i++) {
                keysOut[i] = keyAt(i);
                childrenOut[i] = children[i];
            }
            return cnt;
        }
    }

    /** 48-child node with 1-based {@code byte[256] childIndex} and {@code Object[48]} slots. */
    static final class Node48 extends InnerNode {
        final byte[] childIndex = new byte[256];
        final Object[] children = new Object[48];
        long occupiedMask; // bits 0..47: 1 = slot occupied

        Node48(long prefix8, int prefixLen) {
            super(KIND_48, prefix8, prefixLen);
        }

        @Override
        Object findChildSafe(int b) {
            int slot = childIndex[b] & 0xFF;
            return (slot != 0 && slot <= 48) ? children[slot - 1] : null;
        }

        @Override
        void replaceChild(int b, Object child) {
            int slot = childIndex[b] & 0xFF;
            if (slot != 0) {
                children[slot - 1] = child;
            }
        }

        void addChildInPlace(int b, Object child) {
            long free = (~occupiedMask) & 0x0000_FFFF_FFFF_FFFFL;
            int slot = Long.numberOfTrailingZeros(free);
            children[slot] = child;
            childIndex[b] = (byte) (slot + 1);
            occupiedMask |= (1L << slot);
            count++;
        }

        Node256 growWithChild(int b, Object child) {
            Node256 grown = new Node256(prefix8, prefixLen);
            for (int i = 0; i < 256; i++) {
                int slot = childIndex[i] & 0xFF;
                if (slot != 0) {
                    grown.children[i] = children[slot - 1];
                }
            }
            grown.children[b] = child;
            grown.count = (short) (count + 1);
            return grown;
        }

        void removeChildInPlace(int b) {
            int slot = childIndex[b] & 0xFF;
            if (slot == 0) return;
            int idx = slot - 1;
            childIndex[b] = 0;
            children[idx] = null;
            occupiedMask &= ~(1L << idx);
            count--;
        }

        Node16 shrinkWithout(int b) {
            Node16 n16 = new Node16(prefix8, prefixLen);
            for (int i = 0; i < 256; i++) {
                if (i == b) continue;
                int slot = childIndex[i] & 0xFF;
                if (slot != 0) {
                    n16.addChildInPlace(i, children[slot - 1]);
                }
            }
            return n16;
        }

        @Override
        Object firstChildSafe() {
            for (int i = 0; i < 256; i++) {
                int slot = childIndex[i] & 0xFF;
                if (slot != 0 && slot <= 48) return children[slot - 1];
            }
            return null;
        }

        @Override
        Object lastChildSafe() {
            for (int i = 255; i >= 0; i--) {
                int slot = childIndex[i] & 0xFF;
                if (slot != 0 && slot <= 48) return children[slot - 1];
            }
            return null;
        }

        @Override
        Object floorChildSafe(int b, int[] outByte) {
            for (int i = b; i >= 0; i--) {
                int slot = childIndex[i] & 0xFF;
                if (slot != 0 && slot <= 48) {
                    outByte[0] = i;
                    return children[slot - 1];
                }
            }
            return null;
        }

        @Override
        Object ceilChildSafe(int b, int[] outByte) {
            for (int i = b; i < 256; i++) {
                int slot = childIndex[i] & 0xFF;
                if (slot != 0 && slot <= 48) {
                    outByte[0] = i;
                    return children[slot - 1];
                }
            }
            return null;
        }

        @Override
        int snapshotChildren(int[] keysOut, Object[] childrenOut) {
            int p = 0;
            for (int i = 0; i < 256; i++) {
                int slot = childIndex[i] & 0xFF;
                if (slot != 0 && slot <= 48) {
                    keysOut[p] = i;
                    childrenOut[p] = children[slot - 1];
                    p++;
                }
            }
            return p;
        }
    }

    /** 256-child direct-indexed node. */
    static final class Node256 extends InnerNode {
        final Object[] children = new Object[256];

        Node256(long prefix8, int prefixLen) {
            super(KIND_256, prefix8, prefixLen);
        }

        @Override
        Object findChildSafe(int b) {
            return children[b];
        }

        @Override
        void replaceChild(int b, Object child) {
            children[b] = child;
        }

        void addChildInPlace(int b, Object child) {
            children[b] = child;
            count++;
        }

        void removeChildInPlace(int b) {
            if (children[b] != null) {
                children[b] = null;
                count--;
            }
        }

        Node48 shrinkWithout(int b) {
            Node48 n48 = new Node48(prefix8, prefixLen);
            for (int i = 0; i < 256; i++) {
                if (i == b) continue;
                Object c = children[i];
                if (c != null) {
                    n48.addChildInPlace(i, c);
                }
            }
            return n48;
        }

        @Override
        Object firstChildSafe() {
            for (int i = 0; i < 256; i++) {
                Object c = children[i];
                if (c != null) return c;
            }
            return null;
        }

        @Override
        Object lastChildSafe() {
            for (int i = 255; i >= 0; i--) {
                Object c = children[i];
                if (c != null) return c;
            }
            return null;
        }

        @Override
        Object floorChildSafe(int b, int[] outByte) {
            for (int i = b; i >= 0; i--) {
                Object c = children[i];
                if (c != null) {
                    outByte[0] = i;
                    return c;
                }
            }
            return null;
        }

        @Override
        Object ceilChildSafe(int b, int[] outByte) {
            for (int i = b; i < 256; i++) {
                Object c = children[i];
                if (c != null) {
                    outByte[0] = i;
                    return c;
                }
            }
            return null;
        }

        @Override
        int snapshotChildren(int[] keysOut, Object[] childrenOut) {
            int p = 0;
            for (int i = 0; i < 256; i++) {
                Object c = children[i];
                if (c != null) {
                    keysOut[p] = i;
                    childrenOut[p] = c;
                    p++;
                }
            }
            return p;
        }
    }
}

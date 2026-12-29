package io.github.maps.impl.hot;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.util.Arrays;
import java.util.Objects;
import java.util.function.BiConsumer;

/**
 * **Arena-Backed Height Optimized Trie ({@code ArenaHotMap<V>})** — Classic 1-key-per-leaf HOT
 * (fanout {@code 2..32}, SWAR 8/16/32-bit SPK matching, {@code DIRECT_SHIFT} + {@code Long.compress}
 * BMI2 {@code PEXT}) with all internal nodes ({@code TAG_SINGLE} / {@code TAG_MULTI}) packed
 * contiguously into a 4-byte-aligned bump arena ({@code meta + mask + spks + childRefs} in 1–2
 * cache lines, eliminating {@code HotNode} / {@code long[]} / {@code Object[]} indirections) and
 * raw UTF-8 key bytes packed into a flat key arena (eliminating retained {@code String} objects).
 */
public final class ArenaHotMap<V> {

    static final int MAX_FANOUT = 32;
    static final int SPK_8 = 0;
    static final int SPK_16 = 1;
    static final int SPK_32 = 2;
    static final int DIRECT_SHIFT_BIT = 1 << 14;

    private static final VarHandle INT_LE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
    private static final VarHandle LONG_LE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);

    private static final int TAG_SHIFT = 29;
    private static final int ID_MASK = (1 << TAG_SHIFT) - 1;

    static final int REF_EMPTY  = 0;
    static final int TAG_LEAF   = 1;
    static final int TAG_SINGLE = 2;
    static final int TAG_MULTI  = 3;

    // 4-byte-aligned bump arena (64 KiB chunks)
    private static final int CHUNK_SHIFT = 14;
    private static final int CHUNK_WORDS = 1 << CHUNK_SHIFT;
    private static final int CHUNK_WORD_MASK = CHUNK_WORDS - 1;
    private static final int CHUNK_BYTES = CHUNK_WORDS << 2;

    // Flat byte[] key arena for leaves (256 KiB chunks)
    private static final int KEY_CHUNK_SHIFT = 18;
    private static final int KEY_CHUNK_SIZE = 1 << KEY_CHUNK_SHIFT;
    private static final int KEY_CHUNK_MASK = KEY_CHUNK_SIZE - 1;

    // TAG_SINGLE layout:
    // [0..3]   meta: count(6b) | spkW(2b) | tz(6b) | isDirect(1b) | baseByte(17b)
    // [4..11]  mask (8B long)
    // [12..]   spks (spkWords * 8B) | children (count * 4B)
    private static final int SINGLE_MASK_OFF = 4;
    private static final int SINGLE_SPK_OFF  = 12;

    // TAG_MULTI layout:
    // [0..3]   meta: count(6b) | spkW(2b) | numBytes(5b: 1..31) | discBitCount(5b: 1..31) | gatherable(1b)
    // [4..11]  gatherMask (8B long, valid iff gatherable)
    // [12..]   byteOffsets (numBytes * 4B) | byteMasks (ceil4(numBytes) B) | spks (spkWords * 8B) | children (count * 4B)
    private static final int MULTI_MASK_OFF = 4;
    private static final int MULTI_BOFF_OFF = 12;

    private byte[][] nodeChunks = new byte[8][];
    private int nodeChunkCount = 0;
    private int nextWord = 1;

    // Leaf storage: parallel arrays for key metadata (packed chunkOff + len) and values
    private byte[][] keyChunks = new byte[8][];
    private int keyChunkCount = 0;
    private long nextKeyByte = 0;

    private long[] leafKeyMeta = new long[32]; // (globalOff << 16) | len (supports keys up to 65535 B)
    private Object[] leafVals = new Object[32];
    private int leafCount = 0;

    private int root = REF_EMPTY;
    private int size = 0;

    // Transient split result (zero object allocation on splits!)
    private boolean splitOccurred;
    private int splitBit;
    private int splitLeftRef;
    private int splitRightRef;

    public record Stats(int size, int singleNodes, int multiNodes, int leaves, int maxDepth) {}

    public ArenaHotMap() {
        allocNodeChunk();
        allocKeyChunk();
    }

    private void allocNodeChunk() {
        if (nodeChunkCount == nodeChunks.length) nodeChunks = Arrays.copyOf(nodeChunks, nodeChunks.length << 1);
        nodeChunks[nodeChunkCount++] = new byte[CHUNK_BYTES];
    }

    private void allocKeyChunk() {
        if (keyChunkCount == keyChunks.length) keyChunks = Arrays.copyOf(keyChunks, keyChunks.length << 1);
        keyChunks[keyChunkCount++] = new byte[KEY_CHUNK_SIZE];
    }

    private int allocWords(int words) {
        int curChunk = nextWord >>> CHUNK_SHIFT;
        int off = nextWord & CHUNK_WORD_MASK;
        if (off + words > CHUNK_WORDS) {
            nextWord = (curChunk + 1) << CHUNK_SHIFT;
            curChunk++;
        }
        while (curChunk >= nodeChunkCount) allocNodeChunk();
        int id = nextWord;
        nextWord += words;
        return id;
    }

    private int allocLeaf(byte[] key, Object val) {
        int len = key.length;
        if (len > 0xFFFF) throw new IllegalArgumentException("Key exceeds 65535 bytes");
        long curChunk = nextKeyByte >>> KEY_CHUNK_SHIFT;
        int offInChunk = (int) (nextKeyByte & KEY_CHUNK_MASK);
        if (offInChunk + len > KEY_CHUNK_SIZE) {
            nextKeyByte = (curChunk + 1) << KEY_CHUNK_SHIFT;
            curChunk++;
            offInChunk = 0;
        }
        while (curChunk >= keyChunkCount) allocKeyChunk();
        long globalOff = nextKeyByte;
        if (len > 0) {
            System.arraycopy(key, 0, keyChunks[(int) curChunk], offInChunk, len);
            nextKeyByte += len;
        }
        if (leafCount == leafVals.length) {
            int nc = leafVals.length << 1;
            leafVals = Arrays.copyOf(leafVals, nc);
            leafKeyMeta = Arrays.copyOf(leafKeyMeta, nc);
        }
        int id = leafCount++;
        leafKeyMeta[id] = (globalOff << 16) | len;
        leafVals[id] = val;
        return makeRef(TAG_LEAF, id);
    }

    private byte[] readLeafKey(int leafId) {
        long m = leafKeyMeta[leafId];
        int len = (int) (m & 0xFFFFL);
        if (len == 0) return new byte[0];
        long gOff = m >>> 16;
        byte[] chunk = keyChunks[(int) (gOff >>> KEY_CHUNK_SHIFT)];
        int off = (int) (gOff & KEY_CHUNK_MASK);
        return Arrays.copyOfRange(chunk, off, off + len);
    }

    private boolean leafEqualsBytes(int leafId, byte[] key) {
        long m = leafKeyMeta[leafId];
        int len = (int) (m & 0xFFFFL);
        if (len != key.length) return false;
        if (len == 0) return true;
        long gOff = m >>> 16;
        byte[] chunk = keyChunks[(int) (gOff >>> KEY_CHUNK_SHIFT)];
        int off = (int) (gOff & KEY_CHUNK_MASK);
        return Arrays.equals(chunk, off, off + len, key, 0, len);
    }

    private boolean leafEqualsAscii(int leafId, String key, int keyLen) {
        long m = leafKeyMeta[leafId];
        int len = (int) (m & 0xFFFFL);
        if (len != keyLen) return false;
        if (len == 0) return true;
        long gOff = m >>> 16;
        byte[] chunk = keyChunks[(int) (gOff >>> KEY_CHUNK_SHIFT)];
        int off = (int) (gOff & KEY_CHUNK_MASK);
        for (int i = 0; i < len; i++) {
            if ((chunk[off + i] & 0xFF) != key.charAt(i)) return false;
        }
        return true;
    }

    private int firstDiffBitWithLeaf(int leafId, byte[] key) {
        long m = leafKeyMeta[leafId];
        int lenA = (int) (m & 0xFFFFL);
        long gOff = m >>> 16;
        byte[] chunkA = keyChunks[(int) (gOff >>> KEY_CHUNK_SHIFT)];
        int offA = (int) (gOff & KEY_CHUNK_MASK);
        int lenB = key.length;
        int minLen = Math.min(lenA, lenB);
        for (int i = 0; i < minLen; i++) {
            int xor = (chunkA[offA + i] ^ key[i]) & 0xFF;
            if (xor != 0) return (i << 3) + (Integer.numberOfLeadingZeros(xor) - 24);
        }
        if (lenA == lenB) return -1;
        // Differ in length: compare against 0x00 virtual terminator (null-terminated byte order)
        int extraByte = (lenA < lenB) ? (key[minLen] & 0xFF) : (chunkA[offA + minLen] & 0xFF);
        if (extraByte != 0) return (minLen << 3) + (Integer.numberOfLeadingZeros(extraByte) - 24);
        // Handle trailing 0x00 bytes cleanly: scan until non-zero or end
        if (lenA < lenB) {
            for (int i = minLen + 1; i < lenB; i++) {
                int b = key[i] & 0xFF;
                if (b != 0) return (i << 3) + (Integer.numberOfLeadingZeros(b) - 24);
            }
        } else {
            for (int i = minLen + 1; i < lenA; i++) {
                int b = chunkA[offA + i] & 0xFF;
                if (b != 0) return (i << 3) + (Integer.numberOfLeadingZeros(b) - 24);
            }
        }
        // One key is a prefix of the other with only trailing NULs (rare binary edge case)
        return (minLen << 3) + 7;
    }

    private static int makeRef(int tag, int id) { return (tag << TAG_SHIFT) | (id & ID_MASK); }
    private static int refTag(int ref) { return ref >>> TAG_SHIFT; }
    private static int refId(int ref) { return ref & ID_MASK; }
    private static int ceil4(int n) { return (n + 3) & ~3; }

    private static int spkWordsFor(int count, int spkW) {
        return switch (spkW) {
            case SPK_8 -> (count + 7) >>> 3;
            case SPK_16 -> (count + 3) >>> 2;
            default -> (count + 1) >>> 1;
        };
    }

    private static int spkWidthForBits(int bits) {
        if (bits <= 8) return SPK_8;
        if (bits <= 16) return SPK_16;
        return SPK_32;
    }

    private static int bitAt(byte[] key, int bitPos) {
        int bi = bitPos >>> 3;
        if (bi >= key.length) return 0;
        return ((key[bi] & 0xFF) >>> (7 - (bitPos & 7))) & 1;
    }

    private static long loadBE64Bytes(byte[] key, int baseByte) {
        int len = key.length;
        int rem = len - baseByte;
        if (rem >= 8) {
            return ((key[baseByte] & 0xFFL) << 56)
                    | ((key[baseByte + 1] & 0xFFL) << 48)
                    | ((key[baseByte + 2] & 0xFFL) << 40)
                    | ((key[baseByte + 3] & 0xFFL) << 32)
                    | ((key[baseByte + 4] & 0xFFL) << 24)
                    | ((key[baseByte + 5] & 0xFFL) << 16)
                    | ((key[baseByte + 6] & 0xFFL) << 8)
                    | (key[baseByte + 7] & 0xFFL);
        }
        long w = 0L;
        for (int i = 0; i < rem; i++) {
            w |= (key[baseByte + i] & 0xFFL) << (56 - (i << 3));
        }
        return w;
    }

    private static long loadBE64Ascii(String key, int keyLen, int baseByte) {
        int rem = keyLen - baseByte;
        if (rem >= 8) {
            return ((key.charAt(baseByte) & 0xFFL) << 56)
                    | ((key.charAt(baseByte + 1) & 0xFFL) << 48)
                    | ((key.charAt(baseByte + 2) & 0xFFL) << 40)
                    | ((key.charAt(baseByte + 3) & 0xFFL) << 32)
                    | ((key.charAt(baseByte + 4) & 0xFFL) << 24)
                    | ((key.charAt(baseByte + 5) & 0xFFL) << 16)
                    | ((key.charAt(baseByte + 6) & 0xFFL) << 8)
                    | (key.charAt(baseByte + 7) & 0xFFL);
        }
        long w = 0L;
        for (int i = 0; i < rem; i++) {
            w |= (key.charAt(baseByte + i) & 0xFFL) << (56 - (i << 3));
        }
        return w;
    }

    // ==================== Arena SWAR SPK Search (Zero Indirection!) ====================

    private static int searchSpkArena(byte[] slab, int spkOff, int cnt, int spkW, int dense) {
        return switch (spkW) {
            case SPK_8 -> searchSpk8Arena(slab, spkOff, cnt, dense);
            case SPK_16 -> searchSpk16Arena(slab, spkOff, cnt, dense);
            default -> searchSpk32Arena(slab, spkOff, cnt, dense);
        };
    }

    private static int searchSpk8Arena(byte[] slab, int spkOff, int cnt, int dense) {
        long notD = ((~dense) & 0xFFL) * 0x0101_0101_0101_0101L;
        long laneMask = 0x8080_8080_8080_8080L >>> (((-cnt) & 7) << 3);
        for (int w = (cnt - 1) >>> 3; w >= 0; w--) {
            long diff = ((long) LONG_LE.get(slab, spkOff + (w << 3))) & notD;
            long nonZero = ((diff & 0x7F7F_7F7F_7F7F_7F7FL) + 0x7F7F_7F7F_7F7F_7F7FL) | diff;
            long matched = (~nonZero) & laneMask;
            if (matched != 0L) return (w << 3) + 7 - (Long.numberOfLeadingZeros(matched) >>> 3);
            laneMask = 0x8080_8080_8080_8080L;
        }
        return 0;
    }

    private static int searchSpk16Arena(byte[] slab, int spkOff, int cnt, int dense) {
        long notD = ((~dense) & 0xFFFFL) * 0x0001_0001_0001_0001L;
        long laneMask = 0x8000_8000_8000_8000L >>> (((-cnt) & 3) << 4);
        for (int w = (cnt - 1) >>> 2; w >= 0; w--) {
            long diff = ((long) LONG_LE.get(slab, spkOff + (w << 3))) & notD;
            long nonZero = ((diff & 0x7FFF_7FFF_7FFF_7FFFL) + 0x7FFF_7FFF_7FFF_7FFFL) | diff;
            long matched = (~nonZero) & laneMask;
            if (matched != 0L) return (w << 2) + 3 - (Long.numberOfLeadingZeros(matched) >>> 4);
            laneMask = 0x8000_8000_8000_8000L;
        }
        return 0;
    }

    private static int searchSpk32Arena(byte[] slab, int spkOff, int cnt, int dense) {
        long notD = ((~dense) & 0x7FFF_FFFFL) * 0x0000_0001_0000_0001L;
        long laneMask = 0x8000_0000_8000_0000L >>> ((cnt & 1) << 5);
        for (int w = (cnt - 1) >>> 1; w >= 0; w--) {
            long diff = ((long) LONG_LE.get(slab, spkOff + (w << 3))) & notD;
            long matched = (~(diff + 0x7FFF_FFFF_7FFF_FFFFL)) & laneMask;
            if (matched != 0L) return (w << 1) + (matched < 0L ? 1 : 0);
            laneMask = 0x8000_0000_8000_0000L;
        }
        return 0;
    }

    // ==================== Public Lookup API ====================

    public int size() { return size; }
    public boolean isEmpty() { return size == 0; }

    public V get(String key) {
        if (key == null || root == REF_EMPTY) return null;
        int len = key.length();
        for (int i = 0; i < len; i++) {
            if (key.charAt(i) >= 0x80) return getBytes(key.getBytes(StandardCharsets.UTF_8));
        }
        return getAscii(key, len);
    }

    @SuppressWarnings("unchecked")
    public V getBytes(byte[] key) {
        if (root == REF_EMPTY) return null;
        int ref = root;
        while (true) {
            int tag = refTag(ref);
            int id = refId(ref);
            if (tag == TAG_LEAF) {
                return leafEqualsBytes(id, key) ? (V) leafVals[id] : null;
            }
            byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
            int base = (id & CHUNK_WORD_MASK) << 2;
            int meta = (int) INT_LE.get(slab, base);
            int cnt = meta & 0x3F;
            int spkW = (meta >>> 6) & 3;
            int dense;
            int spkOff;
            if (tag == TAG_SINGLE) {
                long mask = (long) LONG_LE.get(slab, base + SINGLE_MASK_OFF);
                int baseByte = meta >>> 15;
                long word = loadBE64Bytes(key, baseByte);
                dense = (meta & DIRECT_SHIFT_BIT) != 0
                        ? (int) ((word & mask) >>> ((meta >>> 8) & 0x3F))
                        : (int) Long.compress(word, mask);
                spkOff = base + SINGLE_SPK_OFF;
            } else {
                int numBytes = (meta >>> 8) & 0x1F;
                dense = extractMultiBytes(slab, base, meta, numBytes, key);
                spkOff = base + MULTI_BOFF_OFF + (numBytes << 2) + ceil4(numBytes);
            }
            int idx = searchSpkArena(slab, spkOff, cnt, spkW, dense);
            int childrenOff = spkOff + (spkWordsFor(cnt, spkW) << 3);
            ref = (int) INT_LE.get(slab, childrenOff + (idx << 2));
        }
    }

    @SuppressWarnings("unchecked")
    private V getAscii(String key, int keyLen) {
        int ref = root;
        while (true) {
            int tag = refTag(ref);
            int id = refId(ref);
            if (tag == TAG_LEAF) {
                return leafEqualsAscii(id, key, keyLen) ? (V) leafVals[id] : null;
            }
            byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
            int base = (id & CHUNK_WORD_MASK) << 2;
            int meta = (int) INT_LE.get(slab, base);
            int cnt = meta & 0x3F;
            int spkW = (meta >>> 6) & 3;
            int dense;
            int spkOff;
            if (tag == TAG_SINGLE) {
                long mask = (long) LONG_LE.get(slab, base + SINGLE_MASK_OFF);
                int baseByte = meta >>> 15;
                long word = loadBE64Ascii(key, keyLen, baseByte);
                dense = (meta & DIRECT_SHIFT_BIT) != 0
                        ? (int) ((word & mask) >>> ((meta >>> 8) & 0x3F))
                        : (int) Long.compress(word, mask);
                spkOff = base + SINGLE_SPK_OFF;
            } else {
                int numBytes = (meta >>> 8) & 0x1F;
                dense = extractMultiAscii(slab, base, meta, numBytes, key, keyLen);
                spkOff = base + MULTI_BOFF_OFF + (numBytes << 2) + ceil4(numBytes);
            }
            int idx = searchSpkArena(slab, spkOff, cnt, spkW, dense);
            int childrenOff = spkOff + (spkWordsFor(cnt, spkW) << 3);
            ref = (int) INT_LE.get(slab, childrenOff + (idx << 2));
        }
    }

    private static int extractMultiBytes(byte[] slab, int base, int meta, int numBytes, byte[] key) {
        int bOffBase = base + MULTI_BOFF_OFF;
        if ((meta & (1 << 18)) != 0) {
            long gathered = 0L;
            int kLen = key.length;
            for (int i = 0; i < numBytes; i++) {
                int bo = (int) INT_LE.get(slab, bOffBase + (i << 2));
                if (bo < kLen) gathered |= (key[bo] & 0xFFL) << (56 - (i << 3));
            }
            return (int) Long.compress(gathered, (long) LONG_LE.get(slab, base + MULTI_MASK_OFF));
        }
        int bMaskBase = bOffBase + (numBytes << 2);
        int dense = 0;
        int kLen = key.length;
        for (int i = 0; i < numBytes; i++) {
            int bo = (int) INT_LE.get(slab, bOffBase + (i << 2));
            int bm = slab[bMaskBase + i] & 0xFF;
            int b = bo < kLen ? (key[bo] & 0xFF) : 0;
            int bits = Integer.bitCount(bm);
            dense = (dense << bits) | Integer.compress(b, bm);
        }
        return dense;
    }

    private static int extractMultiAscii(byte[] slab, int base, int meta, int numBytes, String key, int kLen) {
        int bOffBase = base + MULTI_BOFF_OFF;
        if ((meta & (1 << 18)) != 0) {
            long gathered = 0L;
            for (int i = 0; i < numBytes; i++) {
                int bo = (int) INT_LE.get(slab, bOffBase + (i << 2));
                if (bo < kLen) gathered |= (key.charAt(bo) & 0xFFL) << (56 - (i << 3));
            }
            return (int) Long.compress(gathered, (long) LONG_LE.get(slab, base + MULTI_MASK_OFF));
        }
        int bMaskBase = bOffBase + (numBytes << 2);
        int dense = 0;
        for (int i = 0; i < numBytes; i++) {
            int bo = (int) INT_LE.get(slab, bOffBase + (i << 2));
            int bm = slab[bMaskBase + i] & 0xFF;
            int b = bo < kLen ? (key.charAt(bo) & 0xFF) : 0;
            int bits = Integer.bitCount(bm);
            dense = (dense << bits) | Integer.compress(b, bm);
        }
        return dense;
    }

    // ==================== Dynamic Put & Arena SPK-Direct Split ====================

    public V put(String key, V value) {
        Objects.requireNonNull(key, "key");
        Objects.requireNonNull(value, "value");
        return putBytes(key.getBytes(StandardCharsets.UTF_8), value);
    }

    @SuppressWarnings("unchecked")
    public V putBytes(byte[] key, V value) {
        Objects.requireNonNull(key, "key");
        Objects.requireNonNull(value, "value");
        if (root == REF_EMPTY) {
            root = allocLeaf(key, value);
            size = 1;
            return null;
        }
        if (refTag(root) == TAG_LEAF) {
            int lid = refId(root);
            int mBit = firstDiffBitWithLeaf(lid, key);
            if (mBit < 0) {
                V old = (V) leafVals[lid];
                leafVals[lid] = value;
                return old;
            }
            int newLeaf = allocLeaf(key, value);
            boolean newBit = bitAt(key, mBit) != 0;
            root = createTwoEntry(mBit, newBit ? root : newLeaf, newBit ? newLeaf : root);
            size = 2;
            return null;
        }

        // Phase 1: descend to candidate leaf
        int cur = root;
        while (refTag(cur) != TAG_LEAF) {
            cur = descendOne(cur, key);
        }
        int lid = refId(cur);
        int mBit = firstDiffBitWithLeaf(lid, key);
        if (mBit < 0) {
            V old = (V) leafVals[lid];
            leafVals[lid] = value;
            return old;
        }

        // Phase 2: insert new leaf at mBit
        int newLeaf = allocLeaf(key, value);
        splitOccurred = false;
        int res = insertAt(root, mBit, newLeaf, key);
        if (splitOccurred) {
            root = createTwoEntry(splitBit, splitLeftRef, splitRightRef);
        } else {
            root = res;
        }
        size++;
        return null;
    }

    private int descendOne(int ref, byte[] key) {
        int tag = refTag(ref);
        int id = refId(ref);
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int meta = (int) INT_LE.get(slab, base);
        int cnt = meta & 0x3F;
        int spkW = (meta >>> 6) & 3;
        int dense;
        int spkOff;
        if (tag == TAG_SINGLE) {
            long mask = (long) LONG_LE.get(slab, base + SINGLE_MASK_OFF);
            long word = loadBE64Bytes(key, meta >>> 15);
            dense = (meta & DIRECT_SHIFT_BIT) != 0
                    ? (int) ((word & mask) >>> ((meta >>> 8) & 0x3F))
                    : (int) Long.compress(word, mask);
            spkOff = base + SINGLE_SPK_OFF;
        } else {
            int numBytes = (meta >>> 8) & 0x1F;
            dense = extractMultiBytes(slab, base, meta, numBytes, key);
            spkOff = base + MULTI_BOFF_OFF + (numBytes << 2) + ceil4(numBytes);
        }
        int idx = searchSpkArena(slab, spkOff, cnt, spkW, dense);
        int childrenOff = spkOff + (spkWordsFor(cnt, spkW) << 3);
        return (int) INT_LE.get(slab, childrenOff + (idx << 2));
    }

    private int insertAt(int ref, int mBit, int newLeafRef, byte[] key) {
        int tag = refTag(ref);
        if (tag == TAG_LEAF) {
            boolean newBit = bitAt(key, mBit) != 0;
            return createTwoEntry(mBit, newBit ? ref : newLeafRef, newBit ? newLeafRef : ref);
        }

        int id = refId(ref);
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int meta = (int) INT_LE.get(slab, base);
        int cnt = meta & 0x3F;
        int spkW = (meta >>> 6) & 3;

        int[] discBits = extractDiscBits(tag, slab, base, meta);
        int minBit = discBits[0];
        if (mBit < minBit) {
            boolean newBit = bitAt(key, mBit) != 0;
            return createTwoEntry(mBit, newBit ? ref : newLeafRef, newBit ? newLeafRef : ref);
        }

        int spkOff = (tag == TAG_SINGLE)
                ? base + SINGLE_SPK_OFF
                : base + MULTI_BOFF_OFF + (((meta >>> 8) & 0x1F) << 2) + ceil4((meta >>> 8) & 0x1F);
        int childrenOff = spkOff + (spkWordsFor(cnt, spkW) << 3);
        int dense = extractDenseRaw(tag, slab, base, meta, discBits, key);
        int[] rawSpks = unpackRawSpks(tag, slab, base, meta, spkOff, cnt, spkW);
        int idx = searchRawSpks(rawSpks, cnt, dense);

        // Compute affected prefix range [lo..hi] sharing all discBits < mBit
        int bitsAbove = 0;
        while (bitsAbove < discBits.length && discBits[bitsAbove] < mBit) bitsAbove++;
        int shift = discBits.length - bitsAbove;
        int prefixMask = bitsAbove == 0 ? 0 : (((1 << bitsAbove) - 1) << shift);
        int targetPrefix = rawSpks[idx] & prefixMask;
        int lo = idx;
        while (lo > 0 && (rawSpks[lo - 1] & prefixMask) == targetPrefix) lo--;
        int hi = idx;
        while (hi + 1 < cnt && (rawSpks[hi + 1] & prefixMask) == targetPrefix) hi++;

        // If range is a single internal child and mBit > all discBits in this node (or inside that child)
        if (lo == hi) {
            int childRef = (int) INT_LE.get(slab, childrenOff + (lo << 2));
            if (refTag(childRef) != TAG_LEAF) {
                int childMinBit = minDiscBitOf(childRef);
                if (mBit >= childMinBit) {
                    int nextChild = insertAt(childRef, mBit, newLeafRef, key);
                    if (!splitOccurred) {
                        if (nextChild != childRef) {
                            byte[] curSlab = nodeChunks[id >>> CHUNK_SHIFT];
                            INT_LE.set(curSlab, childrenOff + (lo << 2), nextChild);
                        }
                        return ref;
                    }
                    // Integrate child's SplitResult into this node!
                    int sb = splitBit;
                    int sLeft = splitLeftRef;
                    int sRight = splitRightRef;
                    splitOccurred = false;
                    return integrateSplitChild(discBits, rawSpks, readChildren(slab, childrenOff, cnt), cnt, lo, sb, sLeft, sRight);
                }
            }
        }

        // Integrate new leaf directly into this node at mBit over range [lo..hi]
        boolean newBit = bitAt(key, mBit) != 0;
        return integrateNewEntry(discBits, rawSpks, readChildren(slab, childrenOff, cnt), cnt, lo, hi, mBit, newBit, newLeafRef);
    }

    private int integrateSplitChild(int[] discBits, int[] rawSpks, int[] children, int cnt,
                                    int pos, int sBit, int leftChild, int rightChild) {
        int[] merged = insertDiscBit(discBits, sBit, rawSpks, cnt);
        int bitPos = findBitIndex(merged, sBit);
        int bitMask = 1 << (merged.length - 1 - bitPos);
        int baseSpk = rawSpks[pos];

        int newCnt = cnt + 1;
        int[] newSpks = new int[newCnt];
        int[] newKids = new int[newCnt];
        System.arraycopy(rawSpks, 0, newSpks, 0, pos);
        System.arraycopy(children, 0, newKids, 0, pos);
        newSpks[pos] = baseSpk & ~bitMask;
        newKids[pos] = leftChild;
        newSpks[pos + 1] = baseSpk | bitMask;
        newKids[pos + 1] = rightChild;
        System.arraycopy(rawSpks, pos + 1, newSpks, pos + 2, cnt - pos - 1);
        System.arraycopy(children, pos + 1, newKids, pos + 2, cnt - pos - 1);

        if (newCnt <= MAX_FANOUT) {
            return createNode(merged, merged.length, newSpks, newKids, newCnt);
        }
        return splitNode(merged, newSpks, newKids, newCnt);
    }

    private int integrateNewEntry(int[] discBits, int[] rawSpks, int[] children, int cnt,
                                  int lo, int hi, int mBit, boolean newBit, int newLeafRef) {
        int[] merged = insertDiscBit(discBits, mBit, rawSpks, cnt);
        int bitPos = findBitIndex(merged, mBit);
        int shift = merged.length - 1 - bitPos;
        int bitMask = 1 << shift;
        int prefixMask = (bitPos == 0) ? 0 : (((1 << bitPos) - 1) << (shift + 1));
        int sharedPrefix = rawSpks[lo] & prefixMask;

        int newCnt = cnt + 1;
        int[] newSpks = new int[newCnt];
        int[] newKids = new int[newCnt];
        if (newBit) {
            int ins = hi + 1;
            System.arraycopy(rawSpks, 0, newSpks, 0, ins);
            System.arraycopy(children, 0, newKids, 0, ins);
            newSpks[ins] = sharedPrefix | bitMask;
            newKids[ins] = newLeafRef;
            int tail = cnt - ins;
            if (tail > 0) {
                System.arraycopy(rawSpks, ins, newSpks, ins + 1, tail);
                System.arraycopy(children, ins, newKids, ins + 1, tail);
            }
        } else {
            System.arraycopy(rawSpks, 0, newSpks, 0, lo);
            System.arraycopy(children, 0, newKids, 0, lo);
            newSpks[lo] = sharedPrefix;
            newKids[lo] = newLeafRef;
            for (int i = lo; i <= hi; i++) {
                newSpks[i + 1] = rawSpks[i] | bitMask;
                newKids[i + 1] = children[i];
            }
            int tail = cnt - (hi + 1);
            if (tail > 0) {
                System.arraycopy(rawSpks, hi + 1, newSpks, hi + 2, tail);
                System.arraycopy(children, hi + 1, newKids, hi + 2, tail);
            }
        }

        if (newCnt <= MAX_FANOUT) {
            return createNode(merged, merged.length, newSpks, newKids, newCnt);
        }
        return splitNode(merged, newSpks, newKids, newCnt);
    }

    /** Splits an overflowing {@code (MAX_FANOUT + 1)}-entry node at its most-significant bit {@code discBits[0]}. */
    private int splitNode(int[] discBits, int[] spks, int[] kids, int cnt) {
        int msbMask = 1 << (discBits.length - 1);
        int leftCnt = 0;
        while (leftCnt < cnt && (spks[leftCnt] & msbMask) == 0) leftCnt++;
        int rightCnt = cnt - leftCnt;

        int leftRef = (leftCnt == 1)
                ? kids[0]
                : buildCompactHalf(discBits, spks, kids, 0, leftCnt);
        int rightRef = (rightCnt == 1)
                ? kids[leftCnt]
                : buildCompactHalf(discBits, spks, kids, leftCnt, rightCnt);

        splitOccurred = true;
        splitBit = discBits[0];
        splitLeftRef = leftRef;
        splitRightRef = rightRef;
        return REF_EMPTY;
    }

    /** Compresses a split half by dropping unused discriminative bits (exact HOT SPK compaction). */
    private int buildCompactHalf(int[] discBits, int[] allSpks, int[] allKids, int start, int len) {
        int dLen = discBits.length;
        int union = 0;
        int allSet = (1 << (dLen - 1)) - 1;
        for (int i = 0; i < len; i++) {
            int s = allSpks[start + i] & allSet;
            union |= s;
        }
        int keepBitsCount = Integer.bitCount(union);
        int[] keepBits = new int[keepBitsCount];
        int k = 0;
        for (int i = 1; i < dLen; i++) {
            int bitMask = 1 << (dLen - 1 - i);
            if ((union & bitMask) != 0) keepBits[k++] = discBits[i];
        }
        int[] compSpks = new int[len];
        int[] compKids = new int[len];
        for (int i = 0; i < len; i++) {
            compSpks[i] = Integer.compress(allSpks[start + i] & allSet, union);
            compKids[i] = allKids[start + i];
        }
        return createNode(keepBits, keepBitsCount, compSpks, compKids, len);
    }

    private static int[] insertDiscBit(int[] discBits, int newBit, int[] rawSpks, int cnt) {
        int pos = 0;
        while (pos < discBits.length && discBits[pos] < newBit) pos++;
        if (pos < discBits.length && discBits[pos] == newBit) return discBits;
        int[] out = new int[discBits.length + 1];
        System.arraycopy(discBits, 0, out, 0, pos);
        out[pos] = newBit;
        System.arraycopy(discBits, pos, out, pos + 1, discBits.length - pos);
        int lowBits = discBits.length - pos;
        int lowMask = (1 << lowBits) - 1;
        for (int i = 0; i < cnt; i++) {
            int s = rawSpks[i];
            int hi = (s & ~lowMask) << 1;
            int lo = s & lowMask;
            rawSpks[i] = hi | lo;
        }
        return out;
    }

    private static int findBitIndex(int[] bits, int target) {
        for (int i = 0; i < bits.length; i++) if (bits[i] == target) return i;
        throw new AssertionError("Bit not found: " + target);
    }

    private int createTwoEntry(int mBit, int leftRef, int rightRef) {
        return createNode(new int[]{mBit}, 1, new int[]{0, 1}, new int[]{leftRef, rightRef}, 2);
    }

    /** Allocates the optimal arena node ({@code TAG_SINGLE} if span &le; 8 bytes, else {@code TAG_MULTI}). */
    private int createNode(int[] discBits, int discCount, int[] rawSpks, int[] children, int count) {
        int minByte = discBits[0] >>> 3;
        int maxByte = discBits[discCount - 1] >>> 3;

        if (maxByte - minByte < 8 && minByte < (1 << 17)) {
            long wordMask = 0L;
            int baseBit = minByte << 3;
            for (int i = 0; i < discCount; i++) wordMask |= 1L << (63 - (discBits[i] - baseBit));
            int tz = Long.numberOfTrailingZeros(wordMask);
            int lz = Long.numberOfLeadingZeros(wordMask);
            int span = 64 - lz - tz;
            boolean direct = span <= 31;
            int spkW = spkWidthForBits(direct ? span : discCount);
            int[] packedSrc = rawSpks;
            if (direct) {
                int directMask32 = (int) (wordMask >>> tz);
                packedSrc = new int[count];
                for (int i = 0; i < count; i++) packedSrc[i] = Integer.expand(rawSpks[i], directMask32);
            }
            int spkWords = spkWordsFor(count, spkW);
            int bytes = SINGLE_SPK_OFF + (spkWords << 3) + (count << 2);
            int id = allocWords(bytes >>> 2);
            byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
            int base = (id & CHUNK_WORD_MASK) << 2;
            int meta = count | (spkW << 6) | (direct ? ((tz << 8) | DIRECT_SHIFT_BIT) : 0) | (minByte << 15);
            INT_LE.set(slab, base, meta);
            LONG_LE.set(slab, base + SINGLE_MASK_OFF, wordMask);
            writePackedSpksArena(slab, base + SINGLE_SPK_OFF, packedSrc, count, spkW);
            int cOff = base + SINGLE_SPK_OFF + (spkWords << 3);
            for (int i = 0; i < count; i++) INT_LE.set(slab, cOff + (i << 2), children[i]);
            return makeRef(TAG_SINGLE, id);
        }

        // TAG_MULTI
        int[] tempOff = new int[discCount];
        byte[] tempMask = new byte[discCount];
        int numBytes = 0;
        for (int i = 0; i < discCount; i++) {
            int bo = discBits[i] >>> 3;
            int bm = 1 << (7 - (discBits[i] & 7));
            if (numBytes > 0 && tempOff[numBytes - 1] == bo) {
                tempMask[numBytes - 1] = (byte) ((tempMask[numBytes - 1] & 0xFF) | bm);
            } else {
                tempOff[numBytes] = bo;
                tempMask[numBytes] = (byte) bm;
                numBytes++;
            }
        }
        boolean gatherable = numBytes <= 8;
        long gatherMask = 0L;
        if (gatherable) {
            for (int i = 0; i < numBytes; i++) gatherMask |= (tempMask[i] & 0xFFL) << (56 - (i << 3));
        }
        int spkW = spkWidthForBits(discCount);
        int spkWords = spkWordsFor(count, spkW);
        int spkRel = MULTI_BOFF_OFF + (numBytes << 2) + ceil4(numBytes);
        int bytes = spkRel + (spkWords << 3) + (count << 2);
        int id = allocWords(bytes >>> 2);
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int meta = count | (spkW << 6) | (numBytes << 8) | (discCount << 13) | (gatherable ? (1 << 18) : 0);
        INT_LE.set(slab, base, meta);
        LONG_LE.set(slab, base + MULTI_MASK_OFF, gatherMask);
        for (int i = 0; i < numBytes; i++) INT_LE.set(slab, base + MULTI_BOFF_OFF + (i << 2), tempOff[i]);
        System.arraycopy(tempMask, 0, slab, base + MULTI_BOFF_OFF + (numBytes << 2), numBytes);
        writePackedSpksArena(slab, base + spkRel, rawSpks, count, spkW);
        int cOff = base + spkRel + (spkWords << 3);
        for (int i = 0; i < count; i++) INT_LE.set(slab, cOff + (i << 2), children[i]);
        return makeRef(TAG_MULTI, id);
    }

    private static void writePackedSpksArena(byte[] slab, int spkOff, int[] vals, int count, int spkW) {
        int words = spkWordsFor(count, spkW);
        for (int w = 0; w < words; w++) LONG_LE.set(slab, spkOff + (w << 3), 0L);
        switch (spkW) {
            case SPK_8 -> {
                for (int i = 0; i < count; i++) {
                    int off = spkOff + ((i >>> 3) << 3);
                    long cur = (long) LONG_LE.get(slab, off);
                    LONG_LE.set(slab, off, cur | ((vals[i] & 0xFFL) << ((i & 7) << 3)));
                }
            }
            case SPK_16 -> {
                for (int i = 0; i < count; i++) {
                    int off = spkOff + ((i >>> 2) << 3);
                    long cur = (long) LONG_LE.get(slab, off);
                    LONG_LE.set(slab, off, cur | ((vals[i] & 0xFFFFL) << ((i & 3) << 4)));
                }
            }
            default -> {
                for (int i = 0; i < count; i++) {
                    int off = spkOff + ((i >>> 1) << 3);
                    long cur = (long) LONG_LE.get(slab, off);
                    LONG_LE.set(slab, off, cur | ((vals[i] & 0x7FFF_FFFFL) << ((i & 1) << 5)));
                }
            }
        }
    }

    private int minDiscBitOf(int ref) {
        int tag = refTag(ref);
        int id = refId(ref);
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int meta = (int) INT_LE.get(slab, base);
        if (tag == TAG_SINGLE) {
            long mask = (long) LONG_LE.get(slab, base + SINGLE_MASK_OFF);
            return ((meta >>> 15) << 3) + Long.numberOfLeadingZeros(mask);
        }
        int bo = (int) INT_LE.get(slab, base + MULTI_BOFF_OFF);
        int numBytes = (meta >>> 8) & 0x1F;
        int bm = slab[base + MULTI_BOFF_OFF + (numBytes << 2)] & 0xFF;
        return (bo << 3) + (Integer.numberOfLeadingZeros(bm) - 24);
    }

    private static int[] extractDiscBits(int tag, byte[] slab, int base, int meta) {
        if (tag == TAG_SINGLE) {
            long mask = (long) LONG_LE.get(slab, base + SINGLE_MASK_OFF);
            int baseBit = (meta >>> 15) << 3;
            int dc = Long.bitCount(mask);
            int[] out = new int[dc];
            long m = mask;
            for (int i = 0; i < dc; i++) {
                int lz = Long.numberOfLeadingZeros(m);
                out[i] = baseBit + lz;
                m ^= (Long.MIN_VALUE >>> lz);
            }
            return out;
        }
        int numBytes = (meta >>> 8) & 0x1F;
        int dc = (meta >>> 13) & 0x1F;
        int[] out = new int[dc];
        int bOffBase = base + MULTI_BOFF_OFF;
        int bMaskBase = bOffBase + (numBytes << 2);
        int k = 0;
        for (int i = 0; i < numBytes; i++) {
            int bo = (int) INT_LE.get(slab, bOffBase + (i << 2));
            int bm = slab[bMaskBase + i] & 0xFF;
            while (bm != 0) {
                int lz = Integer.numberOfLeadingZeros(bm) - 24;
                out[k++] = (bo << 3) + lz;
                bm ^= (0x80 >>> lz);
            }
        }
        return out;
    }

    private static int extractDenseRaw(int tag, byte[] slab, int base, int meta, int[] discBits, byte[] key) {
        int dense = 0;
        for (int i = 0; i < discBits.length; i++) {
            dense = (dense << 1) | bitAt(key, discBits[i]);
        }
        return dense;
    }

    private static int[] unpackRawSpks(int tag, byte[] slab, int base, int meta, int spkOff, int cnt, int spkW) {
        int[] out = new int[cnt];
        switch (spkW) {
            case SPK_8 -> {
                for (int i = 0; i < cnt; i++) {
                    long w = (long) LONG_LE.get(slab, spkOff + ((i >>> 3) << 3));
                    out[i] = (int) ((w >>> ((i & 7) << 3)) & 0xFFL);
                }
            }
            case SPK_16 -> {
                for (int i = 0; i < cnt; i++) {
                    long w = (long) LONG_LE.get(slab, spkOff + ((i >>> 2) << 3));
                    out[i] = (int) ((w >>> ((i & 3) << 4)) & 0xFFFFL);
                }
            }
            default -> {
                for (int i = 0; i < cnt; i++) {
                    long w = (long) LONG_LE.get(slab, spkOff + ((i >>> 1) << 3));
                    out[i] = (int) ((w >>> ((i & 1) << 5)) & 0x7FFF_FFFFL);
                }
            }
        }
        if (tag == TAG_SINGLE && (meta & DIRECT_SHIFT_BIT) != 0) {
            long mask = (long) LONG_LE.get(slab, base + SINGLE_MASK_OFF);
            int directMask32 = (int) (mask >>> ((meta >>> 8) & 0x3F));
            for (int i = 0; i < cnt; i++) out[i] = Integer.compress(out[i], directMask32);
        }
        return out;
    }

    private static int searchRawSpks(int[] rawSpks, int cnt, int dense) {
        int notD = ~dense;
        for (int i = cnt - 1; i >= 0; i--) {
            if ((rawSpks[i] & notD) == 0) return i;
        }
        return 0;
    }

    private static int[] readChildren(byte[] slab, int childrenOff, int cnt) {
        int[] out = new int[cnt];
        for (int i = 0; i < cnt; i++) out[i] = (int) INT_LE.get(slab, childrenOff + (i << 2));
        return out;
    }

    // ==================== Ordered Iteration & Stats ====================

    public void rangeScan(BiConsumer<byte[], V> consumer) {
        if (root == REF_EMPTY) return;
        walkScan(root, consumer);
    }

    @SuppressWarnings("unchecked")
    private void walkScan(int ref, BiConsumer<byte[], V> consumer) {
        int tag = refTag(ref);
        int id = refId(ref);
        if (tag == TAG_LEAF) {
            consumer.accept(readLeafKey(id), (V) leafVals[id]);
            return;
        }
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int meta = (int) INT_LE.get(slab, base);
        int cnt = meta & 0x3F;
        int spkW = (meta >>> 6) & 3;
        int spkOff = (tag == TAG_SINGLE)
                ? base + SINGLE_SPK_OFF
                : base + MULTI_BOFF_OFF + (((meta >>> 8) & 0x1F) << 2) + ceil4((meta >>> 8) & 0x1F);
        int cOff = spkOff + (spkWordsFor(cnt, spkW) << 3);
        for (int i = 0; i < cnt; i++) {
            walkScan((int) INT_LE.get(slab, cOff + (i << 2)), consumer);
        }
    }

    public Stats stats() {
        int[] c = new int[4]; // single, multi, leaves, maxDepth
        if (root != REF_EMPTY) collectStats(root, 0, c);
        return new Stats(size, c[0], c[1], c[2], c[3]);
    }

    private void collectStats(int ref, int depth, int[] c) {
        int tag = refTag(ref);
        int id = refId(ref);
        if (tag == TAG_LEAF) {
            c[2]++;
            if (depth > c[3]) c[3] = depth;
            return;
        }
        if (tag == TAG_SINGLE) c[0]++; else c[1]++;
        byte[] slab = nodeChunks[id >>> CHUNK_SHIFT];
        int base = (id & CHUNK_WORD_MASK) << 2;
        int meta = (int) INT_LE.get(slab, base);
        int cnt = meta & 0x3F;
        int spkW = (meta >>> 6) & 3;
        int spkOff = (tag == TAG_SINGLE)
                ? base + SINGLE_SPK_OFF
                : base + MULTI_BOFF_OFF + (((meta >>> 8) & 0x1F) << 2) + ceil4((meta >>> 8) & 0x1F);
        int cOff = spkOff + (spkWordsFor(cnt, spkW) << 3);
        for (int i = 0; i < cnt; i++) {
            collectStats((int) INT_LE.get(slab, cOff + (i << 2)), depth + 1, c);
        }
    }
}

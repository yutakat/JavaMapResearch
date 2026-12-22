package io.github.maps.impl.lsm;

import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.IOException;

/**
 * Compact per-SSTable Kirsch-Mitzenmacher double-hashing Bloom filter.
 *
 * <p>Zero-allocation {@link #mightContain(byte[], int, int)} hot path with provably zero
 * false negatives (proven in {@code formal/lsm/Lsm/Bloom.lean}: {@code bloom_no_false_negatives}
 * and {@code lookupRunWithBloom_eq}).
 */
final class LsmBloomFilter implements LsmFilter {

    static final int TAG_BLOOM = 0;

    private final int numBits;
    private final int numHashes;
    private final long[] words;

    private LsmBloomFilter(int numBits, int numHashes, long[] words) {
        this.numBits = numBits;
        this.numHashes = numHashes;
        this.words = words;
    }

    static LsmBloomFilter create(int expectedKeys, int bitsPerKey) {
        if (bitsPerKey <= 0 || expectedKeys <= 0) {
            return new LsmBloomFilter(0, 0, new long[0]);
        }
        long rawBits = Math.max(64L, (long) expectedKeys * bitsPerKey);
        int wordCount = (int) Math.min((rawBits + 63L) >>> 6, Integer.MAX_VALUE / 64);
        int numBits = wordCount * 64;
        int k = Math.max(1, Math.min(16, (int) Math.round(bitsPerKey * 0.6931471805599453)));
        return new LsmBloomFilter(numBits, k, new long[wordCount]);
    }

    void add(byte[] key, int off, int len) {
        if (numBits == 0) {
            return;
        }
        long h = hash64(key, off, len);
        int h1 = (int) h;
        int h2 = (int) (h >>> 32) | 1;
        int m = this.numBits;
        long[] w = this.words;
        for (int i = 0; i < numHashes; i++) {
            int combined = h1 + i * h2;
            int bit = Integer.remainderUnsigned(combined, m);
            w[bit >>> 6] |= (1L << (bit & 63));
        }
    }

    @Override
    public boolean mightContain(byte[] key, int off, int len) {
        if (numBits == 0) {
            return true;
        }
        long h = hash64(key, off, len);
        int h1 = (int) h;
        int h2 = (int) (h >>> 32) | 1;
        int m = this.numBits;
        long[] w = this.words;
        for (int i = 0; i < numHashes; i++) {
            int combined = h1 + i * h2;
            int bit = Integer.remainderUnsigned(combined, m);
            if ((w[bit >>> 6] & (1L << (bit & 63))) == 0L) {
                return false;
            }
        }
        return true;
    }

    @Override
    public boolean mightContainRange(byte[] fromInclusive, byte[] toExclusive) {
        return true; // Bloom filters cannot filter range queries
    }

    @Override
    public int serializedSizeBytes() {
        return 1 + 12 + words.length * 8;
    }

    @Override
    public void writeWithTag(DataOutputStream out) throws IOException {
        out.writeByte(TAG_BLOOM);
        writeTo(out);
    }

    void writeTo(DataOutputStream out) throws IOException {
        out.writeInt(numBits);
        out.writeInt(numHashes);
        out.writeInt(words.length);
        for (long word : words) {
            out.writeLong(word);
        }
    }

    static LsmBloomFilter readFrom(DataInputStream in) throws IOException {
        int numBits = in.readInt();
        int numHashes = in.readInt();
        int wordCount = in.readInt();
        long[] words = new long[wordCount];
        for (int i = 0; i < wordCount; i++) {
            words[i] = in.readLong();
        }
        return new LsmBloomFilter(numBits, numHashes, words);
    }

    /** Fast 64-bit avalanche hash over {@code key[off .. off + len)} (zero allocations). */
    private static long hash64(byte[] key, int off, int len) {
        long h = 0x9E3779B97F4A7C15L ^ (len * 0xBF58476D1CE4E5B9L);
        int i = off;
        int end = off + len;
        while (i + 8 <= end) {
            long k = ((long) (key[i] & 0xFF))
                    | ((long) (key[i + 1] & 0xFF) << 8)
                    | ((long) (key[i + 2] & 0xFF) << 16)
                    | ((long) (key[i + 3] & 0xFF) << 24)
                    | ((long) (key[i + 4] & 0xFF) << 32)
                    | ((long) (key[i + 5] & 0xFF) << 40)
                    | ((long) (key[i + 6] & 0xFF) << 48)
                    | ((long) (key[i + 7] & 0xFF) << 56);
            k *= 0xBF58476D1CE4E5B9L;
            k = Long.rotateLeft(k, 31);
            k *= 0x94D049BB133111EBL;
            h ^= k;
            h = Long.rotateLeft(h, 27) * 5L + 0x52DCE729L;
            i += 8;
        }
        long tail = 0L;
        int shift = 0;
        while (i < end) {
            tail |= ((long) (key[i] & 0xFF)) << shift;
            shift += 8;
            i++;
        }
        if (shift > 0) {
            tail *= 0xBF58476D1CE4E5B9L;
            tail = Long.rotateLeft(tail, 31);
            tail *= 0x94D049BB133111EBL;
            h ^= tail;
        }
        h ^= len;
        h ^= (h >>> 33);
        h *= 0xFF51AFD7ED558CCDL;
        h ^= (h >>> 33);
        h *= 0xC4CEB9FE1A85EC53L;
        h ^= (h >>> 33);
        return h;
    }
}

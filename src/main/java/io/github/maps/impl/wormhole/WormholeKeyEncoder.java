package io.github.maps.impl.wormhole;

import io.github.maps.impl.wormhole.WormholeMetaTrie.Leaf;
import io.github.maps.impl.wormhole.WormholeMetaTrie.MetaTrieHT;

import java.nio.charset.StandardCharsets;

/**
 * Zero-allocation, order-preserving explicit-length byte-string encoder for {@link WormholeMap}.
 *
 * <p>Implements the exact explicit-length unsigned byte sequence model ({@code Bytes := List UInt8})
 * formally verified in {@code formal/wormhole/Wormhole/Key.lean} and the 16-byte inline prefix
 * packing verified in {@code formal/wormhole/Wormhole/Prefix16.lean}.
 */
public interface WormholeKeyEncoder<K> {

    int FNV_OFFSET = 0x811c9dc5;
    int FNV_PRIME = 0x01000193;

    /** Murmur3 fmix32 finalizer for 1-byte leaf hash tags and long-prefix hashing. */
    static int mix32(int h) {
        h ^= h >>> 16;
        h *= 0x85ebca6b;
        h ^= h >>> 13;
        h *= 0xc2b2ae35;
        h ^= h >>> 16;
        return h;
    }

    /** Fast 4-instruction hash for prefixes of length {@code 0..8} packed big-endian in {@code p0}. */
    static int hashPrefix8(long p0, int len) {
        long h = p0 ^ (len * 0x9E3779B97F4A7C15L);
        h ^= h >>> 33;
        h *= 0xff51afd7ed558ccdL;
        h ^= h >>> 33;
        return (int) h;
    }

    /** Fast hash for prefixes of length {@code 9..16} packed big-endian in {@code (p0, p1)}. */
    static int hashPrefix16(long p0, long p1, int len) {
        long h = p0 ^ (len * 0x9E3779B97F4A7C15L);
        h ^= h >>> 33;
        h *= 0xff51afd7ed558ccdL;
        h ^= p1;
        h ^= h >>> 33;
        h *= 0xc4ceb9fe1a85ec53L;
        h ^= h >>> 33;
        return (int) h;
    }

    /** Unified hash for any byte prefix {@code bytes[0..len)} matching {@code hashPrefix8}/{@code hashPrefix16}. */
    static int hashBytes(byte[] bytes, int len) {
        if (len <= 8) {
            return hashPrefix8(packBytesBE64(bytes, 0, len), len);
        }
        long p0 = packBytesBE64(bytes, 0, 8);
        if (len <= 16) {
            return hashPrefix16(p0, packBytesBE64(bytes, 8, len), len);
        }
        long p1 = packBytesBE64(bytes, 8, 16);
        int h = hashPrefix16(p0, p1, 16);
        for (int i = 16; i < len; i++) {
            h = (h ^ (bytes[i] & 0xFF)) * FNV_PRIME;
        }
        return mix32(h ^ len);
    }

    /** Packs up to 8 bytes from {@code bytes[off .. Math.min(limit, off + 8))} big-endian (zero-padded). */
    static long packBytesBE64(byte[] bytes, int off, int limit) {
        int avail = limit - off;
        if (avail <= 0) {
            return 0L;
        }
        if (avail >= 8) {
            return ((bytes[off] & 0xFFL) << 56)
                    | ((bytes[off + 1] & 0xFFL) << 48)
                    | ((bytes[off + 2] & 0xFFL) << 40)
                    | ((bytes[off + 3] & 0xFFL) << 32)
                    | ((bytes[off + 4] & 0xFFL) << 24)
                    | ((bytes[off + 5] & 0xFFL) << 16)
                    | ((bytes[off + 6] & 0xFFL) << 8)
                    | (bytes[off + 7] & 0xFFL);
        }
        long w = 0L;
        for (int i = 0; i < avail; i++) {
            w |= (bytes[off + i] & 0xFFL) << ((7 - i) << 3);
        }
        return w;
    }

    /** Returns {@code true} iff {@code key} is a non-null instance handled by this encoder. */
    boolean supportsKey(Object key);

    /** Returns the explicit encoded byte length of {@code key}. */
    int encodedLength(K key);

    /** Returns unsigned byte {@code [0, 255]} at {@code index < encodedLength(key)}. */
    int byteAt(K key, int index);

    /** Returns unified prefix hash of {@code encoded(key)[0..prefixLen)} matching {@link #hashBytes}. */
    int prefixHash(K key, int prefixLen);

    /** Returns {@code true} iff {@code encoded(key)[0..prefixLen)} equals {@code anchor[0..prefixLen)}. */
    boolean equalsPrefix(K key, byte[] anchor, int prefixLen);

    /** Lexicographic comparison on encoded unsigned byte sequences ({@code Wormhole.lexCmp}). */
    int compare(K a, K b);

    /**
     * Computes the shortest distinguishing anchor key {@code a} satisfying {@code prevMax < a <= nextMin},
     * given {@code compare(prevMax, nextMin) < 0}. Matches {@code Wormhole.shortestAnchor} in Lean 4.
     */
    byte[] shortestAnchor(K prevMax, K nextMin);

    /**
     * Returns a non-zero 1-byte hash fingerprint in {@code [1, 255]} for SWAR leaf scanning.
     * Byte value {@code 0} is reserved for unused tail slots in {@code Leaf.tags}.
     */
    byte keyTag(K key);

    /** Optional fast-path hint for bulk sorting ASCII strings via AVX2 {@link String#compareTo}. */
    default boolean isFastAscii(K key) {
        return false;
    }

    /**
     * Routes {@code key} through {@code mt} to its target {@link Leaf}.
     * Built-in encoders override this to pack up to 16 bytes into registers once and call the
     * monomorphic {@code mt.route8}/{@code mt.route16} fast paths with zero per-probe callbacks.
     */
    default Leaf route(K key, MetaTrieHT mt) {
        return mt.routeGeneral(key, this);
    }

    /**
     * Order-preserving 4-byte big-endian encoder for {@link Integer} keys (sign bit flipped).
     */
    WormholeKeyEncoder<Integer> INTEGER = new WormholeKeyEncoder<>() {
        @Override
        public boolean supportsKey(Object key) {
            return key instanceof Integer;
        }

        @Override
        public int encodedLength(Integer key) {
            return 4;
        }

        @Override
        public int byteAt(Integer key, int index) {
            int enc = key.intValue() ^ 0x8000_0000;
            return (enc >>> ((3 - index) << 3)) & 0xFF;
        }

        @Override
        public int prefixHash(Integer key, int prefixLen) {
            long k0 = Integer.toUnsignedLong(key.intValue() ^ 0x8000_0000) << 32;
            long p0 = (prefixLen == 0) ? 0L : (k0 & (-1L << ((8 - prefixLen) << 3)));
            return hashPrefix8(p0, prefixLen);
        }

        @Override
        public boolean equalsPrefix(Integer key, byte[] anchor, int prefixLen) {
            int enc = key.intValue() ^ 0x8000_0000;
            return switch (prefixLen) {
                case 0 -> true;
                case 1 -> (anchor[0] & 0xFF) == ((enc >>> 24) & 0xFF);
                case 2 -> (anchor[0] & 0xFF) == ((enc >>> 24) & 0xFF)
                        && (anchor[1] & 0xFF) == ((enc >>> 16) & 0xFF);
                case 3 -> (anchor[0] & 0xFF) == ((enc >>> 24) & 0xFF)
                        && (anchor[1] & 0xFF) == ((enc >>> 16) & 0xFF)
                        && (anchor[2] & 0xFF) == ((enc >>> 8) & 0xFF);
                case 4 -> (anchor[0] & 0xFF) == ((enc >>> 24) & 0xFF)
                        && (anchor[1] & 0xFF) == ((enc >>> 16) & 0xFF)
                        && (anchor[2] & 0xFF) == ((enc >>> 8) & 0xFF)
                        && (anchor[3] & 0xFF) == (enc & 0xFF);
                default -> false;
            };
        }

        @Override
        public int compare(Integer a, Integer b) {
            return Integer.compare(a.intValue(), b.intValue());
        }

        @Override
        public byte[] shortestAnchor(Integer prevMax, Integer nextMin) {
            int a = prevMax.intValue() ^ 0x8000_0000;
            int b = nextMin.intValue() ^ 0x8000_0000;
            int diffByte = Integer.numberOfLeadingZeros(a ^ b) >>> 3;
            int len = diffByte + 1;
            byte[] out = new byte[len];
            for (int i = 0; i < len; i++) {
                out[i] = (byte) (b >>> ((3 - i) << 3));
            }
            return out;
        }

        @Override
        public byte keyTag(Integer key) {
            int t = mix32(key.intValue()) & 0xFF;
            return (byte) (t == 0 ? 1 : t);
        }

        @Override
        public Leaf route(Integer key, MetaTrieHT mt) {
            long k0 = Integer.toUnsignedLong(key.intValue() ^ 0x8000_0000) << 32;
            return mt.route8(k0, 4);
        }
    };

    /**
     * Order-preserving 8-byte big-endian encoder for {@link Long} keys (sign bit flipped).
     */
    WormholeKeyEncoder<Long> LONG = new WormholeKeyEncoder<>() {
        @Override
        public boolean supportsKey(Object key) {
            return key instanceof Long;
        }

        @Override
        public int encodedLength(Long key) {
            return 8;
        }

        @Override
        public int byteAt(Long key, int index) {
            long enc = key.longValue() ^ Long.MIN_VALUE;
            return (int) ((enc >>> ((7 - index) << 3)) & 0xFFL);
        }

        @Override
        public int prefixHash(Long key, int prefixLen) {
            long k0 = key.longValue() ^ Long.MIN_VALUE;
            long p0 = (prefixLen == 0) ? 0L : (prefixLen == 8 ? k0 : (k0 & (-1L << ((8 - prefixLen) << 3))));
            return hashPrefix8(p0, prefixLen);
        }

        @Override
        public boolean equalsPrefix(Long key, byte[] anchor, int prefixLen) {
            long enc = key.longValue() ^ Long.MIN_VALUE;
            for (int i = 0; i < prefixLen; i++) {
                int b = (int) ((enc >>> ((7 - i) << 3)) & 0xFFL);
                if ((anchor[i] & 0xFF) != b) {
                    return false;
                }
            }
            return true;
        }

        @Override
        public int compare(Long a, Long b) {
            return Long.compare(a.longValue(), b.longValue());
        }

        @Override
        public byte[] shortestAnchor(Long prevMax, Long nextMin) {
            long a = prevMax.longValue() ^ Long.MIN_VALUE;
            long b = nextMin.longValue() ^ Long.MIN_VALUE;
            int diffByte = Long.numberOfLeadingZeros(a ^ b) >>> 3;
            int len = diffByte + 1;
            byte[] out = new byte[len];
            for (int i = 0; i < len; i++) {
                out[i] = (byte) (b >>> ((7 - i) << 3));
            }
            return out;
        }

        @Override
        public byte keyTag(Long key) {
            long v = key.longValue();
            int t = mix32((int) (v ^ (v >>> 32))) & 0xFF;
            return (byte) (t == 0 ? 1 : t);
        }

        @Override
        public Leaf route(Long key, MetaTrieHT mt) {
            long k0 = key.longValue() ^ Long.MIN_VALUE;
            return mt.route8(k0, 8);
        }
    };

    /**
     * Zero-allocation, order-preserving explicit-length UTF-8 encoder for {@link String} keys.
     *
     * <p>When {@code mt.maxAnchorLen < 16}, packs up to {@code min(s.length(), maxAnchorLen + 1)}
     * ASCII characters once into two 64-bit registers {@code (k0, k1)} and executes the monomorphic
     * zero-dereference {@code route8}/{@code route16} fast paths. Non-ASCII or long-anchor strings
     * seamlessly fall back to exact UTF-8 routing.
     */
    WormholeKeyEncoder<String> STRING = new WormholeKeyEncoder<>() {
        @Override
        public boolean supportsKey(Object key) {
            return key instanceof String;
        }

        @Override
        public boolean isFastAscii(String s) {
            int len = s.length();
            for (int i = 0; i < len; i++) {
                if ((s.charAt(i) & 0xFF80) != 0) {
                    return false;
                }
            }
            return true;
        }

        @Override
        public int encodedLength(String s) {
            int len = s.length();
            for (int i = 0; i < len; i++) {
                if ((s.charAt(i) & 0xFF80) != 0) {
                    return s.getBytes(StandardCharsets.UTF_8).length;
                }
            }
            return len;
        }

        @Override
        public int byteAt(String s, int index) {
            if (isAsciiPrefixOrFull(s, index + 1)) {
                return s.charAt(index);
            }
            return s.getBytes(StandardCharsets.UTF_8)[index] & 0xFF;
        }

        @Override
        public int prefixHash(String s, int prefixLen) {
            int slen = s.length();
            if (prefixLen <= slen) {
                if (prefixLen <= 8) {
                    long p0 = 0L;
                    for (int i = 0; i < prefixLen; i++) {
                        char c = s.charAt(i);
                        if ((c & 0xFF80) != 0) {
                            return hashBytes(s.getBytes(StandardCharsets.UTF_8), prefixLen);
                        }
                        p0 |= ((long) c) << ((7 - i) << 3);
                    }
                    return hashPrefix8(p0, prefixLen);
                }
                if (prefixLen <= 16) {
                    long p0 = 0L;
                    for (int i = 0; i < 8; i++) {
                        char c = s.charAt(i);
                        if ((c & 0xFF80) != 0) {
                            return hashBytes(s.getBytes(StandardCharsets.UTF_8), prefixLen);
                        }
                        p0 |= ((long) c) << ((7 - i) << 3);
                    }
                    long p1 = 0L;
                    for (int i = 8; i < prefixLen; i++) {
                        char c = s.charAt(i);
                        if ((c & 0xFF80) != 0) {
                            return hashBytes(s.getBytes(StandardCharsets.UTF_8), prefixLen);
                        }
                        p1 |= ((long) c) << ((15 - i) << 3);
                    }
                    return hashPrefix16(p0, p1, prefixLen);
                }
                long p0 = 0L;
                for (int i = 0; i < 8; i++) {
                    char c = s.charAt(i);
                    if ((c & 0xFF80) != 0) {
                        return hashBytes(s.getBytes(StandardCharsets.UTF_8), prefixLen);
                    }
                    p0 |= ((long) c) << ((7 - i) << 3);
                }
                long p1 = 0L;
                for (int i = 8; i < 16; i++) {
                    char c = s.charAt(i);
                    if ((c & 0xFF80) != 0) {
                        return hashBytes(s.getBytes(StandardCharsets.UTF_8), prefixLen);
                    }
                    p1 |= ((long) c) << ((15 - i) << 3);
                }
                int h = hashPrefix16(p0, p1, 16);
                for (int i = 16; i < prefixLen; i++) {
                    char c = s.charAt(i);
                    if ((c & 0xFF80) != 0) {
                        return hashBytes(s.getBytes(StandardCharsets.UTF_8), prefixLen);
                    }
                    h = (h ^ c) * FNV_PRIME;
                }
                return mix32(h ^ prefixLen);
            }
            return hashBytes(s.getBytes(StandardCharsets.UTF_8), prefixLen);
        }

        @Override
        public boolean equalsPrefix(String s, byte[] anchor, int prefixLen) {
            int slen = s.length();
            if (prefixLen <= slen) {
                for (int i = 0; i < prefixLen; i++) {
                    char c = s.charAt(i);
                    if ((c & 0xFF80) != 0) {
                        return equalsPrefixUtf8(s, anchor, prefixLen);
                    }
                    if ((anchor[i] & 0xFF) != c) {
                        return false;
                    }
                }
                return true;
            }
            return equalsPrefixUtf8(s, anchor, prefixLen);
        }

        @Override
        public int compare(String s1, String s2) {
            int len1 = s1.length();
            int len2 = s2.length();
            int minLen = Math.min(len1, len2);
            for (int i = 0; i < minLen; i++) {
                char c1 = s1.charAt(i);
                char c2 = s2.charAt(i);
                if (((c1 | c2) & 0xFF80) != 0) {
                    return compareUtf8(s1, s2);
                }
                if (c1 != c2) {
                    return c1 - c2;
                }
            }
            return len1 - len2;
        }

        @Override
        public byte[] shortestAnchor(String prevMax, String nextMin) {
            int len1 = prevMax.length();
            int len2 = nextMin.length();
            int minLen = Math.min(len1, len2);
            for (int i = 0; i < minLen; i++) {
                char c1 = prevMax.charAt(i);
                char c2 = nextMin.charAt(i);
                if (((c1 | c2) & 0xFF80) != 0) {
                    return shortestAnchorUtf8(prevMax, nextMin);
                }
                if (c1 != c2) {
                    byte[] out = new byte[i + 1];
                    for (int j = 0; j <= i; j++) {
                        out[j] = (byte) nextMin.charAt(j);
                    }
                    return out;
                }
            }
            char nextChar = nextMin.charAt(len1);
            if ((nextChar & 0xFF80) != 0) {
                return shortestAnchorUtf8(prevMax, nextMin);
            }
            byte[] out = new byte[len1 + 1];
            for (int j = 0; j <= len1; j++) {
                out[j] = (byte) nextMin.charAt(j);
            }
            return out;
        }

        @Override
        public byte keyTag(String key) {
            int t = mix32(key.hashCode()) & 0xFF;
            return (byte) (t == 0 ? 1 : t);
        }

        @Override
        public Leaf route(String s, MetaTrieHT mt) {
            int maxAL = mt.maxAnchorLen;
            int slen = s.length();
            if (maxAL < 8) {
                int lim = Math.min(slen, maxAL + 1);
                long k0 = 0L;
                for (int i = 0; i < lim; i++) {
                    char c = s.charAt(i);
                    if ((c & 0xFF80) != 0) {
                        return mt.routeGeneral(s, this);
                    }
                    k0 |= ((long) c) << ((7 - i) << 3);
                }
                return mt.route8(k0, lim);
            }
            if (maxAL < 16 || slen <= 16) {
                int lim = Math.min(slen, maxAL + 1);
                long k0 = 0L;
                long k1 = 0L;
                int lim0 = Math.min(lim, 8);
                for (int i = 0; i < lim0; i++) {
                    char c = s.charAt(i);
                    if ((c & 0xFF80) != 0) {
                        return mt.routeGeneral(s, this);
                    }
                    k0 |= ((long) c) << ((7 - i) << 3);
                }
                for (int i = 8; i < lim; i++) {
                    char c = s.charAt(i);
                    if ((c & 0xFF80) != 0) {
                        return mt.routeGeneral(s, this);
                    }
                    k1 |= ((long) c) << ((15 - i) << 3);
                }
                return mt.route16(k0, k1, lim);
            }
            // Long-anchor ASCII fast path (maxAL >= 16 and slen > 16):
            // verify ASCII once up to min(slen, maxAL + 1), pack (k0, k1), and run incremental routeLongAscii.
            int lim = Math.min(slen, maxAL + 1);
            long k0 = 0L;
            long k1 = 0L;
            for (int i = 0; i < 8; i++) {
                char c = s.charAt(i);
                if ((c & 0xFF80) != 0) {
                    return mt.routeGeneral(s, this);
                }
                k0 |= ((long) c) << ((7 - i) << 3);
            }
            for (int i = 8; i < 16; i++) {
                char c = s.charAt(i);
                if ((c & 0xFF80) != 0) {
                    return mt.routeGeneral(s, this);
                }
                k1 |= ((long) c) << ((15 - i) << 3);
            }
            for (int i = 16; i < lim; i++) {
                if ((s.charAt(i) & 0xFF80) != 0) {
                    return mt.routeGeneral(s, this);
                }
            }
            int h16 = hashPrefix16(k0, k1, 16);
            return mt.routeLongAscii(s, lim, k0, k1, h16);
        }

        private static boolean isAsciiPrefixOrFull(String s, int limit) {
            if (limit > s.length()) {
                return false;
            }
            for (int i = 0; i < limit; i++) {
                if ((s.charAt(i) & 0xFF80) != 0) {
                    return false;
                }
            }
            return true;
        }

        private static boolean equalsPrefixUtf8(String s, byte[] anchor, int prefixLen) {
            byte[] utf8 = s.getBytes(StandardCharsets.UTF_8);
            if (utf8.length < prefixLen) {
                return false;
            }
            return java.util.Arrays.equals(utf8, 0, prefixLen, anchor, 0, prefixLen);
        }

        private static int compareUtf8(String s1, String s2) {
            byte[] b1 = s1.getBytes(StandardCharsets.UTF_8);
            byte[] b2 = s2.getBytes(StandardCharsets.UTF_8);
            return java.util.Arrays.compareUnsigned(b1, 0, b1.length, b2, 0, b2.length);
        }

        private static byte[] shortestAnchorUtf8(String prevMax, String nextMin) {
            byte[] b1 = prevMax.getBytes(StandardCharsets.UTF_8);
            byte[] b2 = nextMin.getBytes(StandardCharsets.UTF_8);
            int minLen = Math.min(b1.length, b2.length);
            int diff = 0;
            while (diff < minLen && b1[diff] == b2[diff]) {
                diff++;
            }
            byte[] out = new byte[diff + 1];
            System.arraycopy(b2, 0, out, 0, diff + 1);
            return out;
        }
    };
}

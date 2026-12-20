package io.github.maps.impl.hot;

/**
 * Zero-allocation, order-preserving binary key encoder for {@link HotMap}.
 *
 * <p>Implements the exact MSB-first zero-padded byte-key model verified in {@code formal/hot/HOT/Bits.lean}:
 * bit position {@code p} addresses byte {@code p >>> 3} and bit {@code 7 - (p & 7)}.
 *
 * <p>Every encoder MUST satisfy bit-injectivity (distinct keys have distinct zero-padded bit strings),
 * as proved in {@code bitInjective_fixedLen} and {@code bitInjective_nullTerminated}.
 */
public interface KeyEncoder<K> {

    /**
     * Optional one-time per-lookup fast-path check (zero-allocation).
     * When {@code true}, {@link #loadBE64Fast(Object, int)} may skip redundant prefix validation across levels.
     */
    default boolean isFastKey(K key) {
        return true;
    }

    /**
     * Loads 8 bytes starting at {@code baseByte} assuming {@link #isFastKey(Object)} returned {@code true}.
     */
    default long loadBE64Fast(K key, int baseByte) {
        return loadBE64(key, baseByte);
    }

    /**
     * Loads 8 bytes starting at {@code baseByte} in big-endian order (zero-padded past end of key).
     * Matches {@code HOT.loadBE64} in Lean 4.
     */
    long loadBE64(K key, int baseByte);

    /**
     * Reads unsigned byte {@code [0, 255]} at {@code byteIndex} (0 past end of key).
     * Matches {@code HOT.byteAt} in Lean 4.
     */
    int byteAt(K key, int byteIndex);

    /**
     * Returns the smallest MSB-first bit index where {@code k1} and {@code k2} differ,
     * or {@code -1} if they are bit-identical. Matches {@code HOT.firstDiffBit} in Lean 4.
     */
    int firstDiffBit(K k1, K k2);

    /**
     * Compares two keys in ascending encoded bit order (consistent with {@link #firstDiffBit} and {@link #bitAt}).
     */
    default int compare(K a, K b) {
        int d = firstDiffBit(a, b);
        if (d < 0) {
            return 0;
        }
        return bitAt(a, d) ? 1 : -1;
    }

    /**
     * Loads the unsigned byte at {@code byteIndex} assuming {@link #isFastKey(Object)} returned {@code true}.
     */
    default int byteAtFast(K key, int byteIndex) {
        return byteAt(key, byteIndex);
    }

    /**
     * Packs up to 8 distinct key bytes at {@code byteOffsets[0..count)} into a big-endian 64-bit word
     * assuming {@link #isFastKey(Object)} returned {@code true} (skips redundant per-byte validation).
     */
    default long gatherBytes64Fast(K key, int[] byteOffsets, int count) {
        long word = 0L;
        for (int i = 0; i < count; i++) {
            word = (word << 8) | (byteAtFast(key, byteOffsets[i]) & 0xFFL);
        }
        return word;
    }

    /**
     * MSB-first bit test assuming {@link #isFastKey(Object)} returned {@code true}.
     */
    default boolean bitAtFast(K key, int bitPos) {
        return bitAt(key, bitPos);
    }

    /**
     * MSB-first bit test at {@code bitPos}. Matches {@code HOT.bitAt} in Lean 4.
     */
    default boolean bitAt(K key, int bitPos) {
        int b = byteAt(key, bitPos >>> 3);
        return ((b >>> (7 - (bitPos & 7))) & 1) != 0;
    }

    /**
     * Gathers up to 8 arbitrary byte offsets into a big-endian 64-bit word.
     * Matches {@code HOT.gatherBytes} in Lean 4 (verified by {@code pext_gatherBytes_eq_extractDense}).
     */
    default long gatherBytes64(K key, int[] offsets, int count) {
        long word = 0L;
        for (int i = 0; i < count; i++) {
            word = (word << 8) | (byteAt(key, offsets[i]) & 0xFFL);
        }
        return word;
    }

    /**
     * Order-preserving 4-byte encoder for boxed {@link Integer} keys (sign bit flipped).
     * Guaranteed {@code SingleMask} (all discriminative bits lie in bits 0..31).
     */
    KeyEncoder<Integer> INTEGER = new KeyEncoder<>() {
        @Override
        public long loadBE64(Integer key, int baseByte) {
            int enc = key.intValue() ^ 0x8000_0000;
            if (baseByte == 0) {
                return Integer.toUnsignedLong(enc) << 32;
            }
            if (baseByte < 4) {
                return Integer.toUnsignedLong(enc) << (32 + (baseByte << 3));
            }
            return 0L;
        }

        @Override
        public int byteAt(Integer key, int byteIndex) {
            if (byteIndex >= 4) {
                return 0;
            }
            int enc = key.intValue() ^ 0x8000_0000;
            return (enc >>> ((3 - byteIndex) << 3)) & 0xFF;
        }

        @Override
        public boolean bitAt(Integer key, int bitPos) {
            if (bitPos >= 32) {
                return false;
            }
            int enc = key.intValue() ^ 0x8000_0000;
            return ((enc >>> (31 - bitPos)) & 1) != 0;
        }

        @Override
        public int firstDiffBit(Integer k1, Integer k2) {
            int xor = k1.intValue() ^ k2.intValue();
            return xor == 0 ? -1 : Integer.numberOfLeadingZeros(xor);
        }

        @Override
        public int compare(Integer a, Integer b) {
            return Integer.compare(a.intValue(), b.intValue());
        }
    };

    /**
     * Order-preserving 8-byte encoder for boxed {@link Long} keys (sign bit flipped).
     * Guaranteed {@code SingleMask} (all discriminative bits lie in bits 0..63).
     */
    KeyEncoder<Long> LONG = new KeyEncoder<>() {
        @Override
        public long loadBE64(Long key, int baseByte) {
            long enc = key.longValue() ^ Long.MIN_VALUE;
            if (baseByte == 0) {
                return enc;
            }
            if (baseByte < 8) {
                return enc << (baseByte << 3);
            }
            return 0L;
        }

        @Override
        public int byteAt(Long key, int byteIndex) {
            if (byteIndex >= 8) {
                return 0;
            }
            long enc = key.longValue() ^ Long.MIN_VALUE;
            return (int) ((enc >>> ((7 - byteIndex) << 3)) & 0xFFL);
        }

        @Override
        public boolean bitAt(Long key, int bitPos) {
            if (bitPos >= 64) {
                return false;
            }
            long enc = key.longValue() ^ Long.MIN_VALUE;
            return ((enc >>> (63 - bitPos)) & 1L) != 0L;
        }

        @Override
        public int firstDiffBit(Long k1, Long k2) {
            long xor = k1.longValue() ^ k2.longValue();
            return xor == 0L ? -1 : Long.numberOfLeadingZeros(xor);
        }

        @Override
        public int compare(Long a, Long b) {
            return Long.compare(a.longValue(), b.longValue());
        }
    };

    /**
     * Zero-allocation, order-preserving encoder for {@link String} keys.
     *
     * <p>Uses 1-byte-per-char NUL-terminated encoding (fast path for non-NUL ASCII/Latin-1 strings,
     * where {@code charAt(i)} is in {@code [1, 255]} and byte {@code len} is {@code 0x00}, matching
     * {@code HOT.IsNullTerminated}). For strings containing embedded NUL or chars {@code > 255},
     * falls back cleanly to escaped UTF-8 bytes so bit-injectivity holds for ALL Java strings.
     */
    KeyEncoder<String> STRING = new KeyEncoder<>() {
        @Override
        public boolean isFastKey(String s) {
            int len = s.length();
            for (int i = 0; i < len; i++) {
                char c = s.charAt(i);
                if (c <= 1 || c > 0x7F) {
                    return false;
                }
            }
            return true;
        }

        @Override
        public int byteAtFast(String s, int byteIndex) {
            return byteIndex < s.length() ? s.charAt(byteIndex) : 0;
        }

        @Override
        public long gatherBytes64Fast(String s, int[] byteOffsets, int count) {
            int len = s.length();
            long word = 0L;
            for (int i = 0; i < count; i++) {
                int off = byteOffsets[i];
                word = (word << 8) | (off < len ? s.charAt(off) : 0L);
            }
            return word;
        }

        @Override
        public long loadBE64Fast(String s, int baseByte) {
            int len = s.length();
            int rem = len - baseByte;
            if (rem <= 0) {
                return 0L;
            }
            if (rem >= 8) {
                return ((long) s.charAt(baseByte) << 56)
                        | ((long) s.charAt(baseByte + 1) << 48)
                        | ((long) s.charAt(baseByte + 2) << 40)
                        | ((long) s.charAt(baseByte + 3) << 32)
                        | ((long) s.charAt(baseByte + 4) << 24)
                        | ((long) s.charAt(baseByte + 5) << 16)
                        | ((long) s.charAt(baseByte + 6) << 8)
                        | (long) s.charAt(baseByte + 7);
            }
            long w = 0L;
            for (int i = 0; i < rem; i++) {
                w |= ((long) s.charAt(baseByte + i)) << ((7 - i) << 3);
            }
            return w;
        }

        @Override
        public long loadBE64(String s, int baseByte) {
            int len = s.length();
            if (baseByte >= len) {
                return isFastAscii(s) ? 0L : loadBE64Fallback(s, baseByte);
            }
            // Fast path: check if all chars in [0, min(len, baseByte + 8)) are simple Latin-1 non-NUL
            // Note: for consistent global encoding, we check fast-path once via isFastLatin1 if needed,
            // or directly read 8 bytes when string is ASCII/Latin-1 non-NUL.
            int rem = len - baseByte;
            if (rem >= 8) {
                char c0 = s.charAt(baseByte);
                char c1 = s.charAt(baseByte + 1);
                char c2 = s.charAt(baseByte + 2);
                char c3 = s.charAt(baseByte + 3);
                char c4 = s.charAt(baseByte + 4);
                char c5 = s.charAt(baseByte + 5);
                char c6 = s.charAt(baseByte + 6);
                char c7 = s.charAt(baseByte + 7);
                if (((c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7) & 0xFF80) == 0
                        && c0 > 1 && c1 > 1 && c2 > 1 && c3 > 1
                        && c4 > 1 && c5 > 1 && c6 > 1 && c7 > 1
                        && (baseByte == 0 || isFastAsciiPrefix(s, baseByte))) {
                    return ((long) c0 << 56)
                            | ((long) c1 << 48)
                            | ((long) c2 << 40)
                            | ((long) c3 << 32)
                            | ((long) c4 << 24)
                            | ((long) c5 << 16)
                            | ((long) c6 << 8)
                            | (long) c7;
                }
            } else if (isFastAscii(s)) {
                long w = 0L;
                for (int i = 0; i < rem; i++) {
                    w |= ((long) s.charAt(baseByte + i)) << ((7 - i) << 3);
                }
                return w;
            }
            return loadBE64Fallback(s, baseByte);
        }

        @Override
        public boolean bitAtFast(String s, int bitPos) {
            int byteIdx = bitPos >>> 3;
            int b = byteIdx < s.length() ? s.charAt(byteIdx) : 0;
            return ((b >>> (7 - (bitPos & 7))) & 1) != 0;
        }

        @Override
        public int byteAt(String s, int byteIndex) {
            if (isFastAscii(s)) {
                return byteIndex < s.length() ? s.charAt(byteIndex) : 0;
            }
            byte[] enc = encodeEscapedUtf8(s);
            return byteIndex < enc.length ? (enc[byteIndex] & 0xFF) : 0;
        }

        @Override
        public int compare(String s1, String s2) {
            int len1 = s1.length();
            int len2 = s2.length();
            int minLen = Math.min(len1, len2);
            for (int i = 0; i < minLen; i++) {
                char c1 = s1.charAt(i);
                char c2 = s2.charAt(i);
                if (c1 <= 1 || c1 > 0x7F || c2 <= 1 || c2 > 0x7F) {
                    int d = firstDiffBitFallback(s1, s2);
                    return d < 0 ? 0 : (bitAt(s1, d) ? 1 : -1);
                }
                if (c1 != c2) {
                    return c1 - c2;
                }
            }
            if (len1 == len2) {
                return 0;
            }
            char extra = len1 > len2 ? s1.charAt(minLen) : s2.charAt(minLen);
            if (extra <= 1 || extra > 0x7F) {
                int d = firstDiffBitFallback(s1, s2);
                return d < 0 ? 0 : (bitAt(s1, d) ? 1 : -1);
            }
            return len1 - len2;
        }

        @Override
        public int firstDiffBit(String s1, String s2) {
            int len1 = s1.length();
            int len2 = s2.length();
            int minLen = Math.min(len1, len2);
            for (int i = 0; i < minLen; i++) {
                char c1 = s1.charAt(i);
                char c2 = s2.charAt(i);
                if (c1 <= 1 || c1 > 0x7F || c2 <= 1 || c2 > 0x7F) {
                    return firstDiffBitFallback(s1, s2);
                }
                if (c1 != c2) {
                    return (i << 3) + (Integer.numberOfLeadingZeros(c1 ^ c2) - 24);
                }
            }
            if (len1 == len2) {
                return -1;
            }
            char extra = len1 > len2 ? s1.charAt(minLen) : s2.charAt(minLen);
            if (extra <= 1 || extra > 0x7F) {
                return firstDiffBitFallback(s1, s2);
            }
            return (minLen << 3) + (Integer.numberOfLeadingZeros(extra) - 24);
        }

        private static int firstDiffBitFallback(String s1, String s2) {
            byte[] b1 = encodeEscapedUtf8(s1);
            byte[] b2 = encodeEscapedUtf8(s2);
            int maxLen = Math.max(b1.length, b2.length);
            for (int i = 0; i < maxLen; i++) {
                int x1 = i < b1.length ? (b1[i] & 0xFF) : 0;
                int x2 = i < b2.length ? (b2[i] & 0xFF) : 0;
                if (x1 != x2) {
                    return (i << 3) + (Integer.numberOfLeadingZeros(x1 ^ x2) - 24);
                }
            }
            return -1;
        }

        private static boolean isFastAscii(String s) {
            int len = s.length();
            for (int i = 0; i < len; i++) {
                char c = s.charAt(i);
                if (c <= 1 || c > 0x7F) {
                    return false;
                }
            }
            return true;
        }

        private static boolean isFastAsciiPrefix(String s, int endExclusive) {
            for (int i = 0; i < endExclusive; i++) {
                char c = s.charAt(i);
                if (c <= 1 || c > 0x7F) {
                    return false;
                }
            }
            return true;
        }

        private static long loadBE64Fallback(String s, int baseByte) {
            byte[] enc = encodeEscapedUtf8(s);
            long w = 0L;
            for (int i = 0; i < 8; i++) {
                int idx = baseByte + i;
                int b = idx < enc.length ? (enc[idx] & 0xFF) : 0;
                w = (w << 8) | b;
            }
            return w;
        }

        /**
         * Bijective, order-preserving, NUL-free escaped UTF-8 encoding for general Unicode strings
         * (escapes 0x00 -> 0x01 0x01, 0x01 -> 0x01 0x02, terminated by 0x00).
         */
        private static byte[] encodeEscapedUtf8(String s) {
            byte[] utf8 = s.getBytes(java.nio.charset.StandardCharsets.UTF_8);
            int extra = 0;
            for (byte b : utf8) {
                if (b == 0 || b == 1) {
                    extra++;
                }
            }
            byte[] out = new byte[utf8.length + extra + 1];
            int j = 0;
            for (byte b : utf8) {
                if (b == 0) {
                    out[j++] = 1;
                    out[j++] = 1;
                } else if (b == 1) {
                    out[j++] = 1;
                    out[j++] = 2;
                } else {
                    out[j++] = b;
                }
            }
            out[j] = 0;
            return out;
        }
    };
}

package io.github.maps.disk;

/**
 * Serializer/deserializer between Java objects and byte slices for on-disk map structures.
 *
 * <p>For ordered structures (such as B+-Trees and LSM-Trees), key codecs should preserve
 * natural ordering under unsigned lexicographic byte comparison ({@link java.util.Arrays#compareUnsigned}).
 * See {@link Codecs} for built-in order-preserving codecs.
 */
public interface Codec<T> {

    /**
     * Encodes {@code value} into a newly allocated byte array.
     */
    byte[] encode(T value);

    /**
     * Decodes a value from {@code bytes[offset .. offset + length - 1]}.
     */
    T decode(byte[] bytes, int offset, int length);

    /**
     * Convenience helper decoding an entire byte array.
     */
    default T decode(byte[] bytes) {
        return decode(bytes, 0, bytes.length);
    }

    /**
     * Returns the exact encoded length of {@code value} in bytes, or {@code -1} if unknown
     * without encoding.
     */
    default int encodedLength(T value) {
        return -1;
    }

    /**
     * Sentinel return value for {@link #tryEncodeInto(Object, byte[])} indicating that {@code value}
     * cannot be represented by a fixed dictionary (e.g., an unseen character in a trained HOPE
     * codebook), guaranteeing a lookup miss without touching storage.
     */
    int ENCODE_ABSENT = -2;

    /**
     * Encodes {@code value} directly into {@code dst} starting at {@code offset}, returning
     * the number of bytes written. Callers must ensure {@code dst} has enough remaining space.
     */
    default int encodeInto(T value, byte[] dst, int offset) {
        byte[] encoded = encode(value);
        System.arraycopy(encoded, 0, dst, offset, encoded.length);
        return encoded.length;
    }

    /**
     * Zero-allocation best-effort encode into {@code dst[0 .. dst.length - 1]}.
     *
     * @return encoded length {@code >= 0} if written into {@code dst}, {@code -1} if {@code dst}
     *         may be too small (caller should fall back to {@link #encode(Object)}), or
     *         {@link #ENCODE_ABSENT} if {@code value} is provably absent from a trained dictionary.
     */
    default int tryEncodeInto(T value, byte[] dst) {
        int len = encodedLength(value);
        if (len >= 0 && len <= dst.length) {
            return encodeInto(value, dst, 0);
        }
        return -1;
    }
}

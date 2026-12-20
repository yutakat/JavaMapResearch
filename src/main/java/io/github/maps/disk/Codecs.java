package io.github.maps.disk;

import io.github.maps.impl.hope.HopeEncoder;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.util.Arrays;
import java.util.Objects;

/**
 * Built-in {@link Codec} implementations for common key and value types.
 *
 * <p>Order-preserving integer codecs flip the sign bit before big-endian encoding
 * ({@code v ^ Integer.MIN_VALUE} / {@code v ^ Long.MIN_VALUE}), formally proven in
 * {@code formal/bptree/BPlusTree/Key.lean} ({@code encodeInt32_order_preserving}) to make
 * unsigned byte-lexicographic order identical to signed numeric order.
 */
public final class Codecs {

    private static final VarHandle INT_BE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.BIG_ENDIAN);
    private static final VarHandle LONG_BE =
            MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.BIG_ENDIAN);

    private Codecs() {
    }

    private static final Codec<Integer> INT_ORDER_PRESERVING = new Codec<>() {
        @Override
        public byte[] encode(Integer value) {
            Objects.requireNonNull(value, "value");
            byte[] out = new byte[4];
            INT_BE.set(out, 0, value ^ Integer.MIN_VALUE);
            return out;
        }

        @Override
        public Integer decode(byte[] bytes, int offset, int length) {
            if (length != 4) {
                throw new IllegalArgumentException("Expected 4 bytes for int, got " + length);
            }
            return ((int) INT_BE.get(bytes, offset)) ^ Integer.MIN_VALUE;
        }

        @Override
        public int encodedLength(Integer value) {
            Objects.requireNonNull(value, "value");
            return 4;
        }

        @Override
        public int encodeInto(Integer value, byte[] dst, int offset) {
            Objects.requireNonNull(value, "value");
            INT_BE.set(dst, offset, value ^ Integer.MIN_VALUE);
            return 4;
        }
    };

    private static final Codec<Long> LONG_ORDER_PRESERVING = new Codec<>() {
        @Override
        public byte[] encode(Long value) {
            Objects.requireNonNull(value, "value");
            byte[] out = new byte[8];
            LONG_BE.set(out, 0, value ^ Long.MIN_VALUE);
            return out;
        }

        @Override
        public Long decode(byte[] bytes, int offset, int length) {
            if (length != 8) {
                throw new IllegalArgumentException("Expected 8 bytes for long, got " + length);
            }
            return ((long) LONG_BE.get(bytes, offset)) ^ Long.MIN_VALUE;
        }

        @Override
        public int encodedLength(Long value) {
            Objects.requireNonNull(value, "value");
            return 8;
        }

        @Override
        public int encodeInto(Long value, byte[] dst, int offset) {
            Objects.requireNonNull(value, "value");
            LONG_BE.set(dst, offset, value ^ Long.MIN_VALUE);
            return 8;
        }
    };

    private static final Codec<Integer> INT32 = new Codec<>() {
        @Override
        public byte[] encode(Integer value) {
            Objects.requireNonNull(value, "value");
            byte[] out = new byte[4];
            INT_BE.set(out, 0, (int) value);
            return out;
        }

        @Override
        public Integer decode(byte[] bytes, int offset, int length) {
            if (length != 4) {
                throw new IllegalArgumentException("Expected 4 bytes for int, got " + length);
            }
            return (int) INT_BE.get(bytes, offset);
        }

        @Override
        public int encodedLength(Integer value) {
            Objects.requireNonNull(value, "value");
            return 4;
        }

        @Override
        public int encodeInto(Integer value, byte[] dst, int offset) {
            Objects.requireNonNull(value, "value");
            INT_BE.set(dst, offset, (int) value);
            return 4;
        }
    };

    private static final Codec<Long> INT64 = new Codec<>() {
        @Override
        public byte[] encode(Long value) {
            Objects.requireNonNull(value, "value");
            byte[] out = new byte[8];
            LONG_BE.set(out, 0, (long) value);
            return out;
        }

        @Override
        public Long decode(byte[] bytes, int offset, int length) {
            if (length != 8) {
                throw new IllegalArgumentException("Expected 8 bytes for long, got " + length);
            }
            return (long) LONG_BE.get(bytes, offset);
        }

        @Override
        public int encodedLength(Long value) {
            Objects.requireNonNull(value, "value");
            return 8;
        }

        @Override
        public int encodeInto(Long value, byte[] dst, int offset) {
            Objects.requireNonNull(value, "value");
            LONG_BE.set(dst, offset, (long) value);
            return 8;
        }
    };

    private static final Codec<String> UTF8_STRING = new Codec<>() {
        @Override
        public byte[] encode(String value) {
            Objects.requireNonNull(value, "value");
            return value.getBytes(StandardCharsets.UTF_8);
        }

        @Override
        public String decode(byte[] bytes, int offset, int length) {
            return new String(bytes, offset, length, StandardCharsets.UTF_8);
        }

        @Override
        public int tryEncodeInto(String value, byte[] dst) {
            Objects.requireNonNull(value, "value");
            int n = value.length();
            if (n > dst.length) {
                return -1;
            }
            for (int i = 0; i < n; i++) {
                char c = value.charAt(i);
                if (c >= 0x80) {
                    return -1; // non-ASCII fallback to full UTF-8 encode()
                }
                dst[i] = (byte) c;
            }
            return n;
        }
    };

    private static final Codec<byte[]> BYTE_ARRAY = new Codec<>() {
        @Override
        public byte[] encode(byte[] value) {
            Objects.requireNonNull(value, "value");
            return value;
        }

        @Override
        public byte[] decode(byte[] bytes, int offset, int length) {
            return Arrays.copyOfRange(bytes, offset, offset + length);
        }

        @Override
        public int encodedLength(byte[] value) {
            Objects.requireNonNull(value, "value");
            return value.length;
        }

        @Override
        public int encodeInto(byte[] value, byte[] dst, int offset) {
            Objects.requireNonNull(value, "value");
            System.arraycopy(value, 0, dst, offset, value.length);
            return value.length;
        }
    };

    /** Order-preserving signed 32-bit integer codec (safe for ordered keys). */
    public static Codec<Integer> intOrderPreserving() {
        return INT_ORDER_PRESERVING;
    }

    /** Order-preserving signed 64-bit integer codec (safe for ordered keys). */
    public static Codec<Long> longOrderPreserving() {
        return LONG_ORDER_PRESERVING;
    }

    /** Plain big-endian 32-bit integer codec (for values or unordered keys). */
    public static Codec<Integer> int32() {
        return INT32;
    }

    /** Plain big-endian 64-bit integer codec (for values or unordered keys). */
    public static Codec<Long> int64() {
        return INT64;
    }

    /** UTF-8 string codec (lexicographic unsigned byte order matches Unicode codepoint order). */
    public static Codec<String> utf8String() {
        return UTF8_STRING;
    }

    /** Raw byte array passthrough codec. */
    public static Codec<byte[]> byteArray() {
        return BYTE_ARRAY;
    }

    /** Order-preserving HOPE-compressed string codec wrapping a trained {@link HopeEncoder}. */
    public static HopeStringCodec hope(HopeEncoder encoder) {
        return new HopeStringCodec(encoder);
    }
}

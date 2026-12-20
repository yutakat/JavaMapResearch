package io.github.maps.disk;

import io.github.maps.impl.hope.HopeEncoder;

import java.io.IOException;
import java.io.UncheckedIOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Objects;

/**
 * Order-preserving {@link Codec}{@code <String>} backed by {@link HopeEncoder}
 * (HOPE — Zhang et al., SIGMOD 2020; formally verified in {@code formal/hope/}).
 *
 * <p>Plugs directly into ANY {@link DiskMap} ({@code BPLUS_TREE}, {@code ROART},
 * {@code HYBRID_ART}) to compress keys on disk while preserving exact unsigned
 * lexicographic ordering for point lookups, sorted iteration, and range scans.
 *
 * <p>Uses {@link #tryEncodeInto(String, byte[])} for zero-allocation hot-path encoding and
 * instant {@link Codec#ENCODE_ABSENT} rejection when a query string contains a byte outside
 * the trained dictionary.
 */
public final class HopeStringCodec implements Codec<String> {

    private final HopeEncoder encoder;
    private final byte[] decodeScratch;

    public HopeStringCodec(HopeEncoder encoder) {
        this.encoder = Objects.requireNonNull(encoder, "encoder");
        this.decodeScratch = new byte[1024];
    }

    /** Trains a HOPE string codec from a sample of keys (exact alphabet coverage of sample). */
    public static HopeStringCodec train(String[] keys, int count, HopeEncoder.Mode mode) {
        return new HopeStringCodec(HopeEncoder.train(keys, count, mode, false));
    }

    /**
     * Trains a HOPE string codec from a sample of keys.
     *
     * @param universalAscii if {@code true}, reserves codewords for all ASCII bytes {@code 2..127}
     *                       so mutable on-disk maps can insert unseen ASCII characters later.
     */
    public static HopeStringCodec train(
            String[] keys, int count, HopeEncoder.Mode mode, boolean universalAscii) {
        return new HopeStringCodec(HopeEncoder.train(keys, count, mode, universalAscii));
    }

    public HopeEncoder encoder() {
        return encoder;
    }

    public HopeEncoder.Mode mode() {
        return encoder.mode();
    }

    @Override
    public byte[] encode(String value) {
        Objects.requireNonNull(value, "value");
        return encoder.encodeToNewArray(value);
    }

    @Override
    public int tryEncodeInto(String value, byte[] dst) {
        Objects.requireNonNull(value, "value");
        // Worst-case HOPE expansion is at most 20 bits/char (~2.5 bytes/char); ensure buffer safety
        if (value.length() * 3 + 16 > dst.length) {
            return -1;
        }
        int len = encoder.encode(value, dst);
        return (len < 0) ? ENCODE_ABSENT : len;
    }

    @Override
    public String decode(byte[] bytes, int offset, int length) {
        return encoder.decode(bytes, offset, length, decodeScratch);
    }

    /** Serializes the underlying HOPE dictionary to bytes for on-disk persistence. */
    public byte[] toBytes() {
        return encoder.toBytes();
    }

    /** Deserializes a {@link HopeStringCodec} previously serialized via {@link #toBytes()}. */
    public static HopeStringCodec fromBytes(byte[] bytes) {
        return new HopeStringCodec(HopeEncoder.fromBytes(bytes));
    }

    /** Saves the HOPE dictionary to a sidecar file so a disk map can be reopened across restarts. */
    public void saveTo(Path dictFile) {
        try {
            Files.write(dictFile, toBytes());
        } catch (IOException e) {
            throw new UncheckedIOException("Failed to save HOPE dictionary to " + dictFile, e);
        }
    }

    /** Loads a previously saved HOPE dictionary from {@code dictFile}. */
    public static HopeStringCodec loadFrom(Path dictFile) {
        try {
            return fromBytes(Files.readAllBytes(dictFile));
        } catch (IOException e) {
            throw new UncheckedIOException("Failed to load HOPE dictionary from " + dictFile, e);
        }
    }
}

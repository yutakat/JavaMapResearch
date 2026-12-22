package io.github.maps.impl.lsm;

import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.IOException;

/**
 * Per-SSTable membership &amp; range filter abstraction implemented by both
 * {@link LsmBloomFilter} (point-only) and {@link LsmSurfFilter} (point + half-open range).
 */
interface LsmFilter {

    /** Returns {@code false} only when {@code key[off .. off + len)} is provably absent. */
    boolean mightContain(byte[] key, int off, int len);

    /**
     * Returns {@code false} only when no key in the SSTable lies in the half-open interval
     * {@code [fromInclusive, toExclusive)} (where {@code null} means unbounded on that side).
     */
    boolean mightContainRange(byte[] fromInclusive, byte[] toExclusive);

    int serializedSizeBytes();

    void writeWithTag(DataOutputStream out) throws IOException;

    static LsmFilter readWithTag(DataInputStream in) throws IOException {
        int tag = in.readUnsignedByte();
        if (tag == 0) {
            return LsmBloomFilter.readFrom(in);
        }
        return LsmSurfFilter.readFrom(in, tag);
    }
}

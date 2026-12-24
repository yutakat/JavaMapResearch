package io.github.maps.impl.art;

import jdk.incubator.vector.ByteVector;
import jdk.incubator.vector.VectorSpecies;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;

/**
 * 256-bit AVX2 SIMD ({@code ByteVector.SPECIES_256}: {@code vmovdqu ymm} + {@code vpcmpeqb ymm} +
 * {@code vpmovmskb}) lookup helpers for {@link WideArenaArtMap}'s {@code Node32} and 2×256-bit
 * {@code Node64V}.
 *
 * <p>Isolated in its own class so {@link WideArenaArtMap} has zero hard {@code jdk.incubator.vector}
 * class-load dependency when running without {@code --add-modules jdk.incubator.vector}.
 */
public final class VectorWideNodeHelper {

    private static final VectorSpecies<Byte> SPECIES_128 = ByteVector.SPECIES_128;
    private static final VectorSpecies<Byte> SPECIES_256 = ByteVector.SPECIES_256;
    private static final boolean FORCE_YMM_256 = Boolean.getBoolean("wideart.force256");
    private static final VarHandle INT_LE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);

    private VectorWideNodeHelper() {
    }

    /**
     * Exact 32-lane unsigned-byte match against {@code slab[base .. base + 31]}.
     * Uses {@code 2×SPECIES_128} by default (both loads hit the same 64 B cache line in parallel
     * without activating 256-bit YMM / {@code vzeroupper} on Coffee Lake, saving 12–20 ns/op over
     * {@code SPECIES_256}). Unused lanes hold key {@code 0} and child {@code 0}, proved sound
     * (including {@code b == 0}) in {@code Art.WideNodes.simdLookup_eq_validLookup}.
     */
    public static int findChildNode32(byte[] slab, int base, int b) {
        byte target = (byte) b;
        if (FORCE_YMM_256) {
            long mask = ByteVector.fromArray(SPECIES_256, slab, base).eq(target).toLong();
            return mask != 0L
                    ? (int) INT_LE.get(slab, base + 32 + (Long.numberOfTrailingZeros(mask) << 2))
                    : 0;
        }
        long m0 = ByteVector.fromArray(SPECIES_128, slab, base).eq(target).toLong();
        long m1 = ByteVector.fromArray(SPECIES_128, slab, base + 16).eq(target).toLong();
        long mask = m0 | (m1 << 16);
        return mask != 0L
                ? (int) INT_LE.get(slab, base + 32 + (Long.numberOfTrailingZeros(mask) << 2))
                : 0;
    }

    /**
     * Branchless 64-lane unsigned-byte match against {@code slab[base .. base + 63]} combining
     * {@code 4×SPECIES_128} (or {@code 2×SPECIES_256} when {@code -Dwideart.force256=true}) into
     * a single 64-bit bitmask.
     */
    public static int findChildNode64(byte[] slab, int base, int b) {
        byte target = (byte) b;
        if (FORCE_YMM_256) {
            long m0 = ByteVector.fromArray(SPECIES_256, slab, base).eq(target).toLong();
            long m1 = ByteVector.fromArray(SPECIES_256, slab, base + 32).eq(target).toLong();
            long mask = m0 | (m1 << 32);
            return mask != 0L
                    ? (int) INT_LE.get(slab, base + 64 + (Long.numberOfTrailingZeros(mask) << 2))
                    : 0;
        }
        long m0 = ByteVector.fromArray(SPECIES_128, slab, base).eq(target).toLong();
        long m1 = ByteVector.fromArray(SPECIES_128, slab, base + 16).eq(target).toLong();
        long m2 = ByteVector.fromArray(SPECIES_128, slab, base + 32).eq(target).toLong();
        long m3 = ByteVector.fromArray(SPECIES_128, slab, base + 48).eq(target).toLong();
        long mask = m0 | (m1 << 16) | (m2 << 32) | (m3 << 48);
        return mask != 0L
                ? (int) INT_LE.get(slab, base + 64 + (Long.numberOfTrailingZeros(mask) << 2))
                : 0;
    }
}

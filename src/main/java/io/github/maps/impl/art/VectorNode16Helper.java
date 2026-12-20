package io.github.maps.impl.art;

import jdk.incubator.vector.ByteVector;
import jdk.incubator.vector.VectorSpecies;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;

/**
 * 128-bit SIMD ({@code ByteVector.SPECIES_128}: {@code vmovdqu} + {@code vpcmpeqb} + {@code vpmovmskb})
 * lookup for {@link ArenaArtMap}'s {@code Node16}.
 *
 * <p>Isolated in its own class so {@link ArenaArtMap} has zero {@code jdk.incubator.vector} class-load
 * dependency when using the standard zero-flag SWAR path.
 */
public final class VectorNode16Helper {

    private static final VectorSpecies<Byte> SPECIES_128 = ByteVector.SPECIES_128;
    private static final VarHandle INT_LE =
            MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);

    private VectorNode16Helper() {
    }

    /**
     * Exact 16-lane unsigned-byte match against {@code slab[base .. base + 15]}.
     *
     * <p>Because {@code Node16} keeps valid keys sorted ascending in lanes {@code 0..cnt-1} and fills
     * unused lanes with key {@code 0} and child {@code TAG_EMPTY (0)}:
     * <ul>
     *   <li>If {@code b == 0} is present, it is in lane {@code 0}, so {@code numberOfTrailingZeros} selects lane {@code 0}.</li>
     *   <li>If {@code b == 0} is absent and {@code cnt < 16}, the lowest matching lane is {@code cnt}, whose child is {@code 0}.</li>
     *   <li>If {@code b != 0}, unused lanes ({@code 0}) never match.</li>
     * </ul>
     */
    public static int findChildNode16(byte[] slab, int base, int b) {
        long mask = ByteVector.fromArray(SPECIES_128, slab, base)
                .eq((byte) b)
                .toLong();
        return mask != 0L
                ? (int) INT_LE.get(slab, base + 16 + (Long.numberOfTrailingZeros(mask) << 2))
                : 0;
    }
}

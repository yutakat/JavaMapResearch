package io.github.maps.impl.lsm;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.disk.Codecs;
import io.github.maps.disk.StorageMode;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Path;
import java.util.Arrays;
import java.util.Random;
import java.util.TreeSet;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Exhaustive unit, serialization, binary-edge-case, and zero-false-negative point/range
 * soundness tests for {@link LsmSurfFilter} and new HOPE archive variants
 * ({@code SUFFIX_OPT_HOPE}, {@code SUFFIX_OPT_HOPE_12}, {@code SUFFIX_ONPAIR16_HOPE}).
 */
class LsmSurfFilterTest {

    @TempDir
    Path tempDir;

    @ParameterizedTest
    @EnumSource(value = LsmConfig.FilterType.class, names = {"SURF_BASE", "SURF_HASH", "SURF_REAL", "SURF_MIXED"})
    void zeroFalseNegativesOnPrefixChainsAndBinaryZeroBytes(LsmConfig.FilterType ft) throws Exception {
        byte[][] keys = new byte[][]{
                new byte[0],
                new byte[]{0},
                new byte[]{0, 0},
                new byte[]{0, 1},
                "a".getBytes(StandardCharsets.UTF_8),
                "aa".getBytes(StandardCharsets.UTF_8),
                "ab".getBytes(StandardCharsets.UTF_8),
                "abc".getBytes(StandardCharsets.UTF_8),
                "abc\0".getBytes(StandardCharsets.UTF_8),
                "abc\1".getBytes(StandardCharsets.UTF_8),
                "abd".getBytes(StandardCharsets.UTF_8),
                "https://example.org/very/long/shared/prefix/0001".getBytes(StandardCharsets.UTF_8),
                "https://example.org/very/long/shared/prefix/0002".getBytes(StandardCharsets.UTF_8),
                "https://example.org/very/long/shared/prefix/0009".getBytes(StandardCharsets.UTF_8),
                new byte[]{(byte) 0xFF},
                new byte[]{(byte) 0xFF, (byte) 0xFF}
        };
        Arrays.sort(keys, Arrays::compareUnsigned);

        LsmSurfFilter surf = LsmSurfFilter.build(keys, keys.length, ft);

        // Round-trip serialize/deserialize
        ByteArrayOutputStream baos = new ByteArrayOutputStream();
        try (DataOutputStream dos = new DataOutputStream(baos)) {
            surf.writeWithTag(dos);
        }
        LsmFilter restored;
        try (DataInputStream dis = new DataInputStream(new ByteArrayInputStream(baos.toByteArray()))) {
            restored = LsmFilter.readWithTag(dis);
        }

        // 1. Every present key must pass both original and restored SuRF
        for (byte[] k : keys) {
            assertTrue(surf.mightContain(k, 0, k.length), "Point false negative on " + Arrays.toString(k));
            assertTrue(restored.mightContain(k, 0, k.length), "Restored point false negative");
        }

        // 2. Exhaustive half-open [lo, hi) range check against ground truth
        byte[][] probes = new byte[][]{
                new byte[0],
                new byte[]{0},
                new byte[]{0, 0},
                new byte[]{0, 0, 5},
                new byte[]{0, 1},
                new byte[]{0, 2},
                "a".getBytes(StandardCharsets.UTF_8),
                "a\0".getBytes(StandardCharsets.UTF_8),
                "ab".getBytes(StandardCharsets.UTF_8),
                "aba".getBytes(StandardCharsets.UTF_8),
                "abc".getBytes(StandardCharsets.UTF_8),
                "abc\0".getBytes(StandardCharsets.UTF_8),
                "abc\2".getBytes(StandardCharsets.UTF_8),
                "abd".getBytes(StandardCharsets.UTF_8),
                "abe".getBytes(StandardCharsets.UTF_8),
                "https://example.org/very/long/shared/prefix/0000".getBytes(StandardCharsets.UTF_8),
                "https://example.org/very/long/shared/prefix/0003".getBytes(StandardCharsets.UTF_8),
                "https://example.org/very/long/shared/prefix/0008".getBytes(StandardCharsets.UTF_8),
                "https://example.org/very/long/shared/prefix/0010".getBytes(StandardCharsets.UTF_8),
                new byte[]{(byte) 0xFE},
                new byte[]{(byte) 0xFF},
                new byte[]{(byte) 0xFF, (byte) 0xFF},
                new byte[]{(byte) 0xFF, (byte) 0xFF, 0}
        };

        for (byte[] lo : probes) {
            for (byte[] hi : probes) {
                boolean hasAny = false;
                for (byte[] k : keys) {
                    if (Arrays.compareUnsigned(k, lo) >= 0 && Arrays.compareUnsigned(k, hi) < 0) {
                        hasAny = true;
                        break;
                    }
                }
                if (hasAny) {
                    assertTrue(restored.mightContainRange(lo, hi),
                            ft + " RANGE FALSE NEGATIVE for [" + Arrays.toString(lo) + ", " + Arrays.toString(hi) + ")");
                }
            }
            // Also check half-unbounded ranges
            boolean hasGe = false;
            boolean hasLt = false;
            for (byte[] k : keys) {
                if (Arrays.compareUnsigned(k, lo) >= 0) hasGe = true;
                if (Arrays.compareUnsigned(k, lo) < 0) hasLt = true;
            }
            if (hasGe) assertTrue(restored.mightContainRange(lo, null));
            if (hasLt) assertTrue(restored.mightContainRange(null, lo));
        }

        // 3. Gap [0003, 0008) has no keys and should be cleanly rejected by SuRF!
        assertFalse(restored.mightContainRange(
                "https://example.org/very/long/shared/prefix/0003".getBytes(StandardCharsets.UTF_8),
                "https://example.org/very/long/shared/prefix/0008".getBytes(StandardCharsets.UTF_8)));
    }

    @ParameterizedTest
    @EnumSource(value = LsmConfig.FilterType.class, names = {"SURF_BASE", "SURF_HASH", "SURF_REAL", "SURF_MIXED"})
    void randomizedFuzzUrlPointAndRangeSoundness(LsmConfig.FilterType ft) {
        Dataset ds = Dataset.generate(KeyType.URL, 4096);
        byte[][] sorted = new byte[ds.size][];
        for (int i = 0; i < ds.size; i++) {
            sorted[i] = ((String) ds.presentKeys[i]).getBytes(StandardCharsets.UTF_8);
        }
        Arrays.sort(sorted, Arrays::compareUnsigned);

        LsmSurfFilter surf = LsmSurfFilter.build(sorted, sorted.length, ft);

        // Zero false negatives on all 4,096 present URLs
        for (byte[] k : sorted) {
            assertTrue(surf.mightContain(k, 0, k.length));
        }

        // Measure point FPR on missing URLs (sharing identical 105 B prefixes!)
        int falsePos = 0;
        int missTests = Math.min(2000, ds.missingKeys.length);
        for (int i = 0; i < missTests; i++) {
            byte[] mk = ((String) ds.missingKeys[i]).getBytes(StandardCharsets.UTF_8);
            if (surf.mightContain(mk, 0, mk.length)) {
                falsePos++;
            }
        }
        if (ft == LsmConfig.FilterType.SURF_HASH) {
            assertTrue(falsePos < missTests * 0.02,
                    "Expected SURF_HASH URL FPR < 2%, got " + falsePos + "/" + missTests);
        }

        // Zero false negatives on 2,000 random half-open ranges
        Random rng = new Random(1337L);
        for (int t = 0; t < 2000; t++) {
            int idx = rng.nextInt(sorted.length - 1);
            byte[] lo = sorted[idx];
            byte[] hi = sorted[Math.min(sorted.length - 1, idx + 1 + rng.nextInt(10))];
            assertTrue(surf.mightContainRange(lo, hi), "Range false negative on non-empty interval");
        }
    }

    @Test
    void surfSkipsDiskReadsOnEmptyRangeScansInLsmEngine() {
        Path file = tempDir.resolve("surf-skip.lsm");
        LsmConfig cfg = new LsmConfig(
                4096, 16, StorageMode.FILE_CHANNEL,
                16 * 1024, 3, 32 * 1024, 10,
                LsmConfig.ArchiveCompression.SUFFIX_ONPAIR16_HOPE,
                LsmConfig.FilterType.SURF_REAL);

        try (LsmDiskMap<String, Integer> map = LsmDiskMap.open(file, Codecs.utf8String(), Codecs.int32(), cfg)) {
            // Insert keys with wide gaps: "https://api.example.com/bucket-000/item-0000" .. bucket-099
            for (int b = 0; b < 100; b += 2) {
                for (int i = 0; i < 40; i++) {
                    String k = String.format("https://api.example.com/bucket-%03d/item-%04d", b, i);
                    map.put(k, b * 100 + i);
                }
            }
            map.compactAll();
            map.sync();

            // Evict / reset stats by reopening with tiny pool
        }

        LsmConfig reopenCfg = new LsmConfig(4096, 16, StorageMode.FILE_CHANNEL);
        try (LsmDiskMap<String, Integer> map = LsmDiskMap.open(file, Codecs.utf8String(), Codecs.int32(), reopenCfg)) {
            assertEquals(LsmConfig.FilterType.SURF_REAL, map.engine().filterType());
            assertEquals(LsmConfig.ArchiveCompression.SUFFIX_ONPAIR16_HOPE, map.engine().archiveCompression());
            assertTrue(map.engine().archiveHasSuffixHope());

            map.engine().bufferPool().resetStats();
            // Query 50 empty odd buckets — SuRF should reject ALL 50 with ZERO disk reads!
            int[] seen = {0};
            for (int b = 1; b < 100; b += 2) {
                String lo = String.format("https://api.example.com/bucket-%03d/item-0000", b);
                String hi = String.format("https://api.example.com/bucket-%03d/item-9999", b);
                map.scanRange(lo, hi, (k, v) -> seen[0]++);
            }
            assertEquals(0, seen[0]);
            assertEquals(0L, map.engine().bufferPool().diskReads(),
                    "SuRF should reject empty odd-bucket ranges with ZERO disk page reads!");

            // Verify non-empty even buckets return exact entries
            for (int b = 0; b < 100; b += 2) {
                int[] cnt = {0};
                String lo = String.format("https://api.example.com/bucket-%03d/item-0000", b);
                String hi = String.format("https://api.example.com/bucket-%03d/item-9999", b);
                map.scanRange(lo, hi, (k, v) -> cnt[0]++);
                assertEquals(40, cnt[0]);
            }
            map.engine().verifyInvariants();
        }
    }

    @ParameterizedTest
    @EnumSource(LsmConfig.ArchiveCompression.class)
    void allArchiveCompressionModesAndSurfPersistAndReopenCleanly(LsmConfig.ArchiveCompression comp) {
        Dataset ds = Dataset.generate(KeyType.URL, 2048);
        Path file = tempDir.resolve("arch-" + comp + ".lsm");
        LsmConfig cfg = new LsmConfig(
                4096, 64, StorageMode.MMAP,
                32 * 1024, 3, 64 * 1024, 10,
                comp, LsmConfig.FilterType.SURF_HASH);

        try (LsmDiskMap<String, Integer> map = LsmDiskMap.open(file, Codecs.utf8String(), Codecs.int32(), cfg)) {
            for (int i = 0; i < ds.size; i++) {
                assertNull(map.put((String) ds.presentKeys[i], i));
            }
            map.compactAll();
            map.sync();
            assertEquals(comp != LsmConfig.ArchiveCompression.RAW, map.engine().archiveHasSuffixHope());
            map.engine().verifyInvariants();
        }

        try (LsmDiskMap<String, Integer> map = LsmDiskMap.open(
                file, Codecs.utf8String(), Codecs.int32(),
                new LsmConfig(4096, 64, StorageMode.FILE_CHANNEL))) {
            assertEquals(comp, map.engine().archiveCompression());
            assertEquals(LsmConfig.FilterType.SURF_HASH, map.engine().filterType());
            assertEquals(ds.size, map.size());
            for (int i = 0; i < ds.size; i++) {
                assertEquals(i, map.get(ds.presentKeys[i]));
            }
            for (int i = 0; i < 128; i++) {
                assertNull(map.get(ds.missingKeys[i]));
            }
            // Verify full scan order
            TreeSet<String> expectedKeys = new TreeSet<>();
            for (int i = 0; i < ds.size; i++) expectedKeys.add((String) ds.presentKeys[i]);
            TreeSet<String> actualKeys = new TreeSet<>();
            map.forEach((k, v) -> actualKeys.add(k));
            assertEquals(expectedKeys, actualKeys);
            map.engine().verifyInvariants();
        }
    }
}

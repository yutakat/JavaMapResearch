package io.github.maps.impl.lsm;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.disk.Codecs;
import io.github.maps.disk.DiskMap;
import io.github.maps.disk.DiskMapVariant;
import io.github.maps.disk.StorageMode;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;

import java.io.RandomAccessFile;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Comprehensive unit, persistence, compaction, suffix-HOPE archive, and randomized fuzz
 * tests for the Leveled On-Disk LSM-Tree ({@link LsmDiskMap} / {@link LsmEngine}).
 */
class LsmDiskMapTest {

    @TempDir
    Path tempDir;

    @Test
    void emptyMapContractAndNullRejection() {
        Path file = tempDir.resolve("empty.lsm");
        try (LsmDiskMap<String, Integer> map = LsmDiskMap.open(file, Codecs.utf8String(), Codecs.int32())) {
            assertTrue(map.isEmpty());
            assertEquals(0, map.size());
            assertNull(map.get("missing"));
            assertFalse(map.containsKey("missing"));
            assertNull(map.remove("missing"));
            assertNull(map.get(null));
            assertFalse(map.containsKey(null));
            assertNull(map.remove(null));
            assertThrows(NullPointerException.class, () -> map.put(null, 1));
            assertThrows(NullPointerException.class, () -> map.put("a", null));
            map.engine().verifyInvariants();
        }
    }

    @ParameterizedTest
    @EnumSource(StorageMode.class)
    void putGetOverwriteRemoveAcrossStorageModes(StorageMode mode) {
        Path file = tempDir.resolve("basic-" + mode + ".lsm");
        LsmConfig cfg = new LsmConfig(
                4096, 64, mode, 8192, 3, 24576, 10, LsmConfig.ArchiveCompression.SUFFIX_HOPE_ALM);
        try (LsmDiskMap<String, Integer> map = LsmDiskMap.open(file, Codecs.utf8String(), Codecs.int32(), cfg)) {
            for (int i = 0; i < 600; i++) {
                assertNull(map.put(String.format("key-%05d", i), i));
            }
            assertEquals(600, map.size());
            for (int i = 0; i < 600; i++) {
                assertEquals(i, map.get(String.format("key-%05d", i)));
            }
            for (int i = 0; i < 600; i += 2) {
                assertEquals(i, map.put(String.format("key-%05d", i), i * 10));
            }
            for (int i = 0; i < 600; i += 3) {
                Integer expected = (i % 2 == 0) ? i * 10 : i;
                assertEquals(expected, map.remove(String.format("key-%05d", i)));
                assertNull(map.get(String.format("key-%05d", i)));
            }
            assertEquals(400, map.size());
            map.engine().verifyInvariants();
            map.compactAll();
            assertEquals(400, map.size());
            assertTrue(map.engine().hasArchive());
            assertTrue(map.engine().archiveHasSuffixHope());
            map.engine().verifyInvariants();
            for (int i = 0; i < 600; i++) {
                String k = String.format("key-%05d", i);
                if (i % 3 == 0) {
                    assertNull(map.get(k));
                } else {
                    assertEquals((i % 2 == 0) ? i * 10 : i, map.get(k));
                }
            }
        }
    }

    @Test
    void allKeyTypesTriggerCompactionAndFallbackCleanly() {
        for (KeyType kt : KeyType.values()) {
            Path file = tempDir.resolve("kt-" + kt + ".lsm");
            LsmConfig cfg = new LsmConfig(
                    4096, 64, StorageMode.FILE_CHANNEL,
                    12 * 1024, 3, 24 * 1024, 10, LsmConfig.ArchiveCompression.SUFFIX_HOPE_ALM);
            Dataset ds = Dataset.generate(kt, 1500);
            if (kt == KeyType.INTEGER) {
                try (LsmDiskMap<Integer, Integer> map = LsmDiskMap.open(file, Codecs.int32(), Codecs.int32(), cfg)) {
                    TreeMap<Integer, Integer> ref = new TreeMap<>();
                    for (int i = 0; i < ds.size; i++) {
                        Integer k = (Integer) ds.presentKeys[i];
                        assertEquals(ref.put(k, i), map.put(k, i));
                    }
                    map.compactAll();
                    assertEquals(ref.size(), map.size());
                    // Signed-order INT32 bytes include 0x00/0x80 so archive falls back to RAW cleanly
                    assertFalse(map.engine().archiveHasSuffixHope());
                    for (Map.Entry<Integer, Integer> e : ref.entrySet()) {
                        assertEquals(e.getValue(), map.get(e.getKey()));
                    }
                    for (int i = 0; i < 64; i++) {
                        assertNull(map.get(ds.missingKeys[i]));
                    }
                    map.engine().verifyInvariants();
                }
            } else {
                try (LsmDiskMap<String, Integer> map = LsmDiskMap.open(file, Codecs.utf8String(), Codecs.int32(), cfg)) {
                    TreeMap<String, Integer> ref = new TreeMap<>();
                    for (int i = 0; i < ds.size; i++) {
                        String k = (String) ds.presentKeys[i];
                        assertEquals(ref.put(k, i), map.put(k, i));
                    }
                    map.compactAll();
                    assertEquals(ref.size(), map.size());
                    assertTrue(map.engine().archiveHasSuffixHope(), "Expected suffix-HOPE archive for " + kt);
                    for (Map.Entry<String, Integer> e : ref.entrySet()) {
                        assertEquals(e.getValue(), map.get(e.getKey()));
                    }
                    for (int i = 0; i < 64; i++) {
                        assertNull(map.get(ds.missingKeys[i]));
                    }
                    map.engine().verifyInvariants();
                }
            }
        }
    }

    @Test
    void tombstoneShadowingAcrossAllFourTiersAndReclamationAtArchive() {
        Path file = tempDir.resolve("tombstones.lsm");
        LsmConfig cfg = new LsmConfig(
                4096, 64, StorageMode.FILE_CHANNEL,
                8192, 2, 16384, 10, LsmConfig.ArchiveCompression.SUFFIX_HOPE_ALM);

        try (LsmDiskMap<String, Integer> map = LsmDiskMap.open(file, Codecs.utf8String(), Codecs.int32(), cfg)) {
            // 1. Seed 500 URLs into L_max archive
            for (int i = 0; i < 500; i++) {
                map.put(String.format("https://example.org/docs/item-%04d", i), i);
            }
            map.compactAll();
            assertTrue(map.engine().hasArchive());
            assertEquals(0, map.engine().l0RunCount());
            assertFalse(map.engine().hasL1());

            // 2. Delete keys 0..99 and flush twice so tombstones compact into L1 while L_max still holds them
            for (int i = 0; i < 50; i++) {
                assertEquals(i, map.remove(String.format("https://example.org/docs/item-%04d", i)));
            }
            map.engine().flushMemTable();
            for (int i = 50; i < 100; i++) {
                assertEquals(i, map.remove(String.format("https://example.org/docs/item-%04d", i)));
            }
            map.engine().flushMemTable(); // triggers L0 -> L1 compaction; tombstones MUST be retained in L1

            assertTrue(map.engine().hasL1());
            assertTrue(map.engine().hasArchive());
            assertEquals(400, map.size());
            for (int i = 0; i < 100; i++) {
                String k = String.format("https://example.org/docs/item-%04d", i);
                assertNull(map.get(k), "Tombstone in L1 must shadow L_max for " + k);
                assertFalse(map.containsKey(k));
            }

            // 3. Re-insert 0..24 into L0, and 25..49 into MemTable
            for (int i = 0; i < 25; i++) {
                assertNull(map.put(String.format("https://example.org/docs/item-%04d", i), 10_000 + i));
            }
            map.engine().flushMemTable();
            for (int i = 25; i < 50; i++) {
                assertNull(map.put(String.format("https://example.org/docs/item-%04d", i), 20_000 + i));
            }
            assertEquals(450, map.size());
            map.engine().verifyInvariants();

            // Verify merged range scan sees exact shadowed state across MemTable + L0 + L1 + L_max
            List<String> scannedKeys = new ArrayList<>();
            map.scanRange("https://example.org/docs/item-0000", "https://example.org/docs/item-0120", (k, v) -> {
                scannedKeys.add(k);
                int idx = Integer.parseInt(k.substring(k.length() - 4));
                if (idx < 25) assertEquals(10_000 + idx, v);
                else if (idx < 50) assertEquals(20_000 + idx, v);
                else if (idx >= 100) assertEquals(idx, v);
                else fail("Tombstoned key leaked into scanRange: " + k);
            });
            assertEquals(70, scannedKeys.size()); // 0..49 + 100..119

            // 4. Compact all into L_max and verify tombstones are dropped completely
            map.compactAll();
            assertEquals(450, map.size());
            assertEquals(0, map.engine().freePageCount());
            map.engine().verifyInvariants();
        }
    }

    @Test
    void emptyByteArrayValuesDistinctFromTombstones() {
        Path file = tempDir.resolve("empty-vals.lsm");
        try (LsmDiskMap<String, byte[]> map = LsmDiskMap.open(file, Codecs.utf8String(), Codecs.byteArray())) {
            assertNull(map.put("k1", new byte[0]));
            assertNull(map.put("k2", new byte[]{1, 2, 3}));
            assertArrayEquals(new byte[0], map.get("k1"));
            assertTrue(map.containsKey("k1"));
            map.flush();
            assertArrayEquals(new byte[0], map.get("k1"));
            assertTrue(map.containsKey("k1"));
            map.compactAll();
            assertArrayEquals(new byte[0], map.get("k1"));
            assertTrue(map.containsKey("k1"));
            assertArrayEquals(new byte[0], map.remove("k1"));
            assertNull(map.get("k1"));
            assertFalse(map.containsKey("k1"));
            map.engine().verifyInvariants();
        }
    }

    @Test
    void persistenceAndCrossModeReopenWithSuffixHopeArchive() {
        Path file = tempDir.resolve("persist.lsm");
        Dataset ds = Dataset.generate(KeyType.URL, 2000);
        TreeMap<String, Integer> expected = new TreeMap<>();

        LsmConfig fcCfg = new LsmConfig(
                4096, 64, StorageMode.FILE_CHANNEL,
                16 * 1024, 3, 32 * 1024, 10, LsmConfig.ArchiveCompression.SUFFIX_HOPE_ALM);

        try (LsmDiskMap<String, Integer> map = LsmDiskMap.open(file, Codecs.utf8String(), Codecs.int32(), fcCfg)) {
            for (int i = 0; i < ds.size; i++) {
                String u = (String) ds.presentKeys[i];
                map.put(u, i);
                expected.put(u, i);
            }
            map.compactAll();
            // Add fresh writes & deletes into L0 so manifest persists both L0 and L_max
            for (int i = 0; i < 40; i++) {
                String u = (String) ds.presentKeys[i];
                map.put(u, i + 9999);
                expected.put(u, i + 9999);
            }
            for (int i = 40; i < 60; i++) {
                String u = (String) ds.presentKeys[i];
                map.remove(u);
                expected.remove(u);
            }
            map.sync();
            assertTrue(map.engine().archiveHasSuffixHope());
            map.engine().verifyInvariants();
        }

        // Reopen in MMAP mode and verify exact contents + suffix-HOPE archive restored
        LsmConfig mmapCfg = new LsmConfig(4096, 64, StorageMode.MMAP);
        try (LsmDiskMap<String, Integer> map = LsmDiskMap.open(file, Codecs.utf8String(), Codecs.int32(), mmapCfg)) {
            assertEquals(expected.size(), map.size());
            assertTrue(map.engine().hasArchive());
            assertTrue(map.engine().archiveHasSuffixHope());
            for (Map.Entry<String, Integer> e : expected.entrySet()) {
                assertEquals(e.getValue(), map.get(e.getKey()));
            }
            List<String> keys = new ArrayList<>();
            map.forEach((k, v) -> {
                assertEquals(expected.get(k), v);
                keys.add(k);
            });
            assertEquals(new ArrayList<>(expected.keySet()), keys);
            map.engine().verifyInvariants();
        }
    }

    @Test
    void manifestCorruptionDetectedByCrc32() throws Exception {
        Path file = tempDir.resolve("corrupt.lsm");
        try (LsmDiskMap<String, Integer> map = LsmDiskMap.open(file, Codecs.utf8String(), Codecs.int32())) {
            map.put("hello", 42);
            map.sync();
        }
        try (RandomAccessFile raf = new RandomAccessFile(file.toFile(), "rw")) {
            raf.seek(32); // corrupt liveEntryCount inside CRC-covered header
            raf.writeByte(raf.readByte() ^ 0xFF);
        }
        assertThrows(IllegalStateException.class,
                () -> LsmDiskMap.open(file, Codecs.utf8String(), Codecs.int32()));
    }

    @Test
    void entrySetIteratorRemoveAndSetValue() {
        Path file = tempDir.resolve("iter.lsm");
        LsmConfig cfg = new LsmConfig(
                4096, 64, StorageMode.IN_MEMORY,
                4096, 2, 8192, 10, LsmConfig.ArchiveCompression.SUFFIX_HOPE_SC);
        try (LsmDiskMap<String, Integer> map = LsmDiskMap.open(file, Codecs.utf8String(), Codecs.int32(), cfg)) {
            for (int i = 0; i < 200; i++) {
                map.put(String.format("k-%04d", i), i);
            }
            map.compactAll();
            for (int i = 150; i < 220; i++) {
                map.put(String.format("k-%04d", i), i * 2);
            }

            Iterator<Map.Entry<String, Integer>> it = map.entrySet().iterator();
            int seen = 0;
            while (it.hasNext()) {
                Map.Entry<String, Integer> e = it.next();
                int idx = Integer.parseInt(e.getKey().substring(2));
                if (idx % 2 == 0) {
                    it.remove();
                } else {
                    e.setValue(idx + 5000);
                }
                seen++;
            }
            assertEquals(220, seen);
            assertEquals(110, map.size());
            for (int i = 0; i < 220; i++) {
                String k = String.format("k-%04d", i);
                if (i % 2 == 0) {
                    assertNull(map.get(k));
                } else {
                    assertEquals(i + 5000, map.get(k));
                }
            }
            map.engine().verifyInvariants();
        }
    }

    @Test
    void diskMapVariantRegistryOpensLsmTree() {
        Path file = tempDir.resolve("variant.lsm");
        try (DiskMap<String, Integer> map = DiskMapVariant.LSM_TREE.open(
                file, Codecs.utf8String(), Codecs.int32(), 4096, 64, StorageMode.FILE_CHANNEL)) {
            for (int i = 0; i < 300; i++) {
                map.put("url://host/path/" + i, i);
            }
            map.sync();
            assertEquals(300, map.size());
            assertEquals(150, map.get("url://host/path/150"));
        }
    }

    @Test
    void archiveSuffixHopeCompressionSignificantlySmallerThanRawOnUrls() {
        Dataset ds = Dataset.generate(KeyType.URL, 8000);
        long rawBytes;
        long scBytes;
        long almBytes;

        Path rawFile = tempDir.resolve("url-raw.lsm");
        try (LsmDiskMap<String, Integer> m = LsmDiskMap.open(rawFile, Codecs.utf8String(), Codecs.int32(),
                LsmConfig.defaults().withArchiveCompression(LsmConfig.ArchiveCompression.RAW))) {
            for (int i = 0; i < ds.size; i++) m.put((String) ds.presentKeys[i], i);
            m.compactAll();
            rawBytes = m.diskSizeBytes();
            assertFalse(m.engine().archiveHasSuffixHope());
            m.engine().verifyInvariants();
        }

        Path scFile = tempDir.resolve("url-sc.lsm");
        try (LsmDiskMap<String, Integer> m = LsmDiskMap.open(scFile, Codecs.utf8String(), Codecs.int32(),
                LsmConfig.defaults().withArchiveCompression(LsmConfig.ArchiveCompression.SUFFIX_HOPE_SC))) {
            for (int i = 0; i < ds.size; i++) m.put((String) ds.presentKeys[i], i);
            m.compactAll();
            scBytes = m.diskSizeBytes();
            assertTrue(m.engine().archiveHasSuffixHope());
            m.engine().verifyInvariants();
        }

        Path almFile = tempDir.resolve("url-alm.lsm");
        try (LsmDiskMap<String, Integer> m = LsmDiskMap.open(almFile, Codecs.utf8String(), Codecs.int32(),
                LsmConfig.defaults().withArchiveCompression(LsmConfig.ArchiveCompression.SUFFIX_HOPE_ALM))) {
            for (int i = 0; i < ds.size; i++) m.put((String) ds.presentKeys[i], i);
            m.compactAll();
            almBytes = m.diskSizeBytes();
            assertTrue(m.engine().archiveHasSuffixHope());
            m.engine().verifyInvariants();
        }

        assertTrue(scBytes < rawBytes,
                "Expected SUFFIX_HOPE_SC (" + scBytes + ") < RAW (" + rawBytes + ")");
        assertTrue(almBytes <= scBytes,
                "Expected SUFFIX_HOPE_ALM (" + almBytes + ") <= SUFFIX_HOPE_SC (" + scBytes + ")");
    }

    @Test
    void randomizedFuzzAgainstTreeMapWithFlushesCompactionsAndReopens() {
        Path file = tempDir.resolve("fuzz.lsm");
        LsmConfig cfg = new LsmConfig(
                4096, 32, StorageMode.FILE_CHANNEL,
                8192, 3, 20480, 10, LsmConfig.ArchiveCompression.SUFFIX_HOPE_ALM);

        Random rng = new Random(20261220L);
        Dataset ds = Dataset.generate(KeyType.URL, 600);
        String[] keyPool = new String[ds.size];
        for (int i = 0; i < ds.size; i++) {
            keyPool[i] = (String) ds.presentKeys[i];
        }

        TreeMap<String, Integer> ref = new TreeMap<>();
        LsmDiskMap<String, Integer> map = LsmDiskMap.open(file, Codecs.utf8String(), Codecs.int32(), cfg);
        try {
            for (int step = 1; step <= 8000; step++) {
                int op = rng.nextInt(100);
                String k = keyPool[rng.nextInt(keyPool.length)];
                if (op < 48) {
                    int v = rng.nextInt(1_000_000);
                    assertEquals(ref.put(k, v), map.put(k, v), "put mismatch at step " + step);
                } else if (op < 72) {
                    assertEquals(ref.remove(k), map.remove(k), "remove mismatch at step " + step);
                } else if (op < 92) {
                    assertEquals(ref.get(k), map.get(k), "get mismatch at step " + step);
                    assertEquals(ref.containsKey(k), map.containsKey(k), "containsKey mismatch at step " + step);
                } else if (op < 97) {
                    String a = keyPool[rng.nextInt(keyPool.length)];
                    String b = keyPool[rng.nextInt(keyPool.length)];
                    if (a.compareTo(b) > 0) {
                        String tmp = a;
                        a = b;
                        b = tmp;
                    }
                    TreeMap<String, Integer> got = new TreeMap<>();
                    map.scanRange(a, b, got::put);
                    assertEquals(ref.subMap(a, true, b, false), got, "scanRange mismatch at step " + step);
                } else if (op == 97) {
                    map.engine().flushMemTable();
                } else if (op == 98) {
                    map.compactAll();
                } else {
                    map.sync();
                    map.engine().verifyInvariants();
                    map.close();
                    map = LsmDiskMap.open(file, Codecs.utf8String(), Codecs.int32(), cfg);
                }

                if (step % 1000 == 0) {
                    assertEquals(ref.size(), map.size(), "size mismatch at step " + step);
                    map.engine().verifyInvariants();
                }
            }
            assertEquals(ref.size(), map.size());
            TreeMap<String, Integer> full = new TreeMap<>();
            map.forEach(full::put);
            assertEquals(ref, full);
            map.engine().verifyInvariants();
        } finally {
            map.close();
        }
    }
}

package io.github.maps.impl.bptree;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.disk.Codec;
import io.github.maps.disk.Codecs;
import io.github.maps.disk.DiskMap;
import io.github.maps.disk.DiskMapVariant;
import io.github.maps.disk.StorageMode;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;

import java.nio.channels.FileChannel;
import java.nio.ByteBuffer;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

class BPlusTreeDiskMapTest {

    @ParameterizedTest
    @EnumSource(StorageMode.class)
    void emptyMapContract(StorageMode mode, @TempDir Path tempDir) {
        Path file = tempDir.resolve("empty-" + mode + ".bpt");
        BPlusTreeConfig cfg = BPlusTreeConfig.defaults().withStorageMode(mode);
        try (BPlusTreeDiskMap<String, String> map = BPlusTreeDiskMap.open(file, Codecs.utf8String(), Codecs.utf8String(), cfg)) {
            assertTrue(map.isEmpty());
            assertEquals(0, map.size());
            assertNull(map.get("missing"));
            assertFalse(map.containsKey("missing"));
            assertNull(map.remove("missing"));
            assertTrue(map.entrySet().isEmpty());
            assertEquals(Map.of(), map);
            assertEquals(0, map.hashCode());
            map.engine().verifyInvariants();
        }
    }

    @ParameterizedTest
    @EnumSource(StorageMode.class)
    void datasetKeyTypesContractAndSortedOrder(StorageMode mode, @TempDir Path tempDir) {
        BPlusTreeConfig cfg = BPlusTreeConfig.defaults().withStorageMode(mode);
        for (KeyType keyType : KeyType.values()) {
            Dataset ds = Dataset.generate(keyType, 512);
            Path file = tempDir.resolve("ds-" + mode + "-" + keyType + ".bpt");

            if (keyType == KeyType.INTEGER) {
                try (BPlusTreeDiskMap<Integer, Integer> map = BPlusTreeDiskMap.open(
                        file, Codecs.intOrderPreserving(), Codecs.int32(), cfg)) {
                    TreeMap<Integer, Integer> ref = new TreeMap<>();
                    for (int i = 0; i < ds.size; i++) {
                        Integer k = (Integer) ds.presentKeys[i];
                        Integer v = i * 7;
                        assertNull(map.put(k, v));
                        ref.put(k, v);
                    }
                    assertEquals(ref.size(), map.size());
                    for (int i = 0; i < ds.size; i++) {
                        assertEquals(i * 7, map.get(ds.presentKeys[i]));
                        assertTrue(map.containsKey(ds.presentKeys[i]));
                    }
                    for (int i = 0; i < 64; i++) {
                        assertNull(map.get(ds.missingKeys[i]));
                        assertFalse(map.containsKey(ds.missingKeys[i]));
                    }
                    List<Integer> actualOrder = new ArrayList<>();
                    map.forEach((k, v) -> {
                        assertEquals(ref.get(k), v);
                        actualOrder.add(k);
                    });
                    assertEquals(new ArrayList<>(ref.keySet()), actualOrder);
                    assertEquals(ref, map);
                    assertEquals(ref.hashCode(), map.hashCode());
                    map.engine().verifyInvariants();
                }
            } else {
                try (BPlusTreeDiskMap<String, String> map = BPlusTreeDiskMap.open(
                        file, Codecs.utf8String(), Codecs.utf8String(), cfg)) {
                    TreeMap<String, String> ref = new TreeMap<>();
                    for (int i = 0; i < ds.size; i++) {
                        String k = (String) ds.presentKeys[i];
                        String v = "val-" + i;
                        assertNull(map.put(k, v));
                        ref.put(k, v);
                    }
                    assertEquals(ref.size(), map.size());
                    for (int i = 0; i < ds.size; i++) {
                        assertEquals("val-" + i, map.get(ds.presentKeys[i]));
                    }
                    for (int i = 0; i < 64; i++) {
                        assertNull(map.get(ds.missingKeys[i]));
                    }
                    List<String> actualOrder = new ArrayList<>();
                    map.forEach((k, v) -> {
                        assertEquals(ref.get(k), v);
                        actualOrder.add(k);
                    });
                    assertEquals(new ArrayList<>(ref.keySet()), actualOrder);
                    assertEquals(ref, map);
                    map.engine().verifyInvariants();
                }
            }
        }
    }

    @Test
    void multiLevelSplitsFullDrainAndFreePageReuse(@TempDir Path tempDir) {
        Path file = tempDir.resolve("deep-reuse.bpt");
        // Small 512-byte pages force deep height (height >= 3) quickly
        BPlusTreeConfig cfg = new BPlusTreeConfig(512, 64, StorageMode.FILE_CHANNEL);

        try (BPlusTreeDiskMap<Integer, String> map = BPlusTreeDiskMap.open(
                file, Codecs.intOrderPreserving(), Codecs.utf8String(), cfg)) {
            int n = 1500;
            for (int i = 0; i < n; i++) {
                assertNull(map.put(i, "payload-" + i));
            }
            assertTrue(map.engine().height() >= 3, "Expected height >= 3, got " + map.engine().height());
            map.engine().verifyInvariants();

            long peakPages = map.pageCount();

            // Delete all entries in shuffled order -> exercises leaf/internal borrows, merges & root collapses
            List<Integer> keys = new ArrayList<>(n);
            for (int i = 0; i < n; i++) {
                keys.add(i);
            }
            Collections.shuffle(keys, new Random(42L));
            for (int i = 0; i < n; i++) {
                int k = keys.get(i);
                assertEquals("payload-" + k, map.remove(k));
                assertNull(map.get(k));
                if (i % 200 == 0 || i == n - 1) {
                    map.engine().verifyInvariants();
                }
            }
            assertTrue(map.isEmpty());
            assertEquals(0, map.engine().height());
            assertEquals(peakPages - 1, map.engine().freePageCount());

            // Refill same number of entries -> must reuse freed pages without unbounded file growth!
            for (int i = n - 1; i >= 0; i--) {
                assertNull(map.put(i, "refill-" + i));
            }
            map.engine().verifyInvariants();
            assertTrue(map.pageCount() <= peakPages + 5,
                    "Expected free-page reuse to keep pageCount near " + peakPages + ", got " + map.pageCount());
            for (int i = 0; i < n; i++) {
                assertEquals("refill-" + i, map.get(i));
            }
        }
    }

    @Test
    void variableLengthValueGrowthTriggersLeafSplitOnUpdate(@TempDir Path tempDir) {
        Path file = tempDir.resolve("varlen.bpt");
        BPlusTreeConfig cfg = new BPlusTreeConfig(512, 32, StorageMode.FILE_CHANNEL);

        try (BPlusTreeDiskMap<Integer, String> map = BPlusTreeDiskMap.open(
                file, Codecs.intOrderPreserving(), Codecs.utf8String(), cfg)) {
            // Insert 60 tiny values that pack into a couple of 512B leaves
            for (int i = 0; i < 60; i++) {
                map.put(i, "a");
            }
            map.engine().verifyInvariants();

            // Grow every value to 140 bytes (forces splits during in-place update!)
            String big = "Z".repeat(140);
            for (int i = 0; i < 60; i++) {
                assertEquals("a", map.put(i, big + i));
            }
            map.engine().verifyInvariants();
            for (int i = 0; i < 60; i++) {
                assertEquals(big + i, map.get(i));
            }

            // Shrink every value back to 2 bytes
            for (int i = 0; i < 60; i++) {
                assertEquals(big + i, map.put(i, "ok"));
            }
            map.engine().verifyInvariants();
            for (int i = 0; i < 60; i++) {
                assertEquals("ok", map.get(i));
            }
        }
    }

    @ParameterizedTest
    @EnumSource(value = StorageMode.class, names = {"FILE_CHANNEL", "MMAP"})
    void persistSyncCloseAndReopenIncludingCrossMode(StorageMode initialMode, @TempDir Path tempDir) {
        Path file = tempDir.resolve("persist-" + initialMode + ".bpt");
        BPlusTreeConfig cfg = new BPlusTreeConfig(4096, 32, initialMode);
        TreeMap<Integer, String> expected = new TreeMap<>();

        // Phase 1: create, populate, mutate, sync, close
        try (DiskMap<Integer, String> map = DiskMapVariant.BPLUS_TREE.open(
                file, Codecs.intOrderPreserving(), Codecs.utf8String(),
                cfg.pageSize(), cfg.bufferPoolPages(), cfg.storageMode())) {
            for (int i = -500; i < 1500; i++) {
                String v = "v-" + i;
                map.put(i, v);
                expected.put(i, v);
            }
            for (int i = -500; i < 1500; i += 3) {
                map.remove(i);
                expected.remove(i);
            }
            map.sync();
        }

        // Phase 2: reopen with same mode, verify exact contents, mutate further, sync, close
        try (BPlusTreeDiskMap<Integer, String> map = BPlusTreeDiskMap.open(
                file, Codecs.intOrderPreserving(), Codecs.utf8String(), cfg)) {
            map.engine().verifyInvariants();
            assertEquals(expected.size(), map.size());
            assertEquals(expected, map);

            for (int i = 2000; i < 2500; i++) {
                map.put(i, "new-" + i);
                expected.put(i, "new-" + i);
            }
            map.sync();
        }

        // Phase 3: reopen with the OTHER disk mode (FILE_CHANNEL <-> MMAP) to verify binary compatibility
        StorageMode otherMode = (initialMode == StorageMode.FILE_CHANNEL) ? StorageMode.MMAP : StorageMode.FILE_CHANNEL;
        BPlusTreeConfig otherCfg = cfg.withStorageMode(otherMode);
        try (BPlusTreeDiskMap<Integer, String> map = BPlusTreeDiskMap.open(
                file, Codecs.intOrderPreserving(), Codecs.utf8String(), otherCfg)) {
            map.engine().verifyInvariants();
            assertEquals(expected.size(), map.size());
            assertEquals(expected, map);
        }
    }

    @Test
    void corruptMetaChecksumDetectedOnReopen(@TempDir Path tempDir) throws Exception {
        Path file = tempDir.resolve("corrupt.bpt");
        try (BPlusTreeDiskMap<Integer, Integer> map = BPlusTreeDiskMap.open(
                file, Codecs.intOrderPreserving(), Codecs.int32())) {
            map.put(1, 100);
            map.sync();
        }
        // Flip a bit in entryCount field inside Page 0
        try (FileChannel ch = FileChannel.open(file, StandardOpenOption.READ, StandardOpenOption.WRITE)) {
            ByteBuffer one = ByteBuffer.allocate(1);
            ch.read(one, 28);
            one.flip();
            one.put(0, (byte) (one.get(0) ^ 0xFF));
            ch.write(one, 28);
            ch.force(true);
        }
        IllegalStateException ex = assertThrows(IllegalStateException.class, () ->
                BPlusTreeDiskMap.open(file, Codecs.intOrderPreserving(), Codecs.int32()));
        assertTrue(ex.getMessage().contains("checksum"), "Unexpected error: " + ex.getMessage());
    }

    @Test
    void rangeScanAndEntryIteratorRemoveAndSetValue(@TempDir Path tempDir) {
        Path file = tempDir.resolve("range-iter.bpt");
        BPlusTreeConfig cfg = new BPlusTreeConfig(512, 16, StorageMode.FILE_CHANNEL);

        try (BPlusTreeDiskMap<Integer, Integer> map = BPlusTreeDiskMap.open(
                file, Codecs.intOrderPreserving(), Codecs.int32(), cfg)) {
            for (int i = 0; i < 300; i++) {
                map.put(i, i * 10);
            }

            // Closed-open range [50, 120)
            List<Integer> rangeKeys = new ArrayList<>();
            map.scanRange(50, 120, (k, v) -> {
                assertEquals(k * 10, v);
                rangeKeys.add(k);
            });
            assertEquals(70, rangeKeys.size());
            assertEquals(50, rangeKeys.getFirst());
            assertEquals(119, rangeKeys.getLast());

            // Half-open [295, null)
            List<Integer> tail = new ArrayList<>();
            map.scanRange(295, null, (k, v) -> tail.add(k));
            assertEquals(List.of(295, 296, 297, 298, 299), tail);

            // Empty / inverted range [100, 100) and [120, 50)
            List<Integer> empty = new ArrayList<>();
            map.scanRange(100, 100, (k, v) -> empty.add(k));
            map.scanRange(120, 50, (k, v) -> empty.add(k));
            assertTrue(empty.isEmpty());

            // Iterator.remove() on evens, Entry.setValue() on odds
            Iterator<Map.Entry<Integer, Integer>> it = map.entrySet().iterator();
            while (it.hasNext()) {
                Map.Entry<Integer, Integer> e = it.next();
                if (e.getKey() % 2 == 0) {
                    it.remove();
                } else {
                    e.setValue(e.getKey() * 100);
                }
            }
            assertEquals(150, map.size());
            for (int i = 0; i < 300; i++) {
                if (i % 2 == 0) {
                    assertNull(map.get(i));
                } else {
                    assertEquals(i * 100, map.get(i));
                }
            }
            map.engine().verifyInvariants();
        }
    }

    @Test
    void tinyBufferPoolEvictionStressAndRandomizedFuzzAgainstTreeMap(@TempDir Path tempDir) {
        Path file = tempDir.resolve("fuzz.bpt");
        // Tiny buffer pool (only 6 frames!) + 512-byte pages forces constant eviction & reload!
        BPlusTreeConfig cfg = new BPlusTreeConfig(512, 6, StorageMode.FILE_CHANNEL);
        Codec<String> keyCodec = Codecs.utf8String();
        Codec<String> valCodec = Codecs.utf8String();

        TreeMap<String, String> ref = new TreeMap<>();
        Random rng = new Random(20261220L);
        String[] keySpace = new String[800];
        for (int i = 0; i < keySpace.length; i++) {
            // Mix short and medium variable-length keys to stress variable-length splits/borrows/merges
            keySpace[i] = String.format("k-%04d-%s", i, "p".repeat(i % 25));
        }

        BPlusTreeDiskMap<String, String> map = BPlusTreeDiskMap.open(file, keyCodec, valCodec, cfg);
        try {
            for (int op = 0; op < 8000; op++) {
                int roll = rng.nextInt(100);
                String k = keySpace[rng.nextInt(keySpace.length)];
                if (roll < 45) {
                    // put (new or update with variable-length value)
                    String v = "v-" + op + "-" + "x".repeat(rng.nextInt(90));
                    assertEquals(ref.put(k, v), map.put(k, v));
                } else if (roll < 75) {
                    // remove
                    assertEquals(ref.remove(k), map.remove(k));
                } else if (roll < 93) {
                    // get & containsKey
                    assertEquals(ref.get(k), map.get(k));
                    assertEquals(ref.containsKey(k), map.containsKey(k));
                } else if (roll < 97) {
                    // range scan comparison
                    String a = keySpace[rng.nextInt(keySpace.length)];
                    String b = keySpace[rng.nextInt(keySpace.length)];
                    if (a.compareTo(b) > 0) {
                        String tmp = a;
                        a = b;
                        b = tmp;
                    }
                    List<String> expectedRange = new ArrayList<>();
                    ref.subMap(a, true, b, false).forEach((rk, rv) -> expectedRange.add(rk + "=" + rv));
                    List<String> actualRange = new ArrayList<>();
                    map.scanRange(a, b, (ak, av) -> actualRange.add(ak + "=" + av));
                    assertEquals(expectedRange, actualRange);
                } else {
                    // Periodic invariant verification + close & reopen!
                    map.engine().verifyInvariants();
                    assertEquals(ref.size(), map.size());
                    map.sync();
                    map.close();
                    map = BPlusTreeDiskMap.open(file, keyCodec, valCodec, cfg);
                    map.engine().verifyInvariants();
                    assertEquals(ref.size(), map.size());
                }
            }

            map.engine().verifyInvariants();
            assertEquals(ref, map);
            assertTrue(map.engine().bufferPool().evictions() > 100,
                    "Expected heavy buffer pool eviction under 6-frame pool");

            // Test clear() and reuse after clear
            map.clear();
            map.engine().verifyInvariants();
            assertTrue(map.isEmpty());
            assertEquals(1, map.pageCount());
            map.put("after-clear", "ok");
            assertEquals("ok", map.get("after-clear"));
            map.engine().verifyInvariants();
        } finally {
            map.close();
        }
    }

    @Test
    void byteLevelApiSizeLimitsNullRejectionAndMmapMultiChunkGrowth(@TempDir Path tempDir) {
        Path file = tempDir.resolve("mmap-big.bpt");
        BPlusTreeConfig cfg = new BPlusTreeConfig(4096, 128, StorageMode.MMAP);

        try (BPlusTreeDiskMap<byte[], byte[]> map = BPlusTreeDiskMap.open(
                file, Codecs.byteArray(), Codecs.byteArray(), cfg)) {
            BPlusTreeEngine engine = map.engine();

            // Null checks
            assertThrows(NullPointerException.class, () -> map.put(null, new byte[1]));
            assertThrows(NullPointerException.class, () -> map.put(new byte[1], null));
            assertNull(map.get(null));
            assertFalse(map.containsKey(null));
            assertNull(map.remove(null));

            // Entry size limit enforcement
            assertThrows(IllegalArgumentException.class,
                    () -> engine.putBytes(new byte[engine.maxKeyLength() + 1], new byte[1]));
            assertThrows(IllegalArgumentException.class,
                    () -> engine.putBytes(new byte[4], new byte[engine.maxLeafRecordLength()]));

            // Populate > 1.2 MiB of data (> 256 pages = crosses MMAP chunk boundary!)
            byte[] val = new byte[400];
            for (int i = 0; i < 3200; i++) {
                byte[] k = Codecs.intOrderPreserving().encode(i);
                val[0] = (byte) (i & 0xFF);
                val[399] = (byte) ((i >>> 8) & 0xFF);
                assertNull(engine.putBytes(k, val));
            }
            assertTrue(engine.pageCount() > 260,
                    "Expected > 260 pages to cross MMAP 256-page chunk boundary, got " + engine.pageCount());
            engine.verifyInvariants();
            engine.sync();
        }

        // Reopen multi-chunk MMAP file and verify via byte-level range scan
        try (BPlusTreeEngine reopened = BPlusTreeEngine.open(file, cfg)) {
            reopened.verifyInvariants();
            assertEquals(3200L, reopened.entryCount());
            int[] count = {0};
            reopened.scanRangeBytes(
                    Codecs.intOrderPreserving().encode(1000),
                    Codecs.intOrderPreserving().encode(1050),
                    (k, v) -> {
                        int decoded = Codecs.intOrderPreserving().decode(k);
                        assertEquals(1000 + count[0], decoded);
                        assertEquals((byte) (decoded & 0xFF), v[0]);
                        assertEquals((byte) ((decoded >>> 8) & 0xFF), v[399]);
                        count[0]++;
                    });
            assertEquals(50, count[0]);
        }
    }
}

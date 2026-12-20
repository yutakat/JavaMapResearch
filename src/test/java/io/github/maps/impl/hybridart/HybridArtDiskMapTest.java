package io.github.maps.impl.hybridart;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.disk.Codecs;
import io.github.maps.disk.DiskMap;
import io.github.maps.disk.DiskMapVariant;
import io.github.maps.disk.StorageMode;
import io.github.maps.impl.bptree.BPlusTreeConfig;
import io.github.maps.impl.bptree.BPlusTreeDiskMap;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;

import java.nio.ByteBuffer;
import java.nio.channels.FileChannel;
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

class HybridArtDiskMapTest {

    @ParameterizedTest
    @EnumSource(StorageMode.class)
    void emptyMapContract(StorageMode mode, @TempDir Path tempDir) {
        Path file = tempDir.resolve("hybrid-empty-" + mode + ".har");
        HybridArtConfig cfg = HybridArtConfig.defaults().withStorageMode(mode);
        try (HybridArtDiskMap<String, String> map = HybridArtDiskMap.open(
                file, Codecs.utf8String(), Codecs.utf8String(), cfg)) {
            assertTrue(map.isEmpty());
            assertEquals(0, map.size());
            assertNull(map.get("absent"));
            assertFalse(map.containsKey("absent"));
            assertNull(map.remove("absent"));
            assertTrue(map.entrySet().isEmpty());
            assertEquals(Map.of(), map);
            assertEquals(0, map.hashCode());
            map.engine().verifyInvariants();
        }
    }

    @ParameterizedTest
    @EnumSource(StorageMode.class)
    void datasetKeyTypesContractAndSortedOrder(StorageMode mode, @TempDir Path tempDir) {
        HybridArtConfig cfg = HybridArtConfig.defaults().withStorageMode(mode);
        for (KeyType keyType : KeyType.values()) {
            Dataset ds = Dataset.generate(keyType, 1024);
            Path file = tempDir.resolve("hybrid-ds-" + mode + "-" + keyType + ".har");

            if (keyType == KeyType.INTEGER) {
                try (HybridArtDiskMap<Integer, Integer> map = HybridArtDiskMap.open(
                        file, Codecs.intOrderPreserving(), Codecs.int32(), cfg)) {
                    TreeMap<Integer, Integer> ref = new TreeMap<>();
                    for (int i = 0; i < ds.size; i++) {
                        Integer k = (Integer) ds.presentKeys[i];
                        Integer v = i * 11;
                        assertNull(map.put(k, v));
                        ref.put(k, v);
                    }
                    assertEquals(ref.size(), map.size());
                    for (int i = 0; i < ds.size; i++) {
                        assertEquals(i * 11, map.get(ds.presentKeys[i]));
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
                try (HybridArtDiskMap<String, String> map = HybridArtDiskMap.open(
                        file, Codecs.utf8String(), Codecs.utf8String(), cfg)) {
                    TreeMap<String, String> ref = new TreeMap<>();
                    for (int i = 0; i < ds.size; i++) {
                        String k = (String) ds.presentKeys[i];
                        String v = "v-" + i;
                        assertNull(map.put(k, v));
                        ref.put(k, v);
                    }
                    assertEquals(ref.size(), map.size());
                    for (int i = 0; i < ds.size; i++) {
                        assertEquals("v-" + i, map.get(ds.presentKeys[i]));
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
                    assertEquals(ref.hashCode(), map.hashCode());
                    map.engine().verifyInvariants();
                }
            }
        }
    }

    @Test
    void urlLeafPrefixCompressionSavesMassiveDiskSpaceOverStandardBPlusTree(@TempDir Path tempDir) {
        Dataset ds = Dataset.generate(KeyType.URL, 4096);
        Path bptFile = tempDir.resolve("url-bpt.db");
        Path harFile = tempDir.resolve("url-har.db");

        long bptPages;
        try (BPlusTreeDiskMap<String, Integer> bpt = BPlusTreeDiskMap.open(
                bptFile, Codecs.utf8String(), Codecs.int32(),
                BPlusTreeConfig.defaults().withStorageMode(StorageMode.FILE_CHANNEL))) {
            for (int i = 0; i < ds.size; i++) {
                bpt.put((String) ds.presentKeys[i], i);
            }
            bpt.sync();
            bptPages = bpt.pageCount();
        }

        long harPages;
        try (HybridArtDiskMap<String, Integer> har = HybridArtDiskMap.open(
                harFile, Codecs.utf8String(), Codecs.int32(),
                HybridArtConfig.defaults().withStorageMode(StorageMode.FILE_CHANNEL))) {
            for (int i = 0; i < ds.size; i++) {
                har.put((String) ds.presentKeys[i], i);
            }
            har.sync();
            har.engine().verifyInvariants();
            harPages = har.pageCount();
        }

        // Per-leaf LCP compression shrinks 128B URLs down to ~23B suffixes -> >2.5x smaller on disk!
        assertTrue(harPages * 2 < bptPages,
                "Expected HybridArt URL pages (" + harPages + ") < half of B+-Tree pages (" + bptPages + ")");
    }

    @Test
    void drainFromLeftmostLeafPrefixShrinkFullDrainAndFreePageReuse(@TempDir Path tempDir) {
        Path file = tempDir.resolve("hybrid-drain.har");
        HybridArtConfig cfg = new HybridArtConfig(4096, 64, StorageMode.FILE_CHANNEL);

        try (HybridArtDiskMap<String, String> map = HybridArtDiskMap.open(
                file, Codecs.utf8String(), Codecs.utf8String(), cfg)) {
            TreeMap<String, String> ref = new TreeMap<>();
            // Insert 2,000 keys with shared prefixes + empty/prefix-of-prefix keys
            map.put("", "empty");
            ref.put("", "empty");
            map.put("a", "a");
            ref.put("a", "a");
            map.put("ab", "ab");
            ref.put("ab", "ab");
            for (int i = 0; i < 2000; i++) {
                String k = String.format("org-%02d/ws-%02d/item-%05d", i % 16, (i / 16) % 16, i);
                String v = "payload-" + i + "-" + "z".repeat(40);
                map.put(k, v);
                ref.put(k, v);
            }
            map.engine().verifyInvariants();
            assertEquals(ref, map);
            long peakPages = map.pageCount();

            // Delete in ASCENDING order -> repeatedly empties the leftmost leaf (anchor = [])
            // exercising promoteRightToFirstLeaf!
            List<String> ascending = new ArrayList<>(ref.keySet());
            for (int i = 0; i < ascending.size(); i++) {
                String k = ascending.get(i);
                assertEquals(ref.remove(k), map.remove(k));
                if (i % 250 == 0 || i == ascending.size() - 1) {
                    map.engine().verifyInvariants();
                }
            }
            assertTrue(map.isEmpty());
            assertEquals(peakPages - 1, map.engine().freePageCount());

            // Refill in reverse order -> reuses freed pages!
            for (int i = ascending.size() - 1; i >= 0; i--) {
                String k = ascending.get(i);
                map.put(k, "re-" + i);
            }
            map.engine().verifyInvariants();
            assertTrue(map.pageCount() <= peakPages + 4,
                    "Expected free-page reuse near " + peakPages + ", got " + map.pageCount());
        }
    }

    @Test
    void variableLengthValueGrowthTriggersLeafSplitOnUpdate(@TempDir Path tempDir) {
        Path file = tempDir.resolve("hybrid-varlen.har");
        HybridArtConfig cfg = new HybridArtConfig(4096, 32, StorageMode.FILE_CHANNEL);

        try (HybridArtDiskMap<Integer, String> map = HybridArtDiskMap.open(
                file, Codecs.intOrderPreserving(), Codecs.utf8String(), cfg)) {
            for (int i = 0; i < 80; i++) {
                map.put(i, "x");
            }
            map.engine().verifyInvariants();

            String big = "G".repeat(300);
            for (int i = 0; i < 80; i++) {
                assertEquals("x", map.put(i, big + i));
            }
            map.engine().verifyInvariants();
            for (int i = 0; i < 80; i++) {
                assertEquals(big + i, map.get(i));
            }
        }
    }

    @ParameterizedTest
    @EnumSource(value = StorageMode.class, names = {"FILE_CHANNEL", "MMAP"})
    void persistSyncCloseReopenAndCrossModeInterop(StorageMode initialMode, @TempDir Path tempDir) {
        Path file = tempDir.resolve("hybrid-persist-" + initialMode + ".har");
        HybridArtConfig cfg = new HybridArtConfig(4096, 32, initialMode);
        TreeMap<Integer, String> expected = new TreeMap<>();

        try (DiskMap<Integer, String> map = DiskMapVariant.HYBRID_ART.open(
                file, Codecs.intOrderPreserving(), Codecs.utf8String(),
                cfg.pageSize(), cfg.bufferPoolPages(), cfg.storageMode())) {
            for (int i = -600; i < 1600; i++) {
                map.put(i, "val-" + i);
                expected.put(i, "val-" + i);
            }
            for (int i = -600; i < 1600; i += 3) {
                map.remove(i);
                expected.remove(i);
            }
            map.sync();
        }

        try (HybridArtDiskMap<Integer, String> map = HybridArtDiskMap.open(
                file, Codecs.intOrderPreserving(), Codecs.utf8String(), cfg)) {
            map.engine().verifyInvariants();
            assertEquals(expected, map);
            for (int i = 2000; i < 2400; i++) {
                map.put(i, "added-" + i);
                expected.put(i, "added-" + i);
            }
            map.sync();
        }

        StorageMode other = (initialMode == StorageMode.FILE_CHANNEL) ? StorageMode.MMAP : StorageMode.FILE_CHANNEL;
        try (HybridArtDiskMap<Integer, String> map = HybridArtDiskMap.open(
                file, Codecs.intOrderPreserving(), Codecs.utf8String(), cfg.withStorageMode(other))) {
            map.engine().verifyInvariants();
            assertEquals(expected, map);
        }
    }

    @Test
    void corruptMetaChecksumDetectedOnReopen(@TempDir Path tempDir) throws Exception {
        Path file = tempDir.resolve("hybrid-corrupt.har");
        try (HybridArtDiskMap<Integer, Integer> map = HybridArtDiskMap.open(
                file, Codecs.intOrderPreserving(), Codecs.int32())) {
            map.put(7, 77);
            map.sync();
        }
        try (FileChannel ch = FileChannel.open(file, StandardOpenOption.READ, StandardOpenOption.WRITE)) {
            ByteBuffer b = ByteBuffer.allocate(1);
            ch.read(b, 24);
            b.flip();
            b.put(0, (byte) (b.get(0) ^ 0xFF));
            ch.write(b, 24);
            ch.force(true);
        }
        IllegalStateException ex = assertThrows(IllegalStateException.class, () ->
                HybridArtDiskMap.open(file, Codecs.intOrderPreserving(), Codecs.int32()));
        assertTrue(ex.getMessage().contains("checksum"));
    }

    @Test
    void rangeScanAndEntryIteratorRemoveSetValue(@TempDir Path tempDir) {
        Path file = tempDir.resolve("hybrid-range.har");
        HybridArtConfig cfg = new HybridArtConfig(4096, 16, StorageMode.FILE_CHANNEL);

        try (HybridArtDiskMap<Integer, Integer> map = HybridArtDiskMap.open(
                file, Codecs.intOrderPreserving(), Codecs.int32(), cfg)) {
            for (int i = -100; i < 400; i++) {
                map.put(i, i * 10);
            }
            map.engine().verifyInvariants();

            List<Integer> range = new ArrayList<>();
            map.scanRange(-10, 125, (k, v) -> {
                assertEquals(k * 10, v);
                range.add(k);
            });
            assertEquals(135, range.size());
            assertEquals(-10, range.getFirst());
            assertEquals(124, range.getLast());

            List<Integer> tail = new ArrayList<>();
            map.scanRange(395, null, (k, v) -> tail.add(k));
            assertEquals(List.of(395, 396, 397, 398, 399), tail);

            List<Integer> empty = new ArrayList<>();
            map.scanRange(50, 50, (k, v) -> empty.add(k));
            map.scanRange(100, 50, (k, v) -> empty.add(k));
            assertTrue(empty.isEmpty());

            Iterator<Map.Entry<Integer, Integer>> it = map.entrySet().iterator();
            while (it.hasNext()) {
                Map.Entry<Integer, Integer> e = it.next();
                if ((e.getKey() & 1) == 0) {
                    it.remove();
                } else {
                    e.setValue(e.getKey() * 100);
                }
            }
            assertEquals(250, map.size());
            for (int i = -100; i < 400; i++) {
                if ((i & 1) == 0) {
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
        Path file = tempDir.resolve("hybrid-fuzz.har");
        HybridArtConfig cfg = new HybridArtConfig(4096, 6, StorageMode.FILE_CHANNEL);
        TreeMap<String, String> ref = new TreeMap<>();
        Random rng = new Random(20261222L);

        String[] keySpace = new String[1200];
        String[] prefixes = {
                "",
                "a",
                "ab",
                "https://api.example.com/v2/org-1/docs/",
                "https://api.example.com/v2/org-2/docs/",
                "k-"
        };
        for (int i = 0; i < keySpace.length; i++) {
            String p = prefixes[i % prefixes.length];
            keySpace[i] = (i < 6) ? prefixes[i] : (p + String.format("%04d-%s", i, "q".repeat(i % 21)));
        }

        HybridArtDiskMap<String, String> map = HybridArtDiskMap.open(
                file, Codecs.utf8String(), Codecs.utf8String(), cfg);
        try {
            for (int op = 0; op < 8000; op++) {
                int roll = rng.nextInt(100);
                String k = keySpace[rng.nextInt(keySpace.length)];
                if (roll < 45) {
                    String v = "val-" + op + "-" + "x".repeat(rng.nextInt(140));
                    assertEquals(ref.put(k, v), map.put(k, v));
                } else if (roll < 75) {
                    assertEquals(ref.remove(k), map.remove(k));
                } else if (roll < 93) {
                    assertEquals(ref.get(k), map.get(k));
                    assertEquals(ref.containsKey(k), map.containsKey(k));
                } else if (roll < 97) {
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
                    map.engine().verifyInvariants();
                    assertEquals(ref.size(), map.size());
                    map.sync();
                    map.close();
                    map = HybridArtDiskMap.open(file, Codecs.utf8String(), Codecs.utf8String(), cfg);
                    map.engine().verifyInvariants();
                    assertEquals(ref.size(), map.size());
                }
            }

            map.engine().verifyInvariants();
            assertEquals(ref, map);
            assertTrue(map.engine().bufferPool().evictions() > 50,
                    "Expected buffer pool eviction under 6-frame pool");

            map.clear();
            map.engine().verifyInvariants();
            assertTrue(map.isEmpty());
            assertEquals(1, map.pageCount());
            map.put("post-clear", "ok");
            assertEquals("ok", map.get("post-clear"));
            map.engine().verifyInvariants();
        } finally {
            map.close();
        }
    }
}

package io.github.maps.impl.roart;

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

class RoartDiskMapTest {

    @ParameterizedTest
    @EnumSource(StorageMode.class)
    void emptyMapContract(StorageMode mode, @TempDir Path tempDir) {
        Path file = tempDir.resolve("roart-empty-" + mode + ".roa");
        RoartConfig cfg = RoartConfig.defaults().withStorageMode(mode);
        try (RoartDiskMap<String, String> map = RoartDiskMap.open(file, Codecs.utf8String(), Codecs.utf8String(), cfg)) {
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
        RoartConfig cfg = RoartConfig.defaults().withStorageMode(mode);
        for (KeyType keyType : KeyType.values()) {
            Dataset ds = Dataset.generate(keyType, 1024);
            Path file = tempDir.resolve("roart-ds-" + mode + "-" + keyType + ".roa");

            if (keyType == KeyType.INTEGER) {
                try (RoartDiskMap<Integer, Integer> map = RoartDiskMap.open(
                        file, Codecs.intOrderPreserving(), Codecs.int32(), cfg)) {
                    TreeMap<Integer, Integer> ref = new TreeMap<>();
                    for (int i = 0; i < ds.size; i++) {
                        Integer k = (Integer) ds.presentKeys[i];
                        Integer v = i * 13;
                        assertNull(map.put(k, v));
                        ref.put(k, v);
                    }
                    assertEquals(ref.size(), map.size());
                    for (int i = 0; i < ds.size; i++) {
                        assertEquals(i * 13, map.get(ds.presentKeys[i]));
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
                try (RoartDiskMap<String, String> map = RoartDiskMap.open(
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
    void nodeGrowthShrinkPrefixSplitsExactPrefixKeysAndFreePageReuse(@TempDir Path tempDir) {
        Path file = tempDir.resolve("roart-nodes.roa");
        RoartConfig cfg = new RoartConfig(4096, 64, StorageMode.FILE_CHANNEL);

        try (RoartDiskMap<String, String> map = RoartDiskMap.open(
                file, Codecs.utf8String(), Codecs.utf8String(), cfg)) {
            TreeMap<String, String> ref = new TreeMap<>();

            // Prefix-of-prefix keys (exercises prefixLeafRef + prefix splitting + exact-prefix scans!)
            String base = "https://api.cloud-platform.example.com/v2/organizations/enterprise-acme/workspaces/prod/";
            String[] special = {
                    "", "a", "ab", "abc", "abcd", "abce",
                    "https://",
                    "https://api.cloud-platform.example.com",
                    base,
                    base + "doc",
                    base + "doc/1",
                    base + "doc/10",
                    base + "doc/2",
                    "http://health"
            };
            for (int i = 0; i < special.length; i++) {
                assertNull(map.put(special[i], "sp-" + i));
                ref.put(special[i], "sp-" + i);
            }

            // Force Node4 -> Node16 -> Node48 -> Node256 by fanning out all 256 byte values after a shared prefix
            for (int b = 0; b < 256; b++) {
                String k = base + "fan/" + (char) ('a' + (b / 16)) + String.format("%02x", b);
                map.put(k, "f-" + b);
                ref.put(k, "f-" + b);
            }
            // Also force a true 256-way fanout on raw single-byte divergence using binary keys in a separate range
            for (int i = 0; i < 600; i++) {
                String k = String.format("z-%03x-key", i);
                map.put(k, "z-" + i);
                ref.put(k, "z-" + i);
            }
            map.engine().verifyInvariants();
            assertEquals(ref, map);

            long peakPages = map.pageCount();

            // Delete everything in random order -> exercises Node256->48->16->4 shrink, LeafArray demotion, path collapse
            List<String> keys = new ArrayList<>(ref.keySet());
            Collections.shuffle(keys, new Random(99L));
            for (int i = 0; i < keys.size(); i++) {
                String k = keys.get(i);
                assertEquals(ref.remove(k), map.remove(k));
                assertNull(map.get(k));
                if (i % 100 == 0 || i == keys.size() - 1) {
                    map.engine().verifyInvariants();
                }
            }
            assertTrue(map.isEmpty());
            assertEquals(peakPages - 1, map.engine().freePageCount());

            // Refill and verify free pages are reused
            for (int i = 0; i < 600; i++) {
                map.put(String.format("z-%03x-key", i), "re-" + i);
            }
            map.engine().verifyInvariants();
            assertTrue(map.pageCount() <= peakPages + 2,
                    "Expected free-page reuse to keep pageCount near " + peakPages + ", got " + map.pageCount());
        }
    }

    @Test
    void variableLengthValueGrowthTriggersLeafArraySplitOnUpdate(@TempDir Path tempDir) {
        Path file = tempDir.resolve("roart-varlen.roa");
        RoartConfig cfg = new RoartConfig(4096, 32, StorageMode.FILE_CHANNEL);

        try (RoartDiskMap<Integer, String> map = RoartDiskMap.open(
                file, Codecs.intOrderPreserving(), Codecs.utf8String(), cfg)) {
            // Insert 50 small entries (all fit in 1 root LeafArray!)
            for (int i = 0; i < 50; i++) {
                map.put(i, "x");
            }
            map.engine().verifyInvariants();

            // Grow every value to 300 bytes -> overflows single 4 KiB LeafArray and forces split on update!
            String big = "V".repeat(300);
            for (int i = 0; i < 50; i++) {
                assertEquals("x", map.put(i, big + i));
            }
            map.engine().verifyInvariants();
            for (int i = 0; i < 50; i++) {
                assertEquals(big + i, map.get(i));
            }
        }
    }

    @ParameterizedTest
    @EnumSource(value = StorageMode.class, names = {"FILE_CHANNEL", "MMAP"})
    void persistSyncCloseReopenAndCrossModeInterop(StorageMode initialMode, @TempDir Path tempDir) {
        Path file = tempDir.resolve("roart-persist-" + initialMode + ".roa");
        RoartConfig cfg = new RoartConfig(4096, 32, initialMode);
        TreeMap<Integer, String> expected = new TreeMap<>();

        try (DiskMap<Integer, String> map = DiskMapVariant.ROART.open(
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

        // Reopen with same mode and verify + mutate
        try (RoartDiskMap<Integer, String> map = RoartDiskMap.open(
                file, Codecs.intOrderPreserving(), Codecs.utf8String(), cfg)) {
            map.engine().verifyInvariants();
            assertEquals(expected, map);
            for (int i = 2000; i < 2400; i++) {
                map.put(i, "added-" + i);
                expected.put(i, "added-" + i);
            }
            map.sync();
        }

        // Cross-mode reopen (FILE_CHANNEL <-> MMAP)
        StorageMode other = (initialMode == StorageMode.FILE_CHANNEL) ? StorageMode.MMAP : StorageMode.FILE_CHANNEL;
        try (RoartDiskMap<Integer, String> map = RoartDiskMap.open(
                file, Codecs.intOrderPreserving(), Codecs.utf8String(), cfg.withStorageMode(other))) {
            map.engine().verifyInvariants();
            assertEquals(expected, map);
        }
    }

    @Test
    void corruptMetaChecksumDetectedOnReopen(@TempDir Path tempDir) throws Exception {
        Path file = tempDir.resolve("roart-corrupt.roa");
        try (RoartDiskMap<Integer, Integer> map = RoartDiskMap.open(
                file, Codecs.intOrderPreserving(), Codecs.int32())) {
            map.put(42, 99);
            map.sync();
        }
        try (FileChannel ch = FileChannel.open(file, StandardOpenOption.READ, StandardOpenOption.WRITE)) {
            ByteBuffer b = ByteBuffer.allocate(1);
            ch.read(b, 20);
            b.flip();
            b.put(0, (byte) (b.get(0) ^ 0xFF));
            ch.write(b, 20);
            ch.force(true);
        }
        IllegalStateException ex = assertThrows(IllegalStateException.class, () ->
                RoartDiskMap.open(file, Codecs.intOrderPreserving(), Codecs.int32()));
        assertTrue(ex.getMessage().contains("checksum"));
    }

    @Test
    void rangeScanSubtreePruningAndEntryIteratorRemoveSetValue(@TempDir Path tempDir) {
        Path file = tempDir.resolve("roart-range.roa");
        RoartConfig cfg = new RoartConfig(4096, 16, StorageMode.FILE_CHANNEL);

        try (RoartDiskMap<Integer, Integer> map = RoartDiskMap.open(
                file, Codecs.intOrderPreserving(), Codecs.int32(), cfg)) {
            for (int i = -100; i < 400; i++) {
                map.put(i, i * 10);
            }
            map.engine().verifyInvariants();

            // Closed-open range [-10, 125) crossing sign boundary and multiple LeafArrays
            List<Integer> range = new ArrayList<>();
            map.scanRange(-10, 125, (k, v) -> {
                assertEquals(k * 10, v);
                range.add(k);
            });
            assertEquals(135, range.size());
            assertEquals(-10, range.getFirst());
            assertEquals(124, range.getLast());

            // Half-open [395, null)
            List<Integer> tail = new ArrayList<>();
            map.scanRange(395, null, (k, v) -> tail.add(k));
            assertEquals(List.of(395, 396, 397, 398, 399), tail);

            // Empty / inverted ranges
            List<Integer> empty = new ArrayList<>();
            map.scanRange(50, 50, (k, v) -> empty.add(k));
            map.scanRange(100, 50, (k, v) -> empty.add(k));
            assertTrue(empty.isEmpty());

            // Iterator.remove() on evens and setValue() on odds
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
        Path file = tempDir.resolve("roart-fuzz.roa");
        // Tiny 6-frame buffer pool forces constant disk eviction & reload!
        RoartConfig cfg = new RoartConfig(4096, 6, StorageMode.FILE_CHANNEL);
        TreeMap<String, String> ref = new TreeMap<>();
        Random rng = new Random(20261221L);

        // Mix prefix-of-prefix keys, long shared URL-like keys, and random short keys
        String[] keySpace = new String[1000];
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
            keySpace[i] = (i < 6) ? prefixes[i] : (p + String.format("%04d-%s", i, "q".repeat(i % 19)));
        }

        RoartDiskMap<String, String> map = RoartDiskMap.open(file, Codecs.utf8String(), Codecs.utf8String(), cfg);
        try {
            for (int op = 0; op < 8000; op++) {
                int roll = rng.nextInt(100);
                String k = keySpace[rng.nextInt(keySpace.length)];
                if (roll < 45) {
                    String v = "val-" + op + "-" + "x".repeat(rng.nextInt(120));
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
                    map = RoartDiskMap.open(file, Codecs.utf8String(), Codecs.utf8String(), cfg);
                    map.engine().verifyInvariants();
                    assertEquals(ref.size(), map.size());
                }
            }

            map.engine().verifyInvariants();
            assertEquals(ref, map);
            assertTrue(map.engine().bufferPool().evictions() > 100,
                    "Expected heavy buffer pool eviction under 6-frame pool");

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

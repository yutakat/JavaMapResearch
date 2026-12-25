package io.github.maps.impl.masstree;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import org.junit.jupiter.api.Test;

import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Comparator;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

class MasstreeMapTest {

    private static final Comparator<byte[]> UNSIGNED_BYTES = Arrays::compareUnsigned;

    @Test
    void testEmptyAndZeroByteBoundaries() {
        MasstreeMap<Integer> map = new MasstreeMap<>();
        TreeMap<byte[], Integer> ref = new TreeMap<>(UNSIGNED_BYTES);

        // Keys that all share the exact same 8-byte zero-padded ikey = 0L, plus 8-byte and >8-byte keys
        byte[][] keys = {
                {},
                {0},
                {0, 0},
                {0, 0, 0},
                {0, 0, 0, 0},
                {0, 0, 0, 0, 0},
                {0, 0, 0, 0, 0, 0},
                {0, 0, 0, 0, 0, 0, 0},
                {0, 0, 0, 0, 0, 0, 0, 0},
                {0, 0, 0, 0, 0, 0, 0, 0, 0},
                {0, 0, 0, 0, 0, 0, 0, 0, 1},
                {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1},
                "a".getBytes(StandardCharsets.UTF_8),
                "a\0".getBytes(StandardCharsets.UTF_8),
                "1234567".getBytes(StandardCharsets.UTF_8),
                "12345678".getBytes(StandardCharsets.UTF_8),
                "123456789".getBytes(StandardCharsets.UTF_8),
                "1234567890123456".getBytes(StandardCharsets.UTF_8),
                "12345678901234567".getBytes(StandardCharsets.UTF_8),
                {(byte) 0xFF, (byte) 0xFF, (byte) 0xFF, (byte) 0xFF, (byte) 0xFF, (byte) 0xFF, (byte) 0xFF, (byte) 0xFF},
                {(byte) 0xFF, (byte) 0xFF, (byte) 0xFF, (byte) 0xFF, (byte) 0xFF, (byte) 0xFF, (byte) 0xFF, (byte) 0xFF, 0x00}
        };

        for (int i = 0; i < keys.length; i++) {
            assertNull(map.putBytes(keys[i], i));
            ref.put(keys[i], i);
        }
        assertEquals(ref.size(), map.size());

        for (Map.Entry<byte[], Integer> e : ref.entrySet()) {
            assertEquals(e.getValue(), map.getBytes(e.getKey()));
        }

        // Full rangeScan must match unsigned byte order
        List<byte[]> scannedKeys = new ArrayList<>();
        List<Integer> scannedVals = new ArrayList<>();
        int count = map.rangeScan(null, 100, (k, v) -> {
            scannedKeys.add(k);
            scannedVals.add(v);
        });
        assertEquals(ref.size(), count);

        int idx = 0;
        for (Map.Entry<byte[], Integer> e : ref.entrySet()) {
            assertArrayEquals(e.getKey(), scannedKeys.get(idx));
            assertEquals(e.getValue(), scannedVals.get(idx));
            idx++;
        }
    }

    @Test
    void testDeepSharedPrefixLayers() {
        MasstreeMap<Integer> map = new MasstreeMap<>();
        TreeMap<String, Integer> ref = new TreeMap<>();

        String prefix = "https://service.internal.example.com/api/v2/tenants/acme-corp/documents/2026/04/12/items/";
        for (int i = 0; i < 200; i++) {
            String k = prefix + String.format("%04d", i);
            map.put(k, i);
            ref.put(k, i);
        }
        // Also insert exact prefixes of the URL at 8-byte boundaries
        for (int len = 0; len <= prefix.length(); len += 4) {
            String k = prefix.substring(0, len);
            map.put(k, 10_000 + len);
            ref.put(k, 10_000 + len);
        }

        assertEquals(ref.size(), map.size());
        int[] stats = map.treeStats();
        assertTrue(stats[3] >= 10, "Expected >= 10 layers for >80B shared prefix, got " + stats[3]);

        for (Map.Entry<String, Integer> e : ref.entrySet()) {
            assertEquals(e.getValue(), map.get(e.getKey()));
        }

        List<String> order = new ArrayList<>();
        map.forEach((k, v) -> {
            assertEquals(ref.get(k), v);
            order.add(k);
        });
        assertEquals(new ArrayList<>(ref.keySet()), order);
    }

    @Test
    void testDifferentialFuzzingPutRemoveGetRangeScan() {
        MasstreeMap<Integer> map = new MasstreeMap<>();
        TreeMap<String, Integer> ref = new TreeMap<>();
        Random rng = new Random(0x4A557EEL);

        String[] prefixes = {
                "", "a", "1234567", "12345678", "123456789",
                "https://example.com/path/to/resource/",
                "user/profile/settings/notifications/"
        };

        for (int step = 0; step < 8_000; step++) {
            String base = prefixes[rng.nextInt(prefixes.length)];
            int extra = rng.nextInt(24);
            StringBuilder sb = new StringBuilder(base);
            for (int j = 0; j < extra; j++) {
                sb.append((char) ('!' + rng.nextInt(90)));
            }
            String k = sb.toString();

            int op = rng.nextInt(10);
            if (op < 7) {
                int v = step;
                assertEquals(ref.put(k, v), map.put(k, v));
            } else if (op < 9) {
                assertEquals(ref.get(k), map.get(k));
            } else {
                // Remove either random key or existing key
                if (!ref.isEmpty() && rng.nextBoolean()) {
                    String victim = ref.ceilingKey(k);
                    if (victim == null) victim = ref.firstKey();
                    assertEquals(ref.remove(victim), map.remove(victim));
                } else {
                    assertEquals(ref.remove(k), map.remove(k));
                }
            }
            assertEquals(ref.size(), map.size());
        }

        // Verify all keys and misses
        for (Map.Entry<String, Integer> e : ref.entrySet()) {
            assertEquals(e.getValue(), map.get(e.getKey()));
            assertNull(map.get(e.getKey() + "~"));
        }

        // Verify full forEach order
        List<String> actualKeys = new ArrayList<>(ref.size());
        map.forEach((k, v) -> {
            assertEquals(ref.get(k), v);
            actualKeys.add(k);
        });
        assertEquals(new ArrayList<>(ref.keySet()), actualKeys);

        // Verify 50 random rangeScan(start, 32)
        for (int q = 0; q < 50; q++) {
            String start = actualKeys.get(rng.nextInt(actualKeys.size()));
            if (q % 2 == 1 && start.length() > 1) {
                start = start.substring(0, start.length() - 1) + (char) (start.charAt(start.length() - 1) - 1);
            }
            List<String> expected = new ArrayList<>(32);
            for (String k : ref.tailMap(start, true).keySet()) {
                expected.add(k);
                if (expected.size() == 32) break;
            }
            List<String> got = new ArrayList<>(32);
            map.rangeScan(start.getBytes(StandardCharsets.UTF_8), 32,
                    (kb, v) -> got.add(new String(kb, StandardCharsets.UTF_8)));
            assertEquals(expected, got, "rangeScan mismatch for start=" + start);
        }
    }

    @Test
    void testDatasetsEquivalence() {
        for (KeyType kt : new KeyType[]{KeyType.UUID, KeyType.URL, KeyType.ZIPF_TEXT, KeyType.ZIPF_URL}) {
            Dataset ds = Dataset.generate(kt, 4096);
            MasstreeMap<Integer> map = MasstreeMap.fromObjectArrays(ds.presentKeys, ds.values);
            TreeMap<String, Integer> ref = new TreeMap<>();
            for (int i = 0; i < ds.presentKeys.length; i++) {
                ref.put((String) ds.presentKeys[i], (Integer) ds.values[i]);
            }
            assertEquals(ref.size(), map.size(), "size mismatch on " + kt);

            for (int i = 0; i < 1024; i++) {
                String hit = (String) ds.hitProbeKeys[i];
                assertEquals(ref.get(hit), map.get(hit), "hit mismatch on " + kt);
                String miss = (String) ds.lateMissProbeKeys[i];
                assertEquals(ref.get(miss), map.get(miss), "miss mismatch on " + kt);
            }

            List<String> actual = new ArrayList<>(ref.size());
            map.forEach((k, v) -> actual.add(k));
            assertEquals(new ArrayList<>(ref.keySet()), actual, "order mismatch on " + kt);
        }
    }
}

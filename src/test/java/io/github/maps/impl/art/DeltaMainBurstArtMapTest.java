package io.github.maps.impl.art;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import org.junit.jupiter.api.Test;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

class DeltaMainBurstArtMapTest {

    @Test
    void testTombstonesOverwritesAndCompaction() {
        DeltaMainBurstArtMap<Integer> map = new DeltaMainBurstArtMap<>(64, 0.0, true);
        TreeMap<String, Integer> ref = new TreeMap<>();

        for (int i = 0; i < 200; i++) {
            String k = String.format("key-%04d", i);
            assertEquals(ref.put(k, i), map.put(k, i));
        }
        map.compact();
        assertEquals(0, map.deltaSize());
        assertEquals(200, map.mainSize());
        assertEquals(ref.size(), map.size());

        // Overwrite some, delete some, re-insert some, insert new ones
        for (int i = 0; i < 50; i++) {
            String k = String.format("key-%04d", i);
            assertEquals(ref.put(k, i + 1000), map.put(k, i + 1000));
        }
        for (int i = 50; i < 100; i++) {
            String k = String.format("key-%04d", i);
            assertEquals(ref.remove(k), map.remove(k));
            assertNull(map.get(k));
            assertFalse(map.containsKey(k));
            assertNull(map.remove(k)); // idempotent delete of tombstoned key
        }
        // Re-insert half of the deleted keys
        for (int i = 50; i < 75; i++) {
            String k = String.format("key-%04d", i);
            assertEquals(ref.put(k, i + 2000), map.put(k, i + 2000));
        }
        // Insert brand new keys and remove one of them before compact
        assertNull(map.put("aaa-new", 9999));
        ref.put("aaa-new", 9999);
        assertNull(map.put("zzz-temp", 8888));
        assertEquals(8888, map.remove("zzz-temp"));
        assertNull(map.get("zzz-temp"));

        assertEquals(ref.size(), map.size());
        verifyMatchesRef(map, ref);

        // Now compact and re-verify!
        map.compact();
        assertEquals(0, map.deltaSize());
        assertEquals(ref.size(), map.mainSize());
        assertEquals(ref.size(), map.size());
        verifyMatchesRef(map, ref);
    }

    @Test
    void testDifferentialFuzzWithAutoCompact() {
        DeltaMainBurstArtMap<Integer> map = new DeltaMainBurstArtMap<>(64, 0.10, true);
        TreeMap<String, Integer> ref = new TreeMap<>();
        Random rng = new Random(0xDE17A123L);

        // Seed base
        for (int i = 0; i < 2000; i++) {
            String k = "u/" + (rng.nextInt(50)) + "/" + String.format("%06d", rng.nextInt(100_000));
            assertEquals(ref.put(k, i), map.put(k, i));
        }
        map.compact();

        // Mix puts, overwrites, removes, gets across multiple auto-compactions
        for (int step = 0; step < 6000; step++) {
            String k = "u/" + (rng.nextInt(50)) + "/" + String.format("%06d", rng.nextInt(10_000));
            int op = rng.nextInt(10);
            if (op < 5) {
                assertEquals(ref.put(k, step), map.put(k, step));
            } else if (op < 8) {
                assertEquals(ref.get(k), map.get(k));
            } else {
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

        assertTrue(map.mergeCount() >= 2, "Expected auto-compactions, got " + map.mergeCount());
        verifyMatchesRef(map, ref);

        map.compact();
        verifyMatchesRef(map, ref);
    }

    @Test
    void testDatasetBasePlus5PercentDelta() {
        for (KeyType kt : new KeyType[]{KeyType.UUID, KeyType.URL, KeyType.ZIPF_TEXT}) {
            Dataset ds = Dataset.generate(kt, 4096);
            DeltaMainBurstArtMap<Integer> map = DeltaMainBurstArtMap.fromObjectArrays(ds.presentKeys, ds.values, 0.25, true);
            TreeMap<String, Integer> ref = new TreeMap<>();
            for (int i = 0; i < ds.presentKeys.length; i++) {
                ref.put((String) ds.presentKeys[i], (Integer) ds.values[i]);
            }

            // Apply 5% live mutations (updates + deletes + inserts)
            for (int i = 0; i < 100; i++) {
                String k = (String) ds.presentKeys[i];
                assertEquals(ref.put(k, i + 90_000), map.put(k, i + 90_000));
            }
            for (int i = 100; i < 150; i++) {
                String k = (String) ds.presentKeys[i];
                assertEquals(ref.remove(k), map.remove(k));
            }
            for (int i = 0; i < 60; i++) {
                String k = (String) ds.lateMissProbeKeys[i];
                assertEquals(ref.put(k, i + 80_000), map.put(k, i + 80_000));
            }

            verifyMatchesRef(map, ref);
            map.compact();
            verifyMatchesRef(map, ref);
        }
    }

    private static void verifyMatchesRef(DeltaMainBurstArtMap<Integer> map, TreeMap<String, Integer> ref) {
        assertEquals(ref.size(), map.size());
        for (Map.Entry<String, Integer> e : ref.entrySet()) {
            assertEquals(e.getValue(), map.get(e.getKey()), "get mismatch for " + e.getKey());
        }
        List<String> actual = new ArrayList<>(ref.size());
        map.forEach((k, v) -> {
            assertEquals(ref.get(k), v, "forEach value mismatch for " + k);
            actual.add(k);
        });
        assertEquals(new ArrayList<>(ref.keySet()), actual, "forEach order mismatch");
    }
}

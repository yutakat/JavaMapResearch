package io.github.maps.impl.art;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.BurstArtMap.SuffixMode;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;
import org.junit.jupiter.params.provider.ValueSource;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

class WideBurstArtMapTest {

    @ParameterizedTest
    @ValueSource(ints = {4, 16, 32, 64})
    void randomizedPutRemoveCompactMatchesTreeMap(int burstLimit) {
        WideBurstArtMap<Integer> map = new WideBurstArtMap<>(burstLimit);
        TreeMap<String, Integer> ref = new TreeMap<>();
        Random rng = new Random(0x71DE_B045L + burstLimit);

        String[] prefixes = {"", "p", "https://api.test/v1/", "https://api.test/v2/", "k:"};
        List<String> pool = new ArrayList<>();
        for (int i = 0; i < 800; i++) {
            String p = prefixes[rng.nextInt(prefixes.length)];
            int len = rng.nextInt(18);
            StringBuilder sb = new StringBuilder(p);
            for (int j = 0; j < len; j++) sb.append((char) (33 + rng.nextInt(90)));
            pool.add(sb.toString());
        }

        for (int op = 0; op < 6000; op++) {
            String k = pool.get(rng.nextInt(pool.size()));
            int act = rng.nextInt(10);
            if (act < 6) {
                assertEquals(ref.put(k, op), map.put(k, op));
            } else if (act < 8) {
                assertEquals(ref.get(k), map.get(k));
                assertEquals(ref.containsKey(k), map.containsKey(k));
            } else {
                assertEquals(ref.remove(k), map.remove(k));
            }
            assertEquals(ref.size(), map.size());
            if (op == 2500) {
                map.compact();
                assertMapEquals(ref, map);
            }
        }
        assertMapEquals(ref, map);

        // Drain completely
        for (String k : new ArrayList<>(ref.keySet())) {
            assertEquals(ref.remove(k), map.remove(k));
        }
        assertTrue(map.isEmpty());
    }

    @Test
    void fullFanoutGrowthAndShrinkAcrossNode8_32_128P_256() {
        WideBurstArtMap<Integer> map = new WideBurstArtMap<>(4);
        TreeMap<String, Integer> ref = new TreeMap<>();
        List<String> keys = new ArrayList<>();
        keys.add("p"); // b == 0
        for (int c = 2; c < 128; c++) keys.add("p" + (char) c + "tail");
        for (int cp = 0x00A0; cp < 0x0400; cp += 3) keys.add("p" + (char) cp + "u");
        Collections.shuffle(keys, new Random(77));
        for (int i = 0; i < keys.size(); i++) {
            assertEquals(ref.put(keys.get(i), i), map.put(keys.get(i), i));
        }
        assertEquals(ref.size(), map.size());
        for (Map.Entry<String, Integer> e : ref.entrySet()) {
            assertEquals(e.getValue(), map.get(e.getKey()));
        }
        map.compact();
        for (Map.Entry<String, Integer> e : ref.entrySet()) {
            assertEquals(e.getValue(), map.get(e.getKey()));
        }
        Collections.reverse(keys);
        for (String k : keys) {
            assertEquals(ref.remove(k), map.remove(k));
            assertNull(map.get(k));
        }
        assertTrue(map.isEmpty());
    }

    @ParameterizedTest
    @EnumSource(SuffixMode.class)
    void compactAndFromStringArenaArtAllSuffixModes(SuffixMode mode) {
        Dataset ds = Dataset.generate(KeyType.URL, 4096);
        StringArenaArtMap<Object> art = StringArenaArtMap.fromObjectArrays(ds.presentKeys, ds.values);
        WideBurstArtMap<Object> map = WideBurstArtMap.fromStringArenaArt(art, 64, mode);
        TreeMap<String, Object> ref = new TreeMap<>();
        for (int i = 0; i < ds.presentKeys.length; i++) ref.put((String) ds.presentKeys[i], ds.values[i]);

        assertEquals(mode, map.suffixMode());
        assertMapEquals(ref, map);

        // Post-compaction mutations + late misses
        for (int i = 0; i < 150; i++) {
            String nk = "https://example.org/wide-burst/item-" + i;
            assertNull(map.put(nk, 800_000 + i));
            ref.put(nk, 800_000 + i);
        }
        for (int i = 0; i < 50; i++) {
            String rk = (String) ds.presentKeys[i * 29 + 1];
            assertEquals(ref.remove(rk), map.remove(rk));
        }
        assertMapEquals(ref, map);
        for (int i = 0; i < 256; i++) {
            assertNull(map.get(ds.lateMissProbeKeys[i]));
        }
    }

    @Test
    void deferredFoldBuildsPureWideArtThenCompactsToNodeWh() {
        Dataset ds = Dataset.generate(KeyType.ZIPF_TEXT, 4096);
        WideBurstArtMap<Object> map = WideBurstArtMap.fromObjectArrays(ds.presentKeys, ds.values, 64, true);
        TreeMap<String, Object> ref = new TreeMap<>();
        for (int i = 0; i < ds.presentKeys.length; i++) {
            ref.put((String) ds.presentKeys[i], ds.values[i]);
        }
        assertTrue(map.isDeferredFold());
        assertEquals(0, map.nodeStats()[0], "deferredFold must not allocate NodeWH before compact()");
        assertMapEquals(ref, map);

        map.compact();
        assertFalse(map.isDeferredFold());
        assertTrue(map.nodeStats()[0] > 0, "compact() should fold small subtrees into NodeWH");
        assertMapEquals(ref, map);
    }

    private static <V> void assertMapEquals(TreeMap<String, V> ref, WideBurstArtMap<V> map) {
        assertEquals(ref.size(), map.size());
        for (Map.Entry<String, V> e : ref.entrySet()) {
            assertTrue(map.containsKey(e.getKey()), "missing: " + e.getKey());
            assertEquals(e.getValue(), map.get(e.getKey()), "val mismatch: " + e.getKey());
        }
        List<String> expected = new ArrayList<>(ref.keySet());
        List<String> actual = new ArrayList<>(map.size());
        map.forEach((k, v) -> {
            assertEquals(ref.get(k), v);
            actual.add(k);
        });
        assertEquals(expected, actual, "forEach order mismatch");
    }
}

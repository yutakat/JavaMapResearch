package io.github.maps.impl.art;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.WideArenaArtMap.NodeProfile;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

class WideArenaArtMapTest {

    @ParameterizedTest
    @EnumSource(NodeProfile.class)
    void fullFanoutGrowthAndShrink0To256WithPrefixZeroEdge(NodeProfile profile) {
        WideArenaArtMap<Integer> map = new WideArenaArtMap<>(profile);
        TreeMap<String, Integer> ref = new TreeMap<>();

        // Include exact prefix "p" (virtual byte 0x00) + 125 printable ASCII + UTF-8 chars -> exercises EVERY tier up to Node256!
        List<String> keys = new ArrayList<>();
        keys.add("p"); // b == 0 at depth 1!
        for (int c = 2; c < 128; c++) {
            keys.add("p" + (char) c + "tail");
        }
        // Add non-ASCII chars so UTF-8 first bytes (0xC2..0xF4) + escaped bytes exercise upper bitmap words [2..3] and Node256!
        for (int cp = 0x00A0; cp < 0x0400; cp += 3) {
            keys.add("p" + (char) cp + "u");
        }
        // Also test a pure fast-ASCII high-fanout node (94 children -> Node64P/V -> Node128P / Node256)
        WideArenaArtMap<Integer> asciiMap = new WideArenaArtMap<>(profile);
        TreeMap<String, Integer> asciiRef = new TreeMap<>();
        asciiMap.put("a", -1);
        asciiRef.put("a", -1);
        for (int c = 33; c <= 126; c++) {
            String k = "a" + (char) c + "z";
            asciiMap.put(k, c);
            asciiRef.put(k, c);
        }
        assertMapEquals(asciiRef, asciiMap);
        // Remove in shuffled order down to empty
        List<String> asciiKeys = new ArrayList<>(asciiRef.keySet());
        Collections.shuffle(asciiKeys, new Random(42 + profile.ordinal()));
        for (String k : asciiKeys) {
            assertEquals(asciiRef.remove(k), asciiMap.remove(k));
            assertEquals(asciiRef.size(), asciiMap.size());
        }
        assertTrue(asciiMap.isEmpty());

        // Now full UTF-8 0..256 sweep
        Collections.shuffle(keys, new Random(1234 + profile.ordinal()));
        for (int i = 0; i < keys.size(); i++) {
            String k = keys.get(i);
            assertEquals(ref.put(k, i), map.put(k, i));
        }
        assertEquals(ref.size(), map.size());
        for (Map.Entry<String, Integer> e : ref.entrySet()) {
            assertEquals(e.getValue(), map.get(e.getKey()));
        }
        // Remove all in reverse order to trigger every shrink transition (256 -> 128P/64P/64V/48 -> 32/16 -> 8/4 -> 1 -> 0)
        Collections.reverse(keys);
        for (String k : keys) {
            assertEquals(ref.remove(k), map.remove(k));
            assertNull(map.get(k));
            assertEquals(ref.size(), map.size());
        }
        assertTrue(map.isEmpty());
    }

    @ParameterizedTest
    @EnumSource(NodeProfile.class)
    void randomizedFuzzMatchesTreeMap(NodeProfile profile) {
        WideArenaArtMap<Integer> map = new WideArenaArtMap<>(profile);
        TreeMap<String, Integer> ref = new TreeMap<>();
        Random rng = new Random(0x71DE_A270L + profile.ordinal());

        String[] prefixes = {"", "a", "ab", "https://api.test/v1/", "https://api.test/v2/", "k:"};
        List<String> pool = new ArrayList<>();
        for (int i = 0; i < 800; i++) {
            String p = prefixes[rng.nextInt(prefixes.length)];
            int len = rng.nextInt(18);
            StringBuilder sb = new StringBuilder(p);
            for (int j = 0; j < len; j++) {
                sb.append((char) (33 + rng.nextInt(90)));
            }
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
        }
        assertMapEquals(ref, map);
    }

    @ParameterizedTest
    @EnumSource(NodeProfile.class)
    void datasetEquivalenceAcrossKeyTypes(NodeProfile profile) {
        for (KeyType kt : new KeyType[]{KeyType.UUID, KeyType.URL, KeyType.ZIPF_TEXT, KeyType.ZIPF_URL}) {
            Dataset ds = Dataset.generate(kt, 2048);
            WideArenaArtMap<Object> map = WideArenaArtMap.fromObjectArrays(ds.presentKeys, ds.values, profile);
            TreeMap<String, Object> ref = new TreeMap<>();
            for (int i = 0; i < ds.presentKeys.length; i++) {
                ref.put((String) ds.presentKeys[i], ds.values[i]);
            }
            assertMapEquals(ref, map);
            for (int i = 0; i < 256; i++) {
                assertNull(map.get(ds.missProbeKeys[i]));
                assertNull(map.get(ds.lateMissProbeKeys[i]));
            }
        }
    }

    private static <V> void assertMapEquals(TreeMap<String, V> ref, WideArenaArtMap<V> map) {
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

package io.github.maps.impl.wormhole;

import org.junit.jupiter.api.Test;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Targeted unit, corner-case, and randomized fuzz tests for {@link WormholeMap}.
 */
class WormholeMapTest {

    @Test
    void emptyNulPrefixAndUnicodeStrings() {
        WormholeMap<String, Integer> map = WormholeMap.forStrings();
        String[] keys = {
                "", "\0", "\0\0", "\0a", "\1", "\1\0",
                "a", "a\0", "a\0b", "ab", "ab\0", "abc", "abd",
                "app", "apple", "apricot", "ba", "ban", "banana", "cat",
                "café", "café!", "日本語", "日本語テスト", "🚀", "🚀🔥"
        };
        Map<String, Integer> ref = new HashMap<>();
        for (int i = 0; i < keys.length; i++) {
            assertNull(map.put(keys[i], i));
            ref.put(keys[i], i);
        }
        assertEquals(ref.size(), map.size());
        for (Map.Entry<String, Integer> e : ref.entrySet()) {
            assertTrue(map.containsKey(e.getKey()));
            assertEquals(e.getValue(), map.get(e.getKey()));
        }
        assertFalse(map.containsKey("absent"));
        assertFalse(map.containsKey("appl"));
        assertNull(map.get(12345)); // Wrong key type must safely return null
        assertNull(map.remove(12345));

        // Verify strictly ascending encoded order via forEach
        List<String> visited = new ArrayList<>();
        map.forEach((k, v) -> visited.add(k));
        assertEquals(ref.size(), visited.size());
        for (int i = 1; i < visited.size(); i++) {
            assertTrue(WormholeKeyEncoder.STRING.compare(visited.get(i - 1), visited.get(i)) < 0,
                    "Out of order: " + visited.get(i - 1) + " vs " + visited.get(i));
        }

        // Bulk build equivalence on the same tricky keys
        Integer[] vals = new Integer[keys.length];
        for (int i = 0; i < keys.length; i++) {
            vals[i] = i;
        }
        WormholeMap<String, Integer> bulk = WormholeMap.fromArrays(keys, vals);
        assertEquals(ref, bulk);
        assertEquals(map, bulk);
    }

    @Test
    void dynamicSplitsMergesAndHeadDrain() {
        WormholeMap<Integer, String> map = WormholeMap.forIntegers();
        TreeMap<Integer, String> ref = new TreeMap<>();
        Random rng = new Random(20261209L);

        // Insert 4,000 random integers (including MIN_VALUE / MAX_VALUE / negatives / 0)
        int[] edgeKeys = {Integer.MIN_VALUE, Integer.MIN_VALUE + 1, -1, 0, 1, Integer.MAX_VALUE - 1, Integer.MAX_VALUE};
        for (int k : edgeKeys) {
            map.put(k, "v" + k);
            ref.put(k, "v" + k);
        }
        for (int i = 0; i < 4_000; i++) {
            int k = rng.nextInt();
            String v = "val-" + i;
            assertEquals(ref.put(k, v), map.put(k, v));
        }
        assertTrue(map.leafCount() >= 60, "Expected many splits, got " + map.leafCount());
        assertEquals(ref.size(), map.size());
        assertEquals(ref, map);

        // Verify strictly sorted iteration matches TreeMap key-for-key
        List<Integer> mapOrder = new ArrayList<>(map.size());
        map.forEach((k, v) -> mapOrder.add(k));
        assertEquals(new ArrayList<>(ref.keySet()), mapOrder);

        // Drain the smallest 500 keys first (exercises head-leaf drain + head.mergeFrom(head.next)!)
        List<Integer> sortedKeys = new ArrayList<>(ref.keySet());
        for (int i = 0; i < 500; i++) {
            Integer k = sortedKeys.get(i);
            assertEquals(ref.remove(k), map.remove(k));
        }
        assertEquals(ref, map);

        // Delete almost all remaining keys in random order until empty
        List<Integer> remaining = new ArrayList<>(ref.keySet());
        java.util.Collections.shuffle(remaining, rng);
        for (int i = 0; i < remaining.size(); i++) {
            Integer k = remaining.get(i);
            assertEquals(ref.remove(k), map.remove(k));
            if (i % 500 == 0) {
                assertEquals(ref.size(), map.size());
                // Spot check a few surviving keys
                for (int j = i + 1; j < Math.min(remaining.size(), i + 10); j++) {
                    Integer sk = remaining.get(j);
                    assertEquals(ref.get(sk), map.get(sk));
                }
            }
        }
        assertTrue(map.isEmpty());
        assertEquals(0, map.leafCount());

        // Re-insert after full drain
        for (int i = 0; i < 300; i++) {
            assertNull(map.put(i * 17, "re-" + i));
        }
        assertEquals(300, map.size());
        for (int i = 0; i < 300; i++) {
            assertEquals("re-" + i, map.get(i * 17));
        }
    }

    @Test
    void bulkBuildDuplicatesAndNullValues() {
        String[] keys = {"b", "a", "c", "a", "b", "d"};
        String[] vals = {"v1", "v2", null, "v4", "v5", "v6"};

        WormholeMap<String, String> map = WormholeMap.fromArrays(keys, vals);
        assertEquals(4, map.size());
        assertEquals("v4", map.get("a"));
        assertEquals("v5", map.get("b"));
        assertTrue(map.containsKey("c"));
        assertNull(map.get("c"));
        assertEquals("v6", map.get("d"));

        // Null value update & removal
        assertNull(map.put("c", "now-non-null"));
        assertEquals("now-non-null", map.get("c"));
        assertEquals("now-non-null", map.put("c", null));
        assertTrue(map.containsKey("c"));
        assertNull(map.remove("c"));
        assertFalse(map.containsKey("c"));

        assertThrows(NullPointerException.class, () -> map.put(null, "x"));
    }

    @Test
    void longKeysAndBulkEquivalence() {
        int n = 2_000;
        Random rng = new Random(77L);
        Long[] keys = new Long[n];
        String[] vals = new String[n];
        TreeMap<Long, String> ref = new TreeMap<>();
        for (int i = 0; i < n; i++) {
            long k = (i == 0) ? Long.MIN_VALUE : (i == 1 ? Long.MAX_VALUE : rng.nextLong());
            keys[i] = k;
            vals[i] = "L-" + i;
            ref.put(k, vals[i]);
        }
        WormholeMap<Long, String> bulk = WormholeMap.fromArrays(keys, vals);
        assertEquals(ref, bulk);
        List<Long> order = new ArrayList<>();
        bulk.forEach((k, v) -> order.add(k));
        assertEquals(new ArrayList<>(ref.keySet()), order);
    }

    @Test
    void randomizedFuzzStringsWithSharedPrefixes() {
        WormholeMap<String, Integer> map = WormholeMap.forStrings();
        TreeMap<String, Integer> ref = new TreeMap<>();
        Random rng = new Random(99991L);
        String[] prefixes = {"", "a", "ap", "app", "apple", "ba", "ban", "key-p-", "key-p-000"};
        String[] pool = new String[600];
        for (int i = 0; i < pool.length; i++) {
            String p = prefixes[i % prefixes.length];
            pool[i] = p + (i / prefixes.length) + ((i % 7 == 0) ? "" : ("-" + (i * 31 % 97)));
        }

        for (int step = 0; step < 20_000; step++) {
            String k = pool[rng.nextInt(pool.length)];
            int op = rng.nextInt(10);
            if (op < 5) {
                int v = step;
                assertEquals(ref.put(k, v), map.put(k, v), "put mismatch at step " + step + " key=" + k);
            } else if (op < 8) {
                assertEquals(ref.remove(k), map.remove(k), "remove mismatch at step " + step + " key=" + k);
            } else {
                assertEquals(ref.get(k), map.get(k), "get mismatch at step " + step + " key=" + k);
                assertEquals(ref.containsKey(k), map.containsKey(k));
            }
            if (step % 2_000 == 0) {
                assertEquals(ref.size(), map.size());
                List<String> actual = new ArrayList<>(map.size());
                map.forEach((ek, ev) -> {
                    actual.add(ek);
                    assertEquals(ref.get(ek), ev);
                });
                assertEquals(new ArrayList<>(ref.keySet()), actual);
            }
        }
        assertEquals(ref, map);
    }

    @Test
    void longSharedPrefixBeyond16Bytes() {
        // Exercises routeGeneral (> 16-byte anchors), split, merge, and getChildGeneral
        WormholeMap<String, Integer> map = WormholeMap.forStrings();
        TreeMap<String, Integer> ref = new TreeMap<>();
        String common = "very-long-shared-prefix-24ch-";
        for (int i = 0; i < 600; i++) {
            String k = common + String.format("%06d", i);
            assertNull(map.put(k, i));
            ref.put(k, i);
        }
        assertTrue(map.maxAnchorLen() > 16, "Expected maxAnchorLen > 16, got " + map.maxAnchorLen());
        assertEquals(ref, map);
        for (int i = 0; i < 600; i++) {
            String k = common + String.format("%06d", i);
            assertEquals(i, map.get(k));
            assertNull(map.get(common + String.format("%06d", i) + "-miss"));
        }
        // Delete half to exercise >16-byte anchor merge + deleteAnchor
        for (int i = 0; i < 300; i++) {
            String k = common + String.format("%06d", i * 2);
            assertEquals(ref.remove(k), map.remove(k));
        }
        assertEquals(ref, map);
    }
}

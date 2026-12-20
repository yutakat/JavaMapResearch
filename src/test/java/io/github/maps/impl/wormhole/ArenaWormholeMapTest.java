package io.github.maps.impl.wormhole;

import org.junit.jupiter.api.Test;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Targeted unit, corner-case, and randomized fuzz tests for {@link ArenaWormholeMap}.
 */
class ArenaWormholeMapTest {

    @Test
    void emptyNulPrefixAndUnicodeStrings() {
        ArenaWormholeMap<String, Integer> map = ArenaWormholeMap.forStrings();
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
        assertNull(map.get(12345));
        assertNull(map.remove(12345));

        List<String> visited = new ArrayList<>();
        map.forEach((k, v) -> visited.add(k));
        assertEquals(ref.size(), visited.size());
        for (int i = 1; i < visited.size(); i++) {
            assertTrue(WormholeKeyEncoder.STRING.compare(visited.get(i - 1), visited.get(i)) < 0,
                    "Out of order: " + visited.get(i - 1) + " vs " + visited.get(i));
        }

        Integer[] vals = new Integer[keys.length];
        for (int i = 0; i < keys.length; i++) {
            vals[i] = i;
        }
        ArenaWormholeMap<String, Integer> bulk = ArenaWormholeMap.fromArrays(keys, vals);
        assertEquals(ref, bulk);
        assertEquals(map, bulk);
    }

    @Test
    void dynamicSplitsMergesHeadDrainAndFreeListReuse() {
        ArenaWormholeMap<Integer, String> map = ArenaWormholeMap.forIntegers();
        TreeMap<Integer, String> ref = new TreeMap<>();
        Random rng = new Random(20261217L);

        int[] edgeKeys = {Integer.MIN_VALUE, Integer.MIN_VALUE + 1, -1, 0, 1, Integer.MAX_VALUE - 1, Integer.MAX_VALUE};
        for (int k : edgeKeys) {
            map.put(k, "v" + k);
            ref.put(k, "v" + k);
        }
        // Insert 6,000 random integers (> 1 leaf chunk of 64 leaves = 4,096 capacity)
        for (int i = 0; i < 6_000; i++) {
            int k = rng.nextInt();
            String v = "val-" + i;
            assertEquals(ref.put(k, v), map.put(k, v));
        }
        assertTrue(map.leafCount() >= 90, "Expected many splits across chunks, got " + map.leafCount());
        assertEquals(ref.size(), map.size());
        assertEquals(ref, map);

        List<Integer> mapOrder = new ArrayList<>(map.size());
        map.forEach((k, v) -> mapOrder.add(k));
        assertEquals(new ArrayList<>(ref.keySet()), mapOrder);

        // Drain smallest 600 keys first (exercises head-leaf drain + mergeFrom)
        List<Integer> sortedKeys = new ArrayList<>(ref.keySet());
        for (int i = 0; i < 600; i++) {
            Integer k = sortedKeys.get(i);
            assertEquals(ref.remove(k), map.remove(k));
        }
        assertEquals(ref, map);

        // Delete all remaining keys in random order
        List<Integer> remaining = new ArrayList<>(ref.keySet());
        Collections.shuffle(remaining, rng);
        for (int i = 0; i < remaining.size(); i++) {
            Integer k = remaining.get(i);
            assertEquals(ref.remove(k), map.remove(k));
            if (i % 500 == 0) {
                assertEquals(ref.size(), map.size());
                for (int j = i + 1; j < Math.min(remaining.size(), i + 10); j++) {
                    Integer sk = remaining.get(j);
                    assertEquals(ref.get(sk), map.get(sk));
                }
            }
        }
        assertTrue(map.isEmpty());
        assertEquals(0, map.leafCount());

        // Re-insert 4,000 keys to heavily reuse freed leaf/meta handles
        for (int i = 0; i < 4_000; i++) {
            int k = i * 31 - 50_000;
            assertNull(map.put(k, "re-" + i));
            ref.put(k, "re-" + i);
        }
        assertEquals(ref, map);
    }

    @Test
    void bulkBuildFollowedBySplitsAcrossChunkBoundariesAndMetaPromotion() {
        // 5,000 entries -> bulk-builds > 1 chunk with a partially-sized final chunk.
        int n = 5_000;
        String[] keys = new String[n];
        Integer[] vals = new Integer[n];
        TreeMap<String, Integer> ref = new TreeMap<>();
        Random rng = new Random(424242L);
        for (int i = 0; i < n; i++) {
            // Diverse first bytes + shared prefixes to trigger Meta8/Meta16 -> MetaFull promotion
            char c0 = (char) ('a' + (i % 26));
            char c1 = (char) ('0' + ((i / 26) % 10));
            String k = c0 + "" + c1 + "-bulk-" + String.format("%06d", i * 3);
            keys[i] = k;
            vals[i] = i;
            ref.put(k, i);
        }
        ArenaWormholeMap<String, Integer> map = ArenaWormholeMap.fromArrays(keys, vals);
        assertEquals(ref, map);

        // Now insert 4,000 MORE keys dynamically so allocLeaf must grow the tightly-sized last chunk
        // and promote Meta8/Meta16 nodes to MetaFull in-place!
        for (int i = 0; i < 4_000; i++) {
            char c0 = (char) ('a' + (i % 26));
            char c1 = (char) ('A' + ((i / 26) % 26));
            String k = c0 + "" + c1 + "-extra-" + String.format("%06d", rng.nextInt(1_000_000));
            assertEquals(ref.put(k, 10_000 + i), map.put(k, 10_000 + i));
        }
        assertEquals(ref.size(), map.size());
        assertEquals(ref, map);

        List<String> order = new ArrayList<>(map.size());
        map.forEach((k, v) -> order.add(k));
        assertEquals(new ArrayList<>(ref.keySet()), order);
    }

    @Test
    void bulkBuildDuplicatesNullValuesAndIteratorRemove() {
        String[] keys = {"b", "a", "c", "a", "b", "d", "e", "f"};
        String[] vals = {"v1", "v2", null, "v4", "v5", "v6", "v7", "v8"};

        ArenaWormholeMap<String, String> map = ArenaWormholeMap.fromArrays(keys, vals);
        assertEquals(6, map.size());
        assertEquals("v4", map.get("a"));
        assertEquals("v5", map.get("b"));
        assertTrue(map.containsKey("c"));
        assertNull(map.get("c"));
        assertEquals("v6", map.get("d"));

        assertNull(map.put("c", "now-non-null"));
        assertEquals("now-non-null", map.get("c"));
        assertEquals("now-non-null", map.put("c", null));
        assertTrue(map.containsKey("c"));

        // Exercise EntryIterator.remove()
        Iterator<Map.Entry<String, String>> it = map.entrySet().iterator();
        while (it.hasNext()) {
            Map.Entry<String, String> e = it.next();
            if ("c".equals(e.getKey()) || "e".equals(e.getKey())) {
                it.remove();
            }
        }
        assertFalse(map.containsKey("c"));
        assertFalse(map.containsKey("e"));
        assertEquals(4, map.size());

        assertThrows(NullPointerException.class, () -> map.put(null, "x"));
    }

    @Test
    void longUrlSharedPrefixesBeyond100Bytes() {
        // Exercises routeLongAscii (> 16 B ASCII) and then switches to routeGeneral via Unicode insert
        ArenaWormholeMap<String, Integer> map = ArenaWormholeMap.forStrings();
        TreeMap<String, Integer> ref = new TreeMap<>();
        String common = "https://cdn.example-service.internal/api/v2/tenants/org-00042/workspaces/ws-prod/resources/items/";
        for (int i = 0; i < 1_000; i++) {
            String k = common + "bucket-" + String.format("%02d", i % 16) + "/doc-" + String.format("%06d", i);
            assertNull(map.put(k, i));
            ref.put(k, i);
        }
        assertTrue(map.maxAnchorLen() > 64, "Expected deep URL anchors > 64 B, got " + map.maxAnchorLen());
        assertEquals(ref, map);
        for (int i = 0; i < 1_000; i++) {
            String k = common + "bucket-" + String.format("%02d", i % 16) + "/doc-" + String.format("%06d", i);
            assertEquals(i, map.get(k));
            assertNull(map.get(k + "-miss"));
        }

        // Delete half to exercise >16-byte anchor merge + deleteAnchor
        for (int i = 0; i < 500; i++) {
            String k = common + "bucket-" + String.format("%02d", (i * 2) % 16) + "/doc-" + String.format("%06d", i * 2);
            assertEquals(ref.remove(k), map.remove(k));
        }
        assertEquals(ref, map);

        // Insert a non-ASCII key to transition allFastAscii -> false (routeGeneral)
        String unicodeKey = common + "日本語-doc";
        assertNull(map.put(unicodeKey, 99999));
        ref.put(unicodeKey, 99999);
        assertEquals(ref, map);
        assertEquals(99999, map.get(unicodeKey));
    }

    @Test
    void randomizedFuzzIntegersAndStrings30kSteps() {
        // 1) Integer fuzz
        {
            ArenaWormholeMap<Integer, Integer> map = ArenaWormholeMap.forIntegers();
            TreeMap<Integer, Integer> ref = new TreeMap<>();
            Random rng = new Random(1357911L);
            int[] pool = new int[1_200];
            for (int i = 0; i < pool.length; i++) {
                pool[i] = (i % 10 == 0) ? (i * 7 - 4000) : rng.nextInt();
            }
            for (int step = 0; step < 30_000; step++) {
                int k = pool[rng.nextInt(pool.length)];
                int op = rng.nextInt(10);
                if (op < 5) {
                    assertEquals(ref.put(k, step), map.put(k, step), "int put step " + step);
                } else if (op < 8) {
                    assertEquals(ref.remove(k), map.remove(k), "int remove step " + step);
                } else {
                    assertEquals(ref.get(k), map.get(k), "int get step " + step);
                }
                if (step % 5_000 == 0) {
                    assertEquals(ref.size(), map.size());
                    List<Integer> actual = new ArrayList<>(map.size());
                    map.forEach((ek, ev) -> {
                        actual.add(ek);
                        assertEquals(ref.get(ek), ev);
                    });
                    assertEquals(new ArrayList<>(ref.keySet()), actual);
                }
            }
            assertEquals(ref, map);
        }

        // 2) String fuzz with shared prefixes (0..40 bytes)
        {
            ArenaWormholeMap<String, Integer> map = ArenaWormholeMap.forStrings();
            TreeMap<String, Integer> ref = new TreeMap<>();
            Random rng = new Random(999911L);
            String[] prefixes = {
                    "", "a", "ap", "app", "apple", "ba", "ban",
                    "key-p-000", "very-long-shared-prefix-24ch-"
            };
            String[] pool = new String[900];
            for (int i = 0; i < pool.length; i++) {
                String p = prefixes[i % prefixes.length];
                pool[i] = p + (i / prefixes.length) + ((i % 7 == 0) ? "" : ("-" + (i * 31 % 97)));
            }
            for (int step = 0; step < 30_000; step++) {
                String k = pool[rng.nextInt(pool.length)];
                int op = rng.nextInt(10);
                if (op < 5) {
                    assertEquals(ref.put(k, step), map.put(k, step), "str put step " + step + " k=" + k);
                } else if (op < 8) {
                    assertEquals(ref.remove(k), map.remove(k), "str remove step " + step + " k=" + k);
                } else {
                    assertEquals(ref.get(k), map.get(k), "str get step " + step + " k=" + k);
                    assertEquals(ref.containsKey(k), map.containsKey(k));
                }
                if (step % 5_000 == 0) {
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
    }
}

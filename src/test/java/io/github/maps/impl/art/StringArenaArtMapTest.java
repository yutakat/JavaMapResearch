package io.github.maps.impl.art;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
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
 * Unit, edge-case, prefix/suffix, Unicode, compaction, and randomized fuzz tests for
 * {@link StringArenaArtMap}.
 */
class StringArenaArtMapTest {

    @Test
    void prefixChainsTerminatorEdgeAndReverseDelete() {
        StringArenaArtMap<Integer> map = new StringArenaArtMap<>();
        TreeMap<String, Integer> ref = new TreeMap<>();
        String[] keys = {"a", "ab", "abc", "abcd", "abce", "abcf", "abx", "b"};
        for (int i = 0; i < keys.length; i++) {
            assertNull(map.put(keys[i], i));
            ref.put(keys[i], i);
        }
        assertEquals(ref, map);
        // Delete longer keys first so Node4 collapses with surviving edge 0x00!
        for (int i = keys.length - 1; i >= 0; i--) {
            assertEquals(ref.remove(keys[i]), map.remove(keys[i]), "remove " + keys[i]);
            assertEquals(ref, map, "mismatch after removing " + keys[i]);
        }
        assertTrue(map.isEmpty());

        // Re-insert in reverse order (longest first -> bOld == 0 leaf split!)
        for (int i = keys.length - 1; i >= 0; i--) {
            assertNull(map.put(keys[i], i + 10));
            ref.put(keys[i], i + 10);
        }
        assertEquals(ref, map);
        for (String k : keys) {
            assertEquals(ref.remove(k), map.remove(k));
            assertEquals(ref, map);
        }
    }

    @Test
    void emptyNulControlCharsAndUnicodeTransition() {
        StringArenaArtMap<Integer> map = new StringArenaArtMap<>();
        Map<String, Integer> ref = new HashMap<>();

        // Start in fast-ASCII mode
        String[] ascii = {"alpha", "alphabet", "beta", "gamma", "delta"};
        for (int i = 0; i < ascii.length; i++) {
            assertNull(map.put(ascii[i], i));
            ref.put(ascii[i], i);
        }
        assertEquals(ref, map);

        // Transition live to general mode by inserting "", "\0", "\1", and Unicode
        String[] tricky = {
                "", "\0", "\0\0", "\0a", "\1", "\1\0", "\1\1", "a\0", "a\0b", "a\1b",
                "café", "café!", "日本語", "日本語テスト", "🚀", "🚀🔥"
        };
        for (int i = 0; i < tricky.length; i++) {
            assertNull(map.put(tricky[i], 100 + i));
            ref.put(tricky[i], 100 + i);
        }
        assertEquals(ref.size(), map.size());
        for (Map.Entry<String, Integer> e : ref.entrySet()) {
            assertTrue(map.containsKey(e.getKey()), "missing: " + e.getKey());
            assertEquals(e.getValue(), map.get(e.getKey()), "val mismatch: " + e.getKey());
        }
        assertEquals(ref, map);
        assertNull(map.get(12345));
        assertNull(map.remove(12345));

        // Verify null value support & iterator remove
        assertNull(map.put("null-val", null));
        ref.put("null-val", null);
        assertTrue(map.containsKey("null-val"));
        assertNull(map.get("null-val"));

        Iterator<Map.Entry<String, Integer>> it = map.entrySet().iterator();
        while (it.hasNext()) {
            Map.Entry<String, Integer> e = it.next();
            if ("日本語".equals(e.getKey()) || "\0\0".equals(e.getKey()) || "null-val".equals(e.getKey())) {
                it.remove();
                ref.remove(e.getKey());
            }
        }
        assertEquals(ref, map);
        assertThrows(NullPointerException.class, () -> map.put(null, 1));
    }

    @Test
    void longSuffixBeyond128BytesAndDeepUrlSharedPrefixes() {
        StringArenaArtMap<Integer> map = new StringArenaArtMap<>();
        TreeMap<String, Integer> ref = new TreeMap<>();

        // > 200-byte unique suffix (exercises 3-byte varint header + non-in-place trim + prepend)
        String longTail = "x".repeat(220);
        String pfx = "https://cdn.example-service.internal/api/v2/tenants/org-00042/workspaces/ws-prod/resources/";
        for (int i = 0; i < 400; i++) {
            String k = (i % 5 == 0)
                    ? (pfx + "long-" + String.format("%04d", i) + "-" + longTail + "-" + i)
                    : (pfx + "bucket-" + String.format("%02d", i % 16) + "/doc-" + String.format("%06d", i));
            assertNull(map.put(k, i));
            ref.put(k, i);
        }
        assertEquals(ref, map);
        List<String> order = new ArrayList<>(map.size());
        map.forEach((k, v) -> {
            assertEquals(ref.get(k), v);
            order.add(k);
        });
        assertEquals(new ArrayList<>(ref.keySet()), order);

        // Delete 75% to exercise Node1 collapse + prependNode1ToLeafSuffix + suffix compaction
        List<String> all = new ArrayList<>(ref.keySet());
        Collections.shuffle(all, new Random(777L));
        for (int i = 0; i < 300; i++) {
            String k = all.get(i);
            assertEquals(ref.remove(k), map.remove(k));
        }
        assertEquals(ref, map);
    }

    @Test
    void allStringDatasets4096MatchExactly() {
        for (KeyType kt : new KeyType[]{KeyType.STRING, KeyType.UUID, KeyType.SFDC_ID18, KeyType.URL}) {
            Dataset ds = Dataset.generate(kt, 4096);
            StringArenaArtMap<Object> map = StringArenaArtMap.fromObjectArrays(ds.presentKeys, ds.values);
            assertEquals(ds.presentKeys.length, map.size(), "size mismatch for " + kt);
            for (int i = 0; i < ds.presentKeys.length; i++) {
                assertEquals(ds.values[i], map.get(ds.presentKeys[i]), "hit mismatch for " + kt);
            }
            for (int i = 0; i < 512; i++) {
                assertNull(map.get(ds.missProbeKeys[i]), "miss mismatch for " + kt);
            }
            // Verify full forEach reconstruction matches TreeMap order
            TreeMap<String, Object> ref = new TreeMap<>();
            for (int i = 0; i < ds.presentKeys.length; i++) {
                ref.put((String) ds.presentKeys[i], ds.values[i]);
            }
            List<String> order = new ArrayList<>(map.size());
            map.forEach((k, v) -> {
                assertEquals(ref.get(k), v);
                order.add(k);
            });
            assertEquals(new ArrayList<>(ref.keySet()), order, "order mismatch for " + kt);
        }
    }

    @Test
    void randomizedFuzz30kStepsWithCompaction() {
        StringArenaArtMap<Integer> map = new StringArenaArtMap<>();
        TreeMap<String, Integer> ref = new TreeMap<>();
        Random rng = new Random(0x5A12_3456L);

        String[] prefixes = {
                "",
                "a",
                "ab",
                "org/tenant-0001/service-alpha/v2/",
                "https://api.example.com/v2/orgs/alpha/workspaces/ws-0001/records/"
        };
        String[] pool = new String[1_800];
        for (int i = 0; i < pool.length; i++) {
            String p = prefixes[i % prefixes.length];
            pool[i] = p + "id-" + (i / 12) + ((i % 9 == 0) ? "" : ("-" + (char) ('a' + (i % 26)) + "-" + "z".repeat((i % 5) * 40)));
        }

        for (int step = 0; step < 30_000; step++) {
            String k = pool[rng.nextInt(pool.length)];
            int op = rng.nextInt(100);
            if (op < 45) {
                assertEquals(ref.put(k, step), map.put(k, step), "put step " + step + " k=" + k);
            } else if (op < 75) {
                assertEquals(ref.get(k), map.get(k), "get step " + step + " k=" + k);
                assertEquals(ref.containsKey(k), map.containsKey(k));
            } else {
                assertEquals(ref.remove(k), map.remove(k), "remove step " + step + " k=" + k);
            }
            assertEquals(ref.size(), map.size());
        }

        List<String> actualOrder = new ArrayList<>(map.size());
        map.forEach((k, v) -> {
            assertEquals(ref.get(k), v);
            actualOrder.add(k);
        });
        assertEquals(new ArrayList<>(ref.keySet()), actualOrder);
    }
}

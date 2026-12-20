package io.github.maps.impl.wormhole;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import org.junit.jupiter.api.Test;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

class ArtWormholeMapTest {

    @Test
    void integerOrderingBoundariesAndFuzz() {
        ArtWormholeMap<Integer, Integer> map = ArtWormholeMap.forIntegers();
        TreeMap<Integer, Integer> ref = new TreeMap<>();
        int[] specials = {Integer.MIN_VALUE, Integer.MIN_VALUE + 1, -1000, -1, 0, 1, 1000, Integer.MAX_VALUE - 1, Integer.MAX_VALUE};
        for (int k : specials) {
            assertEquals(ref.put(k, k ^ 0x55AA), map.put(k, k ^ 0x55AA));
        }

        Random rng = new Random(20261220L);
        for (int step = 0; step < 20_000; step++) {
            int k = rng.nextInt(4000) - 2000;
            int op = rng.nextInt(10);
            if (op < 6) {
                Integer v = (step % 23 == 0) ? null : step;
                assertEquals(ref.put(k, v), map.put(k, v), "put step " + step);
            } else if (op < 8) {
                assertEquals(ref.remove(k), map.remove(k), "remove step " + step);
            } else {
                assertEquals(ref.get(k), map.get(k), "get step " + step);
                assertEquals(ref.containsKey(k), map.containsKey(k), "contains step " + step);
            }
            if (step % 500 == 0) {
                assertEquals(ref.size(), map.size());
            }
        }
        assertEquals(ref, map);

        List<Integer> actualOrder = new ArrayList<>();
        map.forEach((k, v) -> actualOrder.add(k));
        assertEquals(new ArrayList<>(ref.keySet()), actualOrder);

        // Drain to empty via remove, then refill
        for (Integer k : new ArrayList<>(ref.keySet())) {
            assertEquals(ref.remove(k), map.remove(k));
        }
        assertTrue(map.isEmpty());
        assertEquals(0, map.leafCount());
        map.put(42, 99);
        assertEquals(99, map.get(42));
    }

    @Test
    void stringPrefixUnicodeAndFuzz() {
        ArtWormholeMap<String, Integer> map = ArtWormholeMap.forStrings();
        TreeMap<String, Integer> ref = new TreeMap<>();

        // Prefix-of-prefix strings stressing endLeafId and Node1 prefix splits/merges
        String[] prefixes = {"", "a", "ab", "abc", "abcd", "abce", "b", "ba", "z"};
        for (int i = 0; i < prefixes.length; i++) {
            ref.put(prefixes[i], i);
            map.put(prefixes[i], i);
        }

        Random rng = new Random(999L);
        String[] pool = new String[600];
        for (int i = 0; i < 600; i++) {
            if (i % 25 == 0) {
                pool[i] = "https://api.example.com/v2/orgs/org-001/ws/prod/items/日本語-" + i;
            } else if (i % 10 == 0) {
                pool[i] = "https://api.example.com/v2/orgs/org-001/ws/prod/items/item-" + String.format("%04d", i);
            } else {
                pool[i] = "key/" + (char) ('a' + (i % 26)) + "/" + String.format("%05d", i * 17);
            }
        }

        for (int step = 0; step < 15_000; step++) {
            String k = pool[rng.nextInt(pool.length)];
            int op = rng.nextInt(10);
            if (op < 6) {
                assertEquals(ref.put(k, step), map.put(k, step));
            } else if (op < 8) {
                assertEquals(ref.remove(k), map.remove(k));
            } else {
                assertEquals(ref.get(k), map.get(k));
                assertEquals(ref.containsKey(k), map.containsKey(k));
            }
        }
        assertEquals(ref, map);

        // Lookup non-ASCII miss on an all-ASCII map as well
        ArtWormholeMap<String, Integer> asciiMap = ArtWormholeMap.forStrings();
        for (int i = 0; i < 500; i++) {
            asciiMap.put(String.format("k-%04d", i), i);
        }
        assertNull(asciiMap.get("k-0100-日本語"));
        assertNull(asciiMap.get("日本語"));
        assertEquals(100, asciiMap.get("k-0100"));
    }

    @Test
    void longTextDatasetsBulkAndDynamic() {
        for (KeyType kt : new KeyType[]{KeyType.UUID, KeyType.SFDC_ID18, KeyType.URL}) {
            Dataset ds = Dataset.generate(kt, 2048);
            Object[] keys = ds.presentKeys;
            Object[] vals = ds.values;
            Object[] missing = ds.missProbeKeys;

            ArtWormholeMap<Object, Object> bulk = ArtWormholeMap.fromArrays(keys, vals);
            ArtWormholeMap<Object, Object> dyn = new ArtWormholeMap<>();
            for (int i = 0; i < keys.length; i++) {
                dyn.put(keys[i], vals[i]);
            }

            assertEquals(keys.length, bulk.size());
            assertEquals(keys.length, dyn.size());
            assertEquals(bulk, dyn);

            for (int i = 0; i < keys.length; i++) {
                assertEquals(vals[i], bulk.get(keys[i]), kt + " bulk hit " + i);
                assertEquals(vals[i], dyn.get(keys[i]), kt + " dyn hit " + i);
            }
            for (int i = 0; i < missing.length; i++) {
                assertNull(bulk.get(missing[i]), kt + " bulk miss " + i);
                assertNull(dyn.get(missing[i]), kt + " dyn miss " + i);
            }
        }
    }

    @Test
    void longKeysAndNode256GrowthShrink() {
        ArtWormholeMap<Long, Integer> map = ArtWormholeMap.forLongs();
        TreeMap<Long, Integer> ref = new TreeMap<>();
        // Force all 256 leading byte values in Anchor ART (Node4 -> Node16 -> Node48 -> Node256 -> shrink!)
        int val = 0;
        for (int hi = 0; hi < 256; hi++) {
            long base = ((long) (hi - 128)) << 56;
            for (int j = 0; j < 70; j++) {
                long k = base + j;
                ref.put(k, val);
                map.put(k, val);
                val++;
            }
        }
        assertEquals(ref.size(), map.size());
        for (Map.Entry<Long, Integer> e : ref.entrySet()) {
            assertEquals(e.getValue(), map.get(e.getKey()));
        }
        // Shrink Node256 -> Node48 -> Node16 -> Node4 -> empty!
        for (int hi = 0; hi < 256; hi++) {
            long base = ((long) (hi - 128)) << 56;
            for (int j = 0; j < 70; j++) {
                long k = base + j;
                assertEquals(ref.remove(k), map.remove(k));
            }
        }
        assertTrue(map.isEmpty());
    }
}

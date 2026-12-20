package io.github.maps.impl.csr;

import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

class SwissCsrTwoLevelMapTest {

    @ParameterizedTest
    @EnumSource(SwissCsrTwoLevelMap.Storage.class)
    void emptySmallAndLargeGroups(SwissCsrTwoLevelMap.Storage storage) {
        SwissCsrTwoLevelMap<Integer> empty = SwissCsrTwoLevelMap.empty(storage);
        assertTrue(empty.isEmpty());
        assertNull(empty.get("a"));
        assertNull(empty.get("a", "b"));

        // Test small-group path (maxGroupSize <= 8 -> no innerCtrl)
        String[] sk1 = {"b", "a", "a", "ab", "a", ""};
        String[] sk2 = {"z", "y", "x", "x", "x", ""};
        Integer[] sv = {1, 2, 3, 4, 99, 7};
        SwissCsrTwoLevelMap<Integer> small = SwissCsrTwoLevelMap.fromTriples(sk1, sk2, sv, storage);
        assertEquals(4, small.size());
        assertEquals(5, small.totalEntryCount());
        assertEquals(7, small.get("", ""));
        assertEquals(99, small.get("a", "x"));
        assertEquals(2, small.get("a", "y"));
        assertEquals(4, small.get("ab", "x"));
        assertEquals(1, small.get("b", "z"));
        assertNull(small.get("a", "z"));
        assertNull(small.get("missing", "x"));
        assertEquals(List.of("", "a", "ab", "b"), new ArrayList<>(small.keySet()));

        // Test large-group path (maxGroupSize > 8 -> global inner Swiss table)
        Random rng = new Random(9876L);
        String[] outerPool = new String[32];
        String[] innerPool = new String[64];
        for (int i = 0; i < 32; i++) {
            outerPool[i] = (i % 9 == 0)
                    ? "tenant/日本語-" + i + "\0x"
                    : String.format("tenant/org-%05d/ws-%02x", i, (i * 17) & 0xFF);
        }
        for (int i = 0; i < 64; i++) {
            innerPool[i] = (i % 11 == 0)
                    ? "res/λ-\1-" + i
                    : String.format("res/item-%04d-%04x", i, rng.nextInt(0x10000));
        }

        int n = 4000;
        String[] k1s = new String[n];
        String[] k2s = new String[n];
        Integer[] vals = new Integer[n];
        TreeMap<String, TreeMap<String, Integer>> ref = new TreeMap<>();
        for (int i = 0; i < n; i++) {
            k1s[i] = outerPool[rng.nextInt(outerPool.length)];
            k2s[i] = innerPool[rng.nextInt(innerPool.length)];
            vals[i] = (i % 13 == 0) ? null : i;
            ref.computeIfAbsent(k1s[i], k -> new TreeMap<>()).put(k2s[i], vals[i]);
        }

        SwissCsrTwoLevelMap<Integer> map = SwissCsrTwoLevelMap.fromTriples(k1s, k2s, vals, storage);
        assertEquals(ref, map);
        for (Map.Entry<String, TreeMap<String, Integer>> e : ref.entrySet()) {
            String fk1 = new String(e.getKey());
            Map<String, Integer> sub = map.get(fk1);
            assertNotNull(sub);
            assertEquals(e.getValue(), sub);
            for (Map.Entry<String, Integer> ie : e.getValue().entrySet()) {
                String fk2 = new String(ie.getKey());
                assertEquals(ie.getValue(), map.get(fk1, fk2));
                assertEquals(ie.getValue(), sub.get(fk2));
                assertTrue(map.containsKey(fk1, fk2));
            }
            assertFalse(map.containsKey(fk1, "res/item-9999-ffff"));
            assertFalse(map.containsKey(fk1, "res/item-9999-zzzz"));
        }
        assertNull(map.get("tenant/org-99999/ws-fe"));
        assertNull(map.get("tenant/org-99999/ws-zz"));
    }
}

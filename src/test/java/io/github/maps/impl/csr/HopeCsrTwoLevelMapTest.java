package io.github.maps.impl.csr;

import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

class HopeCsrTwoLevelMapTest {

    @ParameterizedTest
    @EnumSource(HopeCsrTwoLevelMap.Encoding.class)
    void emptyAndBasicOperations(HopeCsrTwoLevelMap.Encoding encoding) {
        HopeCsrTwoLevelMap<Integer> empty = HopeCsrTwoLevelMap.empty(encoding);
        assertTrue(empty.isEmpty());
        assertEquals(0, empty.size());
        assertEquals(0, empty.totalEntryCount());
        assertNull(empty.get("a"));
        assertNull(empty.get("a", "b"));

        String[] k1 = {"b", "a", "a", "ab", "a", ""};
        String[] k2 = {"z", "y", "x", "x", "x", ""};
        Integer[] v = {1, 2, 3, 4, 99, 7}; // duplicate ("a", "x") -> 99

        HopeCsrTwoLevelMap<Integer> map = HopeCsrTwoLevelMap.fromTriples(k1, k2, v, encoding);
        assertEquals(4, map.size());
        assertEquals(5, map.totalEntryCount());

        assertEquals(7, map.get("", ""));
        assertEquals(99, map.get("a", "x"));
        assertEquals(2, map.get("a", "y"));
        assertEquals(4, map.get("ab", "x"));
        assertEquals(1, map.get("b", "z"));
        assertNull(map.get("a", "z"));
        assertNull(map.get("missing", "x"));
        assertNull(map.get("a", "unseen!@#"));

        Map<String, Integer> subA = map.get("a");
        assertNotNull(subA);
        assertEquals(2, subA.size());
        assertEquals(99, subA.get("x"));
        assertEquals(2, subA.get("y"));
        assertNull(subA.get("z"));
        assertThrows(UnsupportedOperationException.class, () -> subA.put("w", 5));
        assertThrows(UnsupportedOperationException.class, () -> map.put("c", Map.of()));

        assertEquals(List.of("", "a", "ab", "b"), new ArrayList<>(map.keySet()));

        List<String> innerOrder = new ArrayList<>();
        map.forEachInGroup("a", (k, val) -> innerOrder.add(k + "=" + val));
        assertEquals(List.of("x=99", "y=2"), innerOrder);

        List<Integer> valsOnly = new ArrayList<>();
        map.forEachValueInGroup("a", valsOnly::add);
        assertEquals(List.of(99, 2), valsOnly);
    }

    @ParameterizedTest
    @EnumSource(HopeCsrTwoLevelMap.Encoding.class)
    void randomizedEquivalenceWithTreeMapAndUnicode(HopeCsrTwoLevelMap.Encoding encoding) {
        Random rng = new Random(12345L);
        String[] outerPool = new String[48];
        String[] innerPool = new String[48];
        for (int i = 0; i < 48; i++) {
            outerPool[i] = (i % 11 == 0)
                    ? "tenant/日本語-" + i + "\0x"
                    : String.format("tenant/org-%05d/ws-%02x", i, (i * 19) & 0xFF);
            innerPool[i] = (i % 13 == 0)
                    ? "res/λ-\1-" + i
                    : String.format("res/item-%04d-%04x", i, rng.nextInt(0x10000));
        }

        int n = 3500;
        String[] k1s = new String[n];
        String[] k2s = new String[n];
        Integer[] vals = new Integer[n];
        TreeMap<String, TreeMap<String, Integer>> ref = new TreeMap<>();

        for (int i = 0; i < n; i++) {
            String k1 = outerPool[rng.nextInt(outerPool.length)];
            String k2 = innerPool[rng.nextInt(innerPool.length)];
            Integer val = (i % 19 == 0) ? null : i;
            k1s[i] = k1;
            k2s[i] = k2;
            vals[i] = val;
            ref.computeIfAbsent(k1, k -> new TreeMap<>()).put(k2, val);
        }

        HopeCsrTwoLevelMap<Integer> map = HopeCsrTwoLevelMap.fromTriples(k1s, k2s, vals, encoding);
        assertEquals(ref.size(), map.size());
        assertEquals(ref, map);

        for (Map.Entry<String, TreeMap<String, Integer>> e : ref.entrySet()) {
            String k1 = new String(e.getKey());
            Map<String, Integer> sub = map.get(k1);
            assertNotNull(sub);
            assertEquals(e.getValue(), sub);
            for (Map.Entry<String, Integer> ie : e.getValue().entrySet()) {
                String k2 = new String(ie.getKey());
                assertEquals(ie.getValue(), map.get(k1, k2));
                assertEquals(ie.getValue(), sub.get(k2));
                assertTrue(map.containsKey(k1, k2));
            }
            assertFalse(map.containsKey(k1, "res/item-9999-ffff"));
            assertFalse(map.containsKey(k1, "res/item-9999-zzzz")); // unseen char 'z'
        }
        assertNull(map.get("tenant/org-99999/ws-ff"));
        assertNull(map.get("tenant/org-99999/ws-zz")); // unseen char 'z'
    }
}

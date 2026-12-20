package io.github.maps.impl.csr;

import org.junit.jupiter.api.Test;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

class CsrTwoLevelMapTest {

    @Test
    void emptyAndBasicTwoLevelLookup() {
        CsrTwoLevelMap<Integer> empty = CsrTwoLevelMap.empty();
        assertTrue(empty.isEmpty());
        assertEquals(0, empty.size());
        assertEquals(0, empty.totalEntryCount());
        assertNull(empty.get("a"));
        assertNull(empty.get("a", "b"));

        String[] k1 = {"b", "a", "a", "ab", "a"};
        String[] k2 = {"z", "y", "x", "x", "x"};
        Integer[] v = {1, 2, 3, 4, 99}; // duplicate ("a", "x") -> last-write-wins (99)

        CsrTwoLevelMap<Integer> map = CsrTwoLevelMap.fromTriples(k1, k2, v);
        assertEquals(3, map.size());
        assertEquals(4, map.totalEntryCount());

        assertEquals(99, map.get("a", "x"));
        assertEquals(2, map.get("a", "y"));
        assertEquals(4, map.get("ab", "x"));
        assertEquals(1, map.get("b", "z"));
        assertNull(map.get("a", "z"));
        assertNull(map.get("missing", "x"));

        Map<String, Integer> subA = map.get("a");
        assertNotNull(subA);
        assertEquals(2, subA.size());
        assertEquals(99, subA.get("x"));
        assertEquals(2, subA.get("y"));
        assertNull(subA.get("z"));
        assertThrows(UnsupportedOperationException.class, () -> subA.put("w", 5));
        assertThrows(UnsupportedOperationException.class, () -> map.put("c", Map.of()));

        // Verify sorted outer and inner order
        List<String> outerOrder = new ArrayList<>(map.keySet());
        assertEquals(List.of("a", "ab", "b"), outerOrder);

        List<String> innerOrder = new ArrayList<>();
        map.forEachInGroup("a", (k, val) -> innerOrder.add(k + "=" + val));
        assertEquals(List.of("x=99", "y=2"), innerOrder);
    }

    @Test
    void randomizedEquivalenceWithTreeMap() {
        Random rng = new Random(42L);
        String[] outerPool = new String[64];
        String[] innerPool = new String[64];
        for (int i = 0; i < 64; i++) {
            outerPool[i] = "org-" + rng.nextInt(1000) + "-" + i;
            innerPool[i] = "key-" + rng.nextInt(1000) + "-" + i;
        }

        int n = 4000;
        String[] k1s = new String[n];
        String[] k2s = new String[n];
        Integer[] vals = new Integer[n];
        TreeMap<String, TreeMap<String, Integer>> ref = new TreeMap<>();

        for (int i = 0; i < n; i++) {
            String k1 = outerPool[rng.nextInt(outerPool.length)];
            String k2 = innerPool[rng.nextInt(innerPool.length)];
            Integer val = (i % 17 == 0) ? null : i;
            k1s[i] = k1;
            k2s[i] = k2;
            vals[i] = val;
            ref.computeIfAbsent(k1, k -> new TreeMap<>()).put(k2, val);
        }

        CsrTwoLevelMap<Integer> csr = CsrTwoLevelMap.fromTriples(k1s, k2s, vals);
        assertEquals(ref.size(), csr.size());
        assertEquals(ref, csr);

        // Fresh String instances (no reference equality shortcut)
        for (Map.Entry<String, TreeMap<String, Integer>> e : ref.entrySet()) {
            String freshK1 = new String(e.getKey());
            Map<String, Integer> sub = csr.get(freshK1);
            assertNotNull(sub);
            assertEquals(e.getValue(), sub);
            for (Map.Entry<String, Integer> ie : e.getValue().entrySet()) {
                String freshK2 = new String(ie.getKey());
                assertEquals(ie.getValue(), csr.get(freshK1, freshK2));
                assertEquals(ie.getValue(), sub.get(freshK2));
                assertTrue(csr.containsKey(freshK1, freshK2));
            }
            assertFalse(csr.containsKey(freshK1, "absent-k2"));
        }
        assertNull(csr.get("absent-k1"));
        assertNull(csr.get("absent-k1", "x"));

        // copyOf equivalence
        CsrTwoLevelMap<Integer> copy = CsrTwoLevelMap.copyOf(ref);
        assertEquals(ref, copy);
    }
}

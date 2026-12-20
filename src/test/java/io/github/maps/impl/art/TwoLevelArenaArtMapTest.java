package io.github.maps.impl.art;

import org.junit.jupiter.api.Test;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Unit, corner-case, live-SubMapView, Unicode/control-char, and 20k-step fuzz tests for
 * {@link TwoLevelArenaArtMap}.
 */
class TwoLevelArenaArtMapTest {

    @Test
    void prefixOuterKeysSingleEntryAndMidNode1SepSubMapViews() {
        TwoLevelArenaArtMap<Integer> map = new TwoLevelArenaArtMap<>();

        // 1) Prefix-of-prefix outer keys + 1-entry group (subHandle = TAG_LEAF, skip > 0)
        map.put("org", "only-item", 1);
        map.put("org-2", "shared-prefix-item-001", 2);
        map.put("org-2", "shared-prefix-item-002", 3);
        map.put("org-2", "shared-prefix-item-003", 4);
        map.put("org-20", "a", 5);
        map.put("org-20", "ab", 6);
        map.put("org-20", "abc", 7);

        assertEquals(3, map.size());
        assertEquals(7, map.totalEntries());

        // 1-entry group view
        Map<String, Integer> subOrg = map.get("org");
        assertNotNull(subOrg);
        assertEquals(1, subOrg.size());
        assertEquals(1, subOrg.get("only-item"));
        assertNull(subOrg.get("only-item-2"));
        assertNull(subOrg.get("only"));

        // Mid-Node1 SEP group view ("org-2" + SEP + "shared-prefix-item-00" spans Node1!)
        Map<String, Integer> subOrg2 = map.get("org-2");
        assertNotNull(subOrg2);
        assertEquals(3, subOrg2.size());
        assertEquals(2, subOrg2.get("shared-prefix-item-001"));
        assertEquals(3, subOrg2.get("shared-prefix-item-002"));
        assertEquals(4, subOrg2.get("shared-prefix-item-003"));
        assertNull(subOrg2.get("shared-prefix-item-004"));

        // Prefix-chain inner keys under "org-20"
        Map<String, Integer> subOrg20 = map.get("org-20");
        assertNotNull(subOrg20);
        assertEquals(3, subOrg20.size());
        assertEquals(5, subOrg20.get("a"));
        assertEquals(6, subOrg20.get("ab"));
        assertEquals(7, subOrg20.get("abc"));
        List<String> k2s = new ArrayList<>();
        subOrg20.forEach((k, v) -> k2s.add(k));
        assertEquals(List.of("a", "ab", "abc"), k2s);

        // Missing outer groups
        assertNull(map.get("or"));
        assertNull(map.get("org-"));
        assertNull(map.get("org-3"));

        // Live mutations via SubMapView
        assertNull(subOrg.put("second-item", 10));
        assertEquals(2, subOrg.size());
        assertEquals(10, map.get("org", "second-item"));
        assertEquals(1, subOrg.remove("only-item"));
        assertEquals(1, subOrg.size());
        assertNull(map.get("org", "only-item"));
        assertEquals(10, subOrg.remove("second-item"));
        assertTrue(subOrg.isEmpty());
        assertNull(map.get("org"));
        assertEquals(2, map.size());
    }

    @Test
    void controlCharsEmptyStringsAndUnicodeTransition() {
        TwoLevelArenaArtMap<Integer> map = new TwoLevelArenaArtMap<>();
        Map<String, Map<String, Integer>> ref = new HashMap<>();

        // Start in fast-ASCII mode
        map.put("tenant-a", "key-1", 1);
        ref.computeIfAbsent("tenant-a", k -> new HashMap<>()).put("key-1", 1);

        // Transition live to general UTF-8/escaped mode with "", \0, \1, \2, and Unicode
        String[] outer = {"", "\0", "\1", "\2", "a\1b", "日本語", "🚀"};
        String[] inner = {"", "\0", "\1", "\2", "x\0y\1z\2", "café", "🔥"};
        int v = 10;
        for (String k1 : outer) {
            for (String k2 : inner) {
                assertNull(map.put(k1, k2, v));
                ref.computeIfAbsent(k1, k -> new HashMap<>()).put(k2, v);
                v++;
            }
        }
        assertEquals(ref.size(), map.size());
        for (Map.Entry<String, Map<String, Integer>> oe : ref.entrySet()) {
            Map<String, Integer> sub = map.get(oe.getKey());
            assertNotNull(sub, "missing outer " + oe.getKey());
            assertEquals(oe.getValue().size(), sub.size());
            for (Map.Entry<String, Integer> ie : oe.getValue().entrySet()) {
                assertEquals(ie.getValue(), map.get(oe.getKey(), ie.getKey()));
                assertEquals(ie.getValue(), sub.get(ie.getKey()));
            }
        }
        assertEquals(ref, map);
    }

    @Test
    void randomizedTwoLevelFuzz20kStepsMatchesTreeMapOfTreeMap() {
        TwoLevelArenaArtMap<Integer> map = new TwoLevelArenaArtMap<>();
        TreeMap<String, TreeMap<String, Integer>> ref = new TreeMap<>();
        Random rng = new Random(0x2222_9999L);

        String[] outerPool = new String[160];
        for (int i = 0; i < outerPool.length; i++) {
            outerPool[i] = (i % 5 == 0 ? "t" : "tenant-org-00") + (i / 3) + ((i % 7 == 0) ? "" : ("-" + (char) ('a' + (i % 26))));
        }
        String[] innerPool = new String[40];
        for (int i = 0; i < innerPool.length; i++) {
            innerPool[i] = (i % 4 == 0 ? "k" : "res/v2/item-") + String.format("%02d", i / 2) + ((i % 3 == 0) ? "" : "-sub");
        }

        for (int step = 0; step < 20_000; step++) {
            String k1 = outerPool[rng.nextInt(outerPool.length)];
            String k2 = innerPool[rng.nextInt(innerPool.length)];
            int op = rng.nextInt(100);
            if (op < 45) {
                Integer prevRef = ref.computeIfAbsent(k1, k -> new TreeMap<>()).put(k2, step);
                assertEquals(prevRef, map.put(k1, k2, step), "put step " + step);
            } else if (op < 75) {
                TreeMap<String, Integer> refSub = ref.get(k1);
                Integer expected = refSub == null ? null : refSub.get(k2);
                assertEquals(expected, map.get(k1, k2), "direct get step " + step);
                Map<String, Integer> sub = map.get(k1);
                if (refSub == null) {
                    assertNull(sub, "expected null subMap step " + step);
                } else {
                    assertNotNull(sub, "expected non-null subMap step " + step);
                    assertEquals(expected, sub.get(k2), "subMap get step " + step);
                }
            } else {
                TreeMap<String, Integer> refSub = ref.get(k1);
                Integer prevRef = null;
                if (refSub != null) {
                    prevRef = refSub.remove(k2);
                    if (refSub.isEmpty()) ref.remove(k1);
                }
                assertEquals(prevRef, map.remove(k1, k2), "remove step " + step);
            }
            if (step % 2_500 == 0) {
                assertEquals(ref.size(), map.size(), "outer size mismatch at step " + step);
                for (Map.Entry<String, TreeMap<String, Integer>> oe : ref.entrySet()) {
                    List<String> keys = new ArrayList<>();
                    map.forEachInGroup(oe.getKey(), (ik, iv) -> {
                        assertEquals(oe.getValue().get(ik), iv);
                        keys.add(ik);
                    });
                    assertEquals(new ArrayList<>(oe.getValue().keySet()), keys);
                }
            }
        }
        assertEquals(ref, map);
    }
}

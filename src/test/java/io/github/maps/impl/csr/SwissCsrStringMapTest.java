package io.github.maps.impl.csr;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.StringArenaArtMap;
import org.junit.jupiter.api.Test;

import java.util.ArrayList;
import java.util.List;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Exhaustive correctness, ordering, Unicode/NUL edge-case, floor/ceiling, and randomized fuzz
 * tests for 1-level {@link SwissCsrStringMap} across all 4 storage modes, constructed both via
 * {@link StringArenaArtMap#toSwissCsrMap(SwissCsrStringMap.Mode)} and {@link SwissCsrStringMap#fromArrays}.
 */
class SwissCsrStringMapTest {

    @Test
    void allModesAcrossAllLongTextDatasetsFromArtAndArrays() {
        for (KeyType kt : new KeyType[]{KeyType.STRING, KeyType.UUID, KeyType.SFDC_ID18, KeyType.URL}) {
            Dataset ds = Dataset.generate(kt, 4096);
            String[] keys = new String[ds.presentKeys.length];
            StringArenaArtMap<Object> art = new StringArenaArtMap<>();
            TreeMap<String, Object> ref = new TreeMap<>();
            for (int i = 0; i < ds.presentKeys.length; i++) {
                keys[i] = (String) ds.presentKeys[i];
                art.put(keys[i], ds.values[i]);
                ref.put(keys[i], ds.values[i]);
            }
            List<String> expectedOrder = new ArrayList<>(ref.keySet());

            for (SwissCsrStringMap.Mode mode : SwissCsrStringMap.Mode.values()) {
                SwissCsrStringMap<Object> fromArt = art.toSwissCsrMap(mode);
                SwissCsrStringMap<Object> fromArr = SwissCsrStringMap.fromArrays(keys, ds.values, mode);

                for (SwissCsrStringMap<Object> map : List.of(fromArt, fromArr)) {
                    assertEquals(ref.size(), map.size(), "size mismatch mode=" + mode + " kt=" + kt);
                    assertEquals(expectedOrder.get(0), map.firstKey());
                    assertEquals(expectedOrder.get(expectedOrder.size() - 1), map.lastKey());

                    for (int i = 0; i < keys.length; i++) {
                        assertEquals(ds.values[i], map.get(keys[i]), "hit mismatch mode=" + mode + " kt=" + kt);
                        assertTrue(map.containsKey(keys[i]));
                    }
                    for (int i = 0; i < 512; i++) {
                        assertNull(map.get(ds.missProbeKeys[i]), "miss mismatch mode=" + mode + " kt=" + kt);
                        assertFalse(map.containsKey(ds.missProbeKeys[i]));
                    }
                    // Verify sorted forEach
                    List<String> actualOrder = new ArrayList<>(map.size());
                    map.forEach((k, v) -> {
                        assertEquals(ref.get(k), v);
                        actualOrder.add(k);
                    });
                    assertEquals(expectedOrder, actualOrder, "forEach order mismatch mode=" + mode + " kt=" + kt);

                    // Verify floorKey / ceilingKey on present & miss probes
                    for (int i = 0; i < 64; i++) {
                        String p = keys[i * 53];
                        assertEquals(ref.floorKey(p), map.floorKey(p));
                        assertEquals(ref.ceilingKey(p), map.ceilingKey(p));
                        String m = (String) ds.missProbeKeys[i];
                        assertEquals(ref.floorKey(m), map.floorKey(m), "floorKey miss mode=" + mode + " kt=" + kt);
                        assertEquals(ref.ceilingKey(m), map.ceilingKey(m), "ceilingKey miss mode=" + mode + " kt=" + kt);
                    }
                }
            }
        }
    }

    @Test
    void edgeCasesEmptySingletonUnicodeNulDuplicatesAndImmutability() {
        for (SwissCsrStringMap.Mode mode : SwissCsrStringMap.Mode.values()) {
            // Empty via both builders
            SwissCsrStringMap<Integer> e1 = new StringArenaArtMap<Integer>().toSwissCsrMap(mode);
            SwissCsrStringMap<Integer> e2 = SwissCsrStringMap.fromArrays(new String[0], new Integer[0], mode);
            for (SwissCsrStringMap<Integer> empty : List.of(e1, e2)) {
                assertTrue(empty.isEmpty());
                assertNull(empty.get("x"));
                assertNull(empty.floorKey("x"));
                assertNull(empty.ceilingKey("x"));
                assertThrows(UnsupportedOperationException.class, () -> empty.put("a", 1));
                assertThrows(UnsupportedOperationException.class, () -> empty.remove("a"));
                assertThrows(UnsupportedOperationException.class, empty::clear);
            }

            // Singleton empty string
            StringArenaArtMap<Integer> singleArt = new StringArenaArtMap<>();
            singleArt.put("", 42);
            SwissCsrStringMap<Integer> s1 = singleArt.toSwissCsrMap(mode);
            SwissCsrStringMap<Integer> s2 = SwissCsrStringMap.fromArrays(new String[]{""}, new Integer[]{42}, mode);
            for (SwissCsrStringMap<Integer> single : List.of(s1, s2)) {
                assertEquals(1, single.size());
                assertEquals(42, single.get(""));
                assertNull(single.get("a"));
                assertEquals("", single.firstKey());
                assertEquals("", single.lastKey());
            }

            // Unicode, NUL, \1 escapes, prefix chains, duplicates, null values, non-ASCII misses
            String[] keys = {
                    "", "\0", "\0\0", "\0a", "\1", "\1\0", "\1\1", "a", "ab", "abc", "abcd",
                    "ab", "café", "café!", "日本語", "日本語テスト", "🚀", "🚀🔥", "null-val"
            };
            Integer[] vals = {
                    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10,
                    77, 12, 13, 14, 15, 16, 17, null
            };
            StringArenaArtMap<Integer> art = new StringArenaArtMap<>();
            for (int i = 0; i < keys.length; i++) {
                art.put(keys[i], vals[i]);
            }
            SwissCsrStringMap<Integer> mArt = art.toSwissCsrMap(mode);
            SwissCsrStringMap<Integer> mArr = SwissCsrStringMap.fromArrays(keys, vals, mode);
            for (SwissCsrStringMap<Integer> m : List.of(mArt, mArr)) {
                assertEquals(18, m.size(), "mode=" + mode);
                assertEquals(77, m.get("ab"));
                assertEquals(1, m.get("\0"));
                assertEquals(6, m.get("\1\1"));
                assertEquals(15, m.get("日本語テスト"));
                assertEquals(17, m.get("🚀🔥"));
                assertTrue(m.containsKey("null-val"));
                assertNull(m.get("null-val"));
                assertNull(m.get("not-present"));
                assertNull(m.get(12345));

                List<String> artOrder = new ArrayList<>();
                List<String> mapOrder = new ArrayList<>();
                art.forEach((k, v) -> artOrder.add(k));
                m.forEach((k, v) -> {
                    assertEquals(art.get(k), v);
                    mapOrder.add(k);
                });
                assertEquals(artOrder, mapOrder, "canonical order mismatch mode=" + mode);
            }
        }
    }

    @Test
    void randomizedFuzz10kAcrossAllModesAndBlockBoundaries() {
        Random rng = new Random(0x51C5_C501L);
        int n = 10_000;
        String[] prefixes = {"", "a/", "api/v1/tenant-", "https://svc.internal/org/000/ws/", "0015000000"};
        StringArenaArtMap<Integer> art = new StringArenaArtMap<>();
        TreeMap<String, Integer> ref = new TreeMap<>();
        for (int i = 0; i < n; i++) {
            String p = prefixes[rng.nextInt(prefixes.length)];
            int len = rng.nextInt(24);
            StringBuilder sb = new StringBuilder(p);
            for (int j = 0; j < len; j++) {
                sb.append((char) ('0' + rng.nextInt(75)));
            }
            String k = sb.toString();
            art.put(k, i);
            ref.put(k, i);
        }
        // Delete ~10% before freezing to verify tombstoned/relinked ART nodes freeze cleanly
        List<String> allKeys = new ArrayList<>(ref.keySet());
        for (int i = 0; i < allKeys.size(); i += 10) {
            String dk = allKeys.get(i);
            art.remove(dk);
            ref.remove(dk);
        }

        for (SwissCsrStringMap.Mode mode : SwissCsrStringMap.Mode.values()) {
            SwissCsrStringMap<Integer> frozen = art.toSwissCsrMap(mode);
            assertEquals(ref.size(), frozen.size());
            for (var e : ref.entrySet()) {
                assertEquals(e.getValue(), frozen.get(e.getKey()), "fuzz hit mismatch mode=" + mode);
            }
            // Deleted keys & non-ASCII misses must all return null
            for (int i = 0; i < allKeys.size(); i += 10) {
                assertNull(frozen.get(allKeys.get(i)));
            }
            assertNull(frozen.get("héllo-non-ascii"));
            assertNull(frozen.get("\u0000"));
            assertEquals(ref.size(), frozen.entrySet().size());
        }
    }
}

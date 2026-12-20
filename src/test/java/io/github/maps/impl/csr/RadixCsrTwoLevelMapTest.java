package io.github.maps.impl.csr;

import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;

import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

class RadixCsrTwoLevelMapTest {

    @ParameterizedTest
    @EnumSource(RadixCsrTwoLevelMap.Storage.class)
    void prefixOfPrefixAndRangeQueries(RadixCsrTwoLevelMap.Storage storage) {
        RadixCsrTwoLevelMap<Integer> empty = RadixCsrTwoLevelMap.empty(storage);
        assertTrue(empty.isEmpty());
        assertNull(empty.get("a", "b"));
        assertNull(empty.floorOuterKey("a"));
        assertNull(empty.ceilingOuterKey("a"));

        // Stress >16 outer keys AND >16 inner keys with prefix-of-prefix strings ("", "a", "ab", "abc", ...)
        int g = 64;
        int m = 48;
        int n = g * m;
        String[] k1s = new String[n];
        String[] k2s = new String[n];
        Integer[] vals = new Integer[n];
        TreeMap<String, TreeMap<String, Integer>> ref = new TreeMap<>();
        int p = 0;
        for (int i = 0; i < g; i++) {
            String k1 = switch (i) {
                case 0 -> "";
                case 1 -> "a";
                case 2 -> "ab";
                case 3 -> "abc";
                case 16 -> "k-016";
                case 17 -> "k-016-sub";
                default -> String.format("k-%03d", i);
            };
            for (int j = 0; j < m; j++) {
                String k2 = switch (j) {
                    case 0 -> "";
                    case 1 -> "x";
                    case 16 -> "v-016";
                    case 17 -> "v-016-ext";
                    default -> String.format("v-%03d", j);
                };
                k1s[p] = k1;
                k2s[p] = k2;
                vals[p] = p;
                ref.computeIfAbsent(k1, k -> new TreeMap<>()).put(k2, p);
                p++;
            }
        }

        RadixCsrTwoLevelMap<Integer> map = RadixCsrTwoLevelMap.fromTriples(k1s, k2s, vals, storage);
        assertEquals(ref, map);

        // Verify hits, boundary misses (just before/after every block separator!), and floor/ceiling
        for (Map.Entry<String, TreeMap<String, Integer>> e : ref.entrySet()) {
            String fk1 = new String(e.getKey());
            Map<String, Integer> sub = map.get(fk1);
            assertNotNull(sub);
            assertEquals(e.getValue(), sub);
            for (Map.Entry<String, Integer> ie : e.getValue().entrySet()) {
                String fk2 = new String(ie.getKey());
                assertEquals(ie.getValue(), map.get(fk1, fk2));
                assertEquals(ie.getValue(), sub.get(fk2));
            }
            assertNull(map.get(fk1, "v-015-zzz"));
            assertNull(map.get(fk1, "v-016-a"));
            assertNull(map.get(fk1, "zzz"));
            if (storage != RadixCsrTwoLevelMap.Storage.HOPE_ALM) {
                assertEquals(ref.floorKey(fk1), map.floorOuterKey(fk1));
                assertEquals(ref.ceilingKey(fk1), map.ceilingOuterKey(fk1));
            }
        }

        if (storage != RadixCsrTwoLevelMap.Storage.HOPE_ALM) {
            for (String probe : new String[]{"!", "a", "aa", "ab", "abb", "k-015", "k-016-a", "k-032", "z"}) {
                assertEquals(ref.floorKey(probe), map.floorOuterKey(probe), "floor(" + probe + ")");
                assertEquals(ref.ceilingKey(probe), map.ceilingOuterKey(probe), "ceiling(" + probe + ")");
            }
        }
    }

    @ParameterizedTest
    @EnumSource(RadixCsrTwoLevelMap.Storage.class)
    void randomizedMultiShapeEquivalence(RadixCsrTwoLevelMap.Storage storage) {
        Random rng = new Random(7777L);
        int[][] shapes = {{256, 4}, {32, 64}, {4, 256}};
        for (int[] sh : shapes) {
            int g = sh[0], m = sh[1], n = g * m;
            String[] k1s = new String[n];
            String[] k2s = new String[n];
            Integer[] vals = new Integer[n];
            TreeMap<String, TreeMap<String, Integer>> ref = new TreeMap<>();
            int idx = 0;
            for (int i = 0; i < g; i++) {
                String k1 = String.format("tenant/org-%05d/ws-%02x", i, (i * 31) & 0xFF);
                for (int j = 0; j < m; j++) {
                    String k2 = String.format("res/item-%04d-%04x", j, rng.nextInt(0x10000));
                    k1s[idx] = k1;
                    k2s[idx] = k2;
                    vals[idx] = idx;
                    ref.computeIfAbsent(k1, k -> new TreeMap<>()).put(k2, idx);
                    idx++;
                }
            }
            // Shuffle
            for (int i = n - 1; i > 0; i--) {
                int j = rng.nextInt(i + 1);
                String t1 = k1s[i]; k1s[i] = k1s[j]; k1s[j] = t1;
                String t2 = k2s[i]; k2s[i] = k2s[j]; k2s[j] = t2;
                Integer tv = vals[i]; vals[i] = vals[j]; vals[j] = tv;
            }
            RadixCsrTwoLevelMap<Integer> map = RadixCsrTwoLevelMap.fromTriples(k1s, k2s, vals, storage);
            assertEquals(ref, map);
            for (int i = 0; i < n; i += 7) {
                assertEquals(vals[i], map.get(new String(k1s[i]), new String(k2s[i])));
            }
            // Misses at beginning, middle, end
            assertNull(map.get("tenant/org-00000/ws-00", "res/item-0000-0000-miss"));
            assertNull(map.get("tenant/org-99999/ws-fe", "res/item-0000-0000"));
            assertNull(map.get("a", "b"));
        }
    }
}

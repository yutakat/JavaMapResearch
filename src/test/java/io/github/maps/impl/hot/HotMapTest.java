package io.github.maps.impl.hot;

import org.junit.jupiter.api.Test;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.SplittableRandom;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Exhaustive differential, edge-case, MultiMask, SWAR-width, and height-optimality tests for {@link HotMap}.
 */
class HotMapTest {

    @Test
    void randomizedIntegerDifferentialAgainstTreeMap() {
        SplittableRandom rng = new SplittableRandom(0x1234_5678_9ABCL);
        HotMap<Integer, Integer> hot = HotMap.forIntegers();
        TreeMap<Integer, Integer> ref = new TreeMap<>();

        List<Integer> pool = new ArrayList<>();
        // Include extreme signed boundaries and dense sequential runs (stresses 32-fanout splits)
        pool.add(Integer.MIN_VALUE);
        pool.add(Integer.MIN_VALUE + 1);
        pool.add(-1000);
        pool.add(-1);
        pool.add(0);
        pool.add(1);
        pool.add(1000);
        pool.add(Integer.MAX_VALUE - 1);
        pool.add(Integer.MAX_VALUE);
        for (int i = -200; i < 200; i++) {
            pool.add(i);
        }
        for (int i = 0; i < 4000; i++) {
            pool.add(rng.nextInt());
        }

        // Insert & update 12,000 operations
        for (int step = 0; step < 12_000; step++) {
            int op = rng.nextInt(100);
            Integer k = pool.get(rng.nextInt(pool.size()));
            if (op < 65) {
                Integer v = step;
                assertEquals(ref.put(k, v), hot.put(k, v), "put mismatch at step " + step);
            } else if (op < 85) {
                assertEquals(ref.get(k), hot.get(k), "get mismatch at step " + step);
                assertEquals(ref.containsKey(k), hot.containsKey(k));
            } else {
                assertEquals(ref.remove(k), hot.remove(k), "remove mismatch at step " + step);
            }
            assertEquals(ref.size(), hot.size());
        }

        // Verify exact ordered iteration matches TreeMap!
        List<Integer> hotKeys = new ArrayList<>();
        hot.forEach((k, v) -> {
            assertEquals(ref.get(k), v);
            hotKeys.add(k);
        });
        assertEquals(new ArrayList<>(ref.keySet()), hotKeys, "HotMap integer iteration must be sorted");

        // Drain completely to empty
        List<Integer> toRemove = new ArrayList<>(ref.keySet());
        Collections.shuffle(toRemove, new java.util.Random(42));
        for (Integer k : toRemove) {
            assertEquals(ref.remove(k), hot.remove(k));
            assertNull(hot.get(k));
        }
        assertTrue(hot.isEmpty());
        assertEquals(0, hot.height());
    }

    @Test
    void randomizedLongDifferentialAgainstTreeMap() {
        SplittableRandom rng = new SplittableRandom(0xCAFE_BABEL);
        HotMap<Long, String> hot = HotMap.forLongs();
        TreeMap<Long, String> ref = new TreeMap<>();

        long[] special = {Long.MIN_VALUE, -1L, 0L, 1L, Long.MAX_VALUE};
        for (long s : special) {
            hot.put(s, "v" + s);
            ref.put(s, "v" + s);
        }
        for (int i = 0; i < 3000; i++) {
            long k = rng.nextLong();
            String v = "val-" + i;
            assertEquals(ref.put(k, v), hot.put(k, v));
        }
        List<Long> hotKeys = new ArrayList<>();
        hot.forEach((k, v) -> {
            assertEquals(ref.get(k), v);
            hotKeys.add(k);
        });
        assertEquals(new ArrayList<>(ref.keySet()), hotKeys);
    }

    @Test
    void longStringsExercisingMultiMaskAndSpk32() {
        // Construct strings whose discriminative bits span > 8 bytes AND > 16 distinct bytes
        // (exercises MultiMask Byte-Gather <= 8 bytes AND > 8 bytes fallback AND SPK_8/16/32)
        HotMap<String, Integer> hot = HotMap.forStrings();
        Map<String, Integer> ref = new HashMap<>();

        String base = "a".repeat(80);
        for (int i = 0; i < 300; i++) {
            char[] chars = base.toCharArray();
            // Spread differing bits across 20 distant byte offsets (0, 4, 8, ..., 76)
            for (int b = 0; b < 20; b++) {
                if (((i >>> (b % 9)) & 1) != 0) {
                    chars[b * 4] = (char) ('b' + (i % 5));
                }
            }
            String key = new String(chars) + "-" + i;
            assertEquals(ref.put(key, i), hot.put(key, i));
        }
        assertEquals(ref.size(), hot.size());
        for (Map.Entry<String, Integer> e : ref.entrySet()) {
            assertEquals(e.getValue(), hot.get(e.getKey()));
        }
        // Prefix keys (one string is a strict prefix of another)
        String[] prefixes = {"", "a", "ab", "abc", "abcd", "abce", "a\0b", "a\0", "\0", "\u0001", "café", "日本語🚀"};
        for (int i = 0; i < prefixes.length; i++) {
            assertEquals(ref.put(prefixes[i], 1000 + i), hot.put(prefixes[i], 1000 + i));
        }
        for (Map.Entry<String, Integer> e : ref.entrySet()) {
            assertEquals(e.getValue(), hot.get(e.getKey()), "Failed lookup for key: " + e.getKey());
        }
        // Remove half and verify remaining
        int idx = 0;
        for (String k : new ArrayList<>(ref.keySet())) {
            if ((idx++ & 1) == 0) {
                assertEquals(ref.remove(k), hot.remove(k));
            }
        }
        assertEquals(ref.size(), hot.size());
        for (Map.Entry<String, Integer> e : ref.entrySet()) {
            assertEquals(e.getValue(), hot.get(e.getKey()));
        }
    }

    @Test
    void heightOptimalityAndDeleteTimeSiblingMerge() {
        HotMap<String, Integer> hot = HotMap.forStrings();
        for (int i = 0; i < 40; i++) {
            hot.put("key-prefix-" + i + "-suffix", i);
        }
        // 40 keys exceed MAX_FANOUT=32 => height 2
        assertEquals(2, hot.height());

        // Delete 20 keys => sibling merging collapses tree back down to height 1!
        for (int i = 0; i < 20; i++) {
            assertEquals(i, hot.remove("key-prefix-" + i + "-suffix"));
        }
        assertEquals(20, hot.size());
        assertEquals(1, hot.height(), "Delete-time sibling merge should collapse height 2 -> 1");
        for (int i = 20; i < 40; i++) {
            assertEquals(i, hot.get("key-prefix-" + i + "-suffix"));
        }
    }

    @Test
    void bulkBuildDuplicatesHeightAndSubsequentMutations() {
        String[] keys = new String[1200];
        Integer[] vals = new Integer[1200];
        TreeMap<String, Integer> ref = new TreeMap<>();
        java.util.Random rng = new java.util.Random(0xBEEFL);
        for (int i = 0; i < 1200; i++) {
            // Intentional duplicates + mixed ASCII & Unicode/NUL strings
            String k = (i % 97 == 0)
                    ? ("u-\u0000-\u0001-αβ-" + (i % 500))
                    : ("bulk-key-" + String.format("%04d", rng.nextInt(900)));
            keys[i] = k;
            vals[i] = i;
            ref.put(k, i);
        }
        HotMap<String, Integer> hot = HotMap.fromArrays(keys, vals);
        assertEquals(ref.size(), hot.size());
        assertTrue(hot.height() <= 3, "Bulk-built 900-key HOT should have height <= 3, got " + hot.height());
        for (Map.Entry<String, Integer> e : ref.entrySet()) {
            assertEquals(e.getValue(), hot.get(e.getKey()));
        }
        // Mutate bulk-built map (updates, inserts, deletes) and verify exact equivalence
        for (int i = 0; i < 400; i++) {
            String k = "bulk-key-" + String.format("%04d", rng.nextInt(1100));
            if (rng.nextBoolean()) {
                assertEquals(ref.put(k, 10_000 + i), hot.put(k, 10_000 + i));
            } else {
                assertEquals(ref.remove(k), hot.remove(k));
            }
        }
        assertEquals(ref.size(), hot.size());
        for (Map.Entry<String, Integer> e : ref.entrySet()) {
            assertEquals(e.getValue(), hot.get(e.getKey()));
        }
    }
}

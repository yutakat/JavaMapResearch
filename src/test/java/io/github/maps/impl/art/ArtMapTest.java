package io.github.maps.impl.art;

import org.junit.jupiter.api.Test;

import java.util.ArrayList;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

class ArtMapTest {

    @Test
    void nodeGrowthAndShrinkAcrossAllFourNodeTypes() {
        ArtMap<Integer, Integer> map = new ArtMap<>();
        TreeMap<Integer, Integer> ref = new TreeMap<>();

        // Insert 256 keys that all share bytes 0..2 = 0 and differ in byte 3 (0..255):
        // exercises Node4 -> Node16 -> Node48 -> Node256!
        for (int i = 0; i < 256; i++) {
            assertNull(map.put(i, i * 10));
            ref.put(i, i * 10);
            assertEquals(ref.size(), map.size());
            assertEquals(i * 10, map.get(i));
        }

        // Verify all 256 keys and misses
        for (int i = 0; i < 256; i++) {
            assertEquals(i * 10, map.get(i));
            assertTrue(map.containsKey(i));
        }
        assertNull(map.get(256));
        assertNull(map.get(-1));

        // Verify exact sorted order via forEach and entrySet
        List<Integer> forEachKeys = new ArrayList<>();
        map.forEach((k, v) -> {
            assertEquals(ref.get(k), v);
            forEachKeys.add(k);
        });
        assertEquals(new ArrayList<>(ref.keySet()), forEachKeys);

        // Delete all 256 keys in scrambled order to exercise Node256 -> Node48 -> Node16 -> Node4 -> Leaf -> empty
        Random rng = new Random(42L);
        List<Integer> order = new ArrayList<>(ref.keySet());
        for (int i = order.size() - 1; i > 0; i--) {
            int j = rng.nextInt(i + 1);
            Integer tmp = order.get(i);
            order.set(i, order.get(j));
            order.set(j, tmp);
        }
        for (Integer k : order) {
            assertEquals(ref.remove(k), map.remove(k));
            assertEquals(ref.size(), map.size());
            assertFalse(map.containsKey(k));
            assertNull(map.get(k));
            // Spot-check remaining entries
            if (ref.size() == 48 || ref.size() == 37 || ref.size() == 16 || ref.size() == 12
                    || ref.size() == 4 || ref.size() == 3 || ref.size() == 1) {
                for (Map.Entry<Integer, Integer> e : ref.entrySet()) {
                    assertEquals(e.getValue(), map.get(e.getKey()));
                }
            }
        }
        assertTrue(map.isEmpty());
    }

    @Test
    void longSharedPrefixesSplitsAndPathCollapse() {
        ArtMap<String, Integer> map = new ArtMap<>();
        TreeMap<String, Integer> ref = new TreeMap<>();

        String base = "https://api.enterprise-platform.example.com/v2/organizations/org-0001/workspaces/ws-alpha/projects/proj-9999/resources/";
        String[] keys = {
                base + "alpha/items/0001",
                base + "alpha/items/0002",
                base + "alpha/items/0010",
                base + "beta/items/0001",
                base + "beta",
                // Split inside the 120+ byte prefix at offset > 8
                "https://api.enterprise-platform.example.com/v2/organizations/org-0002/workspaces/ws-alpha",
                // Split inside the first 8 bytes (offset < 8)
                "http://api.enterprise-platform.example.com/health",
                // Prefix-collision short keys
                "", "a", "ab", "abc", "abcd"
        };

        for (int i = 0; i < keys.length; i++) {
            assertNull(map.put(keys[i], i));
            ref.put(keys[i], i);
        }
        assertEquals(ref.size(), map.size());

        // Miss probes that share the first 8 bytes ("https://") but diverge at byte 15, 50, or 125!
        String[] misses = {
                "https://DIFFERENT.example.com/v2/organizations/org-0001/workspaces/ws-alpha/projects/proj-9999/resources/alpha/items/0001",
                "https://api.enterprise-platform.example.com/v2/organizations/org-9999/workspaces/ws-alpha/projects/proj-9999/resources/alpha/items/0001",
                base + "alpha/items/0003",
                base + "gamma",
                "abcde",
                "b"
        };
        for (String miss : misses) {
            assertNull(map.get(miss), "Expected miss for " + miss);
            assertFalse(map.containsKey(miss));
            assertNull(map.remove(miss));
        }

        // Exact sorted order check
        List<String> actual = new ArrayList<>();
        map.forEach((k, v) -> {
            assertEquals(ref.get(k), v);
            actual.add(k);
        });
        assertEquals(new ArrayList<>(ref.keySet()), actual);

        // Delete to trigger 1-child path collapse on deep >8B prefixes
        for (String k : List.of(base + "alpha/items/0002", base + "alpha/items/0010", "ab", "abc")) {
            assertEquals(ref.remove(k), map.remove(k));
            assertEquals(ref.size(), map.size());
            for (Map.Entry<String, Integer> e : ref.entrySet()) {
                assertEquals(e.getValue(), map.get(e.getKey()));
            }
        }

        // Re-insert after collapse
        map.put(base + "alpha/items/0002", 777);
        ref.put(base + "alpha/items/0002", 777);
        assertEquals(777, map.get(base + "alpha/items/0002"));

        // Verify sorted order again
        List<String> after = new ArrayList<>();
        map.forEach((k, v) -> after.add(k));
        assertEquals(new ArrayList<>(ref.keySet()), after);
    }

    @Test
    void nonAsciiEmbeddedNulAndNullValues() {
        ArtMap<String, String> map = new ArtMap<>();
        // Start with fast ASCII keys, then lookup non-ASCII (must return null safely!)
        map.put("alpha", "1");
        map.put("beta", null);
        assertTrue(map.containsKey("beta"));
        assertNull(map.get("beta"));
        assertNull(map.get("café"));
        assertNull(map.get("a\u0000b"));
        assertFalse(map.containsKey("日本語"));

        // Insert non-ASCII and embedded NUL keys (flips allFastKeys to false)
        map.put("café", "coffee");
        map.put("日本語", "jp");
        map.put("a\u0000b", "nul1");
        map.put("a\u0000", "nul0");
        map.put("a\u0001b", "soh1");

        assertEquals("1", map.get("alpha"));
        assertTrue(map.containsKey("beta"));
        assertNull(map.get("beta"));
        assertEquals("coffee", map.get("café"));
        assertEquals("jp", map.get("日本語"));
        assertEquals("nul1", map.get("a\u0000b"));
        assertEquals("nul0", map.get("a\u0000"));
        assertEquals("soh1", map.get("a\u0001b"));
        assertEquals(7, map.size());

        assertEquals("nul1", map.remove("a\u0000b"));
        assertNull(map.get("a\u0000b"));
        assertEquals("nul0", map.get("a\u0000"));
        assertEquals(6, map.size());
    }

    @Test
    void iteratorRemoveAndLongKeys() {
        ArtMap<Long, String> map = new ArtMap<>();
        TreeMap<Long, String> ref = new TreeMap<>();
        long[] vals = {Long.MIN_VALUE, -1_000_000_000_000L, -1L, 0L, 1L, 42L, 1_000_000_000_000L, Long.MAX_VALUE};
        for (long v : vals) {
            map.put(v, "v" + v);
            ref.put(v, "v" + v);
        }
        Iterator<Map.Entry<Long, String>> it = map.entrySet().iterator();
        while (it.hasNext()) {
            Map.Entry<Long, String> e = it.next();
            if (e.getKey() < 0) {
                it.remove();
                ref.remove(e.getKey());
            }
        }
        assertEquals(ref, map);
        List<Long> keys = new ArrayList<>();
        map.forEach((k, v) -> keys.add(k));
        assertEquals(new ArrayList<>(ref.keySet()), keys);
    }

    @Test
    void randomizedFuzzIntegerMatchesTreeMap() {
        ArtMap<Integer, Integer> map = new ArtMap<>();
        TreeMap<Integer, Integer> ref = new TreeMap<>();
        Random rng = new Random(0xA17_1234L);

        int[] pool = new int[2000];
        for (int i = 0; i < pool.length; i++) {
            // Mix dense low ints, wide random ints, and boundary values
            pool[i] = switch (i % 4) {
                case 0 -> i - 1000;
                case 1 -> rng.nextInt();
                case 2 -> (i / 4) * 256 + (i & 3);
                default -> Integer.MIN_VALUE + i;
            };
        }

        for (int step = 0; step < 30_000; step++) {
            int k = pool[rng.nextInt(pool.length)];
            int op = rng.nextInt(100);
            if (op < 45) {
                Integer v = (step % 17 == 0) ? null : step;
                assertEquals(ref.put(k, v), map.put(k, v), "put mismatch at step " + step);
            } else if (op < 75) {
                assertEquals(ref.get(k), map.get(k), "get mismatch at step " + step);
                assertEquals(ref.containsKey(k), map.containsKey(k), "containsKey mismatch at step " + step);
            } else {
                assertEquals(ref.remove(k), map.remove(k), "remove mismatch at step " + step);
            }
            assertEquals(ref.size(), map.size(), "size mismatch at step " + step);
        }

        List<Integer> actualOrder = new ArrayList<>(map.size());
        map.forEach((k, v) -> {
            assertEquals(ref.get(k), v);
            actualOrder.add(k);
        });
        assertEquals(new ArrayList<>(ref.keySet()), actualOrder);
    }

    @Test
    void randomizedFuzzStringMatchesTreeMap() {
        ArtMap<String, Integer> map = new ArtMap<>();
        TreeMap<String, Integer> ref = new TreeMap<>();
        Random rng = new Random(0xA17_5678L);

        String[] prefixes = {
                "",
                "k/",
                "org/tenant-0001/service-alpha/v2/",
                "https://api.example.com/v2/orgs/alpha/workspaces/ws-0001/records/"
        };
        String[] pool = new String[1500];
        for (int i = 0; i < pool.length; i++) {
            String pfx = prefixes[i % prefixes.length];
            pool[i] = pfx + "id-" + (i / 10) + "-" + (char) ('a' + (i % 26));
        }

        for (int step = 0; step < 30_000; step++) {
            String k = pool[rng.nextInt(pool.length)];
            int op = rng.nextInt(100);
            if (op < 45) {
                assertEquals(ref.put(k, step), map.put(k, step), "put mismatch at step " + step);
            } else if (op < 75) {
                assertEquals(ref.get(k), map.get(k), "get mismatch at step " + step);
                assertEquals(ref.containsKey(k), map.containsKey(k));
            } else {
                assertEquals(ref.remove(k), map.remove(k), "remove mismatch at step " + step);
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

    @Test
    void arenaArtNodeGrowthShrinkLongPrefixesAndFuzz() {
        // 1. Node4 -> Node16 -> Node48 -> Node256 -> empty (exercises all intrusive free lists too)
        ArenaArtMap<Integer, Integer> intMap = new ArenaArtMap<>();
        TreeMap<Integer, Integer> intRef = new TreeMap<>();
        for (int round = 0; round < 2; round++) {
            for (int i = 0; i < 256; i++) {
                assertNull(intMap.put(i, i * 10 + round));
                intRef.put(i, i * 10 + round);
                assertEquals(i * 10 + round, intMap.get(i));
            }
            List<Integer> keys = new ArrayList<>();
            intMap.forEach((k, v) -> {
                assertEquals(intRef.get(k), v);
                keys.add(k);
            });
            assertEquals(new ArrayList<>(intRef.keySet()), keys);
            for (int i = 255; i >= 0; i--) {
                assertEquals(intRef.remove(i), intMap.remove(i));
                assertNull(intMap.get(i));
            }
            assertTrue(intMap.isEmpty());
        }

        // 2. Deep >120 B URL prefix chains (multiple Node1s), splits at <8, 8, >8, >16, and merges/collapses
        ArenaArtMap<String, Integer> strMap = new ArenaArtMap<>();
        TreeMap<String, Integer> strRef = new TreeMap<>();
        String base = "https://api.enterprise-platform.example.com/v2/organizations/org-0001/workspaces/ws-alpha/projects/proj-9999/resources/";
        String[] urls = {
                base + "alpha/items/0001",
                base + "alpha/items/0002",
                base + "alpha/items/0010",
                base + "beta/items/0001",
                base + "beta",
                "https://api.enterprise-platform.example.com/v2/organizations/org-0002/workspaces/ws-alpha",
                "https://DIFFERENT.example.com/v2/health",
                "http://api.enterprise-platform.example.com/health",
                "", "a", "ab", "abc", "café", "a\u0000b", "a\u0000"
        };
        for (int i = 0; i < urls.length; i++) {
            assertNull(strMap.put(urls[i], i));
            strRef.put(urls[i], i);
        }
        assertEquals(strRef.size(), strMap.size());
        for (Map.Entry<String, Integer> e : strRef.entrySet()) {
            assertEquals(e.getValue(), strMap.get(e.getKey()));
        }
        assertNull(strMap.get(base + "alpha/items/0003"));
        assertNull(strMap.get("https://api.enterprise-platform.example.com/v2/organizations/org-9999/workspaces/ws-alpha"));
        for (String k : List.of(base + "alpha/items/0002", base + "alpha/items/0010", "ab", "a\u0000b")) {
            assertEquals(strRef.remove(k), strMap.remove(k));
            for (Map.Entry<String, Integer> e : strRef.entrySet()) {
                assertEquals(e.getValue(), strMap.get(e.getKey()));
            }
        }

        // 3. 30,000-step randomized fuzz on Integer + String (including chunk growth & free-list reuse)
        Random rng = new Random(0xA4E4A_999L);
        ArenaArtMap<Integer, Integer> fuzzInt = new ArenaArtMap<>();
        TreeMap<Integer, Integer> refInt = new TreeMap<>();
        int[] iPool = new int[3000];
        for (int i = 0; i < iPool.length; i++) {
            iPool[i] = (i % 3 == 0) ? rng.nextInt() : (i - 1500);
        }
        for (int step = 0; step < 30_000; step++) {
            int k = iPool[rng.nextInt(iPool.length)];
            int op = rng.nextInt(100);
            if (op < 45) {
                Integer v = (step % 19 == 0) ? null : step;
                assertEquals(refInt.put(k, v), fuzzInt.put(k, v));
            } else if (op < 75) {
                assertEquals(refInt.get(k), fuzzInt.get(k));
                assertEquals(refInt.containsKey(k), fuzzInt.containsKey(k));
            } else {
                assertEquals(refInt.remove(k), fuzzInt.remove(k));
            }
            assertEquals(refInt.size(), fuzzInt.size());
        }
        List<Integer> ordI = new ArrayList<>(fuzzInt.size());
        fuzzInt.forEach((k, v) -> {
            assertEquals(refInt.get(k), v);
            ordI.add(k);
        });
        assertEquals(new ArrayList<>(refInt.keySet()), ordI);

        ArenaArtMap<String, Integer> fuzzStr = new ArenaArtMap<>();
        TreeMap<String, Integer> refStr = new TreeMap<>();
        String[] pfxs = {"", "p/", "https://api.example.com/v2/orgs/alpha/workspaces/ws-0001/records/"};
        String[] sPool = new String[2000];
        for (int i = 0; i < sPool.length; i++) {
            sPool[i] = pfxs[i % pfxs.length] + "item-" + (i / 8) + "-" + (char) ('a' + (i % 26));
        }
        for (int step = 0; step < 30_000; step++) {
            String k = sPool[rng.nextInt(sPool.length)];
            int op = rng.nextInt(100);
            if (op < 45) {
                assertEquals(refStr.put(k, step), fuzzStr.put(k, step));
            } else if (op < 75) {
                assertEquals(refStr.get(k), fuzzStr.get(k));
                assertEquals(refStr.containsKey(k), fuzzStr.containsKey(k));
            } else {
                assertEquals(refStr.remove(k), fuzzStr.remove(k));
            }
            assertEquals(refStr.size(), fuzzStr.size());
        }
        List<String> ordS = new ArrayList<>(fuzzStr.size());
        fuzzStr.forEach((k, v) -> {
            assertEquals(refStr.get(k), v);
            ordS.add(k);
        });
        assertEquals(new ArrayList<>(refStr.keySet()), ordS);
    }

    @Test
    void arenaArtVectorNode16MatchesSwarIncludingZeroByteAndPartialNodes() {
        assertTrue(ArenaArtMap.VECTOR_NODE16_ENABLED, "Expected ByteVector Node16 enabled under maven test");

        // 1) Exhaustive direct Node16 kernel equivalence (VectorNode16Helper vs branchless SWAR movemask)
        //    across counts 5..16, both with and without key byte 0, probing all 256 byte values!
        java.lang.invoke.VarHandle intLe =
                java.lang.invoke.MethodHandles.byteArrayViewVarHandle(int[].class, java.nio.ByteOrder.LITTLE_ENDIAN);
        for (int count = 5; count <= 16; count++) {
            for (boolean includeZero : new boolean[]{false, true}) {
                byte[] slab = new byte[160];
                int base = 80; // second node in slab (non-zero aligned offset)
                for (int i = 0; i < count; i++) {
                    int keyByte = includeZero ? (i == 0 ? 0 : i * 13) : (i * 13 + 5);
                    slab[base + i] = (byte) keyByte;
                    intLe.set(slab, base + 16 + (i << 2), 0x2000_0000 | (i + 1));
                }
                for (int probe = 0; probe < 256; probe++) {
                    int swar = ArenaArtMap.findChildNode16Swar(slab, base, probe);
                    int vec = VectorNode16Helper.findChildNode16(slab, base, probe);
                    assertEquals(swar, vec,
                            "Mismatch count=" + count + " includeZero=" + includeZero + " probe=" + probe);
                }
            }
        }

        // 2) End-to-end partial Node16 (counts 5..16) with and without NUL terminator ("p")
        for (int count = 5; count <= 16; count++) {
            ArenaArtMap<String, Integer> noZero = new ArenaArtMap<>();
            ArenaArtMap<String, Integer> withZero = new ArenaArtMap<>();
            for (int i = 0; i < count; i++) {
                noZero.put("p" + (char) ('a' + i) + "-tail", i);
                withZero.put((i == 0) ? "p" : ("p" + (char) ('a' + i) + "-tail"), i + 100);
            }
            for (int i = 0; i < count; i++) {
                String probe = "p" + (char) ('a' + i) + "-tail";
                assertEquals(i, noZero.get(probe));
                if (i > 0) {
                    assertEquals(i + 100, withZero.get(probe));
                }
            }
            assertNull(noZero.get("p"));
            assertEquals(100, withZero.get("p"));
        }
    }
}

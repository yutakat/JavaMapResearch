package io.github.maps.impl.art;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.BurstArtMap.SuffixMode;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;
import org.junit.jupiter.params.provider.ValueSource;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

class BurstArtMapTest {

    @ParameterizedTest
    @ValueSource(ints = {4, 8, 16, 32, 64})
    void randomizedPutUpdateRemoveMatchesTreeMap(int burstLimit) {
        BurstArtMap<Integer> map = new BurstArtMap<>(burstLimit);
        TreeMap<String, Integer> ref = new TreeMap<>();
        Random rng = new Random(0xB0457A27L + burstLimit);

        String[] prefixes = {"", "a", "ab", "https://example.com/api/v1/", "https://example.com/api/v2/", "user:", "0000"};
        List<String> pool = new ArrayList<>();
        for (int i = 0; i < 600; i++) {
            String p = prefixes[rng.nextInt(prefixes.length)];
            int len = rng.nextInt(20);
            StringBuilder sb = new StringBuilder(p);
            for (int j = 0; j < len; j++) {
                sb.append((char) ('a' + rng.nextInt(12)));
            }
            pool.add(sb.toString());
        }

        for (int op = 0; op < 6000; op++) {
            int action = rng.nextInt(10);
            String k = pool.get(rng.nextInt(pool.size()));
            if (action < 6) {
                int v = op;
                assertEquals(ref.put(k, v), map.put(k, v), "put mismatch at op " + op);
            } else if (action < 8) {
                assertEquals(ref.get(k), map.get(k), "get mismatch at op " + op);
                assertEquals(ref.containsKey(k), map.containsKey(k), "containsKey mismatch at op " + op);
            } else {
                assertEquals(ref.remove(k), map.remove(k), "remove mismatch at op " + op);
            }
            assertEquals(ref.size(), map.size(), "size mismatch at op " + op);

            if (op == 2500) {
                map.compact();
                assertMapEquals(ref, map);
            }
        }
        assertMapEquals(ref, map);

        // Remove everything down to empty
        for (String k : new ArrayList<>(ref.keySet())) {
            assertEquals(ref.remove(k), map.remove(k));
        }
        assertTrue(map.isEmpty());
        assertEquals(0, map.size());
        assertNull(map.get(pool.get(0)));
    }

    @Test
    void prefixChainsAndEmptyStringAcrossBurstsAndCompact() {
        BurstArtMap<Integer> map = new BurstArtMap<>(8);
        TreeMap<String, Integer> ref = new TreeMap<>();
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i <= 40; i++) {
            String k = sb.toString();
            map.put(k, i);
            ref.put(k, i);
            sb.append('x');
        }
        for (int i = 0; i <= 40; i++) {
            String k = "x".repeat(i) + "y";
            map.put(k, 100 + i);
            ref.put(k, 100 + i);
        }
        assertMapEquals(ref, map);

        map.compact();
        assertMapEquals(ref, map);

        map.compact(SuffixMode.SUFFIX_HOPE_SC);
        assertMapEquals(ref, map);

        // Remove every other prefix
        for (int i = 0; i <= 40; i += 2) {
            String k = "x".repeat(i);
            assertEquals(ref.remove(k), map.remove(k));
        }
        assertMapEquals(ref, map);
    }

    @ParameterizedTest
    @EnumSource(SuffixMode.class)
    void compactAndFromStringArenaArtAllSuffixModes(SuffixMode mode) {
        Dataset ds = Dataset.generate(KeyType.URL, 4096);
        StringArenaArtMap<Object> art = new StringArenaArtMap<>();
        BurstArtMap<Object> dyn = new BurstArtMap<>(32);
        TreeMap<String, Object> ref = new TreeMap<>();

        for (int i = 0; i < ds.presentKeys.length; i++) {
            String k = (String) ds.presentKeys[i];
            Object v = ds.values[i];
            art.put(k, v);
            dyn.put(k, v);
            ref.put(k, v);
        }

        // 1. Dynamic -> compact(mode)
        dyn.compact(mode);
        assertEquals(mode, dyn.suffixMode());
        assertMapEquals(ref, dyn);

        // 2. Direct fromStringArenaArt
        BurstArtMap<Object> fromArt = BurstArtMap.fromStringArenaArt(art, 64, mode);
        assertEquals(mode, fromArt.suffixMode());
        assertMapEquals(ref, fromArt);

        // 3. Mutable operations AFTER Suffix-HOPE compaction (new ASCII puts, updates, removes)
        for (int i = 0; i < 200; i++) {
            String nk = "https://example.org/new-mutable/item-" + i + "?q=burst";
            assertNull(fromArt.put(nk, 900_000 + i));
            ref.put(nk, 900_000 + i);
        }
        for (int i = 0; i < 100; i++) {
            String ek = (String) ds.presentKeys[i * 17];
            assertEquals(ref.put(ek, -i), fromArt.put(ek, -i));
        }
        for (int i = 0; i < 50; i++) {
            String rk = (String) ds.presentKeys[i * 31 + 1];
            assertEquals(ref.remove(rk), fromArt.remove(rk));
        }
        assertMapEquals(ref, fromArt);

        // 4. Late misses must return null
        for (int i = 0; i < 512; i++) {
            String mk = (String) ds.lateMissProbeKeys[i];
            assertFalse(fromArt.containsKey(mk));
            assertNull(fromArt.get(mk));
        }
    }

    @Test
    void unicodeNulAndControlByteUpgradeFromHopeMode() {
        BurstArtMap<String> map = new BurstArtMap<>(16);
        TreeMap<String, String> ref = new TreeMap<>();
        for (int i = 0; i < 200; i++) {
            String k = "https://site.test/path/" + i;
            map.put(k, "v" + i);
            ref.put(k, "v" + i);
        }
        map.compact(SuffixMode.SUFFIX_ONPAIR16_HOPE);
        assertEquals(SuffixMode.SUFFIX_ONPAIR16_HOPE, map.suffixMode());

        // Insert NUL, 0x01, CJK, emoji -> must seamlessly downgrade to RAW & preserve all entries
        String[] specials = {
                "https://site.test/path/\u0000nul",
                "https://site.test/path/\u0001soh",
                "https://site.test/path/\u0000\u0001\u0000",
                "日本語キー/テスト",
                "emoji-🚀-key",
                "\u0000",
                "\u0001"
        };
        for (String s : specials) {
            map.put(s, "sp:" + s);
            ref.put(s, "sp:" + s);
        }
        assertEquals(SuffixMode.RAW, map.suffixMode());
        for (Map.Entry<String, String> e : ref.entrySet()) {
            assertEquals(e.getValue(), map.get(e.getKey()), "missing key: " + e.getKey());
        }
        assertEquals(ref.size(), map.size());

        // Compact again in general UTF-8 mode
        map.compact();
        for (Map.Entry<String, String> e : ref.entrySet()) {
            assertEquals(e.getValue(), map.get(e.getKey()));
        }
        assertEquals(ref.size(), map.size());
    }

    @Test
    void datasetEquivalenceAcrossKeyTypes() {
        for (KeyType kt : new KeyType[]{KeyType.STRING, KeyType.UUID, KeyType.URL, KeyType.ZIPF_TEXT, KeyType.ZIPF_URL}) {
            Dataset ds = Dataset.generate(kt, 4096);
            BurstArtMap<Object> map = BurstArtMap.fromObjectArrays(ds.presentKeys, ds.values, 32);
            TreeMap<String, Object> ref = new TreeMap<>();
            for (int i = 0; i < ds.presentKeys.length; i++) {
                ref.put((String) ds.presentKeys[i], ds.values[i]);
            }
            assertMapEquals(ref, map);
            for (int i = 0; i < 512; i++) {
                assertNull(map.get(ds.missProbeKeys[i]));
                assertNull(map.get(ds.lateMissProbeKeys[i]));
            }
        }
    }

    @Test
    void deferredFoldBuildsPureArtThenCompactsToNodeWh() {
        Dataset ds = Dataset.generate(KeyType.ZIPF_TEXT, 4096);
        BurstArtMap<Object> map = BurstArtMap.fromObjectArrays(ds.presentKeys, ds.values, 64, true);
        TreeMap<String, Object> ref = new TreeMap<>();
        for (int i = 0; i < ds.presentKeys.length; i++) {
            ref.put((String) ds.presentKeys[i], ds.values[i]);
        }
        assertTrue(map.isDeferredFold());
        assertEquals(0, map.nodeStats()[0], "deferredFold must not allocate NodeWH before compact()");
        assertMapEquals(ref, map);

        // Include UTF-8 key while still in deferredFold mode
        map.put("日本語-deferred-key", 99999);
        ref.put("日本語-deferred-key", 99999);
        assertEquals(0, map.nodeStats()[0]);
        assertMapEquals(ref, map);

        map.compact();
        assertFalse(map.isDeferredFold(), "compact() should exit deferredFold mode");
        assertTrue(map.nodeStats()[0] > 0, "compact() should fold small subtrees into NodeWH");
        assertMapEquals(ref, map);

        // Post-compaction mutations work normally
        for (int i = 0; i < 100; i++) {
            String k = "post-compact-" + i;
            map.put(k, i);
            ref.put(k, i);
        }
        assertMapEquals(ref, map);
    }

    private static <V> void assertMapEquals(TreeMap<String, V> ref, BurstArtMap<V> map) {
        assertEquals(ref.size(), map.size(), "size mismatch");
        for (Map.Entry<String, V> e : ref.entrySet()) {
            assertTrue(map.containsKey(e.getKey()), "containsKey false for: " + e.getKey());
            assertEquals(e.getValue(), map.get(e.getKey()), "value mismatch for: " + e.getKey());
        }
        List<String> expectedOrder = new ArrayList<>(ref.keySet());
        List<String> actualOrder = new ArrayList<>(map.size());
        map.forEach((k, v) -> {
            assertEquals(ref.get(k), v, "forEach value mismatch for: " + k);
            actualOrder.add(k);
        });
        assertEquals(expectedOrder, actualOrder, "forEach order mismatch");
    }
}

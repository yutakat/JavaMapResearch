package io.github.maps.impl.wormhole;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.StringArenaArtMap;
import io.github.maps.impl.wormhole.StringArtWormholeMap.SuffixMode;
import org.junit.jupiter.api.Test;

import java.util.ArrayList;
import java.util.List;
import java.util.SplittableRandom;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

class StringArtWormholeMapTest {

    @Test
    void allModesAndConstructionPathsMatchTreeMapAcrossAllStringDatasets() {
        KeyType[] keyTypes = {
                KeyType.STRING, KeyType.UUID, KeyType.SFDC_ID18,
                KeyType.URL, KeyType.ZIPF_TEXT, KeyType.ZIPF_URL
        };
        for (KeyType kt : keyTypes) {
            Dataset ds = Dataset.generate(kt, 1024);
            String[] keys = new String[ds.presentKeys.length];
            Object[] vals = ds.values;
            StringArenaArtMap<Object> art = new StringArenaArtMap<>();
            TreeMap<String, Object> ref = new TreeMap<>();
            for (int i = 0; i < keys.length; i++) {
                keys[i] = (String) ds.presentKeys[i];
                art.put(keys[i], vals[i]);
                ref.put(keys[i], vals[i]);
            }

            for (SuffixMode mode : SuffixMode.values()) {
                StringArtWormholeMap<Object> fromArt = StringArtWormholeMap.fromStringArenaArt(art, mode);
                StringArtWormholeMap<Object> fromArtFixed = StringArtWormholeMap.fromStringArenaArtFixedChunk(art, mode);
                StringArtWormholeMap<Object> presampled = StringArtWormholeMap.fromArraysPresampled(keys, vals, mode);
                StringArtWormholeMap<Object> dynamic = StringArtWormholeMap.fromArraysDynamic(keys, vals, mode);

                for (StringArtWormholeMap<Object> m : List.of(fromArt, fromArtFixed, presampled, dynamic)) {
                    assertEquals(ref.size(), m.size(), "size mismatch on " + kt + " / " + mode);
                    assertEquals(ref.firstKey(), m.firstKey());
                    assertEquals(ref.lastKey(), m.lastKey());

                    for (int i = 0; i < 128; i++) {
                        String hk = (String) ds.zipfHitProbeKeys[i];
                        assertEquals(ref.get(hk), m.get(hk), "hit mismatch on " + kt + " / " + mode);
                        assertNull(m.get(ds.earlyMissProbeKeys[i]), "earlyMiss false hit on " + kt + " / " + mode);
                        assertNull(m.get(ds.lateMissProbeKeys[i]), "lateMiss false hit on " + kt + " / " + mode);
                        String lm = (String) ds.lateMissProbeKeys[i];
                        assertEquals(ref.floorKey(lm), m.floorKey(lm), "floorKey mismatch on " + kt + " / " + mode);
                        assertEquals(ref.ceilingKey(lm), m.ceilingKey(lm), "ceilingKey mismatch on " + kt + " / " + mode);
                    }

                    // Verify exact sorted forEach order
                    List<String> actualOrder = new ArrayList<>(m.size());
                    m.forEach((k, v) -> {
                        assertEquals(ref.get(k), v);
                        actualOrder.add(k);
                    });
                    assertEquals(new ArrayList<>(ref.keySet()), actualOrder, "order mismatch on " + kt + " / " + mode);
                }
            }
        }
    }

    @Test
    void postArtConversionMutationFuzzPutUpdateRemoveAgainstTreeMap() {
        Dataset ds = Dataset.generate(KeyType.ZIPF_URL, 1500);
        StringArenaArtMap<Integer> art = new StringArenaArtMap<>();
        TreeMap<String, Integer> ref = new TreeMap<>();
        for (int i = 0; i < 800; i++) {
            String k = (String) ds.presentKeys[i];
            art.put(k, i);
            ref.put(k, i);
        }

        for (SuffixMode mode : new SuffixMode[]{SuffixMode.RAW, SuffixMode.SUFFIX_HOPE_SC, SuffixMode.SUFFIX_HOPE_ALM, SuffixMode.SUFFIX_ONPAIR16_HOPE}) {
            StringArtWormholeMap<Integer> map = StringArtWormholeMap.fromStringArenaArt(art, mode);
            TreeMap<String, Integer> curRef = new TreeMap<>(ref);
            SplittableRandom rng = new SplittableRandom(12345L + mode.ordinal());

            // 3,000 random mutations: inserts (new prefixes + unseen suffixes), updates, removes
            for (int step = 0; step < 3000; step++) {
                int op = rng.nextInt(10);
                if (op < 5) {
                    String k = (op == 0)
                            ? (String) ds.lateMissProbeKeys[rng.nextInt(512)]
                            : (op == 1 ? (String) ds.earlyMissProbeKeys[rng.nextInt(512)]
                                       : (String) ds.presentKeys[rng.nextInt(ds.presentKeys.length)]);
                    Integer val = step + 10_000;
                    assertEquals(curRef.put(k, val), map.put(k, val), "put mismatch at step " + step + " mode=" + mode);
                } else if (op < 8 && !curRef.isEmpty()) {
                    String k = (String) ds.presentKeys[rng.nextInt(ds.presentKeys.length)];
                    assertEquals(curRef.remove(k), map.remove(k), "remove mismatch at step " + step + " mode=" + mode);
                } else {
                    String k = (String) ds.lateMissProbeKeys[rng.nextInt(512)];
                    assertEquals(curRef.remove(k), map.remove(k));
                }
                assertEquals(curRef.size(), map.size());
            }

            List<String> keysOut = new ArrayList<>(map.size());
            map.forEach((k, v) -> {
                assertEquals(curRef.get(k), v);
                keysOut.add(k);
            });
            assertEquals(new ArrayList<>(curRef.keySet()), keysOut);
            for (String k : curRef.keySet()) {
                assertEquals(curRef.get(k), map.get(k));
            }
        }
    }

    @Test
    void edgeCasesEmptySingletonUnicodeNulAndUpgradeFromAscii() {
        StringArtWormholeMap<Integer> empty = new StringArtWormholeMap<>();
        assertTrue(empty.isEmpty());
        assertNull(empty.get("x"));
        assertNull(empty.floorKey("x"));
        assertNull(empty.ceilingKey("x"));

        // Start as fast-ASCII SUFFIX_HOPE_SC from StringArenaArtMap, then mutate with empty, NUL, \u0001, and UTF-8!
        StringArenaArtMap<Integer> art = new StringArenaArtMap<>();
        for (int i = 0; i < 200; i++) {
            art.put("https://api.example.com/item-" + i, i);
        }
        StringArtWormholeMap<Integer> map = StringArtWormholeMap.fromStringArenaArt(art, SuffixMode.SUFFIX_HOPE_SC);
        TreeMap<String, Integer> ref = new TreeMap<>();
        art.forEach(ref::put);

        String[] tricky = {"", "a", "a\0b", "a\0", "a\u0001b", "a\u0001\0c", "日本語キー", "🚀emoji/path"};
        for (int i = 0; i < tricky.length; i++) {
            assertEquals(ref.put(tricky[i], 9000 + i), map.put(tricky[i], 9000 + i));
        }
        assertEquals(ref.size(), map.size());
        for (String k : ref.keySet()) {
            assertEquals(ref.get(k), map.get(k), "Failed on tricky key: " + k);
        }
        // Drain completely to empty and re-insert
        for (String k : new ArrayList<>(ref.keySet())) {
            assertEquals(ref.remove(k), map.remove(k));
        }
        assertTrue(map.isEmpty());
        assertNull(map.put("reborn", 42));
        assertEquals(42, map.get("reborn"));
        assertEquals("reborn", map.firstKey());
        assertEquals("reborn", map.lastKey());
    }
}

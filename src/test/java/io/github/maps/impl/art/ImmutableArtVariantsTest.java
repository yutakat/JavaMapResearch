package io.github.maps.impl.art;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import org.junit.jupiter.api.Test;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

class ImmutableArtVariantsTest {

    @Test
    void testEdgeCasesEmptyPrefixesLongPrefixesAndUtf8() {
        List<String> ks = new ArrayList<>();
        List<Integer> vs = new ArrayList<>();
        ks.add("");
        ks.add("a");
        ks.add("ab");
        ks.add("abc");
        ks.add("user");
        ks.add("user/");
        ks.add("user/1");
        ks.add("日本語キー1");
        ks.add("日本語キー2");
        String longPfx = "x".repeat(310);
        for (int i = 0; i < 80; i++) {
            ks.add(longPfx + String.format("%03d", i));
        }
        // Duplicate key overwrite test
        ks.add("user/1");
        for (int i = 0; i < ks.size(); i++) vs.add(i);

        TreeMap<String, Integer> ref = new TreeMap<>();
        for (int i = 0; i < ks.size(); i++) ref.put(ks.get(i), vs.get(i));

        ImmutablePopArtMap<Integer> pop = ImmutablePopArtMap.fromObjectArrays(ks.toArray(), vs.toArray());
        ImmutableBurstArtMap<Integer> burst64 = ImmutableBurstArtMap.fromObjectArrays(ks.toArray(), vs.toArray(), 64);
        ImmutableBurstArtMap<Integer> burst8 = ImmutableBurstArtMap.fromObjectArrays(ks.toArray(), vs.toArray(), 8);

        for (Map<String, Integer> m : List.of(pop, burst64, burst8)) {
            assertEquals(ref.size(), m.size());
            for (Map.Entry<String, Integer> e : ref.entrySet()) {
                assertEquals(e.getValue(), m.get(e.getKey()));
                assertNull(m.get(e.getKey() + "~"));
            }
            assertNull(m.get("nonexistent"));
            List<String> order = new ArrayList<>();
            m.forEach((k, v) -> {
                assertEquals(ref.get(k), v);
                order.add(k);
            });
            assertEquals(new ArrayList<>(ref.keySet()), order);
        }
    }

    @Test
    void testDatasetsAndFromStringArenaArtEquivalence() {
        for (KeyType kt : new KeyType[]{KeyType.UUID, KeyType.URL, KeyType.ZIPF_TEXT, KeyType.ZIPF_URL}) {
            Dataset ds = Dataset.generate(kt, 4096);
            StringArenaArtMap<Integer> art = StringArenaArtMap.fromObjectArrays(ds.presentKeys, ds.values);
            TreeMap<String, Integer> ref = new TreeMap<>();
            for (int i = 0; i < ds.presentKeys.length; i++) {
                ref.put((String) ds.presentKeys[i], (Integer) ds.values[i]);
            }

            ImmutablePopArtMap<Integer> pop1 = ImmutablePopArtMap.fromObjectArrays(ds.presentKeys, ds.values);
            ImmutablePopArtMap<Integer> pop2 = ImmutablePopArtMap.fromStringArenaArt(art);
            ImmutableBurstArtMap<Integer> burst1 = ImmutableBurstArtMap.fromObjectArrays(ds.presentKeys, ds.values, 64);
            ImmutableBurstArtMap<Integer> burst2 = ImmutableBurstArtMap.fromStringArenaArt(art, 64);
            ImmutableBurstArtMap<Integer> burst32 = ImmutableBurstArtMap.fromStringArenaArt(art, 32);

            for (Map<String, Integer> m : List.of(pop1, pop2, burst1, burst2, burst32)) {
                assertEquals(ref.size(), m.size(), "size mismatch on " + kt);
                for (int i = 0; i < 1024; i++) {
                    String hit = (String) ds.hitProbeKeys[i];
                    assertEquals(ref.get(hit), m.get(hit), "hit mismatch on " + kt);
                    String miss = (String) ds.lateMissProbeKeys[i];
                    assertEquals(ref.get(miss), m.get(miss), "miss mismatch on " + kt);
                }
                List<String> order = new ArrayList<>(ref.size());
                m.forEach((k, v) -> {
                    assertEquals(ref.get(k), v);
                    order.add(k);
                });
                assertEquals(new ArrayList<>(ref.keySet()), order, "order mismatch on " + kt);
            }
        }
    }
}

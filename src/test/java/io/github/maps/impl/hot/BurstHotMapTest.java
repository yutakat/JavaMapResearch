package io.github.maps.impl.hot;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import org.junit.jupiter.api.Test;

import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

class BurstHotMapTest {

    @Test
    void edgeCasesAndDifferentialFuzz() {
        BurstHotMap<Integer> map = new BurstHotMap<>(16);
        TreeMap<String, Integer> ref = new TreeMap<>();

        String longPfx = "p".repeat(300);
        String[] specials = {
                "", "a", "ab", "abc", "user", "user/", "user/1", "user/10", "user/2",
                longPfx, longPfx + "0", longPfx + "1", longPfx + "a", longPfx + "z"
        };
        int v = 1;
        for (String k : specials) {
            assertEquals(ref.put(k, v), map.put(k, v));
            v++;
        }
        for (String k : specials) {
            assertEquals(ref.put(k, v), map.put(k, v));
            v++;
        }

        Random rng = new Random(0xB0457_407L);
        String[] alphas = {"0123456789", "0123456789abcdef", "abcdefghijklmnopqrstuvwxyz/_-."};
        for (int i = 0; i < 8_000; i++) {
            String alpha = alphas[rng.nextInt(alphas.length)];
            int len = 1 + rng.nextInt(18);
            StringBuilder sb = new StringBuilder(len);
            if (rng.nextInt(4) == 0) sb.append("prefix_shared_");
            for (int j = 0; j < len; j++) sb.append(alpha.charAt(rng.nextInt(alpha.length())));
            String k = sb.toString();
            assertEquals(ref.put(k, i), map.put(k, i));
        }
        assertEquals(ref.size(), map.size());
        for (Map.Entry<String, Integer> e : ref.entrySet()) {
            assertEquals(e.getValue(), map.get(e.getKey()));
        }
        assertNull(map.get("not_present_key_xyz"));

        List<String> actual = new ArrayList<>(map.size());
        map.rangeScan((kb, val) -> {
            String s = new String(kb, StandardCharsets.UTF_8);
            assertEquals(ref.get(s), val);
            actual.add(s);
        });
        assertEquals(new ArrayList<>(ref.keySet()), actual);
    }

    @Test
    void datasetsEquivalence() {
        for (KeyType kt : new KeyType[]{KeyType.UUID, KeyType.URL, KeyType.ZIPF_TEXT}) {
            Dataset ds = Dataset.generate(kt, 16_384);
            BurstHotMap<Integer> map = new BurstHotMap<>(64);
            TreeMap<String, Integer> ref = new TreeMap<>();
            for (int i = 0; i < ds.presentKeys.length; i++) {
                String k = (String) ds.presentKeys[i];
                Integer val = (Integer) ds.values[i];
                assertEquals(ref.put(k, val), map.put(k, val));
            }
            assertEquals(ref.size(), map.size());
            for (int i = 0; i < 1024; i++) {
                String hit = (String) ds.hitProbeKeys[i];
                assertEquals(ref.get(hit), map.get(hit), "hit mismatch on " + kt);
                String miss = (String) ds.lateMissProbeKeys[i];
                assertEquals(ref.get(miss), map.get(miss), "miss mismatch on " + kt);
            }
            List<String> actual = new ArrayList<>(map.size());
            map.rangeScan((kb, val) -> actual.add(new String(kb, StandardCharsets.UTF_8)));
            assertEquals(new ArrayList<>(ref.keySet()), actual, "order mismatch on " + kt);
            BurstHotMap.Stats st = map.stats();
            assertTrue(st.maxDepth() <= 4, "Expected shallow HOT tree on " + kt + ", got depth " + st.maxDepth());
        }
    }

    @Test
    void avx2Equivalence() {
        for (KeyType kt : new KeyType[]{KeyType.UUID, KeyType.URL, KeyType.ZIPF_TEXT}) {
            Dataset ds = Dataset.generate(kt, 16_384);
            BurstHotMap<Integer> map = new BurstHotMap<>(64, true);
            TreeMap<String, Integer> ref = new TreeMap<>();
            for (int i = 0; i < ds.presentKeys.length; i++) {
                String k = (String) ds.presentKeys[i];
                Integer val = (Integer) ds.values[i];
                assertEquals(ref.put(k, val), map.put(k, val));
            }
            for (int i = 0; i < 1024; i++) {
                String hit = (String) ds.hitProbeKeys[i];
                assertEquals(ref.get(hit), map.get(hit), "AVX2 hit mismatch on " + kt);
                assertEquals(ref.get(hit), map.getBytes(hit.getBytes(StandardCharsets.UTF_8)), "AVX2 bytes hit mismatch on " + kt);
                String miss = (String) ds.lateMissProbeKeys[i];
                assertEquals(ref.get(miss), map.get(miss), "AVX2 miss mismatch on " + kt);
                assertEquals(ref.get(miss), map.getBytes(miss.getBytes(StandardCharsets.UTF_8)), "AVX2 bytes miss mismatch on " + kt);
            }
        }
    }
}

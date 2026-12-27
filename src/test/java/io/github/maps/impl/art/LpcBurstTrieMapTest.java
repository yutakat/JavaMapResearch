package io.github.maps.impl.art;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import org.junit.jupiter.api.Test;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Comparator;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

class LpcBurstTrieMapTest {

    private static final Comparator<byte[]> UNSIGNED_BYTES = Arrays::compareUnsigned;

    @Test
    void edgeCasesAndFuzzVsTreeMap() {
        LpcBurstTrieMap<Integer> map = new LpcBurstTrieMap<>();
        TreeMap<String, Integer> ref = new TreeMap<>();

        // Empty key, shared prefixes, > 512-byte identical prefixes
        String longPfx = "p".repeat(600);
        String[] specials = {
                "", "a", "ab", "abc", "user", "user/", "user/1", "user/10", "user/2",
                longPfx, longPfx + "0", longPfx + "1", longPfx + "a", longPfx + "z",
                "\u0000", "\u0000\u0000", "\u007f", "\u007f\u0000"
        };
        int val = 1;
        for (String k : specials) {
            assertEquals(ref.put(k, val), map.put(k, val));
            map.validate();
            val++;
        }
        // Overwrite existing keys
        for (String k : specials) {
            assertEquals(ref.put(k, val), map.put(k, val));
            map.validate();
            val++;
        }

        // Randomized differential fuzzing (8,000 ops: inserts, overwrites, hits, misses)
        Random rng = new Random(42L);
        String[] alphabets = {"0123456789", "0123456789abcdef", "abcdefghijklmnopqrstuvwxyz/_-.", "ab"};
        for (int i = 0; i < 8_000; i++) {
            String alpha = alphabets[rng.nextInt(alphabets.length)];
            int len = rng.nextInt(16);
            StringBuilder sb = new StringBuilder(len);
            if (rng.nextInt(5) == 0) sb.append("shared_prefix_");
            for (int j = 0; j < len; j++) sb.append(alpha.charAt(rng.nextInt(alpha.length())));
            String k = sb.toString();
            assertEquals(ref.put(k, i), map.put(k, i));
            if (i % 500 == 0) map.validate();
        }
        map.validate();
        assertEquals(ref.size(), map.size());

        for (Map.Entry<String, Integer> e : ref.entrySet()) {
            assertEquals(e.getValue(), map.get(e.getKey()));
        }
        assertNull(map.get("definitely_not_present_key"));
        assertNull(map.get("shared_prefix_zzzzzzzzzzzz"));

        // Verify exact lexicographical order via forEach
        List<String> expectedKeys = new ArrayList<>(ref.keySet());
        List<String> actualKeys = new ArrayList<>(map.size());
        map.forEach((k, v) -> {
            assertEquals(ref.get(k), v);
            actualKeys.add(k);
        });
        assertEquals(expectedKeys, actualKeys);
    }

    @Test
    void rawBinaryBytesFuzz() {
        LpcBurstTrieMap<Integer> map = new LpcBurstTrieMap<>(16);
        TreeMap<byte[], Integer> ref = new TreeMap<>(UNSIGNED_BYTES);
        Random rng = new Random(0x1BC_7A1EL);
        for (int i = 0; i < 6_000; i++) {
            int len = rng.nextInt(24);
            byte[] k = new byte[len];
            rng.nextBytes(k);
            if (rng.nextInt(4) < 3) {
                assertEquals(ref.put(k, i), map.putBytes(k, i));
            } else {
                assertEquals(ref.get(k), map.getBytes(k));
            }
            if (i % 500 == 0) map.validate();
        }
        map.validate();
        assertEquals(ref.size(), map.size());
        for (Map.Entry<byte[], Integer> e : ref.entrySet()) {
            assertEquals(e.getValue(), map.getBytes(e.getKey()));
        }
        assertTrue(map.doubleCount() > 0, "Expected level-compression doubling on random bytes");
    }

    @Test
    void datasetsEquivalenceAndDoubling() {
        KeyType[] datasets = {
                KeyType.UUID,
                KeyType.URL,
                KeyType.ZIPF_TEXT
        };
        for (KeyType kt : datasets) {
            Dataset ds = Dataset.generate(kt, 16_384);
            LpcBurstTrieMap<Integer> map = new LpcBurstTrieMap<>();
            TreeMap<String, Integer> ref = new TreeMap<>();
            for (int i = 0; i < ds.presentKeys.length; i++) {
                String k = (String) ds.presentKeys[i];
                Integer v = (Integer) ds.values[i];
                assertEquals(ref.put(k, v), map.put(k, v));
            }
            map.validate();
            assertEquals(ref.size(), map.size());
            for (int i = 0; i < 1024; i++) {
                String hit = (String) ds.hitProbeKeys[i];
                assertEquals(ref.get(hit), map.get(hit), "hit mismatch on " + kt);
                String miss = (String) ds.lateMissProbeKeys[i];
                assertEquals(ref.get(miss), map.get(miss), "miss mismatch on " + kt);
            }
            List<String> order = new ArrayList<>(map.size());
            map.forEach((k, v) -> order.add(k));
            assertEquals(new ArrayList<>(ref.keySet()), order, "order mismatch on " + kt);
            LpcBurstTrieMap.Stats st = map.stats();
            assertTrue(st.doubles() > 0, "Expected level-compression doubling on " + kt);
        }

        // Also test 10-digit ASCII INTEGER strings (exercises nibble-aligned bit-prefix + stride=4!)
        LpcBurstTrieMap<Integer> intMap = new LpcBurstTrieMap<>();
        TreeMap<String, Integer> intRef = new TreeMap<>();
        Random rng = new Random(0x14736E7L);
        for (int i = 0; i < 16_384; i++) {
            String k = String.format("%010d", rng.nextInt(Integer.MAX_VALUE));
            assertEquals(intRef.put(k, i), intMap.put(k, i));
        }
        intMap.validate();
        assertEquals(intRef.size(), intMap.size());
        for (Map.Entry<String, Integer> e : intRef.entrySet()) {
            assertEquals(e.getValue(), intMap.get(e.getKey()));
        }
        assertTrue(intMap.stats().doubles() > 0, "Expected doubling on INTEGER strings");
    }
}

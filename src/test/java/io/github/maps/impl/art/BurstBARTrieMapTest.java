package io.github.maps.impl.art;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import org.junit.jupiter.api.Test;

import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Comparator;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

class BurstBARTrieMapTest {

    private static final Comparator<byte[]> UNSIGNED_BYTES = Arrays::compareUnsigned;

    @Test
    void testEmptyPrefixChainsAndVirtualWormholeBurst() {
        // Small leafCap=8, burstThreshold=6, minChildFill=0 so NodePR -> Node8/NodeP bursts trigger repeatedly
        BurstBARTrieMap<Integer> map = new BurstBARTrieMap<>(8, 6, 0);
        TreeMap<byte[], Integer> ref = new TreeMap<>(UNSIGNED_BYTES);

        List<byte[]> keys = new ArrayList<>();
        keys.add(new byte[0]);
        keys.add("user".getBytes(StandardCharsets.UTF_8));
        keys.add("user/".getBytes(StandardCharsets.UTF_8));
        keys.add("user/1".getBytes(StandardCharsets.UTF_8));

        byte[] p520 = new byte[520];
        Arrays.fill(p520, (byte) 'a');
        for (int b : new int[]{0x00, 0x01, 0x3F, 0x40, 0x7F, 0x80, 0xFE, 0xFF}) {
            for (int j = 0; j < 12; j++) {
                byte[] k = Arrays.copyOf(p520, 522);
                k[520] = (byte) b;
                k[521] = (byte) j;
                keys.add(k);
            }
        }
        // Trigger NodePR -> NodeP burst (30 distinct first bytes) + child NodePRs + prefix splits on ART nodes
        for (int b = 0; b < 30; b++) {
            for (int j = 0; j < 10; j++) {
                keys.add(new byte[]{(byte) (b * 8), (byte) j});
            }
        }
        // Trigger exact-length 1-byte keys (empty suffix under NodeP!)
        for (int b = 0; b < 30; b++) {
            keys.add(new byte[]{(byte) (b * 8)});
        }

        int val = 0;
        for (byte[] k : keys) {
            assertEquals(ref.put(k, val), map.putBytes(k, val));
            val++;
            map.validate();
        }

        BurstBARTrieMap.Stats st = map.validate();
        assertTrue(st.burstCount() > 0, "Expected NodePR -> ART bursts, got " + st);
        assertTrue(st.nodePCount() > 0 || st.node8Count() > 0, "Expected ART nodes on top, got " + st);

        for (Map.Entry<byte[], Integer> e : ref.entrySet()) {
            assertEquals(e.getValue(), map.getBytes(e.getKey()));
        }

        List<byte[]> scanned = new ArrayList<>();
        map.rangeScan(null, (k, v) -> {
            assertEquals(ref.get(k), v);
            scanned.add(k);
        });
        assertEquals(ref.size(), scanned.size());
        int idx = 0;
        for (byte[] expected : ref.keySet()) {
            assertArrayEquals(expected, scanned.get(idx++));
        }
    }

    @Test
    void testDifferentialFuzzingSkewedAndRandom() {
        BurstBARTrieMap<Integer> map = new BurstBARTrieMap<>(16, 6);
        TreeMap<byte[], Integer> ref = new TreeMap<>(UNSIGNED_BYTES);
        Random rng = new Random(0xBA47B1EL);

        for (int step = 0; step < 8_000; step++) {
            byte[] k;
            int kind = rng.nextInt(10);
            if (kind < 5) {
                int len = 1 + rng.nextInt(16);
                k = new byte[len];
                k[0] = (rng.nextInt(10) < 9) ? (byte) 0x7F : (byte) rng.nextInt(256);
                for (int i = 1; i < len; i++) k[i] = (byte) rng.nextInt(256);
            } else {
                int len = rng.nextInt(24);
                k = new byte[len];
                rng.nextBytes(k);
            }

            if (rng.nextInt(4) < 3) {
                assertEquals(ref.put(k, step), map.putBytes(k, step));
            } else {
                assertEquals(ref.get(k), map.getBytes(k));
            }
            if ((step & 63) == 0) map.validate();
        }
        BurstBARTrieMap.Stats st = map.validate();
        assertTrue(st.burstCount() > 0, "Expected virtual Wormhole bursts in fuzz test");

        List<byte[]> allKeys = new ArrayList<>(ref.keySet());
        for (Map.Entry<byte[], Integer> e : ref.entrySet()) {
            assertEquals(e.getValue(), map.getBytes(e.getKey()));
        }
        for (int q = 0; q < 50; q++) {
            byte[] start = allKeys.get(rng.nextInt(allKeys.size()));
            List<byte[]> exp = new ArrayList<>(32);
            for (byte[] ek : ref.tailMap(start, true).keySet()) {
                exp.add(ek);
                if (exp.size() == 32) break;
            }
            List<byte[]> got = new ArrayList<>(32);
            map.rangeScan(start, 32, (k, v) -> {
                assertEquals(ref.get(k), v);
                got.add(k);
            });
            assertEquals(exp.size(), got.size());
            for (int i = 0; i < exp.size(); i++) assertArrayEquals(exp.get(i), got.get(i));
        }
    }

    @Test
    void testDatasetsEquivalence() {
        for (KeyType kt : new KeyType[]{KeyType.UUID, KeyType.URL, KeyType.ZIPF_TEXT, KeyType.ZIPF_URL}) {
            Dataset ds = Dataset.generate(kt, 4096);
            BurstBARTrieMap<Integer> map = new BurstBARTrieMap<>(64, 8);
            TreeMap<String, Integer> ref = new TreeMap<>();
            for (int i = 0; i < ds.presentKeys.length; i++) {
                map.put((String) ds.presentKeys[i], (Integer) ds.values[i]);
                ref.put((String) ds.presentKeys[i], (Integer) ds.values[i]);
            }
            BurstBARTrieMap.Stats st = map.validate();
            assertEquals(ref.size(), st.size(), "size mismatch on " + kt);

            for (int i = 0; i < 1024; i++) {
                String hit = (String) ds.hitProbeKeys[i];
                assertEquals(ref.get(hit), map.get(hit), "hit mismatch on " + kt);
                String miss = (String) ds.lateMissProbeKeys[i];
                assertEquals(ref.get(miss), map.get(miss), "miss mismatch on " + kt);
            }

            List<String> actual = new ArrayList<>(ref.size());
            map.rangeScan(null, (kb, v) -> actual.add(new String(kb, StandardCharsets.UTF_8)));
            assertEquals(new ArrayList<>(ref.keySet()), actual, "order mismatch on " + kt);
        }
    }
}

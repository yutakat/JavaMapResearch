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

class LpcBurstArtMapTest {

    private static final Comparator<byte[]> UNSIGNED_BYTES = Arrays::compareUnsigned;

    @Test
    void testDifferentialFuzzingBurstsAndDoubles() {
        LpcBurstArtMap<Integer> map = new LpcBurstArtMap<>(16, 6, 4);
        TreeMap<byte[], Integer> ref = new TreeMap<>(UNSIGNED_BYTES);
        Random rng = new Random(0x1BC_A47L);

        for (int step = 0; step < 6_000; step++) {
            int len = rng.nextInt(24);
            byte[] k = new byte[len];
            rng.nextBytes(k);
            if (rng.nextInt(4) < 3) {
                assertEquals(ref.put(k, step), map.putBytes(k, step));
            } else {
                assertEquals(ref.get(k), map.getBytes(k));
            }
        }
        LpcBurstArtMap.Stats st = map.stats();
        assertEquals(ref.size(), st.size());
        assertTrue(st.burstCount() > 0, "Expected LPC VW -> ART bursts");
        assertTrue(st.doubleCount() > 0, "Expected LPC level-compression doubling");

        for (Map.Entry<byte[], Integer> e : ref.entrySet()) {
            assertEquals(e.getValue(), map.getBytes(e.getKey()));
        }
        List<byte[]> scanned = new ArrayList<>(ref.size());
        map.rangeScan((k, v) -> {
            assertEquals(ref.get(k), v);
            scanned.add(k);
        });
        assertEquals(ref.size(), scanned.size());
        int idx = 0;
        for (byte[] ek : ref.keySet()) assertArrayEquals(ek, scanned.get(idx++));
    }

    @Test
    void testDatasetsEquivalence() {
        for (KeyType kt : new KeyType[]{KeyType.UUID, KeyType.URL, KeyType.ZIPF_TEXT}) {
            Dataset ds = Dataset.generate(kt, 8192);
            LpcBurstArtMap<Integer> map = new LpcBurstArtMap<>(64, 12, 32);
            TreeMap<String, Integer> ref = new TreeMap<>();
            for (int i = 0; i < ds.presentKeys.length; i++) {
                map.put((String) ds.presentKeys[i], (Integer) ds.values[i]);
                ref.put((String) ds.presentKeys[i], (Integer) ds.values[i]);
            }
            assertEquals(ref.size(), map.size());
            for (int i = 0; i < 1024; i++) {
                String hit = (String) ds.hitProbeKeys[i];
                assertEquals(ref.get(hit), map.get(hit), "hit mismatch on " + kt);
                String miss = (String) ds.lateMissProbeKeys[i];
                assertEquals(ref.get(miss), map.get(miss), "miss mismatch on " + kt);
            }
            List<String> actual = new ArrayList<>(ref.size());
            map.rangeScan((kb, v) -> actual.add(new String(kb, StandardCharsets.UTF_8)));
            assertEquals(new ArrayList<>(ref.keySet()), actual, "order mismatch on " + kt);
        }
    }
}

package io.github.maps.impl.art;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import org.junit.jupiter.api.Test;

import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

class BitmapBTreeMapTest {

    private static TreeMap<byte[], Integer> newRef() {
        return new TreeMap<>(Arrays::compareUnsigned);
    }

    @Test
    void emptyKeySharedPrefixesAndWordBoundaryBytes() {
        BitmapBTreeMap<Integer> map = new BitmapBTreeMap<>(8);
        TreeMap<byte[], Integer> ref = newRef();

        // Empty key + shared prefix chains + word-boundary bytes (0x00, 0x3F, 0x40, 0x7F, 0x80, 0xFF)
        byte[][] special = {
                new byte[0],
                "user".getBytes(StandardCharsets.UTF_8),
                "user/".getBytes(StandardCharsets.UTF_8),
                "user/1".getBytes(StandardCharsets.UTF_8),
                "user/10".getBytes(StandardCharsets.UTF_8),
                "user/2".getBytes(StandardCharsets.UTF_8),
                new byte[]{0x00},
                new byte[]{0x00, 0x00},
                new byte[]{0x00, (byte) 0xFF},
                new byte[]{0x3F},
                new byte[]{0x3F, 0x40},
                new byte[]{0x40},
                new byte[]{0x40, 0x00},
                new byte[]{0x7F},
                new byte[]{(byte) 0x80},
                new byte[]{(byte) 0x80, (byte) 0xFF},
                new byte[]{(byte) 0xFF},
                new byte[]{(byte) 0xFF, 0x00},
                new byte[]{(byte) 0xFF, (byte) 0xFF}
        };
        int val = 1;
        for (byte[] k : special) {
            assertEquals(ref.put(k, val), map.putBytes(k, val));
            map.validate();
            val++;
        }
        // Trigger overflows across boundary bytes
        int[] bounds = {0x00, 0x3F, 0x40, 0x7F, 0x80, 0xFF};
        for (int b : bounds) {
            for (int j = 0; j < 20; j++) {
                byte[] k = new byte[]{(byte) b, (byte) (j * 7), (byte) j};
                assertEquals(ref.put(k, val), map.putBytes(k, val));
                map.validate();
                val++;
            }
        }
        assertEquivAndRangeScans(ref, map, new Random(1));
    }

    @Test
    void longSharedPrefixesOver255And512Bytes() {
        BitmapBTreeMap<Integer> map = new BitmapBTreeMap<>(8);
        TreeMap<byte[], Integer> ref = newRef();

        byte[] pfx600 = new byte[600];
        for (int i = 0; i < 600; i++) pfx600[i] = (byte) ('a' + (i % 26));

        // 40 keys sharing an identical 600-byte prefix (forces >255 and >512 prefix chains!)
        for (int i = 0; i < 40; i++) {
            byte[] k = Arrays.copyOf(pfx600, 600 + 4);
            k[600] = (byte) (i / 10);
            k[601] = (byte) (i % 10);
            k[602] = (byte) 'X';
            k[603] = (byte) i;
            assertEquals(ref.put(k, i), map.putBytes(k, i));
            map.validate();
        }
        // Now split in the middle of the 600-byte prefix chain at multiple depths (0, 100, 255, 300, 510, 600)
        int[] splitPoints = {600, 510, 300, 255, 254, 100, 1, 0};
        int v = 1000;
        for (int sp : splitPoints) {
            // Terminal key right at sp
            byte[] termKey = Arrays.copyOf(pfx600, sp);
            assertEquals(ref.put(termKey, v), map.putBytes(termKey, v));
            map.validate();
            v++;
            // Diverging key at sp
            byte[] divKey = Arrays.copyOf(pfx600, sp + 3);
            byte baseB = sp < pfx600.length ? pfx600[sp] : (byte) 'z';
            divKey[sp] = (byte) ((baseB + 1) & 0xFF);
            divKey[sp + 1] = 0x42;
            divKey[sp + 2] = (byte) sp;
            assertEquals(ref.put(divKey, v), map.putBytes(divKey, v));
            map.validate();
            v++;
        }
        assertEquivAndRangeScans(ref, map, new Random(2));
    }

    @Test
    void skewed90PercentSingleByteDistribution() {
        BitmapBTreeMap<Integer> map = new BitmapBTreeMap<>(16);
        TreeMap<byte[], Integer> ref = newRef();
        Random rng = new Random(0x5EED90L);

        for (int i = 0; i < 2000; i++) {
            byte[] k = new byte[4 + rng.nextInt(12)];
            rng.nextBytes(k);
            if (rng.nextInt(10) < 9) {
                k[0] = (byte) 0x40; // 90% concentrated on single byte 0x40
                if (rng.nextInt(10) < 9) k[1] = (byte) 0x7F;
            }
            assertEquals(ref.put(k, i), map.putBytes(k, i));
            if (i % 50 == 0) map.validate();
        }
        map.validate();
        assertEquivAndRangeScans(ref, map, rng);
    }

    @Test
    void randomizedDifferentialFuzzVsTreeMap() {
        BitmapBTreeMap<Integer> map = new BitmapBTreeMap<>(16);
        TreeMap<byte[], Integer> ref = newRef();
        Random rng = new Random(0xB17B7EE2L);

        byte[][] pool = new byte[1200][];
        for (int i = 0; i < pool.length; i++) {
            int len = rng.nextInt(24);
            byte[] k = new byte[len];
            rng.nextBytes(k);
            if (i % 4 == 0 && len >= 3) {
                k[0] = (byte) (i % 3 == 0 ? 0x00 : (i % 3 == 1 ? 0x80 : 0xFF));
                k[1] = 0x3F;
            }
            pool[i] = k;
        }

        for (int step = 0; step < 4000; step++) {
            byte[] k = pool[rng.nextInt(pool.length)];
            int op = rng.nextInt(10);
            if (op < 6) {
                assertEquals(ref.put(k, step), map.putBytes(k, step));
            } else {
                assertEquals(ref.get(k), map.getBytes(k));
            }
            if (step % 200 == 0) {
                map.validate();
            }
        }
        map.validate();
        assertEquivAndRangeScans(ref, map, rng);
    }

    @Test
    void realDatasetsEquivalenceAndValidate() {
        for (KeyType kt : new KeyType[]{KeyType.UUID, KeyType.URL, KeyType.ZIPF_TEXT}) {
            Dataset ds = Dataset.generate(kt, 4096);
            BitmapBTreeMap<Object> map = BitmapBTreeMap.fromObjectArrays(ds.presentKeys, ds.values);
            BitmapBTreeMap.Stats st = map.validate();
            assertEquals(4096, st.size());
            for (int i = 0; i < ds.presentKeys.length; i++) {
                assertEquals(ds.values[i], map.get((String) ds.presentKeys[i]));
            }
            for (int i = 0; i < 256; i++) {
                assertNull(map.get((String) ds.lateMissProbeKeys[i]));
            }
        }
    }

    private static void assertEquivAndRangeScans(TreeMap<byte[], Integer> ref, BitmapBTreeMap<Integer> map, Random rng) {
        assertEquals(ref.size(), map.size(), "size mismatch");
        for (Map.Entry<byte[], Integer> e : ref.entrySet()) {
            assertEquals(e.getValue(), map.getBytes(e.getKey()), "getBytes mismatch");
        }
        // Full scan
        List<byte[]> refKeys = new ArrayList<>(ref.keySet());
        List<byte[]> actKeys = new ArrayList<>(map.size());
        map.rangeScan(new byte[0], (k, v) -> {
            assertEquals(ref.get(k), v, "rangeScan value mismatch");
            actKeys.add(k);
        });
        assertEquals(refKeys.size(), actKeys.size(), "full scan count mismatch");
        for (int i = 0; i < refKeys.size(); i++) {
            assertArrayEquals(refKeys.get(i), actKeys.get(i), "full scan order mismatch at " + i);
        }

        // 40 random lower-bound rangeScans (both existing keys and random non-existing probes)
        for (int q = 0; q < 40; q++) {
            byte[] start;
            if (q % 2 == 0 && !refKeys.isEmpty()) {
                start = refKeys.get(rng.nextInt(refKeys.size()));
            } else {
                start = new byte[rng.nextInt(10)];
                rng.nextBytes(start);
            }
            List<byte[]> expTail = new ArrayList<>(ref.tailMap(start, true).keySet());
            List<byte[]> actTail = new ArrayList<>();
            map.rangeScan(start, (k, v) -> {
                assertEquals(ref.get(k), v);
                actTail.add(k);
            });
            assertEquals(expTail.size(), actTail.size(), "tail scan size mismatch for q=" + q);
            for (int i = 0; i < expTail.size(); i++) {
                assertArrayEquals(expTail.get(i), actTail.get(i), "tail scan mismatch at " + i);
            }
        }
    }
}

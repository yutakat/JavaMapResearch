package io.github.maps.impl.openaddr;

import org.junit.jupiter.api.Test;

import java.util.HashMap;
import java.util.Map;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Targeted unit, high-density load-factor, adversarial-collision, tombstone-churn, and
 * randomized fuzz tests for {@link ElasticHashMap}, {@link FunnelHashMap}, and {@link SwissHashMap}.
 */
class OpenAddrMapTest {

    private record CollidingKey(int id, int forcedHash) {
        @Override
        public int hashCode() {
            return forcedHash;
        }
    }

    @Test
    void highDensityLoadFactorAt65536() {
        int n = 65_536;
        ElasticHashMap<Integer, Integer> elastic = new ElasticHashMap<>(n);
        FunnelHashMap<Integer, Integer> funnel = new FunnelHashMap<>(n);
        for (int i = 0; i < n; i++) {
            assertNull(elastic.put(i * 31 + 7, i));
            assertNull(funnel.put(i * 31 + 7, i));
        }
        assertEquals(n, elastic.size());
        assertEquals(n, funnel.size());
        double elasticLoad = (double) n / elastic.capacity();
        double funnelLoad = (double) n / funnel.capacity();
        assertTrue(elasticLoad >= 0.85, "Expected Elastic load >= 85%, got " + elasticLoad);
        assertTrue(funnelLoad >= 0.85, "Expected Funnel load >= 85%, got " + funnelLoad);

        for (int i = 0; i < n; i++) {
            int k = i * 31 + 7;
            assertEquals(i, elastic.get(k));
            assertEquals(i, funnel.get(k));
            assertNull(elastic.get(-(i + 1)));
            assertNull(funnel.get(-(i + 1)));
        }
    }

    @Test
    void adversarialHashCollisionsAndSpecialOverflow() {
        ElasticHashMap<CollidingKey, Integer> elastic = new ElasticHashMap<>(256);
        FunnelHashMap<CollidingKey, Integer> funnel = new FunnelHashMap<>(256);
        Map<CollidingKey, Integer> ref = new HashMap<>();

        // 200 distinct keys sharing only 3 hash codes! Forces deep Elastic probes & Funnel special array spill!
        for (int i = 0; i < 200; i++) {
            CollidingKey k = new CollidingKey(i, i % 3);
            assertNull(elastic.put(k, i * 10));
            assertNull(funnel.put(k, i * 10));
            ref.put(k, i * 10);
        }
        assertEquals(ref, elastic);
        assertEquals(ref, funnel);

        // Delete half of the colliding keys, leaving tombstones along the collision chain
        for (int i = 0; i < 100; i++) {
            CollidingKey k = new CollidingKey(i, i % 3);
            Integer expected = ref.remove(k);
            assertEquals(expected, elastic.remove(k));
            assertEquals(expected, funnel.remove(k));
        }
        assertEquals(ref, elastic);
        assertEquals(ref, funnel);

        // Re-insert into tombstones & update surviving keys
        for (int i = 0; i < 50; i++) {
            CollidingKey k = new CollidingKey(i, i % 3);
            assertNull(elastic.put(k, i * 99));
            assertNull(funnel.put(k, i * 99));
            ref.put(k, i * 99);
        }
        assertEquals(ref, elastic);
        assertEquals(ref, funnel);
    }

    @Test
    void nullValuesDuplicatesAndTombstoneChurn() {
        ElasticHashMap<String, String> elastic = new ElasticHashMap<>(64);
        FunnelHashMap<String, String> funnel = new FunnelHashMap<>(64);

        for (Map<String, String> map : new Map[]{elastic, funnel}) {
            assertThrows(NullPointerException.class, () -> map.put(null, "x"));
            assertNull(map.get(null));
            assertFalse(map.containsKey(null));
            assertNull(map.remove(null));

            assertNull(map.put("k1", null));
            assertTrue(map.containsKey("k1"));
            assertNull(map.get("k1"));
            assertNull(map.put("k1", "v1"));
            assertEquals("v1", map.get("k1"));
            assertEquals("v1", map.remove("k1"));
            assertFalse(map.containsKey("k1"));
        }

        // 10,000 delete+insert churn cycles on a small map to verify bounded capacity (no infinite rehash!)
        int initialElasticCap = elastic.capacity();
        int initialFunnelCap = funnel.capacity();
        for (int round = 0; round < 5_000; round++) {
            String k = "churn-" + round;
            assertNull(elastic.put(k, "v"));
            assertEquals("v", elastic.remove(k));
            assertNull(funnel.put(k, "v"));
            assertEquals("v", funnel.remove(k));
        }
        assertTrue(elastic.isEmpty());
        assertTrue(funnel.isEmpty());
        assertTrue(elastic.capacity() <= initialElasticCap * 2);
        assertTrue(funnel.capacity() <= initialFunnelCap * 2);
    }

    @Test
    void randomizedFuzzElasticAndFunnel() {
        ElasticHashMap<String, Integer> elastic = new ElasticHashMap<>();
        FunnelHashMap<String, Integer> funnel = new FunnelHashMap<>();
        Map<String, Integer> ref = new HashMap<>();
        Random rng = new Random(250102305L);

        String[] pool = new String[2_000];
        for (int i = 0; i < pool.length; i++) {
            pool[i] = "k-" + (i * 131 + 17);
        }

        for (int step = 0; step < 30_000; step++) {
            String k = pool[rng.nextInt(pool.length)];
            int op = rng.nextInt(10);
            if (op < 5) {
                Integer r = ref.put(k, step);
                assertEquals(r, elastic.put(k, step), "Elastic put mismatch at step " + step);
                assertEquals(r, funnel.put(k, step), "Funnel put mismatch at step " + step);
            } else if (op < 8) {
                Integer r = ref.remove(k);
                assertEquals(r, elastic.remove(k), "Elastic remove mismatch at step " + step);
                assertEquals(r, funnel.remove(k), "Funnel remove mismatch at step " + step);
            } else {
                Integer r = ref.get(k);
                assertEquals(r, elastic.get(k), "Elastic get mismatch at step " + step);
                assertEquals(r, funnel.get(k), "Funnel get mismatch at step " + step);
                assertEquals(ref.containsKey(k), elastic.containsKey(k));
                assertEquals(ref.containsKey(k), funnel.containsKey(k));
            }
            if (step % 5_000 == 0) {
                assertEquals(ref.size(), elastic.size());
                assertEquals(ref.size(), funnel.size());
                assertEquals(ref, elastic);
                assertEquals(ref, funnel);
            }
        }
        assertEquals(ref, elastic);
        assertEquals(ref, funnel);
    }

    @Test
    void configurableFillFactorsAndValidation() {
        assertThrows(IllegalArgumentException.class, () -> new ElasticHashMap<>(64, 0.20));
        assertThrows(IllegalArgumentException.class, () -> new ElasticHashMap<>(64, 0.96));
        assertThrows(IllegalArgumentException.class, () -> new ElasticHashMap<>(64, 0.80, 1, 3));
        assertThrows(IllegalArgumentException.class, () -> new ElasticHashMap<>(64, 0.80, 5, 0));

        assertThrows(IllegalArgumentException.class, () -> new FunnelHashMap<>(64, 0.20));
        assertThrows(IllegalArgumentException.class, () -> new FunnelHashMap<>(64, 0.96));
        assertThrows(IllegalArgumentException.class, () -> new FunnelHashMap<>(64, 0.80, 0.05, 5));
        assertThrows(IllegalArgumentException.class, () -> new FunnelHashMap<>(64, 0.80, 0.60, 0));

        double[] factors = {0.75, 0.80, 0.90};
        int n = 10_000;
        for (double lf : factors) {
            ElasticHashMap<Integer, Integer> elastic = new ElasticHashMap<>(n, lf);
            FunnelHashMap<Integer, Integer> funnel = new FunnelHashMap<>(n, lf);
            assertEquals(lf, elastic.targetLoadFactor(), 1e-9);
            assertEquals(lf, funnel.targetLoadFactor(), 1e-9);

            Map<Integer, Integer> ref = new HashMap<>(n * 2);
            for (int i = 0; i < n; i++) {
                int k = i * 37 + 13;
                assertNull(elastic.put(k, i));
                assertNull(funnel.put(k, i));
                ref.put(k, i);
            }
            assertEquals(ref, elastic);
            assertEquals(ref, funnel);

            double elasticActual = (double) n / elastic.capacity();
            double funnelActual = (double) n / funnel.capacity();
            assertTrue(elasticActual <= lf + 0.02,
                    "Elastic actual load " + elasticActual + " exceeded target " + lf);
            assertTrue(funnelActual <= lf + 0.02,
                    "Funnel actual load " + funnelActual + " exceeded target " + lf);

            // Churn half the keys and verify consistency
            for (int i = 0; i < n / 2; i++) {
                int k = i * 37 + 13;
                assertEquals(i, elastic.remove(k));
                assertEquals(i, funnel.remove(k));
                ref.remove(k);
            }
            for (int i = 0; i < n / 2; i++) {
                int k = i * 37 + 13;
                assertNull(elastic.put(k, i + 100_000));
                assertNull(funnel.put(k, i + 100_000));
                ref.put(k, i + 100_000);
            }
            assertEquals(ref, elastic);
            assertEquals(ref, funnel);
        }

        // Verify explicit full-control constructors
        ElasticHashMap<String, Integer> customElastic = new ElasticHashMap<>(128, 0.80, 5, 2);
        FunnelHashMap<String, Integer> customFunnel = new FunnelHashMap<>(128, 0.80, 0.65, 4);
        assertEquals(5, customElastic.deltaInv());
        assertEquals(2, customElastic.maxUpperGroupProbes());
        assertEquals(0.65, customFunnel.level0Share(), 1e-9);
        assertEquals(4, customFunnel.maxFunnelLevels());
        for (int i = 0; i < 200; i++) {
            customElastic.put("key-" + i, i);
            customFunnel.put("key-" + i, i);
        }
        assertEquals(200, customElastic.size());
        assertEquals(200, customFunnel.size());
        assertEquals(customElastic, customFunnel);
    }

    @Test
    void swissHighDensitySmartDeletionAndCollisions() {
        // 1. Exact 87.5% peak load (57,344 entries in 65,536 slots = 8,192 groups, zero rehashes!)
        int peakN = 57_344;
        SwissHashMap<Integer, Integer> swissPeak = new SwissHashMap<>(peakN);
        assertEquals(65_536, swissPeak.capacity());
        for (int i = 0; i < peakN; i++) {
            assertNull(swissPeak.put(i * 31 + 7, i));
        }
        assertEquals(peakN, swissPeak.size());
        assertEquals(65_536, swissPeak.capacity());
        assertEquals(0, swissPeak.deletedCount());
        for (int i = 0; i < peakN; i++) {
            int k = i * 31 + 7;
            assertEquals(i, swissPeak.get(k));
            assertNull(swissPeak.get(-(i + 1)));
        }

        // 2. Smart deletion on non-full groups: 5,000 churn rounds leave 0 tombstones & 0 growth
        SwissHashMap<String, String> smart = new SwissHashMap<>(64);
        int initCap = smart.capacity();
        assertThrows(NullPointerException.class, () -> smart.put(null, "x"));
        assertNull(smart.get(null));
        assertFalse(smart.containsKey(null));
        assertNull(smart.remove(null));
        assertNull(smart.put("k1", null));
        assertTrue(smart.containsKey("k1"));
        assertNull(smart.get("k1"));
        assertNull(smart.remove("k1"));

        for (int round = 0; round < 5_000; round++) {
            String k = "churn-" + round;
            assertNull(smart.put(k, "v"));
            assertEquals("v", smart.remove(k));
        }
        assertTrue(smart.isEmpty());
        assertEquals(0, smart.deletedCount(), "Smart deletion should leave 0 tombstones on non-full groups");
        assertEquals(initCap, smart.capacity(), "Smart deletion should never grow capacity on 1-entry churn");

        // 3. Adversarial hash collisions: 200 keys sharing 3 hashes (forces full groups, CTRL_DELETED, triangular wrap)
        SwissHashMap<CollidingKey, Integer> swissCol = new SwissHashMap<>(256);
        Map<CollidingKey, Integer> ref = new HashMap<>();
        for (int i = 0; i < 200; i++) {
            CollidingKey k = new CollidingKey(i, i % 3);
            assertNull(swissCol.put(k, i * 10));
            ref.put(k, i * 10);
        }
        assertEquals(ref, swissCol);

        // Delete from full groups -> must write CTRL_DELETED so overflow keys stay reachable!
        for (int i = 0; i < 100; i++) {
            CollidingKey k = new CollidingKey(i, i % 3);
            assertEquals(ref.remove(k), swissCol.remove(k));
        }
        assertEquals(ref, swissCol);
        assertTrue(swissCol.deletedCount() > 0, "Full-group deletions should preserve probe chains with CTRL_DELETED");

        // Re-insert into CTRL_DELETED slots
        for (int i = 0; i < 50; i++) {
            CollidingKey k = new CollidingKey(i, i % 3);
            assertNull(swissCol.put(k, i * 99));
            ref.put(k, i * 99);
        }
        assertEquals(ref, swissCol);

        // Verify forEach visits exact same entries as ref
        Map<CollidingKey, Integer> visited = new HashMap<>();
        swissCol.forEach(visited::put);
        assertEquals(ref, visited);
    }

    @Test
    void swissRandomizedFuzzAndFillFactors() {
        assertThrows(IllegalArgumentException.class, () -> new SwissHashMap<>(64, 0.20));
        assertThrows(IllegalArgumentException.class, () -> new SwissHashMap<>(64, 0.91));
        assertThrows(IllegalArgumentException.class, () -> new SwissHashMap<>(64, Double.NaN));

        SwissHashMap<String, Integer> swiss = new SwissHashMap<>();
        Map<String, Integer> ref = new HashMap<>();
        Random rng = new Random(0x5B1557AB1EL);

        String[] pool = new String[2_000];
        for (int i = 0; i < pool.length; i++) {
            pool[i] = "sw-" + (i * 131 + 17);
        }

        for (int step = 0; step < 30_000; step++) {
            String k = pool[rng.nextInt(pool.length)];
            int op = rng.nextInt(10);
            if (op < 5) {
                assertEquals(ref.put(k, step), swiss.put(k, step), "Swiss put mismatch at step " + step);
            } else if (op < 8) {
                assertEquals(ref.remove(k), swiss.remove(k), "Swiss remove mismatch at step " + step);
            } else {
                assertEquals(ref.get(k), swiss.get(k), "Swiss get mismatch at step " + step);
                assertEquals(ref.containsKey(k), swiss.containsKey(k));
            }
            if (step % 5_000 == 0) {
                assertEquals(ref.size(), swiss.size());
                assertEquals(ref, swiss);
            }
        }
        assertEquals(ref, swiss);

        // Configurable fill factors
        for (double lf : new double[]{0.50, 0.75, 0.875, 0.90}) {
            SwissHashMap<Integer, Integer> m = new SwissHashMap<>(5_000, lf);
            assertEquals(lf, m.targetLoadFactor(), 1e-9);
            Map<Integer, Integer> r = new HashMap<>();
            for (int i = 0; i < 5_000; i++) {
                int k = i * 41 + 3;
                assertNull(m.put(k, i));
                r.put(k, i);
            }
            assertEquals(r, m);
            assertTrue((double) 5_000 / m.capacity() <= lf + 1e-9);
        }
    }

    @Test
    void vectorSwissShort256AndByte128CorrectnessCollisionsAndFuzz() {
        // 1. Exact 87.5% peak load (57,344 entries in 65,536 slots, zero rehashes!)
        int peakN = 57_344;
        VectorSwissHashMap<Integer, Integer> shortVec = new VectorSwissHashMap<>(peakN);
        ByteVectorSwissHashMap<Integer, Integer> byteVec = new ByteVectorSwissHashMap<>(peakN);
        assertEquals(65_536, shortVec.capacity());
        assertEquals(65_536 * 2L, shortVec.offHeapCtrlBytes());
        assertEquals(65_536, byteVec.capacity());
        assertEquals(65_536L, byteVec.offHeapCtrlBytes());

        for (int i = 0; i < peakN; i++) {
            int k = i * 31 + 7;
            assertNull(shortVec.put(k, i));
            assertNull(byteVec.put(k, i));
        }
        assertEquals(peakN, shortVec.size());
        assertEquals(peakN, byteVec.size());
        assertEquals(65_536, shortVec.capacity());
        assertEquals(65_536, byteVec.capacity());
        for (int i = 0; i < peakN; i++) {
            int k = i * 31 + 7;
            assertEquals(i, shortVec.get(k));
            assertEquals(i, byteVec.get(k));
            assertNull(shortVec.get(-(i + 1)));
            assertNull(byteVec.get(-(i + 1)));
        }

        // 2. Adversarial collisions + smart deletion + forEach
        VectorSwissHashMap<CollidingKey, Integer> sCol = new VectorSwissHashMap<>(256);
        ByteVectorSwissHashMap<CollidingKey, Integer> bCol = new ByteVectorSwissHashMap<>(256);
        Map<CollidingKey, Integer> refCol = new HashMap<>();
        for (int i = 0; i < 200; i++) {
            CollidingKey k = new CollidingKey(i, i % 3);
            assertNull(sCol.put(k, i * 10));
            assertNull(bCol.put(k, i * 10));
            refCol.put(k, i * 10);
        }
        assertEquals(refCol, sCol);
        assertEquals(refCol, bCol);

        for (int i = 0; i < 100; i++) {
            CollidingKey k = new CollidingKey(i, i % 3);
            Integer expected = refCol.remove(k);
            assertEquals(expected, sCol.remove(k));
            assertEquals(expected, bCol.remove(k));
        }
        assertEquals(refCol, sCol);
        assertEquals(refCol, bCol);

        Map<CollidingKey, Integer> sVisited = new HashMap<>();
        Map<CollidingKey, Integer> bVisited = new HashMap<>();
        sCol.forEach(sVisited::put);
        bCol.forEach(bVisited::put);
        assertEquals(refCol, sVisited);
        assertEquals(refCol, bVisited);

        // 3. Randomized fuzz (30,000 ops vs HashMap)
        VectorSwissHashMap<String, Integer> sFuzz = new VectorSwissHashMap<>();
        ByteVectorSwissHashMap<String, Integer> bFuzz = new ByteVectorSwissHashMap<>();
        Map<String, Integer> ref = new HashMap<>();
        Random rng = new Random(0xA7E25B155L);
        String[] pool = new String[2_000];
        for (int i = 0; i < pool.length; i++) {
            pool[i] = "vs-" + (i * 131 + 17);
        }
        for (int step = 0; step < 30_000; step++) {
            String k = pool[rng.nextInt(pool.length)];
            int op = rng.nextInt(10);
            if (op < 5) {
                Integer r = ref.put(k, step);
                assertEquals(r, sFuzz.put(k, step));
                assertEquals(r, bFuzz.put(k, step));
            } else if (op < 8) {
                Integer r = ref.remove(k);
                assertEquals(r, sFuzz.remove(k));
                assertEquals(r, bFuzz.remove(k));
            } else {
                Integer r = ref.get(k);
                assertEquals(r, sFuzz.get(k));
                assertEquals(r, bFuzz.get(k));
                assertEquals(ref.containsKey(k), sFuzz.containsKey(k));
                assertEquals(ref.containsKey(k), bFuzz.containsKey(k));
            }
        }
        assertEquals(ref, sFuzz);
        assertEquals(ref, bFuzz);
    }

    @Test
    void cuckooHighDensityAdversarialCollisionsAndFuzz() {
        assertThrows(IllegalArgumentException.class, () -> new CuckooHashMap<>(64, 0.20));
        assertThrows(IllegalArgumentException.class, () -> new CuckooHashMap<>(64, 0.96));
        assertThrows(IllegalArgumentException.class, () -> new CuckooHashMap<>(64, Double.NaN));

        // 1. High-density 90% and 95% load at 65,536 (zero stash, zero growth!)
        int n = 65_536;
        for (double lf : new double[]{0.90, 0.95}) {
            CuckooHashMap<Integer, Integer> cuckoo = new CuckooHashMap<>(n, lf);
            int initCap = cuckoo.capacity();
            for (int i = 0; i < n; i++) {
                assertNull(cuckoo.put(i * 31 + 7, i));
            }
            assertEquals(n, cuckoo.size());
            assertEquals(initCap, cuckoo.capacity(), "Presized Cuckoo should not rehash at load " + lf);
            assertEquals(0, cuckoo.stashSize(), "Normal keys should require 0 stash slots at load " + lf);
            double actualLoad = (double) n / cuckoo.capacity();
            assertTrue(actualLoad >= lf - 0.01, "Expected load near " + lf + ", got " + actualLoad);

            for (int i = 0; i < n; i++) {
                int k = i * 31 + 7;
                assertEquals(i, cuckoo.get(k));
                assertNull(cuckoo.get(-(i + 1)));
            }
        }

        // 2. Adversarial identical-hash DoS (200 keys sharing 3 hash codes -> exercises lazy stash!)
        CuckooHashMap<CollidingKey, Integer> cCol = new CuckooHashMap<>(256);
        Map<CollidingKey, Integer> refCol = new HashMap<>();
        for (int i = 0; i < 200; i++) {
            CollidingKey k = new CollidingKey(i, i % 3);
            assertNull(cCol.put(k, i * 10));
            refCol.put(k, i * 10);
        }
        assertEquals(refCol, cCol);
        assertTrue(cCol.stashSize() > 0, "66+ keys per identical hash must spill safely into lazy stash");

        for (int i = 0; i < 100; i++) {
            CollidingKey k = new CollidingKey(i, i % 3);
            assertEquals(refCol.remove(k), cCol.remove(k));
        }
        assertEquals(refCol, cCol);

        Map<CollidingKey, Integer> visited = new HashMap<>();
        cCol.forEach(visited::put);
        assertEquals(refCol, visited);

        // 3. Tombstone-free churn (5,000 rounds, zero growth, null-value support)
        CuckooHashMap<String, String> churn = new CuckooHashMap<>(64);
        int initChurnCap = churn.capacity();
        assertThrows(NullPointerException.class, () -> churn.put(null, "x"));
        assertNull(churn.put("k1", null));
        assertTrue(churn.containsKey("k1"));
        assertNull(churn.get("k1"));
        assertNull(churn.remove("k1"));
        for (int r = 0; r < 5_000; r++) {
            String k = "ck-" + r;
            assertNull(churn.put(k, "v"));
            assertEquals("v", churn.remove(k));
        }
        assertTrue(churn.isEmpty());
        assertEquals(initChurnCap, churn.capacity());
        assertEquals(0, churn.stashSize());

        // 4. 30,000-step randomized fuzz vs HashMap
        CuckooHashMap<String, Integer> fuzz = new CuckooHashMap<>();
        Map<String, Integer> ref = new HashMap<>();
        Random rng = new Random(0xC0C008B8L);
        String[] pool = new String[2_000];
        for (int i = 0; i < pool.length; i++) {
            pool[i] = "ckf-" + (i * 131 + 17);
        }
        for (int step = 0; step < 30_000; step++) {
            String k = pool[rng.nextInt(pool.length)];
            int op = rng.nextInt(10);
            if (op < 5) {
                assertEquals(ref.put(k, step), fuzz.put(k, step), "Cuckoo put mismatch at step " + step);
            } else if (op < 8) {
                assertEquals(ref.remove(k), fuzz.remove(k), "Cuckoo remove mismatch at step " + step);
            } else {
                assertEquals(ref.get(k), fuzz.get(k), "Cuckoo get mismatch at step " + step);
                assertEquals(ref.containsKey(k), fuzz.containsKey(k));
            }
            if (step % 5_000 == 0) {
                assertEquals(ref, fuzz);
            }
        }
        assertEquals(ref, fuzz);
    }
}

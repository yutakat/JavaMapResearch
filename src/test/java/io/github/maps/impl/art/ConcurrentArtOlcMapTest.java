package io.github.maps.impl.art;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import org.junit.jupiter.api.Test;

import java.util.ArrayList;
import java.util.List;
import java.util.NoSuchElementException;
import java.util.Random;
import java.util.TreeMap;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicInteger;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Exhaustive single-threaded contract/fuzz tests and high-contention multi-threaded stress tests
 * for {@link ConcurrentArtOlcMap} (ART-OLC).
 */
class ConcurrentArtOlcMapTest {

    @Test
    void integerFuzzAndOrderedOps() {
        ConcurrentArtOlcMap<Integer, Integer> map = ConcurrentArtOlcMap.forIntegers();
        TreeMap<Integer, Integer> ref = new TreeMap<>();
        Random rng = new Random(0xA870_1C01L);

        assertTrue(map.isEmpty());
        assertThrows(NoSuchElementException.class, map::firstKey);
        assertThrows(NoSuchElementException.class, map::lastKey);
        assertNull(map.floorKey(0));
        assertNull(map.ceilingKey(0));
        assertThrows(NullPointerException.class, () -> map.put(null, 1));
        assertThrows(NullPointerException.class, () -> map.put(1, null));

        // 15,000 random puts, updates, conditional ops, and removes (including MIN/MAX/negative)
        int[] specials = {Integer.MIN_VALUE, Integer.MIN_VALUE + 1, -1, 0, 1, Integer.MAX_VALUE - 1, Integer.MAX_VALUE};
        for (int s : specials) {
            assertNull(map.put(s, s));
            ref.put(s, s);
        }
        for (int i = 0; i < 15_000; i++) {
            int k = rng.nextInt(4000) - 2000;
            int op = rng.nextInt(10);
            if (op < 5) {
                assertEquals(ref.put(k, i), map.put(k, i));
            } else if (op == 5) {
                assertEquals(ref.putIfAbsent(k, i), map.putIfAbsent(k, i));
            } else if (op == 6) {
                assertEquals(ref.replace(k, i), map.replace(k, i));
            } else if (op == 7) {
                Integer cur = ref.get(k);
                Integer expect = (cur != null && rng.nextBoolean()) ? cur : i;
                assertEquals(ref.replace(k, expect, i + 1), map.replace(k, expect, i + 1));
            } else if (op == 8) {
                Integer cur = ref.get(k);
                Integer expect = (cur != null && rng.nextBoolean()) ? cur : i;
                assertEquals(ref.remove(k, expect), map.remove(k, expect));
            } else {
                assertEquals(ref.remove(k), map.remove(k));
            }
            if ((i & 511) == 0) {
                assertEquals(ref.size(), map.size());
                assertEquals(ref.firstKey(), map.firstKey());
                assertEquals(ref.lastKey(), map.lastKey());
                int q = rng.nextInt(4500) - 2250;
                assertEquals(ref.floorKey(q), map.floorKey(q));
                assertEquals(ref.ceilingKey(q), map.ceilingKey(q));
            }
        }

        assertEquals(ref.size(), map.size());
        List<Integer> actual = new ArrayList<>(map.size());
        map.forEach((k, v) -> {
            assertEquals(ref.get(k), v);
            actual.add(k);
        });
        assertEquals(new ArrayList<>(ref.keySet()), actual);
    }

    @Test
    void longTextDatasetsAndUnicodeEdgeCases() {
        for (KeyType kt : new KeyType[]{KeyType.STRING, KeyType.UUID, KeyType.SFDC_ID18, KeyType.URL}) {
            Dataset ds = Dataset.generate(kt, 4096);
            ConcurrentArtOlcMap<String, Object> map = ConcurrentArtOlcMap.forStrings();
            TreeMap<String, Object> ref = new TreeMap<>();
            for (int i = 0; i < ds.presentKeys.length; i++) {
                String k = (String) ds.presentKeys[i];
                assertNull(map.put(k, ds.values[i]));
                ref.put(k, ds.values[i]);
            }
            assertEquals(ref.size(), map.size());
            for (int i = 0; i < ds.presentKeys.length; i++) {
                assertEquals(ds.values[i], map.get(ds.presentKeys[i]), "hit kt=" + kt);
            }
            for (int i = 0; i < 256; i++) {
                assertNull(map.get(ds.missProbeKeys[i]), "miss kt=" + kt);
            }
            // Remove half and verify prefixes / collapses stay exact
            for (int i = 0; i < ds.presentKeys.length; i += 2) {
                String k = (String) ds.presentKeys[i];
                assertEquals(ref.remove(k), map.remove(k));
            }
            assertEquals(ref.size(), map.size());
            List<String> actual = new ArrayList<>();
            map.forEach((k, v) -> {
                assertEquals(ref.get(k), v);
                actual.add(k);
            });
            assertEquals(new ArrayList<>(ref.keySet()), actual);
            assertEquals(ref.firstKey(), map.firstKey());
            assertEquals(ref.lastKey(), map.lastKey());
        }

        // Unicode, NUL, \1 escapes, empty string
        ConcurrentArtOlcMap<String, Integer> uMap = ConcurrentArtOlcMap.forStrings();
        String[] keys = {"", "\0", "\0\0", "\0a", "\1", "\1\0", "a", "ab", "abc", "café", "日本語", "🚀", "🚀🔥"};
        for (int i = 0; i < keys.length; i++) {
            assertNull(uMap.put(keys[i], i));
        }
        assertEquals(keys.length, uMap.size());
        for (int i = 0; i < keys.length; i++) {
            assertEquals(i, uMap.get(keys[i]));
        }
        for (int i = 0; i < keys.length; i += 2) {
            assertEquals(i, uMap.remove(keys[i]));
            assertNull(uMap.get(keys[i]));
        }
        assertEquals(keys.length / 2, uMap.size());
    }

    @Test
    void multiThreadedIntegerContentionAndLinearizabilityStress() throws Exception {
        final int threads = 8;
        final int keysPerThread = 2000;
        final int sharedKeys = 512;
        ConcurrentArtOlcMap<Integer, Integer> map = ConcurrentArtOlcMap.forIntegers();
        ExecutorService pool = Executors.newFixedThreadPool(threads);
        CountDownLatch start = new CountDownLatch(1);
        AtomicInteger totalSharedIncrements = new AtomicInteger();

        // Pre-seed shared keys with 0
        for (int k = 0; k < sharedKeys; k++) {
            map.put(k, 0);
        }

        List<Future<?>> futures = new ArrayList<>();
        for (int t = 0; t < threads; t++) {
            final int tid = t;
            futures.add(pool.submit(() -> {
                Random rng = new Random(0xC0DE_0000L + tid);
                try {
                    start.await();
                } catch (InterruptedException e) {
                    Thread.currentThread().interrupt();
                    throw new RuntimeException(e);
                }
                int base = 10_000 + tid * keysPerThread * 2;
                // Disjoint insert/update/remove + shared CAS replace + concurrent reads/floor/ceiling
                for (int round = 0; round < 3; round++) {
                    for (int i = 0; i < keysPerThread; i++) {
                        int dk = base + i;
                        map.put(dk, dk + round);
                        assertEquals(dk + round, map.get(dk));

                        // Contended lock-free CAS increment on shared key
                        int sk = rng.nextInt(sharedKeys);
                        for (;;) {
                            Integer cur = map.get(sk);
                            if (cur != null && map.replace(sk, cur, cur + 1)) {
                                totalSharedIncrements.incrementAndGet();
                                break;
                            }
                        }
                        if ((i & 63) == 0) {
                            Integer f = map.floorKey(dk);
                            assertNotNull(f);
                            assertTrue(f <= dk);
                            Integer c = map.ceilingKey(dk);
                            assertNotNull(c);
                            assertTrue(c >= dk);
                        }
                    }
                    // Delete odd disjoint keys to exercise concurrent Node4/16/48/256 shrinks & collapses
                    for (int i = 1; i < keysPerThread; i += 2) {
                        int dk = base + i;
                        assertEquals(dk + round, map.remove(dk));
                        assertNull(map.get(dk));
                    }
                }
            }));
        }

        start.countDown();
        for (Future<?> f : futures) {
            f.get(30, TimeUnit.SECONDS);
        }
        pool.shutdown();
        assertTrue(pool.awaitTermination(5, TimeUnit.SECONDS));

        // Verify exact linearizable sum of all shared CAS increments!
        int observedSum = 0;
        for (int k = 0; k < sharedKeys; k++) {
            Integer v = map.get(k);
            assertNotNull(v);
            observedSum += v;
        }
        assertEquals(totalSharedIncrements.get(), observedSum, "Lost update detected under 8-thread CAS!");

        // Verify exact size & all surviving disjoint even keys!
        int expectedSize = sharedKeys + threads * (keysPerThread / 2);
        assertEquals(expectedSize, map.size());
        for (int t = 0; t < threads; t++) {
            int base = 10_000 + t * keysPerThread * 2;
            for (int i = 0; i < keysPerThread; i++) {
                if ((i & 1) == 0) {
                    assertEquals(base + i + 2, map.get(base + i));
                } else {
                    assertNull(map.get(base + i));
                }
            }
        }
    }

    @Test
    void multiThreadedUrlDeepPrefixSplitCollapseAndScanStress() throws Exception {
        final int threads = 8;
        Dataset ds = Dataset.generate(KeyType.URL, 8192);
        ConcurrentArtOlcMap<String, Integer> map = ConcurrentArtOlcMap.forStrings();
        ExecutorService pool = Executors.newFixedThreadPool(threads);
        CountDownLatch start = new CountDownLatch(1);

        List<Future<?>> futures = new ArrayList<>();
        // 6 writer/reader threads splitting and collapsing deep 109-byte URL prefixes simultaneously
        for (int t = 0; t < 6; t++) {
            final int tid = t;
            futures.add(pool.submit(() -> {
                try {
                    start.await();
                } catch (InterruptedException e) {
                    Thread.currentThread().interrupt();
                    throw new RuntimeException(e);
                }
                for (int round = 0; round < 3; round++) {
                    for (int i = tid; i < ds.presentKeys.length; i += 6) {
                        String k = (String) ds.presentKeys[i];
                        map.put(k, i + round * 100_000);
                        assertEquals(i + round * 100_000, map.get(k));
                    }
                    // Delete half of this thread's keys, then reinsert on next round
                    for (int i = tid; i < ds.presentKeys.length; i += 12) {
                        String k = (String) ds.presentKeys[i];
                        assertEquals(i + round * 100_000, map.remove(k));
                        assertNull(map.get(k));
                    }
                }
            }));
        }
        // 2 pure reader + forEach scanner threads
        for (int t = 0; t < 2; t++) {
            final int tid = t;
            futures.add(pool.submit(() -> {
                Random rng = new Random(0x5CA1_0000L + tid);
                try {
                    start.await();
                } catch (InterruptedException e) {
                    Thread.currentThread().interrupt();
                    throw new RuntimeException(e);
                }
                for (int i = 0; i < 4000; i++) {
                    map.get(ds.presentKeys[rng.nextInt(ds.presentKeys.length)]);
                    assertNull(map.get(ds.missProbeKeys[rng.nextInt(ds.missProbeKeys.length)]));
                    if ((i & 511) == 0) {
                        int[] cnt = {0};
                        map.forEach((k, v) -> {
                            assertNotNull(k);
                            assertNotNull(v);
                            cnt[0]++;
                        });
                    }
                }
            }));
        }

        start.countDown();
        for (Future<?> f : futures) {
            f.get(30, TimeUnit.SECONDS);
        }
        pool.shutdown();
        assertTrue(pool.awaitTermination(5, TimeUnit.SECONDS));

        // Verify exact final state of all 8,192 URL keys
        int expectedPresent = 0;
        for (int i = 0; i < ds.presentKeys.length; i++) {
            String k = (String) ds.presentKeys[i];
            int groupPos = (i / 6);
            if ((groupPos & 1) == 0) {
                assertNull(map.get(k), "key should be removed: " + i);
            } else {
                assertEquals(i + 200_000, map.get(k), "key should be present: " + i);
                expectedPresent++;
            }
        }
        assertEquals(expectedPresent, map.size());
    }
}

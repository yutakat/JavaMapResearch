package io.github.maps.impl.openaddr;

import org.junit.jupiter.api.Test;

import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.atomic.AtomicReference;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Sequential oracle fuzzing, {@code ConcurrentMap} atomic contract tests, 8-thread resize/churn
 * stress, and adversarial hash-collision overflow deadlock-freedom tests for
 * {@link ConcurrentSwissHashMap}.
 */
class ConcurrentSwissHashMapTest {

    @Test
    void sequentialOracleFuzzWithChurnAndResizes() {
        ConcurrentSwissHashMap<Integer, String> map = new ConcurrentSwissHashMap<>();
        HashMap<Integer, String> oracle = new HashMap<>();
        Random rng = new Random(0xC055_2025L);

        assertThrows(NullPointerException.class, () -> map.put(null, "v"));
        assertThrows(NullPointerException.class, () -> map.put(1, null));
        assertThrows(NullPointerException.class, () -> map.get(null));
        assertThrows(NullPointerException.class, () -> map.remove(null));

        for (int step = 0; step < 30_000; step++) {
            int key = rng.nextInt(2_500);
            int op = rng.nextInt(100);
            if (op < 35) {
                String val = "v" + step;
                assertEquals(oracle.put(key, val), map.put(key, val));
            } else if (op < 50) {
                String val = "pia" + step;
                assertEquals(oracle.putIfAbsent(key, val), map.putIfAbsent(key, val));
            } else if (op < 65) {
                assertEquals(oracle.remove(key), map.remove(key));
            } else if (op < 75) {
                String guess = oracle.getOrDefault(key, "wrong");
                if (rng.nextBoolean()) guess = "wrong";
                assertEquals(oracle.remove(key, guess), map.remove(key, guess));
            } else if (op < 85) {
                String val = "rep" + step;
                assertEquals(oracle.replace(key, val), map.replace(key, val));
            } else if (op < 95) {
                String guess = oracle.getOrDefault(key, "wrong");
                if (rng.nextBoolean()) guess = "wrong";
                String val = "cas" + step;
                assertEquals(oracle.replace(key, guess, val), map.replace(key, guess, val));
            } else {
                assertEquals(oracle.get(key), map.get(key));
                assertEquals(oracle.containsKey(key), map.containsKey(key));
            }
            if ((step & 1023) == 1023) {
                assertEquals(oracle.size(), map.size());
            }
        }

        assertEquals(oracle.size(), map.size());
        Map<Integer, String> scanned = new HashMap<>();
        map.forEach((k, v) -> assertNull(scanned.put(k, v), "Duplicate key in forEach: " + k));
        assertEquals(oracle, scanned);
        assertEquals(oracle.entrySet(), map.entrySet());

        map.clear();
        assertEquals(0, map.size());
        assertTrue(map.isEmpty());
        for (int k = 0; k < 2_500; k++) {
            assertNull(map.get(k));
        }
    }

    @Test
    void multiThreadedAtomicContractPutIfAbsentReplaceAndRemove() throws Exception {
        ConcurrentSwissHashMap<Integer, Integer> map = new ConcurrentSwissHashMap<>(16);
        int threads = 8;
        int keys = 512;
        int incrementsPerThread = 200;

        ExecutorService pool = Executors.newFixedThreadPool(threads);
        try {
            // 1. putIfAbsent: exactly one winner per key across 8 threads
            AtomicInteger wins = new AtomicInteger();
            CountDownLatch start1 = new CountDownLatch(1);
            Future<?>[] f1 = new Future<?>[threads];
            for (int t = 0; t < threads; t++) {
                final int tid = t;
                f1[t] = pool.submit(() -> {
                    start1.await();
                    for (int k = 0; k < keys; k++) {
                        int key = (k * 31 + tid * 7) & (keys - 1);
                        if (map.putIfAbsent(key, 0) == null) {
                            wins.incrementAndGet();
                        }
                    }
                    return null;
                });
            }
            start1.countDown();
            for (Future<?> f : f1) f.get(30, TimeUnit.SECONDS);
            assertEquals(keys, wins.get());
            assertEquals(keys, map.size());

            // 2. replace(k, old, new): linearizable atomic counter increments
            CountDownLatch start2 = new CountDownLatch(1);
            Future<?>[] f2 = new Future<?>[threads];
            for (int t = 0; t < threads; t++) {
                f2[t] = pool.submit(() -> {
                    start2.await();
                    for (int i = 0; i < incrementsPerThread; i++) {
                        for (int k = 0; k < keys; k++) {
                            for (;;) {
                                Integer cur = map.get(k);
                                assertNotNull(cur);
                                if (map.replace(k, cur, cur + 1)) {
                                    break;
                                }
                            }
                        }
                    }
                    return null;
                });
            }
            start2.countDown();
            for (Future<?> f : f2) f.get(30, TimeUnit.SECONDS);
            for (int k = 0; k < keys; k++) {
                assertEquals(threads * incrementsPerThread, map.get(k));
            }

            // 3. remove(k, expected): exactly one thread removes each key
            AtomicInteger removedCount = new AtomicInteger();
            CountDownLatch start3 = new CountDownLatch(1);
            Future<?>[] f3 = new Future<?>[threads];
            for (int t = 0; t < threads; t++) {
                final int expected = threads * incrementsPerThread;
                f3[t] = pool.submit(() -> {
                    start3.await();
                    for (int k = 0; k < keys; k++) {
                        if (map.remove(k, expected)) {
                            removedCount.incrementAndGet();
                        }
                    }
                    return null;
                });
            }
            start3.countDown();
            for (Future<?> f : f3) f.get(30, TimeUnit.SECONDS);
            assertEquals(keys, removedCount.get());
            assertEquals(0, map.size());
        } finally {
            pool.shutdownNow();
        }
    }

    @Test
    void multiThreadedResizeGrowChurnAndOptimisticReadStress() throws Exception {
        // Start tiny so 8 threads trigger ~11 concurrent cooperative resizes!
        ConcurrentSwissHashMap<String, Integer> map = new ConcurrentSwissHashMap<>(0);
        int threads = 8;
        int perThreadKeys = 4_000;
        AtomicBoolean done = new AtomicBoolean(false);
        AtomicReference<Throwable> error = new AtomicReference<>();

        ExecutorService pool = Executors.newFixedThreadPool(threads + 2);
        try {
            // 2 background readers continuously probing + scanning during active resizes
            Future<?> reader = pool.submit(() -> {
                Random r = new Random(123);
                while (!done.get() && error.get() == null) {
                    int tid = r.nextInt(threads);
                    int idx = r.nextInt(perThreadKeys);
                    String k = "t" + tid + "-k" + idx;
                    Integer v = map.get(k);
                    if (v != null && v != idx && v != idx + 1_000_000) {
                        error.compareAndSet(null, new AssertionError("Torn value for " + k + ": " + v));
                    }
                }
            });
            Future<?> scanner = pool.submit(() -> {
                while (!done.get() && error.get() == null) {
                    map.forEach((k, v) -> {
                        if (k == null || v == null) {
                            error.compareAndSet(null, new AssertionError("Null in forEach"));
                        }
                    });
                }
            });

            CountDownLatch start = new CountDownLatch(1);
            Future<?>[] writers = new Future<?>[threads];
            for (int t = 0; t < threads; t++) {
                final int tid = t;
                writers[t] = pool.submit(() -> {
                    start.await();
                    // Insert disjoint keys (triggers many cooperative resizes)
                    for (int i = 0; i < perThreadKeys; i++) {
                        String k = "t" + tid + "-k" + i;
                        assertNull(map.put(k, i));
                    }
                    // Update every key in place
                    for (int i = 0; i < perThreadKeys; i++) {
                        String k = "t" + tid + "-k" + i;
                        assertEquals(i, map.put(k, i + 1_000_000));
                    }
                    // Remove odd keys and reinsert them (heavy churn)
                    for (int i = 1; i < perThreadKeys; i += 2) {
                        String k = "t" + tid + "-k" + i;
                        assertEquals(i + 1_000_000, map.remove(k));
                        assertNull(map.put(k, i));
                    }
                    return null;
                });
            }
            start.countDown();
            for (Future<?> w : writers) w.get(60, TimeUnit.SECONDS);
            done.set(true);
            reader.get(15, TimeUnit.SECONDS);
            scanner.get(15, TimeUnit.SECONDS);
            assertNull(error.get());

            int expectedTotal = threads * perThreadKeys;
            assertEquals(expectedTotal, map.size());
            Set<String> seen = new HashSet<>(expectedTotal * 2);
            map.forEach((k, v) -> assertTrue(seen.add(k), "Duplicate key: " + k));
            assertEquals(expectedTotal, seen.size());
            for (int t = 0; t < threads; t++) {
                for (int i = 0; i < perThreadKeys; i++) {
                    String k = "t" + t + "-k" + i;
                    int expected = (i & 1) == 0 ? (i + 1_000_000) : i;
                    assertEquals(expected, map.get(k), "Mismatch for " + k);
                }
            }
        } finally {
            pool.shutdownNow();
        }
    }

    /** Adversarial key whose hashCode collapses into only 4 buckets to stress overflow 2-lock ordering. */
    private record CollidingKey(int id) {
        @Override public int hashCode() { return id & 3; }
    }

    @Test
    void multiThreadedAdversarialHashCollisionOverflowDeadlockFreedom() throws Exception {
        ConcurrentSwissHashMap<CollidingKey, Integer> map = new ConcurrentSwissHashMap<>(16);
        int threads = 8;
        int keysPerThread = 128; // 1024 colliding keys across just 4 home groups!

        ExecutorService pool = Executors.newFixedThreadPool(threads);
        try {
            CountDownLatch start = new CountDownLatch(1);
            Future<?>[] futures = new Future<?>[threads];
            for (int t = 0; t < threads; t++) {
                final int tid = t;
                futures[t] = pool.submit(() -> {
                    start.await();
                    for (int round = 0; round < 3; round++) {
                        for (int i = 0; i < keysPerThread; i++) {
                            CollidingKey k = new CollidingKey(tid * keysPerThread + i);
                            assertNull(map.put(k, round * 1000 + i));
                            assertEquals(round * 1000 + i, map.get(k));
                            assertEquals(round * 1000 + i, map.put(k, round * 1000 + i + 1));
                        }
                        for (int i = 0; i < keysPerThread; i++) {
                            CollidingKey k = new CollidingKey(tid * keysPerThread + i);
                            assertEquals(round * 1000 + i + 1, map.remove(k));
                            assertNull(map.get(k));
                        }
                    }
                    // Final insert pass
                    for (int i = 0; i < keysPerThread; i++) {
                        CollidingKey k = new CollidingKey(tid * keysPerThread + i);
                        assertNull(map.put(k, tid * 10_000 + i));
                    }
                    return null;
                });
            }
            start.countDown();
            for (Future<?> f : futures) f.get(60, TimeUnit.SECONDS);

            assertEquals(threads * keysPerThread, map.size());
            for (int t = 0; t < threads; t++) {
                for (int i = 0; i < keysPerThread; i++) {
                    assertEquals(t * 10_000 + i, map.get(new CollidingKey(t * keysPerThread + i)));
                }
            }
        } finally {
            pool.shutdownNow();
        }
    }
}

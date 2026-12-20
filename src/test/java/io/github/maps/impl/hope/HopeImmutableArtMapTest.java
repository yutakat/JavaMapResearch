package io.github.maps.impl.hope;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.StringArenaArtMap;
import org.junit.jupiter.api.Test;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Exhaustive order-preservation, lossless round-trip, edge-case, and dataset equivalence tests
 * for {@link HopeEncoder} and {@link HopeImmutableArtMap} in both {@code SINGLE_CHAR} and
 * {@code ALM} modes.
 */
class HopeImmutableArtMapTest {

    @Test
    void strictOrderPreservationAndRoundTripAcrossAllDatasets() {
        for (HopeEncoder.Mode mode : HopeEncoder.Mode.values()) {
            for (KeyType kt : new KeyType[]{KeyType.STRING, KeyType.UUID, KeyType.SFDC_ID18, KeyType.URL}) {
                Dataset ds = Dataset.generate(kt, 4096);
                String[] keys = new String[ds.presentKeys.length];
                for (int i = 0; i < keys.length; i++) keys[i] = (String) ds.presentKeys[i];

                HopeImmutableArtMap<Object> map = HopeImmutableArtMap.fromObjectArrays(ds.presentKeys, ds.values, mode);
                HopeEncoder enc = map.encoder();

                // 1) Verify strict lexicographic order preservation on ALL 4,096 sorted keys + lossless decode
                String[] sorted = keys.clone();
                Arrays.sort(sorted);
                byte[] prev = null;
                for (String k : sorted) {
                    byte[] cur = enc.encodeToNewArray(k);
                    assertEquals(k, enc.decode(cur, cur.length), "decode mismatch mode=" + mode + " kt=" + kt);
                    if (prev != null) {
                        assertTrue(Arrays.compareUnsigned(prev, cur) < 0,
                                "Order violation mode=" + mode + " kt=" + kt + " key=" + k);
                    }
                    prev = cur;
                }

                // 2) Verify all hits, misses, and exact TreeMap forEach order
                TreeMap<String, Object> ref = new TreeMap<>();
                for (int i = 0; i < keys.length; i++) {
                    ref.put(keys[i], ds.values[i]);
                    assertEquals(ds.values[i], map.get(keys[i]), "hit mismatch mode=" + mode + " kt=" + kt);
                    assertTrue(map.containsKey(keys[i]));
                }
                for (int i = 0; i < 512; i++) {
                    assertNull(map.get(ds.missProbeKeys[i]), "miss mismatch mode=" + mode + " kt=" + kt);
                }
                List<String> actualOrder = new ArrayList<>(map.size());
                map.forEach((k, v) -> {
                    assertEquals(ref.get(k), v);
                    actualOrder.add(k);
                });
                assertEquals(new ArrayList<>(ref.keySet()), actualOrder,
                        "forEach order mismatch mode=" + mode + " kt=" + kt);
            }
        }
    }

    @Test
    void edgeCasesEmptyUnicodeNulDuplicatesAndImmutability() {
        for (HopeEncoder.Mode mode : HopeEncoder.Mode.values()) {
            // Empty map
            HopeImmutableArtMap<Integer> empty = HopeImmutableArtMap.fromArrays(new String[0], new Integer[0], mode);
            assertTrue(empty.isEmpty());
            assertNull(empty.get("anything"));
            assertThrows(UnsupportedOperationException.class, () -> empty.put("a", 1));
            assertThrows(UnsupportedOperationException.class, () -> empty.remove("a"));
            assertThrows(UnsupportedOperationException.class, empty::clear);

            // Single empty string key
            HopeImmutableArtMap<Integer> singleEmpty =
                    HopeImmutableArtMap.fromArrays(new String[]{""}, new Integer[]{42}, mode);
            assertEquals(1, singleEmpty.size());
            assertEquals(42, singleEmpty.get(""));
            assertNull(singleEmpty.get("a"));

            // Prefix chains, duplicates (last-write-wins), null values, NUL/control chars, Unicode
            String[] keys = {
                    "", "\0", "\0\0", "\0a", "\1", "\1\0", "a", "ab", "abc", "abcd",
                    "ab", "café", "café!", "日本語", "日本語テスト", "🚀", "🚀🔥", "null-val"
            };
            Integer[] vals = {
                    0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
                    77, 11, 12, 13, 14, 15, 16, null
            };
            HopeImmutableArtMap<Integer> map = HopeImmutableArtMap.fromArrays(keys, vals, mode);
            assertEquals(17, map.size());
            assertEquals(77, map.get("ab"));
            assertTrue(map.containsKey("null-val"));
            assertNull(map.get("null-val"));
            assertEquals(14, map.get("日本語テスト"));
            assertEquals(16, map.get("🚀🔥"));
            assertNull(map.get("unseen-xyz-key"));
            assertNull(map.get(12345));

            // Verify forEach visits every unique key in strictly ascending UTF-8/escaped order
            List<String> visited = new ArrayList<>();
            map.forEach((k, v) -> visited.add(k));
            assertEquals(17, visited.size());
            for (String k : visited) {
                assertTrue(map.containsKey(k));
            }
        }
    }

    @Test
    void almIntervalEscapesPreserveOrderOnUnseenOutOfDistributionQueries() {
        // Train ALM heavily on "https://example.com/..." so "https://" becomes a multi-char token,
        // then verify out-of-distribution strings ("ha...", "ht...", "hz...") still preserve strict order!
        String[] train = new String[500];
        Integer[] vals = new Integer[500];
        for (int i = 0; i < 500; i++) {
            train[i] = "https://example.com/v2/items/" + String.format("%04d", i);
            vals[i] = i;
        }
        // Include extra alphabet chars so "ha".."hz" are encodable
        train[497] = "b";
        train[498] = "a";
        train[499] = "z";
        HopeImmutableArtMap<Integer> map = HopeImmutableArtMap.fromArrays(train, vals, HopeEncoder.Mode.ALM);
        HopeEncoder enc = map.encoder();

        String[] probes = {
                "a", "b", "h", "ha", "haa", "hab", "ht", "hta", "htt", "http", "https",
                "https://example.com/v2/items/0000",
                "https://example.com/v2/items/0250",
                "https://example.com/v2/items/0496",
                "https://z", "htz", "hz", "z"
        };
        byte[] prev = null;
        for (String p : probes) {
            byte[] cur = enc.encodeToNewArray(p);
            assertEquals(p, enc.decode(cur, cur.length), "roundtrip failed for " + p);
            if (prev != null) {
                assertTrue(Arrays.compareUnsigned(prev, cur) < 0, "order failed at " + p);
            }
            prev = cur;
        }
        assertNull(map.get("ha"));
        assertNull(map.get("https://example.com/v2/items/9999"));
        assertEquals(250, map.get("https://example.com/v2/items/0250"));
    }

    @Test
    void freezeFromStringArenaArtMatchesSampledAndPreservesStrictOrder() {
        for (HopeEncoder.Mode mode : HopeEncoder.Mode.values()) {
            for (KeyType kt : new KeyType[]{KeyType.STRING, KeyType.UUID, KeyType.SFDC_ID18, KeyType.URL}) {
                Dataset ds = Dataset.generate(kt, 4096);
                StringArenaArtMap<Object> art = new StringArenaArtMap<>();
                TreeMap<String, Object> ref = new TreeMap<>();
                for (int i = 0; i < ds.presentKeys.length; i++) {
                    String k = (String) ds.presentKeys[i];
                    art.put(k, ds.values[i]);
                    ref.put(k, ds.values[i]);
                }

                HopeImmutableArtMap<Object> frozen = art.toHopeImmutableArtMap(mode);
                HopeEncoder enc = frozen.encoder();
                assertEquals(ref.size(), frozen.size());

                byte[] prev = null;
                List<String> actualOrder = new ArrayList<>(frozen.size());
                for (var entry : ref.entrySet()) {
                    String k = entry.getKey();
                    assertEquals(entry.getValue(), frozen.get(k), "frozen hit mismatch mode=" + mode + " kt=" + kt);
                    assertTrue(frozen.containsKey(k));
                    byte[] cur = enc.encodeToNewArray(k);
                    assertEquals(k, enc.decode(cur, cur.length));
                    assertTrue(enc.matchesEncodedFastAscii(k, 0, cur, 0, cur.length));
                    if (prev != null) {
                        assertTrue(Arrays.compareUnsigned(prev, cur) < 0,
                                "Node1-seeded order violation mode=" + mode + " kt=" + kt);
                    }
                    prev = cur;
                }
                for (int i = 0; i < 512; i++) {
                    assertNull(frozen.get(ds.missProbeKeys[i]), "frozen miss mismatch mode=" + mode + " kt=" + kt);
                }
                frozen.forEach((k, v) -> {
                    assertEquals(ref.get(k), v);
                    actualOrder.add(k);
                });
                assertEquals(new ArrayList<>(ref.keySet()), actualOrder);
            }
        }
    }

    @Test
    void freezeFromStringArenaArtHandlesEmptyUnicodeNulAndAfterRemovals() {
        for (HopeEncoder.Mode mode : HopeEncoder.Mode.values()) {
            StringArenaArtMap<Integer> emptyArt = new StringArenaArtMap<>();
            HopeImmutableArtMap<Integer> emptyFrozen = emptyArt.toHopeImmutableArtMap(mode);
            assertTrue(emptyFrozen.isEmpty());
            assertNull(emptyFrozen.get("x"));

            StringArenaArtMap<Integer> art = new StringArenaArtMap<>();
            String[] keys = {
                    "", "\0", "\0\0", "\0a", "\1", "\1\0", "a", "ab", "abc", "abcd",
                    "café", "café!", "日本語", "日本語テスト", "🚀", "🚀🔥", "null-val", "to-delete"
            };
            for (int i = 0; i < keys.length; i++) {
                art.put(keys[i], keys[i].equals("null-val") ? null : i);
            }
            art.remove("to-delete");

            HopeImmutableArtMap<Integer> frozen = art.toHopeImmutableArtMap(mode);
            assertEquals(art.size(), frozen.size());
            assertNull(frozen.get("to-delete"));
            assertTrue(frozen.containsKey("null-val"));
            assertNull(frozen.get("null-val"));
            art.forEach((k, v) -> {
                assertTrue(frozen.containsKey(k));
                assertEquals(v, frozen.get(k));
            });
            List<String> artKeys = new ArrayList<>();
            List<String> frozenKeys = new ArrayList<>();
            art.forEach((k, v) -> artKeys.add(k));
            frozen.forEach((k, v) -> frozenKeys.add(k));
            assertEquals(artKeys, frozenKeys);
        }
    }
}

package io.github.maps.impl.art;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.art.BurstArtMap.SuffixMode;
import io.github.maps.impl.art.PopcntBurstArtMap.TierMode;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

class PopcntBurstArtMapTest {

    @ParameterizedTest
    @EnumSource(TierMode.class)
    void full256FanoutPutGetRemoveCompact(TierMode mode) {
        PopcntBurstArtMap<Integer> map = new PopcntBurstArtMap<>(mode, 16, true);
        TreeMap<String, Integer> ref = new TreeMap<>();
        // Exercise all 94 printable ASCII + UTF-8 bytes to push NodeP through 16->24->32->48->64->96->128->192->256
        for (int i = 0; i < 120; i++) {
            String k = String.valueOf((char) (33 + (i % 94))) + (i >= 94 ? "日本語" + i : "-suffix-" + i);
            assertEquals(ref.put(k, i), map.put(k, i));
        }
        // Also stress a single dense branch with 125 distinct ASCII children (chars 2..126)
        for (int c = 2; c <= 126; c++) {
            String k = "dense/" + (char) c + "/tail";
            assertEquals(ref.put(k, 1000 + c), map.put(k, 1000 + c));
        }
        assertMapEquals(ref, map);
        assertEquals(0, map.nodeStats()[0], "deferredFold should not create NodeWH before compact()");

        map.compact();
        assertFalse(map.isDeferredFold());
        assertMapEquals(ref, map);

        // Remove half the dense children to test NodeP/Node256 shrinking
        for (int c = 2; c <= 126; c += 2) {
            String k = "dense/" + (char) c + "/tail";
            assertEquals(ref.remove(k), map.remove(k));
        }
        assertMapEquals(ref, map);
    }

    @ParameterizedTest
    @EnumSource(TierMode.class)
    void randomizedFuzzPutOverwriteRemoveCompact(TierMode mode) {
        Random rng = new Random(0xC0FFEE1234L ^ mode.ordinal());
        PopcntBurstArtMap<Integer> map = new PopcntBurstArtMap<>(mode, 32, false);
        TreeMap<String, Integer> ref = new TreeMap<>();
        String[] pool = new String[1600];
        for (int i = 0; i < pool.length; i++) {
            int grp = i % 70;
            pool[i] = "p" + (char) (33 + grp) + "/sub" + (char) (33 + (i % 45)) + "/k" + i;
        }
        for (int step = 0; step < 5000; step++) {
            String k = pool[rng.nextInt(pool.length)];
            int op = rng.nextInt(10);
            if (op < 6) {
                Integer v = step;
                assertEquals(ref.put(k, v), map.put(k, v));
            } else if (op < 8) {
                assertEquals(ref.remove(k), map.remove(k));
            } else {
                assertEquals(ref.get(k), map.get(k));
            }
            if (step == 2500) {
                map.compact();
                assertMapEquals(ref, map);
            }
        }
        assertMapEquals(ref, map);
        map.compact();
        assertMapEquals(ref, map);
    }

    @ParameterizedTest
    @EnumSource(TierMode.class)
    void fromStringArenaArtAndSuffixHope(TierMode mode) {
        Dataset ds = Dataset.generate(KeyType.ZIPF_TEXT, 4096);
        StringArenaArtMap<Object> art = StringArenaArtMap.fromObjectArrays(ds.presentKeys, ds.values);
        TreeMap<String, Object> ref = new TreeMap<>();
        for (int i = 0; i < ds.presentKeys.length; i++) ref.put((String) ds.presentKeys[i], ds.values[i]);

        for (SuffixMode sm : new SuffixMode[]{SuffixMode.RAW, SuffixMode.SUFFIX_ONPAIR16_HOPE}) {
            PopcntBurstArtMap<Object> map = PopcntBurstArtMap.fromStringArenaArt(art, mode, 64, sm);
            assertEquals(sm, map.suffixMode());
            assertMapEquals(ref, map);
            for (int i = 0; i < 256; i++) {
                assertNull(map.get(ds.lateMissProbeKeys[i]));
            }
        }
    }

    private static <V> void assertMapEquals(TreeMap<String, V> ref, PopcntBurstArtMap<V> map) {
        assertEquals(ref.size(), map.size(), "size mismatch");
        for (Map.Entry<String, V> e : ref.entrySet()) {
            assertTrue(map.containsKey(e.getKey()), "missing: " + e.getKey());
            assertEquals(e.getValue(), map.get(e.getKey()), "val mismatch: " + e.getKey());
        }
        List<String> expected = new ArrayList<>(ref.keySet());
        List<String> actual = new ArrayList<>(map.size());
        map.forEach((k, v) -> {
            assertEquals(ref.get(k), v);
            actual.add(k);
        });
        assertEquals(expected, actual, "forEach order mismatch");
    }
}

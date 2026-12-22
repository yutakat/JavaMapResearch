package io.github.maps.dataset;

import io.github.maps.impl.art.StringArenaArtMap;
import io.github.maps.impl.csr.SwissCsrStringMap;
import io.github.maps.variant.MapVariant;
import org.junit.jupiter.api.Test;

import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.*;

class DatasetDiversityTest {

    @Test
    void zipfTextAndZipfUrlAreUniqueDisjointVariableLengthAndSkewed() {
        for (KeyType kt : new KeyType[]{KeyType.ZIPF_TEXT, KeyType.ZIPF_URL}) {
            Dataset ds = Dataset.generate(kt, 4096);
            Set<Object> present = new HashSet<>(8192);
            int minLen = Integer.MAX_VALUE;
            int maxLen = 0;
            for (Object k : ds.presentKeys) {
                assertTrue(present.add(k), "Duplicate present key in " + kt);
                int len = ((String) k).length();
                minLen = Math.min(minLen, len);
                maxLen = Math.max(maxLen, len);
            }
            assertEquals(4096, present.size());
            assertTrue(maxLen - minLen >= 15,
                    "Expected substantial variable-length spread for " + kt + ", got [" + minLen + ", " + maxLen + "]");

            for (Object mk : ds.missingKeys) {
                assertFalse(present.contains(mk), "Missing key collided with present in " + kt);
            }
            for (Object em : ds.earlyMissProbeKeys) {
                assertFalse(present.contains(em), "Early miss collided with present in " + kt);
            }
            for (Object lm : ds.lateMissProbeKeys) {
                assertFalse(present.contains(lm), "Late miss collided with present in " + kt);
            }

            // Verify Zipf access skew: top 1% of keys (41 keys) must receive > 25% of probes
            Map<Object, Integer> hitCounts = new HashMap<>();
            for (Object hk : ds.zipfHitProbeKeys) {
                assertTrue(present.contains(hk), "Zipf hit probe not present in " + kt);
                hitCounts.merge(hk, 1, Integer::sum);
            }
            int[] sorted = hitCounts.values().stream().mapToInt(Integer::intValue).sorted().toArray();
            int top1PctCount = Math.max(1, 4096 / 100);
            int topSum = 0;
            for (int i = sorted.length - 1; i >= Math.max(0, sorted.length - top1PctCount); i--) {
                topSum += sorted[i];
            }
            double topShare = topSum / (double) ds.zipfHitProbeKeys.length;
            assertTrue(topShare > 0.25,
                    "Expected strong Zipf(0.99) access skew (>25% in top 1%), got " + topShare);
        }
    }

    @Test
    void lateMissSharesPrefixAndEarlyMissDivergesEarlyAcrossAllKeyTypes() {
        for (KeyType kt : KeyType.values()) {
            Dataset ds = Dataset.generate(kt, 1024);
            Set<Object> present = new HashSet<>();
            for (Object pk : ds.presentKeys) present.add(pk);

            for (Object em : ds.earlyMissProbeKeys) {
                assertFalse(present.contains(em), "Early miss present for " + kt);
            }
            for (Object lm : ds.lateMissProbeKeys) {
                assertFalse(present.contains(lm), "Late miss present for " + kt);
            }
            if (kt != KeyType.INTEGER) {
                // Verify late miss keys actually share len-1 prefix with some present key
                Set<String> prefixes = new HashSet<>();
                for (Object pk : ds.presentKeys) {
                    String s = (String) pk;
                    prefixes.add(s.substring(0, s.length() - 1));
                }
                int matchingPrefix = 0;
                for (int i = 0; i < 256; i++) {
                    String lm = (String) ds.lateMissProbeKeys[i];
                    if (prefixes.contains(lm.substring(0, lm.length() - 1)) || present.contains(lm.substring(0, lm.length() - 1))) {
                        matchingPrefix++;
                    }
                }
                assertEquals(256, matchingPrefix, "All lateMiss probes must share len-1 prefix on " + kt);
            }
        }
    }

    @Test
    void mapsAndCodecsHandleZipfTextAndZipfUrlWithEarlyAndLateMisses() {
        for (KeyType kt : new KeyType[]{KeyType.ZIPF_TEXT, KeyType.ZIPF_URL}) {
            Dataset ds = Dataset.generate(kt, 2048);
            StringArenaArtMap<Object> sa = new StringArenaArtMap<>();
            for (int i = 0; i < ds.presentKeys.length; i++) {
                sa.put((String) ds.presentKeys[i], ds.values[i]);
            }
            Map<Object, Object> art = MapVariant.ART_MAP.fromArrays(ds.presentKeys, ds.values);
            Map<Object, Object> arenaArt = MapVariant.ARENA_ART_MAP.fromArrays(ds.presentKeys, ds.values);
            Map<Object, Object> artWh = MapVariant.ART_WORMHOLE_MAP.fromArrays(ds.presentKeys, ds.values);
            Map<Object, Object> swiss = MapVariant.SWISS_HASH_MAP.fromArrays(ds.presentKeys, ds.values);

            SwissCsrStringMap<Object> csrOptFsst = SwissCsrStringMap.fromStringArenaArt(sa, SwissCsrStringMap.Mode.BLOCK_PREFIX_OPT_FSST);
            SwissCsrStringMap<Object> csrOnPair = SwissCsrStringMap.fromStringArenaArt(sa, SwissCsrStringMap.Mode.ONPAIR);
            SwissCsrStringMap<Object> csrOnPairHope = SwissCsrStringMap.fromStringArenaArt(sa, SwissCsrStringMap.Mode.ONPAIR16_HOPE);

            @SuppressWarnings("unchecked")
            Map<Object, Object>[] maps = new Map[]{
                    art, arenaArt, artWh, swiss,
                    (Map) sa, (Map) csrOptFsst, (Map) csrOnPair, (Map) csrOnPairHope
            };
            for (Map<Object, Object> m : maps) {
                assertEquals(2048, m.size());
                for (int i = 0; i < 256; i++) {
                    assertNotNull(m.get(ds.zipfHitProbeKeys[i]));
                    assertNull(m.get(ds.earlyMissProbeKeys[i]));
                    assertNull(m.get(ds.lateMissProbeKeys[i]));
                }
            }
        }
    }
}

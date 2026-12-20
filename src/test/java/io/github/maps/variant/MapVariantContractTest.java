package io.github.maps.variant;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;

import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Contract test suite executed against every registered {@link MapVariant}.
 * Ensures all future cutting-edge map implementations satisfy {@link Map} semantics.
 */
class MapVariantContractTest {

    private static final int[] TEST_SIZES = {0, 1, 2, 16, 127, 1024};

    @ParameterizedTest
    @EnumSource(MapVariant.class)
    void emptyMapContract(MapVariant variant) {
        Map<Object, Object> map = variant.createEmpty();
        assertTrue(map.isEmpty());
        assertEquals(0, map.size());
        assertNull(map.get("absent"));
        assertFalse(map.containsKey("absent"));
        assertFalse(map.containsValue("absent"));
        assertTrue(map.keySet().isEmpty());
        assertTrue(map.values().isEmpty());
        assertTrue(map.entrySet().isEmpty());
        assertEquals(Map.of(), map);
        assertEquals(0, map.hashCode());
    }

    @ParameterizedTest
    @EnumSource(MapVariant.class)
    void lookupAndIterationAcrossSizesAndKeyTypes(MapVariant variant) {
        for (KeyType keyType : KeyType.values()) {
            for (int size : TEST_SIZES) {
                Dataset ds = Dataset.generate(keyType, size);
                Map<Object, Object> fromArrays = variant.fromArrays(ds.presentKeys, ds.values);
                Map<Object, Object> fromEntries = variant.fromEntryArray(ds.entries);

                verifyContents(fromArrays, ds);
                verifyContents(fromEntries, ds);
                assertEquals(fromArrays, fromEntries);
                assertEquals(fromArrays.hashCode(), fromEntries.hashCode());

                Map<Object, Object> copy = variant.copyOf(fromArrays);
                assertEquals(fromArrays, copy);
            }
        }
    }

    @ParameterizedTest
    @EnumSource(MapVariant.class)
    void mutabilityContract(MapVariant variant) {
        Dataset ds = Dataset.generate(KeyType.STRING, 64);
        Map<Object, Object> map = variant.fromArrays(ds.presentKeys, ds.values);

        if (variant.isMutable()) {
            // Update existing key
            Object existingKey = ds.presentKeys[0];
            Object oldVal = ds.values[0];
            Object newVal = "updated-value";
            assertEquals(oldVal, map.put(existingKey, newVal));
            assertEquals(newVal, map.get(existingKey));
            assertEquals(64, map.size());

            // Insert new key
            Object missingKey = ds.missingKeys[0];
            assertNull(map.put(missingKey, "inserted"));
            assertEquals("inserted", map.get(missingKey));
            assertEquals(65, map.size());

            // Remove existing key
            assertEquals("inserted", map.remove(missingKey));
            assertFalse(map.containsKey(missingKey));
            assertNull(map.get(missingKey));
            assertEquals(64, map.size());

            // Clear
            map.clear();
            assertTrue(map.isEmpty());
            assertEquals(0, map.size());
        } else {
            assertThrows(UnsupportedOperationException.class, () -> map.put(ds.missingKeys[0], "x"));
            assertThrows(UnsupportedOperationException.class, () -> map.remove(ds.presentKeys[0]));
            assertThrows(UnsupportedOperationException.class, map::clear);
        }
    }

    private static void verifyContents(Map<Object, Object> map, Dataset ds) {
        assertEquals(ds.size, map.size());
        assertEquals(ds.size == 0, map.isEmpty());

        Map<Object, Object> reference = new HashMap<>(ds.size * 2);
        for (int i = 0; i < ds.size; i++) {
            Object k = ds.presentKeys[i];
            Object v = ds.values[i];
            reference.put(k, v);
            assertTrue(map.containsKey(k));
            assertEquals(v, map.get(k));
        }

        for (int i = 0; i < Math.min(ds.size, 64); i++) {
            Object mk = ds.missingKeys[i];
            assertFalse(map.containsKey(mk));
            assertNull(map.get(mk));
        }

        // Verify entrySet iteration visits every entry exactly once
        Set<Object> seenKeys = new HashSet<>(ds.size * 2);
        for (Map.Entry<Object, Object> e : map.entrySet()) {
            assertTrue(seenKeys.add(e.getKey()), "Duplicate key during entrySet iteration");
            assertEquals(reference.get(e.getKey()), e.getValue());
        }
        assertEquals(ds.size, seenKeys.size());

        // Verify forEach visits every entry
        int[] count = {0};
        map.forEach((k, v) -> {
            assertEquals(reference.get(k), v);
            count[0]++;
        });
        assertEquals(ds.size, count[0]);

        assertEquals(reference, map);
        assertEquals(reference.hashCode(), map.hashCode());
    }
}

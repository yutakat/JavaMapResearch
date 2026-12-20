package io.github.maps.variant;

import io.github.maps.impl.art.ArenaArtMap;
import io.github.maps.impl.art.ArtMap;
import io.github.maps.impl.hot.HotMap;
import io.github.maps.impl.openaddr.CuckooHashMap;
import io.github.maps.impl.openaddr.ElasticHashMap;
import io.github.maps.impl.openaddr.FunnelHashMap;
import io.github.maps.impl.openaddr.SwissHashMap;
import io.github.maps.impl.wormhole.ArenaWormholeMap;
import io.github.maps.impl.wormhole.ArtWormholeMap;
import io.github.maps.impl.wormhole.WormholeMap;

import java.util.HashMap;
import java.util.Map;
import java.util.TreeMap;

/**
 * Registry of {@link Map} implementations evaluated by the benchmark and analysis suites.
 *
 * <p>Baseline variants cover the standard JDK mutable ({@link HashMap}) and unmodifiable
 * ({@link Map#ofEntries} / {@code ImmutableCollections.MapN}) implementations.
 * Add new cutting-edge map structures as additional enum constants here.
 */
public enum MapVariant implements MapFactory {

    JDK_HASH_MAP("JDK HashMap", true) {
        @Override
        public <K, V> Map<K, V> createEmpty() {
            return new HashMap<>();
        }

        @Override
        public <K, V> Map<K, V> createWithExpectedSize(int expectedSize) {
            return HashMap.newHashMap(expectedSize);
        }

        @Override
        public <K, V> Map<K, V> fromArrays(K[] keys, V[] values) {
            if (keys.length != values.length) {
                throw new IllegalArgumentException("keys and values length mismatch");
            }
            Map<K, V> map = HashMap.newHashMap(keys.length);
            for (int i = 0; i < keys.length; i++) {
                map.put(keys[i], values[i]);
            }
            return map;
        }

        @Override
        public <K, V> Map<K, V> fromArraysDynamic(K[] keys, V[] values) {
            if (keys.length != values.length) {
                throw new IllegalArgumentException("keys and values length mismatch");
            }
            Map<K, V> map = new HashMap<>();
            for (int i = 0; i < keys.length; i++) {
                map.put(keys[i], values[i]);
            }
            return map;
        }

        @Override
        public <K, V> Map<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
            Map<K, V> map = HashMap.newHashMap(entries.length);
            for (Map.Entry<K, V> entry : entries) {
                map.put(entry.getKey(), entry.getValue());
            }
            return map;
        }

        @Override
        public <K, V> Map<K, V> copyOf(Map<K, V> source) {
            return new HashMap<>(source);
        }
    },

    JDK_IMMUTABLE_MAP("JDK ImmutableMap (Map.ofEntries)", false) {
        @Override
        public <K, V> Map<K, V> createEmpty() {
            return Map.of();
        }

        @Override
        public <K, V> Map<K, V> createWithExpectedSize(int expectedSize) {
            throw new UnsupportedOperationException("JDK ImmutableMap does not support incremental mutation");
        }

        @Override
        @SuppressWarnings("unchecked")
        public <K, V> Map<K, V> fromArrays(K[] keys, V[] values) {
            if (keys.length != values.length) {
                throw new IllegalArgumentException("keys and values length mismatch");
            }
            int n = keys.length;
            if (n == 0) {
                return Map.of();
            }
            if (n == 1) {
                return Map.of(keys[0], values[0]);
            }
            Map.Entry<K, V>[] entries = new Map.Entry[n];
            for (int i = 0; i < n; i++) {
                entries[i] = Map.entry(keys[i], values[i]);
            }
            return Map.ofEntries(entries);
        }

        @Override
        public <K, V> Map<K, V> fromArraysDynamic(K[] keys, V[] values) {
            return fromArrays(keys, values);
        }

        @Override
        public <K, V> Map<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
            if (entries.length == 0) {
                return Map.of();
            }
            if (entries.length == 1) {
                return Map.of(entries[0].getKey(), entries[0].getValue());
            }
            return Map.ofEntries(entries);
        }

        @Override
        public <K, V> Map<K, V> copyOf(Map<K, V> source) {
            return Map.copyOf(source);
        }
    },

    JDK_TREE_MAP("JDK TreeMap", true) {
        @Override
        public <K, V> Map<K, V> createEmpty() {
            return new TreeMap<>();
        }

        @Override
        public <K, V> Map<K, V> createWithExpectedSize(int expectedSize) {
            return new TreeMap<>();
        }

        @Override
        public <K, V> Map<K, V> fromArrays(K[] keys, V[] values) {
            if (keys.length != values.length) {
                throw new IllegalArgumentException("keys and values length mismatch");
            }
            TreeMap<K, V> map = new TreeMap<>();
            for (int i = 0; i < keys.length; i++) {
                map.put(keys[i], values[i]);
            }
            return map;
        }

        @Override
        public <K, V> Map<K, V> fromArraysDynamic(K[] keys, V[] values) {
            return fromArrays(keys, values);
        }

        @Override
        public <K, V> Map<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
            TreeMap<K, V> map = new TreeMap<>();
            for (Map.Entry<K, V> entry : entries) {
                map.put(entry.getKey(), entry.getValue());
            }
            return map;
        }

        @Override
        public <K, V> Map<K, V> copyOf(Map<K, V> source) {
            return new TreeMap<>(source);
        }
    },

    HOT_MAP("HOT (Height Optimized Trie)", true) {
        @Override
        public <K, V> Map<K, V> createEmpty() {
            return new HotMap<>();
        }

        @Override
        public <K, V> Map<K, V> createWithExpectedSize(int expectedSize) {
            return new HotMap<>();
        }

        @Override
        public <K, V> Map<K, V> fromArrays(K[] keys, V[] values) {
            return HotMap.fromArrays(keys, values);
        }

        @Override
        public <K, V> Map<K, V> fromArraysDynamic(K[] keys, V[] values) {
            if (keys.length != values.length) {
                throw new IllegalArgumentException("keys and values length mismatch");
            }
            HotMap<K, V> map = new HotMap<>();
            for (int i = 0; i < keys.length; i++) {
                map.put(keys[i], values[i]);
            }
            return map;
        }

        @Override
        public <K, V> Map<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
            return HotMap.fromEntryArray(entries);
        }

        @Override
        public <K, V> Map<K, V> copyOf(Map<K, V> source) {
            HotMap<K, V> map = new HotMap<>();
            map.putAll(source);
            return map;
        }
    },

    WORMHOLE_MAP("Wormhole (MetaTrie + SWAR Leaf)", true) {
        @Override
        public <K, V> Map<K, V> createEmpty() {
            return new WormholeMap<>();
        }

        @Override
        public <K, V> Map<K, V> createWithExpectedSize(int expectedSize) {
            return new WormholeMap<>();
        }

        @Override
        public <K, V> Map<K, V> fromArrays(K[] keys, V[] values) {
            return WormholeMap.fromArrays(keys, values);
        }

        @Override
        public <K, V> Map<K, V> fromArraysDynamic(K[] keys, V[] values) {
            if (keys.length != values.length) {
                throw new IllegalArgumentException("keys and values length mismatch");
            }
            WormholeMap<K, V> map = new WormholeMap<>();
            for (int i = 0; i < keys.length; i++) {
                map.put(keys[i], values[i]);
            }
            return map;
        }

        @Override
        public <K, V> Map<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
            return WormholeMap.fromEntryArray(entries);
        }

        @Override
        public <K, V> Map<K, V> copyOf(Map<K, V> source) {
            WormholeMap<K, V> map = new WormholeMap<>();
            map.putAll(source);
            return map;
        }
    },

    ELASTIC_HASH_MAP("Elastic Hashing (arXiv:2501.02305)", true) {
        @Override
        public <K, V> Map<K, V> createEmpty() {
            return new ElasticHashMap<>();
        }

        @Override
        public <K, V> Map<K, V> createWithExpectedSize(int expectedSize) {
            return new ElasticHashMap<>(expectedSize);
        }

        @Override
        public <K, V> Map<K, V> fromArrays(K[] keys, V[] values) {
            return ElasticHashMap.fromArrays(keys, values);
        }

        @Override
        public <K, V> Map<K, V> fromArraysDynamic(K[] keys, V[] values) {
            if (keys.length != values.length) {
                throw new IllegalArgumentException("keys and values length mismatch");
            }
            ElasticHashMap<K, V> map = new ElasticHashMap<>();
            for (int i = 0; i < keys.length; i++) {
                map.put(keys[i], values[i]);
            }
            return map;
        }

        @Override
        public <K, V> Map<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
            return ElasticHashMap.fromEntryArray(entries);
        }

        @Override
        public <K, V> Map<K, V> copyOf(Map<K, V> source) {
            ElasticHashMap<K, V> map = new ElasticHashMap<>(source.size());
            map.putAll(source);
            return map;
        }
    },

    FUNNEL_HASH_MAP("Funnel Hashing (arXiv:2501.02305)", true) {
        @Override
        public <K, V> Map<K, V> createEmpty() {
            return new FunnelHashMap<>();
        }

        @Override
        public <K, V> Map<K, V> createWithExpectedSize(int expectedSize) {
            return new FunnelHashMap<>(expectedSize);
        }

        @Override
        public <K, V> Map<K, V> fromArrays(K[] keys, V[] values) {
            return FunnelHashMap.fromArrays(keys, values);
        }

        @Override
        public <K, V> Map<K, V> fromArraysDynamic(K[] keys, V[] values) {
            if (keys.length != values.length) {
                throw new IllegalArgumentException("keys and values length mismatch");
            }
            FunnelHashMap<K, V> map = new FunnelHashMap<>();
            for (int i = 0; i < keys.length; i++) {
                map.put(keys[i], values[i]);
            }
            return map;
        }

        @Override
        public <K, V> Map<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
            return FunnelHashMap.fromEntryArray(entries);
        }

        @Override
        public <K, V> Map<K, V> copyOf(Map<K, V> source) {
            FunnelHashMap<K, V> map = new FunnelHashMap<>(source.size());
            map.putAll(source);
            return map;
        }
    },

    SWISS_HASH_MAP("SwissTable (8-slot SWAR)", true) {
        @Override
        public <K, V> Map<K, V> createEmpty() {
            return new SwissHashMap<>();
        }

        @Override
        public <K, V> Map<K, V> createWithExpectedSize(int expectedSize) {
            return new SwissHashMap<>(expectedSize);
        }

        @Override
        public <K, V> Map<K, V> fromArrays(K[] keys, V[] values) {
            return SwissHashMap.fromArrays(keys, values);
        }

        @Override
        public <K, V> Map<K, V> fromArraysDynamic(K[] keys, V[] values) {
            if (keys.length != values.length) {
                throw new IllegalArgumentException("keys and values length mismatch");
            }
            SwissHashMap<K, V> map = new SwissHashMap<>();
            for (int i = 0; i < keys.length; i++) {
                map.put(keys[i], values[i]);
            }
            return map;
        }

        @Override
        public <K, V> Map<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
            return SwissHashMap.fromEntryArray(entries);
        }

        @Override
        public <K, V> Map<K, V> copyOf(Map<K, V> source) {
            SwissHashMap<K, V> map = new SwissHashMap<>(source.size());
            map.putAll(source);
            return map;
        }
    },

    CUCKOO_HASH_MAP("Bucketed Cuckoo (8-slot, 2-choice)", true) {
        @Override
        public <K, V> Map<K, V> createEmpty() {
            return new CuckooHashMap<>();
        }

        @Override
        public <K, V> Map<K, V> createWithExpectedSize(int expectedSize) {
            return new CuckooHashMap<>(expectedSize);
        }

        @Override
        public <K, V> Map<K, V> fromArrays(K[] keys, V[] values) {
            return CuckooHashMap.fromArrays(keys, values);
        }

        @Override
        public <K, V> Map<K, V> fromArraysDynamic(K[] keys, V[] values) {
            if (keys.length != values.length) {
                throw new IllegalArgumentException("keys and values length mismatch");
            }
            CuckooHashMap<K, V> map = new CuckooHashMap<>();
            for (int i = 0; i < keys.length; i++) {
                map.put(keys[i], values[i]);
            }
            return map;
        }

        @Override
        public <K, V> Map<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
            return CuckooHashMap.fromEntryArray(entries);
        }

        @Override
        public <K, V> Map<K, V> copyOf(Map<K, V> source) {
            CuckooHashMap<K, V> map = new CuckooHashMap<>(source.size());
            map.putAll(source);
            return map;
        }
    },

    ART_MAP("ART (Adaptive Radix Tree)", true) {
        @Override
        public <K, V> Map<K, V> createEmpty() {
            return new ArtMap<>();
        }

        @Override
        public <K, V> Map<K, V> createWithExpectedSize(int expectedSize) {
            return new ArtMap<>();
        }

        @Override
        public <K, V> Map<K, V> fromArrays(K[] keys, V[] values) {
            return ArtMap.fromArrays(keys, values);
        }

        @Override
        public <K, V> Map<K, V> fromArraysDynamic(K[] keys, V[] values) {
            if (keys.length != values.length) {
                throw new IllegalArgumentException("keys and values length mismatch");
            }
            ArtMap<K, V> map = new ArtMap<>();
            for (int i = 0; i < keys.length; i++) {
                map.put(keys[i], values[i]);
            }
            return map;
        }

        @Override
        public <K, V> Map<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
            return ArtMap.fromEntryArray(entries);
        }

        @Override
        public <K, V> Map<K, V> copyOf(Map<K, V> source) {
            ArtMap<K, V> map = new ArtMap<>();
            map.putAll(source);
            return map;
        }
    },

    ARENA_ART_MAP("ART Arena (byte[][] + Node1)", true) {
        @Override
        public <K, V> Map<K, V> createEmpty() {
            return new ArenaArtMap<>();
        }

        @Override
        public <K, V> Map<K, V> createWithExpectedSize(int expectedSize) {
            return new ArenaArtMap<>();
        }

        @Override
        public <K, V> Map<K, V> fromArrays(K[] keys, V[] values) {
            return ArenaArtMap.fromArrays(keys, values);
        }

        @Override
        public <K, V> Map<K, V> fromArraysDynamic(K[] keys, V[] values) {
            if (keys.length != values.length) {
                throw new IllegalArgumentException("keys and values length mismatch");
            }
            ArenaArtMap<K, V> map = new ArenaArtMap<>();
            for (int i = 0; i < keys.length; i++) {
                map.put(keys[i], values[i]);
            }
            return map;
        }

        @Override
        public <K, V> Map<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
            return ArenaArtMap.fromEntryArray(entries);
        }

        @Override
        public <K, V> Map<K, V> copyOf(Map<K, V> source) {
            ArenaArtMap<K, V> map = new ArenaArtMap<>();
            map.putAll(source);
            return map;
        }
    },

    ARENA_WORMHOLE_MAP("Wormhole Arena (byte[][] slabs)", true) {
        @Override
        public <K, V> Map<K, V> createEmpty() {
            return new ArenaWormholeMap<>();
        }

        @Override
        public <K, V> Map<K, V> createWithExpectedSize(int expectedSize) {
            return new ArenaWormholeMap<>();
        }

        @Override
        public <K, V> Map<K, V> fromArrays(K[] keys, V[] values) {
            return ArenaWormholeMap.fromArrays(keys, values);
        }

        @Override
        public <K, V> Map<K, V> fromArraysDynamic(K[] keys, V[] values) {
            if (keys.length != values.length) {
                throw new IllegalArgumentException("keys and values length mismatch");
            }
            ArenaWormholeMap<K, V> map = new ArenaWormholeMap<>();
            for (int i = 0; i < keys.length; i++) {
                map.put(keys[i], values[i]);
            }
            return map;
        }

        @Override
        public <K, V> Map<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
            return ArenaWormholeMap.fromEntryArray(entries);
        }

        @Override
        public <K, V> Map<K, V> copyOf(Map<K, V> source) {
            ArenaWormholeMap<K, V> map = new ArenaWormholeMap<>();
            map.putAll(source);
            return map;
        }
    },

    ART_WORMHOLE_MAP("ArtWormhole (Anchor ART + Arena Leaves)", true) {
        @Override
        public <K, V> Map<K, V> createEmpty() {
            return new ArtWormholeMap<>();
        }

        @Override
        public <K, V> Map<K, V> createWithExpectedSize(int expectedSize) {
            return new ArtWormholeMap<>();
        }

        @Override
        public <K, V> Map<K, V> fromArrays(K[] keys, V[] values) {
            return ArtWormholeMap.fromArrays(keys, values);
        }

        @Override
        public <K, V> Map<K, V> fromArraysDynamic(K[] keys, V[] values) {
            if (keys.length != values.length) {
                throw new IllegalArgumentException("keys and values length mismatch");
            }
            ArtWormholeMap<K, V> map = new ArtWormholeMap<>();
            for (int i = 0; i < keys.length; i++) {
                map.put(keys[i], values[i]);
            }
            return map;
        }

        @Override
        public <K, V> Map<K, V> fromEntryArray(Map.Entry<K, V>[] entries) {
            return ArtWormholeMap.fromEntryArray(entries);
        }

        @Override
        public <K, V> Map<K, V> copyOf(Map<K, V> source) {
            ArtWormholeMap<K, V> map = new ArtWormholeMap<>();
            map.putAll(source);
            return map;
        }
    };

    private final String displayName;
    private final boolean mutable;

    MapVariant(String displayName, boolean mutable) {
        this.displayName = displayName;
        this.mutable = mutable;
    }

    @Override
    public String displayName() {
        return displayName;
    }

    @Override
    public boolean isMutable() {
        return mutable;
    }
}

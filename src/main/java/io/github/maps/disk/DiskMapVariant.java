package io.github.maps.disk;

import io.github.maps.impl.bptree.BPlusTreeConfig;
import io.github.maps.impl.bptree.BPlusTreeDiskMap;
import io.github.maps.impl.hybridart.HybridArtConfig;
import io.github.maps.impl.hybridart.HybridArtDiskMap;
import io.github.maps.impl.lsm.LsmConfig;
import io.github.maps.impl.lsm.LsmDiskMap;
import io.github.maps.impl.roart.RoartConfig;
import io.github.maps.impl.roart.RoartDiskMap;

import java.nio.file.Path;

/**
 * Registry of on-disk {@link DiskMap} implementations.
 *
 * <p>Additional on-disk structures (e.g. LSM-Tree, Bw-Tree, Fractal Tree, Disk Hash)
 * can be registered here to automatically participate in shared disk contract tests
 * and JMH benchmarks.
 */
public enum DiskMapVariant {

    BPLUS_TREE("Standard On-Disk B+-Tree") {
        @Override
        public <K, V> DiskMap<K, V> open(
                Path file,
                Codec<K> keyCodec,
                Codec<V> valueCodec,
                int pageSize,
                int bufferPoolPages,
                StorageMode storageMode) {
            BPlusTreeConfig config = new BPlusTreeConfig(pageSize, bufferPoolPages, storageMode);
            return BPlusTreeDiskMap.open(file, keyCodec, valueCodec, config);
        }
    },

    ROART("On-Disk ROART (ART + SWAR LeafArray)") {
        @Override
        public <K, V> DiskMap<K, V> open(
                Path file,
                Codec<K> keyCodec,
                Codec<V> valueCodec,
                int pageSize,
                int bufferPoolPages,
                StorageMode storageMode) {
            RoartConfig config = new RoartConfig(pageSize, bufferPoolPages, storageMode);
            return RoartDiskMap.open(file, keyCodec, valueCodec, config);
        }
    },

    HYBRID_ART("Hybrid Disk-ART (Anchor ART + Prefix Sorted Leaves)") {
        @Override
        public <K, V> DiskMap<K, V> open(
                Path file,
                Codec<K> keyCodec,
                Codec<V> valueCodec,
                int pageSize,
                int bufferPoolPages,
                StorageMode storageMode) {
            HybridArtConfig config = new HybridArtConfig(pageSize, bufferPoolPages, storageMode);
            return HybridArtDiskMap.open(file, keyCodec, valueCodec, config);
        }
    },

    LSM_TREE("Leveled On-Disk LSM-Tree (Raw L0/L1 + Suffix-HOPE Archive)") {
        @Override
        public <K, V> DiskMap<K, V> open(
                Path file,
                Codec<K> keyCodec,
                Codec<V> valueCodec,
                int pageSize,
                int bufferPoolPages,
                StorageMode storageMode) {
            LsmConfig config = new LsmConfig(pageSize, bufferPoolPages, storageMode);
            return LsmDiskMap.open(file, keyCodec, valueCodec, config);
        }
    };

    private final String displayName;

    DiskMapVariant(String displayName) {
        this.displayName = displayName;
    }

    public String displayName() {
        return displayName;
    }

    public abstract <K, V> DiskMap<K, V> open(
            Path file,
            Codec<K> keyCodec,
            Codec<V> valueCodec,
            int pageSize,
            int bufferPoolPages,
            StorageMode storageMode);
}

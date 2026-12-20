package io.github.maps.impl.lsm;

import io.github.maps.disk.Codec;
import io.github.maps.disk.DiskMap;
import io.github.maps.disk.PageStore;
import io.github.maps.impl.bptree.BPlusTreeEngine;

import java.nio.file.Path;
import java.util.AbstractMap;
import java.util.AbstractSet;
import java.util.Iterator;
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.Set;
import java.util.function.BiConsumer;

/**
 * Typed {@link DiskMap} backed by the single-file paged Leveled On-Disk LSM-Tree
 * ({@link LsmEngine}): MemTable + raw LCP upper SSTables (L0/L1) + automatic suffix-HOPE
 * bottom archive SSTable ({@code L_max}).
 */
public final class LsmDiskMap<K, V> extends AbstractMap<K, V> implements DiskMap<K, V> {

    private final LsmEngine engine;
    private final Codec<K> keyCodec;
    private final Codec<V> valueCodec;
    private final BPlusTreeEngine.SliceDecoder<V> valueDecoder;
    private final byte[] keyScratch;

    public static <K, V> LsmDiskMap<K, V> open(Path file, Codec<K> keyCodec, Codec<V> valueCodec) {
        return open(file, keyCodec, valueCodec, LsmConfig.defaults());
    }

    public static <K, V> LsmDiskMap<K, V> open(
            Path file, Codec<K> keyCodec, Codec<V> valueCodec, LsmConfig config) {
        LsmEngine engine = LsmEngine.open(file, config);
        return new LsmDiskMap<>(engine, keyCodec, valueCodec);
    }

    public static <K, V> LsmDiskMap<K, V> open(
            PageStore store, Codec<K> keyCodec, Codec<V> valueCodec, int bufferPoolPages) {
        LsmEngine engine = LsmEngine.open(store, bufferPoolPages);
        return new LsmDiskMap<>(engine, keyCodec, valueCodec);
    }

    public LsmDiskMap(LsmEngine engine, Codec<K> keyCodec, Codec<V> valueCodec) {
        this.engine = Objects.requireNonNull(engine, "engine");
        this.keyCodec = Objects.requireNonNull(keyCodec, "keyCodec");
        this.valueCodec = Objects.requireNonNull(valueCodec, "valueCodec");
        this.valueDecoder = this.valueCodec::decode;
        this.keyScratch = new byte[Math.max(2048, engine.maxKeyLength() * 3 + 32)];
    }

    public LsmEngine engine() {
        return engine;
    }

    /** Triggers a full major compaction into the ~98%-full bottom archive SSTable ({@code L_max}). */
    public void compactAll() {
        engine.compactAll();
    }

    @Override
    public int size() {
        long count = engine.entryCount();
        return count > Integer.MAX_VALUE ? Integer.MAX_VALUE : (int) count;
    }

    @Override
    public boolean isEmpty() {
        return engine.entryCount() == 0L;
    }

    @Override
    @SuppressWarnings("unchecked")
    public boolean containsKey(Object key) {
        if (key == null) {
            return false;
        }
        K k;
        try {
            k = (K) key;
        } catch (ClassCastException e) {
            return false;
        }
        try {
            int written = keyCodec.tryEncodeInto(k, keyScratch);
            if (written == Codec.ENCODE_ABSENT) {
                return false;
            }
            if (written >= 0) {
                return engine.containsKeyBytes(keyScratch, 0, written);
            }
            byte[] kb = keyCodec.encode(k);
            return engine.containsKeyBytes(kb, 0, kb.length);
        } catch (ClassCastException e) {
            return false;
        }
    }

    @Override
    @SuppressWarnings("unchecked")
    public V get(Object key) {
        if (key == null) {
            return null;
        }
        K k;
        try {
            k = (K) key;
        } catch (ClassCastException e) {
            return null;
        }
        try {
            int written = keyCodec.tryEncodeInto(k, keyScratch);
            if (written == Codec.ENCODE_ABSENT) {
                return null;
            }
            if (written >= 0) {
                return engine.getDecoded(keyScratch, 0, written, valueDecoder);
            }
            byte[] kb = keyCodec.encode(k);
            return engine.getDecoded(kb, 0, kb.length, valueDecoder);
        } catch (ClassCastException e) {
            return null;
        }
    }

    @Override
    public V put(K key, V value) {
        Objects.requireNonNull(key, "key");
        Objects.requireNonNull(value, "value");
        byte[] kb = keyCodec.encode(key);
        byte[] vb = valueCodec.encode(value);
        byte[] prev = engine.putBytes(kb, vb);
        return prev == null ? null : valueCodec.decode(prev);
    }

    @Override
    @SuppressWarnings("unchecked")
    public V remove(Object key) {
        if (key == null) {
            return null;
        }
        K k;
        try {
            k = (K) key;
        } catch (ClassCastException e) {
            return null;
        }
        byte[] kb;
        try {
            int written = keyCodec.tryEncodeInto(k, keyScratch);
            if (written == Codec.ENCODE_ABSENT) {
                return null;
            }
            kb = (written >= 0) ? java.util.Arrays.copyOf(keyScratch, written) : keyCodec.encode(k);
        } catch (ClassCastException e) {
            return null;
        }
        byte[] prev = engine.removeBytes(kb);
        return prev == null ? null : valueCodec.decode(prev);
    }

    @Override
    public void clear() {
        engine.clear();
    }

    @Override
    public void forEach(BiConsumer<? super K, ? super V> action) {
        Objects.requireNonNull(action, "action");
        engine.scanRangeDecoded(null, null, (kBuf, kOff, kLen, vBuf, vOff, vLen) -> {
            K k = keyCodec.decode(kBuf, kOff, kLen);
            V v = valueCodec.decode(vBuf, vOff, vLen);
            action.accept(k, v);
        });
    }

    @Override
    public void scanRange(K fromInclusive, K toExclusive, BiConsumer<? super K, ? super V> action) {
        Objects.requireNonNull(action, "action");
        byte[] fromBytes = (fromInclusive == null) ? null : keyCodec.encode(fromInclusive);
        byte[] toBytes = (toExclusive == null) ? null : keyCodec.encode(toExclusive);
        engine.scanRangeDecoded(fromBytes, toBytes, (kBuf, kOff, kLen, vBuf, vOff, vLen) -> {
            K k = keyCodec.decode(kBuf, kOff, kLen);
            V v = valueCodec.decode(vBuf, vOff, vLen);
            action.accept(k, v);
        });
    }

    @Override
    public Set<Entry<K, V>> entrySet() {
        return new EntrySetView();
    }

    @Override
    public void flush() {
        engine.flush();
    }

    @Override
    public void sync() {
        engine.sync();
    }

    @Override
    public void close() {
        engine.close();
    }

    @Override
    public long pageCount() {
        return engine.pageCount();
    }

    @Override
    public long diskSizeBytes() {
        return engine.diskSizeBytes();
    }

    private final class EntrySetView extends AbstractSet<Entry<K, V>> {
        @Override
        public Iterator<Entry<K, V>> iterator() {
            return new EntryCursor();
        }

        @Override
        public int size() {
            return LsmDiskMap.this.size();
        }

        @Override
        public boolean contains(Object o) {
            if (!(o instanceof Map.Entry<?, ?> e) || e.getKey() == null || e.getValue() == null) {
                return false;
            }
            V v = get(e.getKey());
            return v != null && v.equals(e.getValue());
        }

        @Override
        public boolean remove(Object o) {
            if (!(o instanceof Map.Entry<?, ?> e) || e.getKey() == null || e.getValue() == null) {
                return false;
            }
            V v = get(e.getKey());
            if (v != null && v.equals(e.getValue())) {
                LsmDiskMap.this.remove(e.getKey());
                return true;
            }
            return false;
        }

        @Override
        public void clear() {
            LsmDiskMap.this.clear();
        }
    }

    private final class EntryCursor implements Iterator<Entry<K, V>> {
        private byte[][] nextRaw;
        private byte[] lastReturnedKey;

        EntryCursor() {
            this.nextRaw = engine.nextEntryAfter(null);
        }

        @Override
        public boolean hasNext() {
            return nextRaw != null;
        }

        @Override
        public Entry<K, V> next() {
            if (nextRaw == null) {
                throw new NoSuchElementException();
            }
            byte[] kBytes = nextRaw[0];
            byte[] vBytes = nextRaw[1];
            lastReturnedKey = kBytes;
            nextRaw = engine.nextEntryAfter(kBytes);
            K k = keyCodec.decode(kBytes);
            V v = valueCodec.decode(vBytes);
            return new AbstractMap.SimpleEntry<>(k, v) {
                @Override
                public V setValue(V newValue) {
                    V old = LsmDiskMap.this.put(k, newValue);
                    super.setValue(newValue);
                    return old;
                }
            };
        }

        @Override
        public void remove() {
            if (lastReturnedKey == null) {
                throw new IllegalStateException("next() has not been called or remove() already called");
            }
            engine.removeBytes(lastReturnedKey);
            lastReturnedKey = null;
        }
    }
}

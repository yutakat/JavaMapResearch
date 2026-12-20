package io.github.maps.impl.bptree;

import io.github.maps.disk.Codec;
import io.github.maps.disk.DiskMap;
import io.github.maps.disk.PageStore;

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
 * Typed {@link DiskMap} backed by a standard on-disk B+-Tree ({@link BPlusTreeEngine}).
 *
 * <p>Implements the full {@link Map} contract plus ordered range scans ({@link #scanRange}),
 * explicit durability controls ({@link #flush()}, {@link #sync()}), and deterministic resource
 * cleanup ({@link #close()}). Null keys and null values are rejected with {@link NullPointerException}.
 */
public final class BPlusTreeDiskMap<K, V> extends AbstractMap<K, V> implements DiskMap<K, V> {

    private final BPlusTreeEngine engine;
    private final Codec<K> keyCodec;
    private final Codec<V> valueCodec;
    private final BPlusTreeEngine.SliceDecoder<V> valueDecoder;
    private final byte[] keyScratch;

    public static <K, V> BPlusTreeDiskMap<K, V> open(Path file, Codec<K> keyCodec, Codec<V> valueCodec) {
        return open(file, keyCodec, valueCodec, BPlusTreeConfig.defaults());
    }

    public static <K, V> BPlusTreeDiskMap<K, V> open(
            Path file, Codec<K> keyCodec, Codec<V> valueCodec, BPlusTreeConfig config) {
        BPlusTreeEngine engine = BPlusTreeEngine.open(file, config);
        return new BPlusTreeDiskMap<>(engine, keyCodec, valueCodec);
    }

    public static <K, V> BPlusTreeDiskMap<K, V> open(
            PageStore store, Codec<K> keyCodec, Codec<V> valueCodec, int bufferPoolPages) {
        BPlusTreeEngine engine = BPlusTreeEngine.open(store, bufferPoolPages);
        return new BPlusTreeDiskMap<>(engine, keyCodec, valueCodec);
    }

    public BPlusTreeDiskMap(BPlusTreeEngine engine, Codec<K> keyCodec, Codec<V> valueCodec) {
        this.engine = Objects.requireNonNull(engine, "engine");
        this.keyCodec = Objects.requireNonNull(keyCodec, "keyCodec");
        this.valueCodec = Objects.requireNonNull(valueCodec, "valueCodec");
        this.valueDecoder = this.valueCodec::decode;
        this.keyScratch = new byte[Math.max(2048, engine.maxKeyLength() * 3 + 32)];
    }

    /** Exposes the underlying byte-level B+-Tree engine for diagnostics or zero-codec operations. */
    public BPlusTreeEngine engine() {
        return engine;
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
            return engine.containsKeyBytes(keyCodec.encode(k));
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
            return engine.getDecoded(keyCodec.encode(k), valueDecoder);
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
        engine.scanRangeSlices(null, null, (page, kOff, kLen, vOff, vLen) -> {
            K k = keyCodec.decode(page, kOff, kLen);
            V v = valueCodec.decode(page, vOff, vLen);
            action.accept(k, v);
        });
    }

    @Override
    public void scanRange(K fromInclusive, K toExclusive, BiConsumer<? super K, ? super V> action) {
        Objects.requireNonNull(action, "action");
        byte[] fromBytes = (fromInclusive == null) ? null : keyCodec.encode(fromInclusive);
        byte[] toBytes = (toExclusive == null) ? null : keyCodec.encode(toExclusive);
        engine.scanRangeSlices(fromBytes, toBytes, (page, kOff, kLen, vOff, vLen) -> {
            K k = keyCodec.decode(page, kOff, kLen);
            V v = valueCodec.decode(page, vOff, vLen);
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
            return BPlusTreeDiskMap.this.size();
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
                BPlusTreeDiskMap.this.remove(e.getKey());
                return true;
            }
            return false;
        }

        @Override
        public void clear() {
            BPlusTreeDiskMap.this.clear();
        }
    }

    /**
     * Stateless-frame cursor iterator: never holds a pinned buffer frame between calls,
     * and supports {@link #remove()} cleanly even across splits/merges.
     */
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
                    V old = BPlusTreeDiskMap.this.put(k, newValue);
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

package io.github.maps.impl.csr;

import java.util.AbstractMap;
import java.util.AbstractSet;
import java.util.Iterator;
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.Set;
import java.util.function.BiConsumer;

/**
 * Immutable Compressed Sparse Row (CSR) two-level {@code Map<String, Map<String, V>>}.
 *
 * <p>Layout (only 5 structural heap objects total):
 * <ul>
 *   <li>{@code String[] first} (length {@code G}): strictly sorted outer keys.</li>
 *   <li>{@code int[] offsets} (length {@code G + 1}): group boundaries, where outer key
 *       {@code first[a]} owns inner slice {@code [offsets[a], offsets[a + 1])}.</li>
 *   <li>{@code String[] second} (length {@code N}): inner keys, strictly sorted within each
 *       {@code [offsets[a], offsets[a + 1])} range.</li>
 *   <li>{@code Object[] values} (length {@code N}): values aligned 1:1 with {@code second}.</li>
 * </ul>
 *
 * <p>Point lookup {@code get(k1, k2)} performs two monomorphic {@code String.compareTo} binary
 * searches with zero allocation. {@code get(k1)} returns a lightweight immutable {@link SubMapView}
 * (scalar-replaced to {@code 0 B/op} by HotSpot C2 when non-escaping), and sub-map iteration is a
 * single contiguous array loop with zero allocation.
 */
public final class CsrTwoLevelMap<V> extends AbstractMap<String, Map<String, V>> {

    private static final String[] EMPTY_STRINGS = new String[0];
    private static final int[] EMPTY_OFFSETS = new int[]{0};
    private static final Object[] EMPTY_VALUES = new Object[0];

    private final String[] first;
    private final int[] offsets;
    private final String[] second;
    private final Object[] values;

    private CsrTwoLevelMap(String[] first, int[] offsets, String[] second, Object[] values) {
        this.first = first;
        this.offsets = offsets;
        this.second = second;
        this.values = values;
    }

    public static <V> CsrTwoLevelMap<V> empty() {
        return new CsrTwoLevelMap<>(EMPTY_STRINGS, EMPTY_OFFSETS, EMPTY_STRINGS, EMPTY_VALUES);
    }

    /**
     * Builds an immutable CSR two-level map from arbitrary (unsorted) {@code (k1, k2, value)}
     * triples. Duplicate {@code (k1, k2)} pairs follow last-write-wins semantics.
     */
    public static <V> CsrTwoLevelMap<V> fromTriples(String[] k1s, String[] k2s, V[] vals) {
        Objects.requireNonNull(k1s, "k1s");
        Objects.requireNonNull(k2s, "k2s");
        Objects.requireNonNull(vals, "vals");
        int n = k1s.length;
        if (k2s.length != n || vals.length != n) {
            throw new IllegalArgumentException("Mismatched triple array lengths");
        }
        if (n == 0) {
            return empty();
        }
        for (int i = 0; i < n; i++) {
            if (k1s[i] == null || k2s[i] == null) {
                throw new NullPointerException("Null key at index " + i);
            }
        }

        // Stable bottom-up merge sort on primitive index array: preserves original order on
        // duplicate (k1, k2) so a linear deduplication pass yields exact last-write-wins.
        int[] order = new int[n];
        for (int i = 0; i < n; i++) {
            order[i] = i;
        }
        int[] aux = new int[n];
        order = stableMergeSort(order, aux, k1s, k2s);

        // Pass 1: count distinct groups G and distinct (k1, k2) pairs M
        int groupCount = 1;
        int entryCount = 1;
        String prevK1 = k1s[order[0]];
        String prevK2 = k2s[order[0]];
        for (int i = 1; i < n; i++) {
            int idx = order[i];
            String curK1 = k1s[idx];
            String curK2 = k2s[idx];
            if (curK1 != prevK1 && !curK1.equals(prevK1)) {
                groupCount++;
                entryCount++;
                prevK1 = curK1;
                prevK2 = curK2;
            } else if (curK2 != prevK2 && !curK2.equals(prevK2)) {
                entryCount++;
                prevK2 = curK2;
            }
        }

        // Pass 2: fill exact-sized CSR arrays (last-write-wins on duplicates)
        String[] first = new String[groupCount];
        int[] offsets = new int[groupCount + 1];
        String[] second = new String[entryCount];
        Object[] values = new Object[entryCount];

        int g = 0;
        int e = 0;
        int firstIdx = order[0];
        prevK1 = k1s[firstIdx];
        prevK2 = k2s[firstIdx];
        first[0] = prevK1;
        offsets[0] = 0;
        second[0] = prevK2;
        values[0] = vals[firstIdx];

        for (int i = 1; i < n; i++) {
            int idx = order[i];
            String curK1 = k1s[idx];
            String curK2 = k2s[idx];
            if (curK1 != prevK1 && !curK1.equals(prevK1)) {
                e++;
                g++;
                first[g] = curK1;
                offsets[g] = e;
                second[e] = curK2;
                values[e] = vals[idx];
                prevK1 = curK1;
                prevK2 = curK2;
            } else if (curK2 != prevK2 && !curK2.equals(prevK2)) {
                e++;
                second[e] = curK2;
                values[e] = vals[idx];
                prevK2 = curK2;
            } else {
                // Duplicate (k1, k2): overwrite with later value (stable sort guarantees idx is later)
                values[e] = vals[idx];
            }
        }
        offsets[groupCount] = entryCount;
        return new CsrTwoLevelMap<>(first, offsets, second, values);
    }

    /**
     * Builds a CSR map from an existing {@code Map<String, ? extends Map<String, V>>}.
     */
    @SuppressWarnings("unchecked")
    public static <V> CsrTwoLevelMap<V> copyOf(Map<String, ? extends Map<String, V>> source) {
        Objects.requireNonNull(source, "source");
        int total = 0;
        for (Map<String, V> inner : source.values()) {
            if (inner != null) {
                total += inner.size();
            }
        }
        if (total == 0) {
            return empty();
        }
        String[] k1s = new String[total];
        String[] k2s = new String[total];
        Object[] vals = new Object[total];
        int p = 0;
        for (Map.Entry<String, ? extends Map<String, V>> outer : source.entrySet()) {
            String k1 = outer.getKey();
            Map<String, V> inner = outer.getValue();
            if (inner == null || inner.isEmpty()) {
                continue;
            }
            for (Map.Entry<String, V> e : inner.entrySet()) {
                k1s[p] = k1;
                k2s[p] = e.getKey();
                vals[p] = e.getValue();
                p++;
            }
        }
        return fromTriples(k1s, k2s, (V[]) vals);
    }

    // -------------------------------------------------------------------------
    // Direct 2-key API (zero view allocation)
    // -------------------------------------------------------------------------

    @SuppressWarnings("unchecked")
    public V get(String k1, String k2) {
        if (k1 == null || k2 == null) {
            return null;
        }
        int g = binarySearch(first, 0, first.length, k1);
        if (g < 0) {
            return null;
        }
        int pos = binarySearch(second, offsets[g], offsets[g + 1], k2);
        return pos >= 0 ? (V) values[pos] : null;
    }

    public boolean containsKey(String k1, String k2) {
        if (k1 == null || k2 == null) {
            return false;
        }
        int g = binarySearch(first, 0, first.length, k1);
        if (g < 0) {
            return false;
        }
        return binarySearch(second, offsets[g], offsets[g + 1], k2) >= 0;
    }

    public int totalEntryCount() {
        return second.length;
    }

    public int groupCount() {
        return first.length;
    }

    @SuppressWarnings("unchecked")
    public void forEachInGroup(String k1, BiConsumer<? super String, ? super V> action) {
        Objects.requireNonNull(action, "action");
        if (k1 == null) {
            return;
        }
        int g = binarySearch(first, 0, first.length, k1);
        if (g < 0) {
            return;
        }
        String[] sec = this.second;
        Object[] vals = this.values;
        for (int i = offsets[g], end = offsets[g + 1]; i < end; i++) {
            action.accept(sec[i], (V) vals[i]);
        }
    }

    // -------------------------------------------------------------------------
    // java.util.Map<String, Map<String, V>> contract
    // -------------------------------------------------------------------------

    @Override
    public int size() {
        return first.length;
    }

    @Override
    public boolean isEmpty() {
        return first.length == 0;
    }

    @Override
    public boolean containsKey(Object key) {
        return key instanceof String s && binarySearch(first, 0, first.length, s) >= 0;
    }

    @Override
    public Map<String, V> get(Object key) {
        if (!(key instanceof String s)) {
            return null;
        }
        int g = binarySearch(first, 0, first.length, s);
        if (g < 0) {
            return null;
        }
        return new SubMapView(offsets[g], offsets[g + 1]);
    }

    @Override
    public Set<Entry<String, Map<String, V>>> entrySet() {
        return new AbstractSet<>() {
            @Override
            public int size() {
                return first.length;
            }

            @Override
            public Iterator<Entry<String, Map<String, V>>> iterator() {
                return new Iterator<>() {
                    private int idx = 0;

                    @Override
                    public boolean hasNext() {
                        return idx < first.length;
                    }

                    @Override
                    public Entry<String, Map<String, V>> next() {
                        if (idx >= first.length) {
                            throw new NoSuchElementException();
                        }
                        int g = idx++;
                        return new SimpleImmutableEntry<>(
                                first[g], new SubMapView(offsets[g], offsets[g + 1]));
                    }
                };
            }
        };
    }

    // -------------------------------------------------------------------------
    // Immutable SubMapView (24 B; scalar-replaced to 0 B/op by HotSpot C2)
    // -------------------------------------------------------------------------

    private final class SubMapView extends AbstractMap<String, V> {
        private final int lo;
        private final int hi;

        SubMapView(int lo, int hi) {
            this.lo = lo;
            this.hi = hi;
        }

        @Override
        public int size() {
            return hi - lo;
        }

        @Override
        public boolean isEmpty() {
            return lo == hi;
        }

        @Override
        public boolean containsKey(Object key) {
            return key instanceof String s && binarySearch(second, lo, hi, s) >= 0;
        }

        @Override
        @SuppressWarnings("unchecked")
        public V get(Object key) {
            if (!(key instanceof String s)) {
                return null;
            }
            int pos = binarySearch(second, lo, hi, s);
            return pos >= 0 ? (V) values[pos] : null;
        }

        @Override
        @SuppressWarnings("unchecked")
        public void forEach(BiConsumer<? super String, ? super V> action) {
            Objects.requireNonNull(action, "action");
            String[] sec = second;
            Object[] vals = values;
            for (int i = lo, end = hi; i < end; i++) {
                action.accept(sec[i], (V) vals[i]);
            }
        }

        @Override
        public Set<Entry<String, V>> entrySet() {
            return new AbstractSet<>() {
                @Override
                public int size() {
                    return hi - lo;
                }

                @Override
                public Iterator<Entry<String, V>> iterator() {
                    return new Iterator<>() {
                        private int idx = lo;

                        @Override
                        public boolean hasNext() {
                            return idx < hi;
                        }

                        @Override
                        @SuppressWarnings("unchecked")
                        public Entry<String, V> next() {
                            if (idx >= hi) {
                                throw new NoSuchElementException();
                            }
                            int p = idx++;
                            return new SimpleImmutableEntry<>(second[p], (V) values[p]);
                        }
                    };
                }
            };
        }
    }

    // -------------------------------------------------------------------------
    // Monomorphic String binary search & stable primitive merge sort
    // -------------------------------------------------------------------------

    private static int binarySearch(String[] arr, int fromIndex, int toIndex, String key) {
        int lo = fromIndex;
        int hi = toIndex - 1;
        while (lo <= hi) {
            int mid = (lo + hi) >>> 1;
            int cmp = arr[mid].compareTo(key);
            if (cmp < 0) {
                lo = mid + 1;
            } else if (cmp > 0) {
                hi = mid - 1;
            } else {
                return mid;
            }
        }
        return -(lo + 1);
    }

    private static int comparePair(int a, int b, String[] k1s, String[] k2s) {
        String a1 = k1s[a];
        String b1 = k1s[b];
        int c = (a1 == b1) ? 0 : a1.compareTo(b1);
        if (c != 0) {
            return c;
        }
        String a2 = k2s[a];
        String b2 = k2s[b];
        return (a2 == b2) ? 0 : a2.compareTo(b2);
    }

    private static int[] stableMergeSort(int[] src, int[] dst, String[] k1s, String[] k2s) {
        int n = src.length;
        // Insertion-sort small runs of size 16
        final int run = 16;
        for (int start = 0; start < n; start += run) {
            int end = Math.min(start + run, n);
            for (int i = start + 1; i < end; i++) {
                int v = src[i];
                int j = i - 1;
                while (j >= start && comparePair(src[j], v, k1s, k2s) > 0) {
                    src[j + 1] = src[j];
                    j--;
                }
                src[j + 1] = v;
            }
        }
        int[] a = src;
        int[] b = dst;
        for (int width = run; width < n; width <<= 1) {
            for (int left = 0; left < n; left += width << 1) {
                int mid = Math.min(left + width, n);
                int right = Math.min(left + (width << 1), n);
                if (mid >= right) {
                    System.arraycopy(a, left, b, left, right - left);
                    continue;
                }
                // Fast path: already sorted across boundary
                if (comparePair(a[mid - 1], a[mid], k1s, k2s) <= 0) {
                    System.arraycopy(a, left, b, left, right - left);
                    continue;
                }
                int i = left;
                int j = mid;
                int k = left;
                while (i < mid && j < right) {
                    if (comparePair(a[i], a[j], k1s, k2s) <= 0) {
                        b[k++] = a[i++];
                    } else {
                        b[k++] = a[j++];
                    }
                }
                if (i < mid) {
                    System.arraycopy(a, i, b, k, mid - i);
                } else if (j < right) {
                    System.arraycopy(a, j, b, k, right - j);
                }
            }
            int[] tmp = a;
            a = b;
            b = tmp;
        }
        return a;
    }
}

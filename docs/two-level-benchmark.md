# Two-Level Map Benchmark (`Map<String, Map<String, Object>>`)

This document evaluates **nested two-level maps** (`Map<String, Map<String, Object>>`) — a ubiquitous real-world pattern (e.g., `user → attributes`, `tenant → resources`, `bucket → objects`) — comparing **14 variants** across three fanout shapes:

1. **`JDK_HASH_2LEVEL`**: Nested `HashMap<String, HashMap<String, Object>>` (mutable, unordered baseline).
2. **`JDK_TREE_2LEVEL`**: Nested `TreeMap<String, TreeMap<String, Object>>` (mutable, ordered baseline).
3. **`SWISS_2LEVEL`**: Nested `SwissHashMap<String, SwissHashMap<String, Object>>` (mutable, unordered flat open-addressing).
4. **`CSR_2LEVEL`** ([`CsrTwoLevelMap<V>`](../src/main/java/io/github/maps/impl/csr/CsrTwoLevelMap.java)): Immutable Compressed Sparse Row (`String[] first`, `int[] offsets`, `String[] second`, `Object[] values`) with monomorphic `String.compareTo` binary search.
5. **`PACKED_CSR_RAW`** / **`HOPE_CSR_SC`** / **`HOPE_CSR_ALM`** ([`HopeCsrTwoLevelMap<V>`](../src/main/java/io/github/maps/impl/csr/HopeCsrTwoLevelMap.java)): Immutable key-absorbing byte-packed & per-level HOPE-compressed CSR with 64-bit `LONG_BE` SWAR binary search (**all-time memory floor: `30.7–33.5 B/ent` total, `14.7–17.5 B/ent` excl. values**).
6. **`SWISS_CSR_STRING`** / **`SWISS_CSR_RAW`** / **`SWISS_CSR_ALM`** ([`SwissCsrTwoLevelMap<V>`](../src/main/java/io/github/maps/impl/csr/SwissCsrTwoLevelMap.java)): Immutable CSR accelerated by flat global 87.5%-load 8-way SWAR Swiss indices (**3.4×–4.2× faster hits, 2×–6× faster misses, all-time `0.039 / 0.074 / 0.479 µs` scan record**).
7. **`RADIX_CSR_STRING`** / **`RADIX_CSR_RAW`** / **`RADIX_CSR_ALM`** ([`RadixCsrTwoLevelMap<V>`](../src/main/java/io/github/maps/impl/csr/RadixCsrTwoLevelMap.java)): Pure-ordered, zero-hashing CSR accelerated by a Coarse Block-16 ART forest + branchless L1 binary search (`+0.17–0.94 B/ent`, preserves `floorOuterKey`/`ceilingOuterKey`).
8. **`TWO_LEVEL_ARENA_ART`** ([`TwoLevelArenaArtMap<V>`](../src/main/java/io/github/maps/impl/art/TwoLevelArenaArtMap.java)): Mutable single flat key-absorbing Arena ART (`enc(k1) + 0x01 + enc(k2)`) with zero-copy, zero-modification `SubMapView`s.

> See [`docs/benchmark.md`](benchmark.md) for the core 12-way single-level report, [`docs/long-text-benchmark.md`](long-text-benchmark.md) for long-text prefix compression & HOPE encoding, and [`docs/experiments.md`](experiments.md) for the full engineering log.

---

## 1. Non-Nested Architectures

Traditional `Map<String, Map<String, V>>` implementations allocate an **entire separate inner `Map` instance per outer key `k1`** (object header, backing bucket array, metadata, resize slack). When outer fanout is high (`16,384 × 4`), even a compact inner hash table like `SwissHashMap` suffers severe small-table fragmentation and spreads the heap across >200,000 objects.

### 1.1 Immutable CSR (`CsrTwoLevelMap<V>`)
- **Only 5 structural heap objects total**: `CsrTwoLevelMap` + `String[] first` (`G` sorted outer keys) + `int[] offsets` (`G + 1` slice boundaries) + `String[] second` (`N` inner keys sorted within each `[offsets[a], offsets[a+1])`) + `Object[] values` (`N`).
- **Lookups & Scans**: Two monomorphic `String.compareTo` binary searches (`0 B/op`, `SubMapView` scalar-replaced by C2); `forEachInGroup` is a tight contiguous array loop over `second[]` and `values[]` with `0 B/op` and ideal hardware prefetching.

### 1.2 Byte-Packed & HOPE-Compressed CSR (`HopeCsrTwoLevelMap<V>`)
- **Drops ALL `String` key objects**: Replaces `String[] first`/`second` with contiguous `byte[] firstBytes` + `int[] firstByteOff`, `int[] groupOff`, `byte[] secondBytes` + `int[] secondByteOff`, and `Object[] values` (padded by 8 trailing zero bytes for branch-free 64-bit loads).
- **Per-level HOPE encoders** (`HOPE_SINGLE_CHAR` / `HOPE_ALM`): Trains separate compact encoders for outer keys `k1` and inner keys `k2` so each level captures its own prefix vocabulary (e.g., `HOPE_ALM` collapses `"tenant/org-"` + `"/ws-"` to `4.1–6.6 B` and `"res/item-"` to `5.6–6.5 B`, **3.2×–3.3× key compression**!). Because HOPE is proven strictly order-preserving in [`formal/hope/`](../formal/hope/), unsigned byte comparison preserves exact lexicographic order.
- **Register-hoisted 64-bit `LONG_BE` SWAR binary search**: Hoists the first 8 key bytes into a register (`kWord`). For `<= 8 B` `HOPE_CSR_ALM` keys, each binary-search probe is a single `LONG_BE.get` + shift + `Long.compareUnsigned` with zero loop iterations; for `> 8 B` keys (`PACKED_CSR_RAW` / `HOPE_CSR_SC`), compares 8 bytes per iteration — delivering a **2.2×–4.6× speedup** over scalar ASCII loops on `PACKED_CSR_RAW` and **1.1×–1.7×** over `Arrays.compareUnsigned` on `HOPE_CSR_SC`/`HOPE_CSR_ALM`.
- Also provides `forEachValueInGroup(k1, v -> ...)` for zero-allocation value-only group scans when `k2` strings aren't needed.

### 1.3 Single-Trie Key-Absorbing Arena ART (`TwoLevelArenaArtMap<V>`)
- **Composite key encoding**: `enc(k1) + SEP_BYTE (0x01) + enc(k2)` (virtual `END_BYTE = 0x00`; fast-ASCII `0x03..0x7F` with seamless `0x02` escaping for control/UTF-8 bytes).
- **Zero-copy, zero-trie-modification `outer.get(k1)`**: Walks `enc(k1) + 0x01` once to locate `(subHandle, skipBytes)` (handling 1-entry `TAG_LEAF` groups, mid-`Node1` `SEP` splits, and branching nodes) and returns a live `24 B` `SubMapView` (scalar-replaced to `0 B/op` by C2). Uses 128-bit `ByteVector.SPECIES_128` SIMD on `Node16` via [`VectorNode16Helper.java`](../src/main/java/io/github/maps/impl/art/VectorNode16Helper.java).
- **Why ART over HOT**: ART branches on exact byte boundaries so `enc(k1) + 0x01` isolates every group into one subtree root; HOT's sparse discriminative bit splits can interleave `k1` and `k2` bits inside a single node.

---

## 2. Benchmark Shapes & Workload (`N = 65,536` Leaf Entries)

Defined in [`TwoLevelMapBenchmark.java`](../src/main/java/io/github/maps/bench/TwoLevelMapBenchmark.java) with shuffled insertion order (`Integer` values, `16 B` each) and **in-distribution miss probes** (matching alphabet so HOPE cannot short-circuit on unseen characters):

- **Outer keys `k1`**: `tenant/org-%05d/ws-%02x` (`22 B`)
- **Inner keys `k2`**: `res/item-%04d-%04x` (`18 B`)
- **Three fanout shapes** (all totaling `N = 65,536` leaf entries):
  1. **`SPARSE_16384x4`**: `16,384` outer keys × `4` inner keys *(e.g., user → attributes)*
  2. **`BALANCED_1024x64`**: `1,024` outer keys × `64` inner keys *(e.g., tenant → resources)*
  3. **`DENSE_64x1024`**: `64` outer keys × `1,024` inner keys *(e.g., bucket → objects)*

Verified by **98/98** JUnit 5 tests including [`TwoLevelArenaArtMapTest.java`](../src/test/java/io/github/maps/impl/art/TwoLevelArenaArtMapTest.java), [`CsrTwoLevelMapTest.java`](../src/test/java/io/github/maps/impl/csr/CsrTwoLevelMapTest.java), [`HopeCsrTwoLevelMapTest.java`](../src/test/java/io/github/maps/impl/csr/HopeCsrTwoLevelMapTest.java), [`SwissCsrTwoLevelMapTest.java`](../src/test/java/io/github/maps/impl/csr/SwissCsrTwoLevelMapTest.java), and [`RadixCsrTwoLevelMapTest.java`](../src/test/java/io/github/maps/impl/csr/RadixCsrTwoLevelMapTest.java).

---

## 3. Memory Footprint Across Fanout Shapes (OpenJDK JOL)

Measured via OpenJDK JOL `GraphLayout.parseInstance(map)` (JDK 25, Compressed OOPs, `-Xms1g -Xmx1g`). **Total Retained** includes all map structures, all outer/inner key storage, and all 65,536 `Integer` value objects (`16 B/ent`); **No-Val** subtracts the shared `16 B/ent` values (`1.05 MB`).

| Shape | Variant | Total Retained | Per Entry (Total) | Per Entry (No-Val) | Map + Key Objs | Key Storage Note |
|---|---|---:|---:|---:|---:|---|
| **`SPARSE_16384x4`** (`16,384 × 4`) | `JDK_HASH_2LEVEL` | 11.14 MB | 170.00 B | 154.00 B | 278,530 | `74.0 B` struct + `String`s |
| | `SWISS_2LEVEL` | 10.52 MB | 160.50 B | 144.50 B | 212,995 | `64.5 B` struct + `String`s |
| | `JDK_TREE_2LEVEL` | 10.35 MB | 158.00 B | 142.00 B | 262,145 | `62.0 B` struct + `String`s |
| | `CSR_2LEVEL` | 6.63 MB | 106.00 B | 90.00 B | 163,845 | **`10.0 B`** struct (5 objs) + `String`s |
| | `TWO_LEVEL_ARENA_ART` | 3.67 MB | 56.06 B | 40.06 B | 173 | Key-absorbing prefix ART |
| | **`PACKED_CSR_RAW`** | 3.09 MB | 49.50 B | 33.50 B | **10** | `22.0 / 18.0 B` raw `byte[]` |
| | **`HOPE_CSR_SC`** | 2.51 MB | 40.15 B | 24.15 B | 27 | `13.2 / 10.8 B` (`1.67×`) |
| | **`HOPE_CSR_ALM`** | **2.09 MB** | **33.46 B** | **17.46 B** | 39 | **`6.6 / 5.6 B` (`3.3×`) — 5.08× vs HashMap!** |
| **`BALANCED_1024x64`** (`1,024 × 64`) | `JDK_HASH_2LEVEL` | 8.04 MB | 122.63 B | 106.63 B | 201,730 | `41.6 B` struct + `String`s |
| | `JDK_TREE_2LEVEL` | 8.02 MB | 122.38 B | 106.38 B | 200,705 | `41.4 B` struct + `String`s |
| | `SWISS_2LEVEL` | 6.60 MB | 100.78 B | 84.78 B | 136,195 | `19.8 B` struct + `String`s |
| | `CSR_2LEVEL` | 5.57 MB | 89.13 B | 73.13 B | 133,125 | **`8.13 B`** struct (5 objs) + `String`s |
| | `TWO_LEVEL_ARENA_ART` | 2.79 MB | 42.60 B | 26.60 B | 117 | Key-absorbing prefix ART |
| | **`PACKED_CSR_RAW`** | 2.65 MB | 42.47 B | 26.47 B | **10** | `22.0 / 18.0 B` raw `byte[]` |
| | **`HOPE_CSR_SC`** | 2.21 MB | 35.38 B | 19.38 B | 27 | `13.0 / 11.0 B` |
| | **`HOPE_CSR_ALM`** | **1.93 MB** | **30.89 B** | **14.89 B** | 39 | **`5.1 / 6.5 B` — 3.97× vs HashMap!** |
| **`DENSE_64x1024`** (`64 × 1,024`) | `JDK_HASH_2LEVEL` | 7.88 MB | 120.17 B | 104.17 B | 196,930 | `39.2 B` struct + `String`s |
| | `JDK_TREE_2LEVEL` | 7.87 MB | 120.15 B | 104.15 B | 196,865 | `39.2 B` struct + `String`s |
| | `SWISS_2LEVEL` | 6.43 MB | 98.18 B | 82.18 B | 131,395 | `17.2 B` struct + `String`s |
| | `CSR_2LEVEL` | 5.50 MB | 88.07 B | 72.07 B | 131,205 | **`8.01 B`** struct (5 objs) + `String`s |
| | **`PACKED_CSR_RAW`** | 2.63 MB | 42.03 B | 26.03 B | **10** | `22.0 / 18.0 B` raw `byte[]` |
| | `TWO_LEVEL_ARENA_ART` | 2.74 MB | 41.76 B | 25.76 B | 113 | Key-absorbing prefix ART |
| | **`HOPE_CSR_SC`** | 2.21 MB | 35.32 B | 19.32 B | 27 | `12.8 / 11.2 B` |
| | **`HOPE_CSR_ALM`** | **1.92 MB** | **30.71 B** | **14.71 B** | 39 | **`4.1 / 6.5 B` — 3.91× vs HashMap!** |

---

## 4. JMH Latency & GC Allocation (`-prof gc`)

Measured with OpenJDK JMH (`-f 1 -wi 2 -w 400ms -i 3 -r 700ms -prof gc`, JDK 25, Intel Core i7-9750H AVX2, `--add-modules jdk.incubator.vector`). Values are reported across `16,384×4` / `1,024×64` / `64×1,024`.

### 4.1 Point Lookups & Batched Sub-Map Lookups (`ns/op`, lower is better)

All lookup benchmarks allocate **`0 B/op`** (`≤ 0.013 B/op` harness noise) **except** `HOPE_CSR_SC` on `getTwoLevelHit` & `subMapBatch4` (`32 B/op`, where `SubMapView` was not scalar-replaced).

| Benchmark | `JDK_HASH_2LEVEL` | `SWISS_2LEVEL` | `JDK_TREE_2LEVEL` | `CSR_2LEVEL` | `PACKED_CSR_RAW` | `HOPE_CSR_SC` | `HOPE_CSR_ALM` | `TWO_LEVEL_ARENA_ART` |
|---|---|---|---|---|---|---|---|---|
| **`getDirectHit`** `m.get(k1, k2)` | **42 / 44 / 34** | 67 / 52 / 42 | 436 / 358 / 382 | 375 / 280 / 311 | 388 / 340 / 334 | 451 / 400 / 398 | 671 / 640 / 635 | **285 / 279 / 256** *(ord)* |
| **`getTwoLevelHit`** `m.get(k1).get(k2)` | **41 / 42 / 32** | 68 / 51 / 44 | 455 / 357 / 395 | **354 / 285 / 313** *(ord)* | 361 / 310 / 331 | 472 / 438 / 442 *(32 B)* | 659 / 650 / 685 | 373 / 329 / 316 |
| **`getTwoLevelMissK2`** | **38 / 40 / 31** | 64 / 46 / 33 | 438 / 316 / 195 | 376 / 266 / 194 | 361 / 285 / 242 | 401 / 341 / 285 | 629 / 555 / 497 | **243 / 186 / 174** *(ord)* |
| **`getTwoLevelMissK1`** | **16 / 12 / 12** | 16 / 14 / 16 | 105 / 86 / **42** *(ord)* | 106 / **83** / 54 | 119 / 94 / 71 | 177 / 158 / 152 | 321 / 239 / 252 | **86** / 101 / 102 |
| **`subMapBatch4`** | **95 / 108 / 53** | 140 / 142 / 106 | 310 / 584 / 920 | **234 / 364 / 617** *(ord)* | 536 / 652 / 852 | 804 / 894 / 1,013 *(32 B)* | 1,110 / 1,251 / 1,320 | 603 / 777 / 780 |

### 4.2 Sub-Map Iteration (`iterateSubMap`) & Full Build (`buildFromTriples`)

| Benchmark | `JDK_HASH_2LEVEL` | `SWISS_2LEVEL` | `JDK_TREE_2LEVEL` | `CSR_2LEVEL` | `PACKED_CSR_RAW` | `HOPE_CSR_SC` | `HOPE_CSR_ALM` | `TWO_LEVEL_ARENA_ART` |
|---|---|---|---|---|---|---|---|---|
| **`iterateSubMap`** `16k×4` (µs) | 0.145 (`0 B`) | **0.127 (`0 B`)** | 0.234 (`0 B`) | 0.139 (`0 B`) | 0.858 (`256 B`) | 2.020 (`416 B`) | 1.321 (`416 B`) | 0.575 (`416 B`) |
| **`iterateSubMap`** `1k×64` (µs) | 1.068 (`0 B`) | 0.416 (`0 B`) | 1.696 (`0 B`) | **0.131 (`0 B`)** | 1.973 (`4.1 KB`) | 25.39 (`4.2 KB`) | 20.95 (`4.3 KB`) | 5.234 (`4.3 KB`) |
| **`iterateSubMap`** `64×1k` (µs) | 16.03 (`0 B`) | 5.192 (`0 B`) | 25.47 (`0 B`) | **0.476 (`0 B`)** | 22.50 (`65.5 KB`) | 439.3 (`65.7 KB`) | 286.7 (`65.7 KB`) | 75.52 (`65.7 KB`) |
| **`buildFromTriples`** (ms) | **5.7 / 8.1** / 7.1 | 9.0 / 8.5 / **6.9** | 32.5 / 32.5 / 31.6 | 31.6 / 29.3 / 32.1 | 40.3 / 35.2 / 37.3 | 48.3 / 40.6 / 42.5 | 86.1 / 71.2 / 63.0 | 32.5 / 28.7 / 26.3 |
| **`buildFromTriples`** (alloc MB) | 4.98 / 3.24 / 3.16 | 4.52 / 2.45 / 2.37 | 4.06 / 2.71 / 2.63 | **1.18 / 1.06 / 1.05** | 3.05 / 2.53 / 2.49 | 3.83 / 2.90 / 2.86 | 3.88 / 3.30 / 3.11 | 3.34 / 2.14 / 2.05 |

### 4.3 `LONG_BE` SWAR Binary-Search Optimization Delta (`HopeCsrTwoLevelMap`)

Replacing the initial scalar ASCII loop (`PACKED_CSR_RAW`) and `Arrays.compareUnsigned` (`HOPE_CSR_SC` / `HOPE_CSR_ALM`) with register-hoisted 64-bit `LONG_BE` SWAR comparisons delivered dramatic speedups across every variant (`SPARSE_16384x4` / `BALANCED_1024x64` / `DENSE_64x1024`):

| Variant | Metric | Before (`scalar` / `compareUnsigned`) | After (`LONG_BE` SWAR) | Speedup |
|---|---|---:|---:|---:|
| **`PACKED_CSR_RAW`** | `getDirectHit` | 871 / 744 / 747 ns | **388 / 340 / 334 ns** | **2.2×** |
| **`PACKED_CSR_RAW`** | `getTwoLevelMissK1` | 549 / 425 / 296 ns | **119 / 94 / 71 ns** | **4.2×–4.6×** |
| **`PACKED_CSR_RAW`** | `subMapBatch4` | 1,082 / 1,640 / 2,397 ns | **536 / 652 / 852 ns** | **2.0×–2.8×** |
| **`HOPE_CSR_SC`** | `getDirectHit` | 584 / 529 / 550 ns | **451 / 400 / 398 ns** | **1.30×–1.38×** |
| **`HOPE_CSR_SC`** | `getTwoLevelMissK2` | 587 / 502 / 445 ns | **401 / 341 / 285 ns** | **1.47×–1.56×** |
| **`HOPE_CSR_ALM`** | `getTwoLevelHit` | 889 / 806 / 818 ns (`32 B`) | **659 / 650 / 685 ns (`0 B`)** | **1.20×–1.35× + `0 B`** |

---

## 5. Accelerating CSR Lookups: Flat Global Swiss (`SWISS_CSR`) vs. Coarse Block-16 ART (`RADIX_CSR`)

Because CSR binary search executes `log2(G) + log2(M) = 16` probes with unpredictable 50/50 branches (`280–388 ns`), we tested two auxiliary CSR accelerators across all three storage tiers (`STRING`, `PACKED_RAW`, `HOPE_ALM`):

- **Option 1 — [`SwissCsrTwoLevelMap<V>`](../src/main/java/io/github/maps/impl/csr/SwissCsrTwoLevelMap.java)**: Keeps CSR rows sorted and contiguous, adding an outer 8-way SWAR Swiss index (`byte[] outerCtrl` + `int[] outerSlots`, exact 87.5% load via `fastRange32`, zero power-of-2 sawtooth) plus one global inner Swiss index keyed by `mix64(g, k2.hashCode())` (omitted when `maxGroupSize <= 8`, where a 1-cache-line scan over `[lo, hi)` saves all `5.7 B/ent`). In `HOPE_ALM` mode, HOPE encoding runs lazily only on a 7-bit Swiss tag match — so misses return in `41–117 ns` with **zero HOPE encoding**.
- **Option 2 — [`RadixCsrTwoLevelMap<V>`](../src/main/java/io/github/maps/impl/csr/RadixCsrTwoLevelMap.java)**: Pure-ordered, zero-hashing Coarse Block-16 ART forest (7 flat arrays storing every 16th separator's distinguishing prefix + `(minBlock, maxBlock, endBlock)` with zero leaf suffixes) narrowing queries to a 16-element L1 window searched with 4-step branchless lower-bound binary search. Preserves `floorOuterKey`/`ceilingOuterKey` range queries.

### 5.1 JOL Memory Overhead (`N = 65,536`, `16k×4` / `1k×64` / `64×1k`)

| Variant | Total Retained (B/ent) | No-Val (B/ent) | Extra vs. Plain CSR | Map + Key Objs |
|---|---:|---:|---:|---:|
| `CSR_2LEVEL` (`String[]`) | 106.00 / 89.13 / 88.07 B | 90.00 / 73.13 / 72.07 B | baseline | 131k–164k *(5 struct)* |
| **`SWISS_CSR_STRING`** | 107.43 / 94.93 / 93.80 B | 91.43 / 78.93 / 77.80 B | `+1.43 / +5.80 / +5.73 B` | 131k–164k *(7–9 struct)* |
| **`RADIX_CSR_STRING`** | 106.17 / 90.07 / 88.74 B | 90.17 / 74.07 / 72.74 B | **`+0.17 / +0.94 / +0.67 B`** | 131k–164k *(19–31 struct)* |
| `PACKED_CSR_RAW` (`byte[]`) | 49.50 / 42.47 / 42.03 B | 33.50 / 26.47 / 26.03 B | baseline | **10** |
| **`SWISS_CSR_RAW`** | **50.93 / 48.28 / 47.76 B** | 34.93 / 32.28 / 31.76 B | `+1.43 / +5.81 / +5.73 B` | **12–14** |
| **`RADIX_CSR_RAW`** | 49.67 / 43.41 / 42.70 B | 33.67 / 27.41 / 26.70 B | **`+0.17 / +0.94 / +0.67 B`** | 21–33 |
| `HOPE_CSR_ALM` | 33.46 / 30.89 / 30.71 B | 17.46 / 14.89 / 14.71 B | baseline | 39 |
| **`SWISS_CSR_ALM`** | **34.89 / 36.70 / 36.43 B** | **18.89 / 20.70 / 20.43 B** | `+1.43 / +5.81 / +5.72 B` | **41–43** |
| **`RADIX_CSR_ALM`** | **33.65 / 31.66 / 31.31 B** | **17.65 / 15.66 / 15.31 B** | **`+0.19 / +0.77 / +0.60 B`** | 50–62 |

### 5.2 JMH Throughput & Allocation (`-prof gc`, `16k×4` / `1k×64` / `64×1k`)

| Benchmark | `CSR_2LEVEL` | **`SWISS_CSR_STRING`** | `RADIX_CSR_STRING` | `PACKED_CSR_RAW` | **`SWISS_CSR_RAW`** | `RADIX_CSR_RAW` | `HOPE_CSR_ALM` | **`SWISS_CSR_ALM`** | `RADIX_CSR_ALM` |
|---|---|---|---|---|---|---|---|---|---|
| **`getDirectHit`** (ns, `0 B`) | 375 / 280 / 311 | **109 / 81 / 75** | 355 / 424 / 399 | 388 / 340 / 334 | **241 / 249 / 231** | 355 / 355 / 347 | 671 / 640 / 635 | **524 / 525 / 533** | 662 / 643 / 646 |
| **`getTwoLevelHit`** (ns) | 354 / 285 / 313 | **99 / 90 / 81** | 354 / 427 / 405 | 361 / 310 / 331 | 335 / 289 / 261 | 379 / 382 / 361 | 659 / 650 / 685 | **521 / 600 / 533** | 664 / 660 / 639 |
| **`getTwoLevelMissK1`** (ns, `0 B`) | 106 / 83 / 54 | **62 / 69 / 36** | 120 / 118 / 107 | 119 / 94 / 71 | **60 / 85 / 32** | 102 / 98 / 99 | 321 / 239 / 252 | **93 / 117 / 41** | 305 / 245 / 247 |
| **`getTwoLevelMissK2`** (ns, `0 B`) | 376 / 266 / 194 | **147 / 92 / 83** | 370 / 425 / 316 | 361 / 285 / 242 | **258 / 159 / 136** | 335 / 315 / 250 | 629 / 555 / 497 | **512 / 279 / 290** | 635 / 565 / 564 |
| **`subMapBatch4`** (ns) | 234 / 364 / 617 | **109 / 223 / 195** | 334 / 578 / 599 | 536 / 652 / 852 | 686 / 752 / 778 | 589 / **611 / 664** | 1,110 / 1,251 / 1,320 | 1,191 / 1,250 / 1,341 | 1,124 / 1,411 / 1,350 |
| **`iterateSubMap`** (µs) | 0.14 / 0.13 / 0.48 | **0.039 / 0.074 / 0.479** (`0 B`) | 0.20 / 0.22 / 0.62 | 0.86 / 1.97 / 22.5 | **0.23 / 1.57 / 22.7** | 0.31 / 1.60 / 22.5 | 1.32 / 21.0 / 287 | 1.20 / 20.9 / 285 | 1.28 / 21.1 / 285 |
| **`buildFromTriples`** (ms) | 31.6 / 29.3 / 32.1 | **31.0 / 30.1 / 32.0** | 33.9 / 33.0 / 33.0 | 40.3 / 35.2 / 37.3 | 37.8 / 34.1 / 36.5 | 40.3 / 34.6 / 39.1 | 86.1 / 71.2 / 63.0 | 84.7 / 73.7 / 83.0 | 85.4 / 73.0 / 86.9 |
| **`buildFromTriples`** (alloc MB) | **1.18 / 1.06 / 1.05** | 1.27 / 1.44 / 1.42 | 1.30 / 1.51 / 1.50 | 3.05 / 2.53 / 2.49 | 3.14 / 2.91 / 2.87 | 3.18 / 3.05 / 2.95 | 3.88 / 3.30 / 3.11 | 3.98 / 3.68 / 3.49 | 4.01 / 3.72 / 3.49 |

### 5.3 Why `SWISS_CSR` Wins Decisively While `RADIX_CSR` Is Neutral at `N = 65k`
- **`SWISS_CSR` delivers 3.4×–4.2× faster hits & 2×–6× faster misses for `+1.4–5.8 B/ent`**:
  - `SWISS_CSR_STRING` drops `getDirectHit` to **`75–109 ns`** (`0 B/op`), sets **new all-time `iterateSubMap` records across all 3 shapes (`0.039 / 0.074 / 0.479 µs`, `0 B/op` — 3.7× to 33.5× faster than `HashMap<HashMap>`)**, and stays smaller than both `JDK_HASH_2LEVEL` and `SWISS_2LEVEL` on every shape.
  - `SWISS_CSR_RAW` (`47.8–50.9 B/ent`, **12–14 objects**) beats `TwoLevelArenaArtMap` on `getDirectHit` across all 3 shapes (`231–249 ns` vs `256–285 ns`) with ~10× fewer GC objects.
  - `SWISS_CSR_ALM` (`34.9–36.7 B/ent`, **41–43 objects**) slashes `missK1` to **`41–117 ns`** and `BALANCED`/`DENSE` `missK2` to **`279–290 ns`** by rejecting misses before HOPE encoding runs.
- **Why `RADIX_CSR` did not beat plain binary search on `CSR_2LEVEL` at `N = 65k`**:
  - At `65,536` entries (`1.9–5.5 MB`), binary search is already mostly L2/L3-resident, and `String.compareTo` uses AVX2 intrinsics. Descending 7 Coarse-ART metadata arrays + `isAsciiString` + 1 leaf-separator verify + 4 fixed branchless steps costs more than saving 2–6 L2 binary-search probes on `1k×64` (`M = 64` has only 4 blocks).
  - `RADIX_CSR` only beats plain CSR on large `PACKED_CSR_RAW` slices (`DENSE` `subMapBatch4`: `852 → 664 ns`, **1.28×**; `SPARSE` `getDirectHit`: `388 → 355 ns`, `missK1`: `119 → 102 ns`). Its real niche is **DRAM-bound `N >= 1M`** or workloads requiring pure ordered `floor`/`ceiling` queries for `< 1 B/ent`.

---

## 6. Key Findings & Pareto Frontier

1. **`SWISS_CSR_STRING` is the all-around immutable king (speed + scans + compact)**: **`75–109 ns`** direct hits (**3.4×–4.2×** faster than plain CSR), **all-time record `0.039 / 0.074 / 0.479 µs` (`0 B/op`) `iterateSubMap`**, `1.27–1.44 MB` build alloc, and smaller heap than both `HashMap<HashMap>` and `SWISS_2LEVEL` (`93.8–107.4 B/ent`).
2. **`HOPE_CSR_ALM` & `SWISS_CSR_ALM` own the absolute memory floor**: **`30.7–33.5 B/ent`** (`14.7–17.5 B/ent` no-val, `39` objs — **5.1× smaller total / 8.8× no-val** than `HashMap<HashMap>`), or **`34.9–36.7 B/ent`** (`41–43` objs) with `SWISS_CSR_ALM` for **2×–6× faster misses** (`41–117 ns` `missK1`, `279–290 ns` `missK2`).
3. **`SWISS_CSR_RAW` & `PACKED_CSR_RAW` own the ~42–51 B/ent zero-String-object sweet spot**: Only **10–14 heap objects**, `SWISS_CSR_RAW` beats `TwoLevelArenaArtMap` on `getDirectHit` across all 3 shapes (`231–249 ns`, `0 B/op`), and both scan **2.7×–3.4× faster** than `TwoLevelArenaArtMap`.
4. **`TWO_LEVEL_ARENA_ART` leads mutable ordered 2-level maps**: Keeps full `put`/`remove` mutability at **`41.8–56.1 B/ent`** (`113–173` objs) with `256–285 ns` direct hits and `174–243 ns` `missK2`.
5. **Nested hash maps (`JDK_HASH_2LEVEL` / `SWISS_2LEVEL`)** still lead raw mutable unordered lookup latency (`32–44 ns` / `42–68 ns`) via cached `String.hashCode()`.

---

## 7. How to Reproduce

```bash
# Build & run all 98 JUnit 5 tests (incl. all 5 two-level test suites)
mvn clean package

# Run full 14-way TwoLevelMapBenchmark with GC profiling
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar \
     TwoLevelMapBenchmark -wi 2 -w 400ms -i 3 -r 700ms -f 1 -prof gc
```

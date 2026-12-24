# Cutting-Edge `java.util.Map` Implementations & Experiments

This document records the design, Lean 4 formal verification, Java 25 optimization iterations, OpenJDK JOL structural memory measurements, and JMH (`-prof gc`) benchmark results for all thirteen `java.util.Map` variants implemented in this repository.

---

## 1. Environment & Methodology

- **Platform**: Linux x86-64 (Intel i7-9750H; AVX2, BMI1, BMI2; no AVX-512)
- **JVM**: OpenJDK 25.0.5.1 (64-bit Server VM, compressed OOPs & compressed class pointers, 8-byte alignment, `-Xms1g -Xmx1g`)
- **Build & Test**: Maven 3.9.12, JUnit 5 (**110 contract + variant fuzz/property tests**, with `--add-modules jdk.incubator.vector` enabled for optional Vector SwissTable and Arena-ART `ByteVector` `Node16` experiments)
- **Formal Verification**: Lean `v4.36.0` (`elan`) — all six formal models (`formal/art/`, `formal/artwormhole/`, `formal/hope/`, `formal/hot/`, `formal/wormhole/`, `formal/openaddr/`) build with **0 errors, 0 warnings, 0 `sorry`s**, and depend **only on standard Lean axioms** (`[propext, Classical.choice, Quot.sound]`)
- **Benchmarks**:
  - **JOL (`io.github.maps.jol.JolMemoryAnalyzer`)**: Structural overhead excluding shared key & value instances (`Ovh(B/ent)` and overhead object count).
  - **JMH (`-prof gc`)**: Average latency (`avgt`, `ns/op` or `us/op`) and normalized GC allocation (`gc.alloc.rate.norm`, `B/op`) across `INTEGER` and `STRING` keys at `size = 1,024` and `65,536`.

### Workflow Used for Every Cutting-Edge Variant

1. **Formal Model (Lean 4)**: Prove core data-structure invariants, bit-level encodings, lookup/insert/delete soundness, and optimization lemmas.
2. **Optimize Formal Model**: Prove algebraic/bit-level rewrites (e.g., SWAR lane isolation, inline 16-byte big-endian prefix packing, odd-stride bijections, Lemire range reduction, active-level cutoffs) before touching Java.
3. **Implement & Optimize in Java 25**: Translate verified structures into zero-allocation hot paths (`VarHandle` little-endian 64-bit SWAR loads, monomorphic fast paths, flat layouts).
4. **Verify & Measure**: Run contract/fuzz tests, JOL structural footprint analysis, and JMH `-prof gc`.

---

## 2. Master 13-Way Summary (Best Production Configuration)

### 2.1 Structural Memory Footprint (JOL, `size = 65,536`, excluding keys & values)

| Variant | Ordering | Overhead (`INT`) | Overhead (`STR`) | Overhead Objects (`INT`/`STR`) | Key Trait |
|---|---:|---:|---:|---:|---|
| **`CUCKOO_HASH_MAP`** *(Reordering)* | Unordered | **10.00 B/ent** | **10.00 B/ent** | **3 / 3** | **Tightest memory at every `N`; 2.1×–4.2× faster than Elastic/Funnel at 90% load; fastest high-load misses** |
| **`FUNNEL_HASH_MAP`** *(No-Reorder)* | Unordered | 10.01 B/ent | 10.01 B/ent | 5 / 5 | Fastest 90%-dense presized 65k build (`4.75 ms`), strict No-Reordering |
| **`ELASTIC_HASH_MAP`** *(No-Reorder)* | Unordered | 10.13 B/ent | 10.13 B/ent | 7 / 7 | Tombstone-free ~90%-dense No-Reordering open addressing |
| **`ART_WORMHOLE_MAP`** *(Anchor ART + Arena)* | Ordered | **10.11 B/ent** | **10.32 B/ent** | 1,390 / 1,437 | **All-time tightest ordered memory across all 5 key types (`10.1–12.0 B/ent`), lowest dynamic-build alloc (`1.03 MB`), 1.1×–2.6× faster than hash Wormhole, `42.7 µs` scans** |
| **`ARENA_WORMHOLE_MAP`** *(byte[][] slabs)* | Ordered | 10.63 B/ent | 11.87 B/ent | **66 / 71** | Fewest GC-traced objects among ordered maps (**66–79 objs**, ~110× fewer than `WORMHOLE_MAP`), `45 µs` scans |
| **`WORMHOLE_MAP`** *(linear `MetaTrieHT`)* | Ordered | 13.03 B/ent | 14.65 B/ent | 6,785 / 7,803 | Fastest iteration (`40.6 µs`), ordered |
| **`HOT_MAP`** | Ordered | 13.20 B/ent | 14.94 B/ent | 8,828 / 9,014 | Ordered radix/trie, compact nodes, fast URL prefix compression |
| `JDK_IMMUTABLE_MAP` | Unordered | 16.00 B/ent | 16.00 B/ent | 2 / 2 | Immutable JDK baseline (`MapN`, 50% load) |
| **`SWISS_HASH_MAP`** | Unordered | 18.00 B/ent *(10.29 B @ 87.5%)* | 18.00 B/ent *(10.29 B @ 87.5%)* | **3 / 3** | **Fastest `1k`/`65k`/`512k` lookups & 50%-load `1M` misses, beats `HashMap`!** |
| **`ARENA_ART_MAP`** | Ordered | **20.00 B/ent** | **19.65 B/ent** | **72 / 76** | **Fastest ordered `INT`/`STR` hit/`UUID` reads & builds (`54.6 / 121.8 / 107.0 ns`, `0 B/op` churn), `ByteVector` `Node16` + `byte[][]` slabs** |
| `JDK_HASH_MAP` | Unordered | 40.00 B/ent | 40.00 B/ent | 65,538 / 65,538 | Mutable JDK unordered baseline |
| `JDK_TREE_MAP` *(ord)* | Ordered | 40.00 B/ent | 40.00 B/ent | 65,537 / 65,537 | Mutable JDK ordered baseline (Red-Black Tree) |
| **`ART_MAP`** | Ordered | 41.26 B/ent | 46.28 B/ent | 83,717 / 92,948 | **Fastest ordered `STR`/`URL` reads (`126.5 / 194.6 ns`) via single-jump optimistic `prefix8`** |

> **Cuckoo**, **Funnel**, and **Elastic** all beat `JDK_IMMUTABLE_MAP` by **37%** and `JDK_HASH_MAP` by **4.0×** in structural memory at every size (`10.00–10.13 B/ent`, zero power-of-2 sawtooth) while remaining fully mutable with `0 B/op` point mutations. **SwissTable** hits **10.29 B/ent** at its 87.5% peak (`N = 57,344`) and **18.00 B/ent** right after power-of-2 doubling (`N = 65,536`) using only **3 heap objects**. Both ordered variants (**Wormhole**, **HOT**) stay below `JDK_IMMUTABLE_MAP`'s 16 B/entry budget and **3.0× smaller** than `JDK_TREE_MAP`.

---

### 2.2 Point Lookups & Iteration (JMH, `0 B/op` on all reads)

| Variant | `getHit` `INT` 1k | `getHit` `INT` 65k | `getHit` `STR` 1k | `getHit` `STR` 65k | `getMiss` `INT` 65k | `getMiss` `STR` 65k | `iterateForEach` 65k (`INT`/`STR`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`SWISS_HASH_MAP`** | **9.4 ns** | **20.5 ns** | **12.9 ns** | **26.9 ns** | **14.6 ns** | **19.7 ns** | 243.8 / 247.2 µs |
| **`CUCKOO_HASH_MAP`** | 10.5 ns | 23.8 ns | 15.2 ns | 33.1 ns | 18.2 ns | 31.1 ns | 133.3 / 135.2 µs |
| `JDK_HASH_MAP` | 11.6 ns | 28.9 ns | 14.5 ns | 34.4 ns | 25.9 ns | 31.3 ns | 939.6 / 919.1 µs |
| `JDK_IMMUTABLE_MAP` | 17.4 ns | 32.3 ns | 26.5 ns | 42.0 ns | 42.0 ns | 86.9 ns | 670.3 / 662.7 µs |
| **`ELASTIC_HASH_MAP`** | 32.3 ns | 49.7 ns | 51.9 ns | 71.8 ns | 68.9 ns | 101.6 ns | 81.5 / 83.1 µs |
| **`FUNNEL_HASH_MAP`** | 47.1 ns | 69.8 ns | 56.4 ns | 87.1 ns | 76.0 ns | 100.8 ns | 83.8 / 83.5 µs |
| **`ARENA_ART_MAP`** *(ordered)* | 26.5 ns | **54.6 ns** | 67.4 ns | **121.8 ns** | **44.3 ns** | 20.8 ns | 1,125.3 / 1,026.2 µs |
| **`ART_MAP`** *(ordered)* | **26.1 ns** | 61.2 ns | **62.0 ns** | 126.5 ns | 47.1 ns | **17.6 ns** | 1,068.8 / 893.6 µs |
| **`ART_WORMHOLE_MAP`** *(ordered)* | 72.1 ns | 91.3 ns | 97.6 ns | 194.1 ns | 85.1 ns | 81.5 ns | **42.7 / 43.3 µs** |
| **`WORMHOLE_MAP`** *(ordered)* | 75.2 ns | 151.8 ns | 131.4 ns | 219.3 ns | 134.3 ns | 118.4 ns | **40.6 / 41.8 µs** |
| **`HOT_MAP`** *(ordered)* | 56.0 ns | 153.8 ns | 92.1 ns | 214.2 ns | 159.3 ns | 275.6 ns | 152.3 / 151.5 µs |
| **`ARENA_WORMHOLE_MAP`** *(ordered)* | 96.5 ns | 163.1 ns | 154.7 ns | 270.3 ns | 143.3 ns | 132.8 ns | **45.3 / 44.7 µs** |
| `JDK_TREE_MAP` *(ordered)* | 86.6 ns | 315.9 ns | 174.2 ns | 491.7 ns | 363.8 ns | 141.6 ns | 1,482.8 / 1,492.7 µs |

### 2.3 Mutations & Construction (`size = 1,024` / `65,536`)

| Variant | `putUpdate` `INT` 1k | `putUpdate` `STR` 1k | `removeAndReinsert` `INT` 1k | `removeAndReinsert` `STR` 1k | `buildPresized` `INT` 1k | `buildPresized` `STR` 1k | `buildDynamic` `INT` 1k |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`SWISS_HASH_MAP`** | 15.6 ns | 18.5 ns | **32.5 ns** *(0 B)* | 53.7 ns *(0 B)* | **24.4 µs** | **26.8 µs** | **60.2 µs** |
| **`CUCKOO_HASH_MAP`** | 20.0 ns | 25.8 ns | 36.4 ns *(0 B)* | 55.5 ns *(0 B)* | 28.8 µs | 29.6 µs | 83.4 µs |
| `JDK_HASH_MAP` | **13.7 ns** | **15.0 ns** | 36.7 ns *(32 B)* | **38.7 ns** *(32 B)* | **15.8 µs** | **17.3 µs** | **31.3 µs** |
| `JDK_IMMUTABLE_MAP` | — | — | — | — | 53.1 µs | 53.6 µs | 49.7 µs |
| **`ELASTIC_HASH_MAP`** | 34.5 ns | 51.4 ns | 107.4 ns *(0 B)* | 156.3 ns *(0 B)* | 63.4 µs | 72.8 µs | 153.8 µs |
| **`FUNNEL_HASH_MAP`** | 47.5 ns | 62.5 ns | 119.2 ns *(0 B)* | 141.8 ns *(0 B)* | 39.9 µs | 43.7 µs | 135.7 µs |
| **`ARENA_ART_MAP`** *(ordered)* | 44.6 ns | 104.8 ns | 152.0 ns *(0 B)* | 310.2 ns *(0 B)* | 81.8 µs | 168.5 µs | 84.4 µs |
| **`ART_MAP`** *(ordered)* | **41.7 ns** | **100.0 ns** | **148.9 ns** *(29 B)* | **271.5 ns** *(37 B)* | **60.3 µs** | **138.7 µs** | **62.7 µs** |
| **`ART_WORMHOLE_MAP`** *(ordered)* | 71.8 ns | 126.2 ns | 398.2 ns *(0 B)* | 646.5 ns *(0 B)* | 83.4 µs | 249.0 µs | 266.1 µs |
| **`WORMHOLE_MAP`** *(ordered)* | 76.0 ns | 134.8 ns | 381.1 ns *(0 B)* | 662.7 ns *(0 B)* | 113.8 µs | 285.7 µs | 256.5 µs |
| **`ARENA_WORMHOLE_MAP`** *(ordered)* | 95.5 ns | 179.0 ns | 482.9 ns *(0 B)* | 805.0 ns *(0 B)* | 102.8 µs | 288.7 µs | 313.4 µs |
| **`HOT_MAP`** *(ordered)* | 62.1 ns | 127.2 ns | 594.3 ns | 747.0 ns | 239.0 µs | 646.0 µs | 393.0 µs |
| `JDK_TREE_MAP` *(ordered)* | 91.2 ns | 162.2 ns | 293.7 ns | 406.8 ns | 124.5 µs | 200.5 µs | 120.1 µs |

---

## 3. Variant-by-Variant Engineering Log

### 3.1 Height Optimized Trie (`HOT_MAP`)

- **Paper**: Binna et al., *HOT: A Height Optimized Trie Index for Main-Memory Database Systems* (SIGMOD 2018).
- **Formal Model**: `formal/hot/` (bit-extraction masks, discriminative-bit sparse partial keys, single-mask & multi-mask node layouts, lookup/insert/delete soundness).
- **Java Implementation**: `src/main/java/io/github/maps/impl/hot/` (`HotMap`, `HotNode`, `HotKeyEncoder`).
- **Key Optimizations Applied**:
  - `Long.compress` (hardware BMI2 `PEXT` on x86-64) for single-mask discriminative-bit extraction.
  - Inline 32-entry sorted partial-key arrays + branchless mask matching, eliminating per-entry `Map.Entry` wrapper allocations.
- **Outcome**: ~2× faster reads than `JDK_TREE_MAP` (`153.8` vs `315.9 ns` `INT` 65k; `214.2` vs `491.7 ns` `STR` 65k), **10× faster iteration** (`152 µs` vs `1,483 µs`), and **13.20 / 14.94 B/ent** memory (within `JDK_IMMUTABLE_MAP`'s 16 B/ent budget), at the cost of ~2× slower structural updates (`removeAndReinsert` `594–747 ns` vs `TreeMap`'s `294–407 ns`).

---

### 3.2 Wormhole (`WORMHOLE_MAP`)

- **Paper**: Wu, Ni, Jiang, *Wormhole: A Fast Ordered Index for In-Memory Data Management* (EuroSys 2019).
- **Formal Model**: `formal/wormhole/` (**20/20 Lake jobs**, 0 `sorry`s, standard axioms only):
  - Explicit-length unsigned byte keys (`Key.lean`), 256-bit child bitmap & 8-way borrow-free SWAR byte-equality (`Bitmap256.lean`), capped longest-prefix binary search & unified sibling-jump routing (`Incremental.lean`: `longestPrefixLenCapped_eq`, `leftmost_prefix_bytes`, `metaTrieInsertGet_matches`, `metaTrieDeleteGet_matches`), and inline 16-byte big-endian prefix packing (`Prefix16.lean`: `testBit_packBE64`, `maskTopBytes64_packBE64`, `prefix16_eq_iff`).
- **Java Implementation**: `src/main/java/io/github/maps/impl/wormhole/` (`WormholeMap`, `WormholeMetaTrie`, `WormholeKeyEncoder`).
- **Architecture (Option B)**:
  - Strictly sorted 64-entry doubly-linked leaves with parallel `byte[] tags` scanned via 2×-unrolled 8-way SWAR (`VarHandle` `LONG_LE`), giving **zero-allocation `forEach` in `40.6 µs`** (3.6× faster than `HOT_MAP`, 16× faster than `JDK_IMMUTABLE_MAP`, 23× faster than `JDK_HASH_MAP`, **36× faster than `JDK_TREE_MAP`**).
  - Compact 80-byte `MetaNode` with **inline 16-byte prefix registers `(p0, p1)`** + **inline 256-bit child bitmap `(bm0..bm3)`** (zero `long[4]` or `byte[]` indirection on prefixes ≤ 16 B).
  - Speculative mean-depth probe (`hintLen`) in `route8` / `route16` cutting binary-search probes from ~4 to ~2.
  - O(L) incremental split/merge updates with shortest distinguishing anchors.
- **Outcome**: Matches/beats `HOT_MAP` on `65k` `INT` reads (`151.8 ns`), beats `HOT_MAP` by **2.3× on `STR` misses** (`118.4` vs `275.6 ns`), runs **`removeAndReinsert` at `0 B/op`** (`381 / 663 ns`), and achieves **13.03 / 14.65 B/ent** structural overhead.

---

### 3.3 Elastic Hashing & Funnel Hashing (`ELASTIC_HASH_MAP`, `FUNNEL_HASH_MAP`)

- **Paper**: Farach-Colton, Krapivin, Kuszmaul, *Optimal Bounds for Open Addressing Without Reordering* (arXiv:2501.02305, Jan 2025 — Section 2 Elastic Hashing & Section 3 Funnel Hashing).
- **Formal Model**: `formal/openaddr/` (**20/20 Lake jobs**, **55 main theorems** across Elastic, Funnel, SwissTable, and Bucketed Cuckoo, 0 `sorry`s, standard axioms only):
  - `Table.lean`: `Slot`, `NoDupKeys`, `PreservesOtherLiveSlots` (strict No-Reordering), disjoint `LevelLayout`.
  - `Phi.lean`: Binary-interleaved injection $\phi(i, j)$ with inverse `decodePhi`, injectivity, and $\phi(i, j) < 16 \cdot i \cdot j^2$.
  - `Elastic.lean`: Non-greedy 3-case batch insertion + lookup/delete soundness and No-Reordering preservation.
  - `Funnel.lean`: Greedy bucketed Funnel Hashing + special overflow array $A_\alpha$ with `greedyPrefix` early-exit-on-`empty` invariant.
  - `Optimized.lean`: Power-of-2 odd-stride bijection (`oddStride_injective`/`surjective`), Lemire division-free range reduction (`fastRange32_lt`), SWAR lane carry-isolation (`swar_no_carry_between_lanes`, `swarEmptyLane_spec`), and active-level cutoff (`elastic_activeLevels_equiv`).
  - `Swiss.lean`: 7-bit H2 + MSB sentinel disjointness (`swiss_h2_disjoint_sentinels`), 15-bit H2 + `memset`-friendly sentinel (`0x8080`/`0xFEFE`) theorems (`swiss16_h2_disjoint_sentinels`, `swiss16_empty_or_deleted_iff_msb`), 1-op `matchEmptyOrDeleted` (`swiss_matchEmptyOrDeleted_spec`), 3-op borrow-free `matchEmpty` (`swiss_matchEmpty_spec`), power-of-2 triangular-probing bijection (`triangular_step_recurrence`, `triangular_injective`), and Abseil smart-deletion soundness (`swiss_smartDelete_preserves_wf`, `swiss_lookup_delete_self/other`).
  - `Cuckoo.lean`: 8-bit H2 disjointness (`cuckoo_h2_disjoint_empty`), alternate-bucket involution (`cuckooOtherBucket_involutive`), strictly ≤ 2-bucket lookup completeness (`cuckoo_lookup_eq_model`), arbitrary-length **Reordering** kick-chain soundness (`cuckoo_kick_sound`), insert/update soundness (`cuckoo_insert_preserves_wf`, `cuckoo_lookup_insert_self/other`), and tombstone-free deletion (`cuckoo_delete_preserves_wf`, `cuckoo_lookup_delete_self/other`).
- **Java Implementation**: `src/main/java/io/github/maps/impl/openaddr/` (`ElasticHashMap`, `FunnelHashMap`).

#### Optimization Breakthroughs (Before → After)

1. **`ElasticHashMap`**:
   - **Problem in scalar baseline**: Unbounded Case 3 probes inflated `maxGroupProbe[lvl]` on tail outliers, turning 65k misses into `826 ns` (`INT`) / `2,384 ns` (`STR`) and 65k dynamic builds into `485–1,318 ms`.
   - **Fixes**:
     - **8-slot SWAR control-byte groups** (`ctrl[]`, 1 aligned 64-bit `VarHandle` load scans 8 slots, filtering 99.6% of `kv[]`/`equals` dereferences).
     - **`MAX_UPPER_GROUP_PROBES = 4`** per-level horizon cap (overflowing rare outliers to the next level so `maxGroupProbe[lvl]` stays ≤ 4).
     - **Tombstone-free deletion**: Because Elastic `findSlot()` never terminates early on `CTRL_EMPTY`, `remove()` clears directly to `CTRL_EMPTY`, decrements `used[lvl]`, and rewinds `batchIdx` — eliminating tombstones, expanding H2 tags to `1..255`, shrinking container header from 72 B → 64 B (0 B padding), and eliminating the `8–12 B/op` amortized rehash during `removeAndReinsert` (**→ `0.001 B/op`**).
   - **Measured Gains (`65,536` entries)**:
     - `getHit`: `108.4 → 49.7 ns` (**2.18×**) `INT` | `264.1 → 71.8 ns` (**3.68×**) `STR`
     - `getMiss`: `826.6 → 68.9 ns` (**12.0×**) `INT` | `2,384.0 → 101.6 ns` (**23.5×**) `STR`
     - `buildFromArraysDynamic`: `485.0 → 15.0 ms` (**32.3×**) `INT` | `1,317.6 → 25.2 ms` (**52.4×**) `STR`
     - `removeAndReinsert`: `146.4 → 107.4 ns` (`INT` 1k, **0 B/op**) | `229.7 → 205.3 ns` (`STR` 65k, **0 B/op**)
     - JOL overhead: **10.13 B/entry** (7 overhead objects).

2. **`FunnelHashMap`**:
   - **Fixes**: Upgraded from `beta = 8` (~18–20 levels) to **`beta = 16` (2×64-bit SWAR in 1 cache line, ≤ 10 levels)** + Lemire `fastRange32` + zero-tombstone fast path in `put()`.
   - **Measured Gains**:
     - `getMiss` (`65k`): `133.8 → 76.0 ns` (**1.76×**) `INT` | `159.4 → 100.8 ns` (**1.58×**) `STR`
     - `buildFromArraysPresized` (`1k`): `51.9 → 39.9 µs` (`INT`) | `51.8 → 43.7 µs` (`STR`) — **19–25% faster than `JDK_IMMUTABLE_MAP`** (`53.1–53.6 µs`) with ~5× less GC allocation (`10.8 KB`)!
     - `removeAndReinsert` (`65k`): `189.1 → 154.2 ns` `INT` | `258.9 → 194.4 ns` `STR` (**0 B/op**).
     - JOL overhead: **10.01 B/entry** (5 overhead objects — smallest in the entire suite).

---

### 3.4 SwissTable (`SWISS_HASH_MAP`)

- **Reference**: Matt Kulukundis, *Designing a Fast, Efficient, Cache-friendly Hash Table, Step by Step* (CppCon 2017 / Google Abseil `absl::flat_hash_map`).
- **Motivation**: Even after unrolling Level 0 and shrinking `mix64` to 1 multiply, `ElasticHashMap` and `FunnelHashMap` remained 1.6×–2.3× behind `JDK_HASH_MAP` on `getHit` at 1k–65k because multi-level layouts pay extra metadata/level dispatch and Lemire `fastRange32`, and at `N = 1M` (`LargeScaleBenchmark`) `FUNNEL_080` still trailed `JDK_HASH_MAP` slightly (`109.3` vs `97.9 ns`). A single-level power-of-2 SwissTable removes all multi-level indirection while preserving compact flat `kv[]` + 1-byte `ctrl[]` cache locality.
- **Formal Model**: `formal/openaddr/OpenAddr/Swiss.lean` (13 main theorems, 0 `sorry`s, standard axioms only).
- **Java Implementation**: `src/main/java/io/github/maps/impl/openaddr/SwissHashMap.java`:
  - **3 heap objects total** (64-byte container + `Object[] kv` + `byte[] ctrl`), default `targetLoadFactor = 0.875` (`7/8`), configurable in `[0.25, 0.90]`.
  - **Bit-split 1-multiply Fibonacci hash**: `g = (int)(h >>> groupShift)` (top bits, zero mask) and `h2 = (byte)(h & 0x7FL)` (low 7 bits, MSB = 0).
  - **C2-inlinable Probe-0 fast path** in `get()`: 1 aligned 64-bit `LONG_LE.get`, borrow-free `matchH2`, 3-op `matchEmpty` early-exit, delegating `step >= 1` triangular probing to `getSlow()`.
  - **Abseil smart deletion**: clears directly to `CTRL_EMPTY` (decrementing `occupiedAndDeleted`) whenever the target group already contains an `EMPTY` slot; falls back to `CTRL_DELETED` only on full groups, and reuses `CTRL_DELETED` slots without consuming `growthLeft`.
- **Outcome**:
  - **Beats `JDK_HASH_MAP` on `getHit` at every scale tested**: `9.4` vs `11.6 ns` (`1k`), `22.8` vs `28.0 ns` (`56k` @ **85.4% load / 10.53 B/ent**), `20.5` vs `28.9 ns` (`65k`), `62.9` vs `87.2 ns` (`512k`), `71.2` vs `99.1 ns` (`900k` @ **85.8% load / 10.49 B/ent**), and `74.3` vs `96.4 ns` (`1M` `INT`).
  - **1.46×–1.89× faster than `JDK_HASH_MAP` on `getMiss`** at 50% load (`7.2` vs `12.5 ns` @ 1k; `14.6` vs `25.9 ns` @ 65k; `42.0` vs `78.3 ns` @ 1M `INT`; `48.1` vs `90.6 ns` @ 1M `STR`) because its 2 MiB `ctrl[]` stays L3-resident while `HashMap`'s 40 MiB node graph spills to DRAM.
  - **Observed high-load miss nuance**: At ~85.5% load (`56k`, `900k`), an 8-slot group is completely full with probability $0.855^8 \approx 28.6\%$, causing `getMiss` to spill into `getSlow()` (`36.2` vs `23.7 ns` @ `56k` `INT`, `86.7` vs `75.6 ns` @ `900k` `INT`).
  - **3.7×–3.9× faster `iterateForEach`** (`243.8` vs `939.6 µs` @ 65k) and **`0 B/op` `removeAndReinsert`** (`68.5` vs `80.4 ns` @ 65k `INT`, 0 GC pauses).

#### Follow-Up Experiment: 16-Slot (`2×64-bit` SWAR) vs. 8-Slot SwissTable

- **Hypothesis**: Matching Abseil's SSE2 `kWidth = 16` via two adjacent 64-bit SWAR words (`w0, w1` in 1 cache line) cuts full-group probability at 85.4%–87.5% load by 3.5× ($0.854^8 = 28.3\% \to 0.854^{16} = 8.0\%$), potentially eliminating the high-load `getMiss` spike.
- **Two iterations tested** (both verified against `SwissConfig ⟨2, 16⟩` in `Swiss.lean` and 42/42 tests):
  1. **16-slot v1 (dual `while (eq0)` / `while (eq1)` loops)**: `get()` compiled to **333 bytes** of bytecode — 8 bytes over HotSpot C2's `FreqInlineSize = 325` limit (blocking C2 inlining) — and created a 50/50 branch misprediction between `eq0` and `eq1` on every hit.
  2. **16-slot v2 (merged 64-bit match mask `m = (eq0 >>> 4) | eq1`, slot `(tz >>> 3) | ((tz & 4) << 1)`)**: shrank `get()` to **279 bytes** (C2-inlined!) with a single `do-while` loop, recovering **2–11 ns** over v1 — yet **8-slot SWAR still won all 24 measured cells (`1k` → `1M`, `INT` & `STR`, hit & miss)**:

| Scale & Load | Key | **8-slot Hit / Miss** | 16-slot v1 Hit / Miss | 16-slot v2 Hit / Miss | `JDK_HASH_MAP` Hit / Miss |
|---|---|---:|---:|---:|---:|
| `1,024` (50.0%) | `INT` | **9.4 / 7.2 ns** | 14.4 / 11.2 ns | 12.5 / 10.4 ns | 11.6 / 12.5 ns |
| `56,000` (85.4%) | `INT` | **22.8 / 36.2 ns** | 31.5 / 40.4 ns | 26.1 / 38.5 ns | 28.0 / **23.7 ns** |
| `65,536` (50.0%) | `INT` | **20.5 / 14.6 ns** | 28.1 / 23.0 ns | 25.6 / 20.0 ns | 28.9 / 25.9 ns |
| `524,288` (50.0%) | `STR` | **69.9 / 38.9 ns** | — | 83.4 / 70.2 ns | 89.3 / 73.5 ns |
| `900,000` (85.8%) | `INT` | **71.2 / 86.7 ns** | — | 76.7 / 100.5 ns | 99.1 / **75.6 ns** |
| `900,000` (85.8%) | `STR` | **82.9 / 123.4 ns** | — | 86.9 / 123.8 ns | 111.8 / **77.9 ns** |
| `1,048,576` (50.0%) | `INT` | **74.3 / 42.0 ns** | — | 80.2 / 58.1 ns | 96.4 / 78.3 ns |
| `1,048,576` (50.0%) | `STR` | **96.3 / 48.1 ns** | — | 99.7 / 75.6 ns | 118.5 / 90.6 ns |

- **Root Cause (Why 8-slot beats 16-slot on JVM without inline value types / SSE2 intrinsics)**:
  1. **Expected H2 false-positive DRAM chases**: At 85.8% load (`900k`), `ctrl[]` is 1 MiB (L3-resident, ~12 ns/probe). 8-slot probes $1 / (1 - 0.858^8) = 1.42$ groups × $8 \times 0.858 = 9.7$ occupied slots ($7.6\%$ 7-bit H2 false positives). 16-slot saves only $0.33$ L3 probes (~4 ns) while increasing occupied slots scanned to $1.09 \times 16 \times 0.858 = 15.0$ (**+55% more H2 false positives = 11.7%**), each triggering a boxed-key DRAM chase (`kv[]` + `Integer`/`String` + `byte[]`). At 50% load (`512k`/`1M`), 16-slot doubles false positives (`3.1%` → `6.25%`), costing `+16` to `+31 ns` on misses!
  2. **2× SWAR ALU work without hardware SSE2**: Unlike C++'s 2-cycle `_mm_cmpeq_epi8` + `_mm_movemask_epi8`, `2×64-bit` SWAR doubles the arithmetic instructions on every lookup.
- **Decision**: **Kept 8-slot SWAR** in `SwissHashMap.java` (preserving the 16-slot `#guard` check in `Swiss.lean` since `SwissConfig` is proved generically for any `groupSize > 0`).

#### Follow-Up Experiment: 64-Byte Cache-Line-Aligned `MemorySegment` + Java Vector API (`ByteVector.SPECIES_128` vs. `ShortVector.SPECIES_256`)

- **Hypothesis**:
  1. Replacing `2×64-bit` SWAR with hardware SIMD (`jdk.incubator.vector`) over a **64-byte cache-line-aligned off-heap `MemorySegment`** (`Arena.ofAuto().allocate(..., 64)`, finalized in JDK 25) eliminates both the `2×` SWAR ALU overhead and cache-line splits (Java heap arrays are only 8-byte aligned).
  2. Upgrading control tags from 7-bit H2 (`byte`, 16 B/group, `ByteVector.SPECIES_128`) to **15-bit H2** (`short`, 32 B = ½ cache line, `ShortVector.SPECIES_256`, `EMPTY = 0x8080`, `DELETED = 0xFEFE`, proved in `Swiss.lean`) slashes 16-slot false positives by **256×** (`11.7% → 0.046%`), eliminating boxed-key DRAM chases on high-load misses for only `+1 B/slot` (`11.43 B/ent` @ 87.5%).
- **Implementations & verification**:
  - `ByteVectorSwissHashMap.java` (`ByteVector.SPECIES_128`, 16×7-bit H2, `get()` = 178 bytes bytecode).
  - `VectorSwissHashMap.java` (`ShortVector.SPECIES_256`, 16×15-bit H2, `get()` = 180 bytes bytecode).
  - Both verified in `OpenAddrMapTest` (43/43 tests pass) and benchmarked via `VectorSwissBenchmark` with `-prof gc` (**`0 B/op` / `≈ 10⁻⁴ B/op`** on every read — **zero vector boxing**).

| Scale & Load | Key | `SWISS_SWAR_8` Hit / Miss | **`SWISS_BYTEVEC_128`** Hit / Miss | **`SWISS_SHORTVEC_256`** Hit / Miss | `JDK_HASH_MAP` *(ref)* Hit / Miss |
|---|---|---:|---:|---:|---:|
| `1,024` (50.0%) | `INT` | **10.2 / 7.6 ns** | 10.5 / 8.7 ns | 12.2 / 9.3 ns | 11.6 / 12.5 ns |
| `1,024` (50.0%) | `STR` | 14.1 / **10.3 ns** | 13.9 / 11.3 ns | **13.2** / 10.6 ns | 14.5 / 14.2 ns |
| `56,000` (85.4%) | `INT` | 25.2 / 37.2 ns | **23.4 / 33.8 ns** | 27.9 / 37.6 ns | 28.0 / 23.7 ns |
| `56,000` (85.4%) | `STR` | 37.4 / 61.7 ns | 34.5 / 54.4 ns | **34.2 / 49.3 ns** | 33.1 / 27.7 ns |
| `65,536` (50.0%) | `INT` | 23.2 / **15.2 ns** | **22.7** / 16.7 ns | 26.5 / 16.5 ns | 28.9 / 25.9 ns |
| `65,536` (50.0%) | `STR` | 35.7 / 24.3 ns | **35.1** / 25.7 ns | 35.1 / **23.7 ns** | 34.4 / 31.3 ns |
| `900,000` (85.8%) | `INT` | 71.6 / 87.2 ns | **68.1** / 76.8 ns | 77.7 / **68.9 ns** | 99.1 / 75.6 ns |
| `900,000` (85.8%) | `STR` | 84.3 / 108.4 ns | **78.3** / 102.3 ns | 79.4 / **81.3 ns** | 111.8 / 77.9 ns |
| `1,048,576` (50.0%) | `INT` | **74.7 / 41.3 ns** | 75.2 / 49.1 ns | 86.3 / 45.8 ns | 96.4 / 78.3 ns |
| `1,048,576` (50.0%) | `STR` | 94.9 / **48.6 ns** | **84.0** / 54.1 ns | 89.2 / 51.9 ns | 118.5 / 90.6 ns |

- **Takeaways (3-way Pareto frontier)**:
  1. **Hardware SIMD + 64-byte alignment flipped the 16-slot outcome**: `SWISS_BYTEVEC_128` beats `SWISS_SWAR_8` on nearly every `getHit` from `56k` to `1M` (**`68.1 ns`** @ `900k INT`, **`78.3 ns`** @ `900k STR`, **`84.0 ns`** @ `1M STR` — **1.41×–1.46× faster than `JDK_HASH_MAP`** at the exact same `9 B/slot` footprint) and beats 8-slot SWAR on every high-load miss.
  2. **15-bit H2 (`SWISS_SHORTVEC_256`) confirmed the DRAM false-positive thesis**: at `900k` (85.8% load), eliminating 99.6% of boxed-key DRAM false positives drops `getMiss` to **`68.9 ns` `INT`** (**beating `JDK_HASH_MAP`'s `75.6 ns` even at 85.8% load / 11.4 B/ent!**) and **`81.3 ns` `STR`** (`-27.1 ns` / 1.33× faster than `SWISS_SWAR_8`). On `1M` hits it trails `SWISS_BYTEVEC_128` slightly because `ctrl` is 4 MiB vs. 2 MiB in L3.
  3. **Production default vs. SIMD opt-in**: `SWISS_HASH_MAP` (`SWISS_SWAR_8`) stays the default zero-flag standard JDK 25 variant (fastest in L1 at `1k` and on 50%-load `1M` misses), while `ByteVectorSwissHashMap` and `VectorSwissHashMap` are retained in `io.github.maps.impl.openaddr` for `--add-modules jdk.incubator.vector` workloads.

---

### 3.5 Bucketed 2-Choice Cuckoo Hashing (`CUCKOO_HASH_MAP` — Reordering Open Addressing)

- **Reference**: Dietzfelbinger & Weidling (2007); Erlingsson, Manasse & McSherry (2006) — 8-slot Bucketed 2-Choice Cuckoo Hashing (theoretical load threshold ~99.7%).
- **Motivation**: Direct **Reordering** scientific counterpart to No-Reordering `ElasticHashMap`/`FunnelHashMap` (arXiv:2501.02305) and triangular-probing `SwissHashMap`: moving displaced keys on insert guarantees **strictly ≤ 2 bucket probes worst-case** even at 90%–95% load, eliminating both multi-level dispatch and SwissTable's high-load miss tail.
- **Formal Model**: `formal/openaddr/OpenAddr/Cuckoo.lean` (11 main theorems including `cuckoo_kick_sound` and `cuckoo_lookup_eq_model`, 0 `sorry`s, standard axioms only; 90.6%-load `#guard` verified).
- **Java Implementation**: `src/main/java/io/github/maps/impl/openaddr/CuckooHashMap.java`:
  - **Exact non-power-of-2 sizing (`10.00 B/entry` at `56k` and `65k`, only 3 heap objects, 72 B container with 0 B padding)** via Lemire `fastRange32`, default `targetLoadFactor = 0.90` (configurable in `[0.25, 0.95]`).
  - **Full 8-bit H2 tags (`1..255`, `CTRL_EMPTY = 0`) & tombstone-free deletion**: halves H2 false positives vs. SwissTable's 7-bit tags (`1/255` vs. `1/128`) and runs `removeAndReinsert` at `0 B/op`.
  - **C2-inlinable split hot path**: initial single-method `get()` compiled to `386 B` (over `FreqInlineSize = 325`); splitting Bucket 2 into `getBucket2()` brought `get()` to `217 B` and `getBucket2()` to `184 B` (both C2-inlined).
  - **Primary-bucket-preferred insert + non-recursive seeded rehash + lazy stash**: places ~75% of keys in Bucket 1 (1 `ctrl` load on hits), avoids recursive rehash loops under >16-way identical-`hashCode()` DoS by falling through to a lazy overflow stash (`null` / 0 bytes on all normal datasets).
- **Outcome**:
  - **2.1×–4.2× faster than No-Reordering `Elastic`/`Funnel` at the exact same `10.00 B/ent` (90%) density**: `23.8 / 33.1 ns` `getHit` and `18.2 / 31.1 ns` `getMiss` at `65k` (beating `JDK_HASH_MAP` on all four!).
  - **Lab record for high-load `900k` misses (zero incubator flags)**: **`59.0 ns` `INT`** (`CUCKOO_080`: `57.5 ns`) and **`75.8 ns` `STR`** — beating `SWISS_SHORTVEC_256` (`68.9 / 81.3 ns`), `JDK_HASH_MAP` (`75.6 / 77.9 ns`), and `SWISS_SWAR_8` (`87.2 / 108.4 ns`), while `CUCKOO_080` leads `1M` `getHit` (`71.6 / 86.5 ns`).
  - **7.0× faster `iterateForEach` than `JDK_HASH_MAP`** (`133.3 / 135.2 µs` @ 65k) and **`0 B/op` `removeAndReinsert`** (`70.8 ns` `INT` @ 65k).

---

### 3.7 Adaptive Radix Tree (`ART_MAP` & `ARENA_ART_MAP`)

- **Paper**: Leis, Kemper, Neumann, *The Adaptive Radix Tree: ARTful Indexing for Main-Memory Databases* (ICDE 2013).
- **Formal Model**: `formal/art/Art/{Key,Node,Ops}.lean` (**10/10 Lake jobs, 0 warnings, 0 `sorry`s, standard axioms only**):
  - Proves inline lane-packed byte key equivalence for `Node4`/`Node16` (`pack4_laneByte`, `pack8_laneByte`), 1-based `Node48` (`toNode48_lookup_eq`), `Node256` (`toNode256_lookup_eq`), **hybrid/optimistic path compression** (`art_subtree_shares_prefix`, `art_optimisticLookup_eq_exact`), lazy-expansion + prefix-splitting insert (`art_insert_preserves_wf`, `art_lookup_insert_self/other`), and 1-child path-collapsing delete (`art_delete_preserves_wf`, `art_lookup_delete_self/other`), plus executable `#guard artRunTest`.
- **Two Java 25 Designs Compared Head-to-Head**:
  1. **`ART_MAP`** (`ArtMap.java`, `ArtNode.java` — object-graph ART):
     - `Node4` packs `int keys` + inline `c0..c3` into a **single 48 B object** (no child array); `Node16` uses 2×64-bit SWAR; `Node48` uses 1-based `byte[256]` + `long occupiedMask`; `Node256` direct-indexes `Object[256]`; static monomorphic `ArtNode.findChild` (`~258 B` < `FreqInlineSize`) avoids 4-way megamorphic vtable dispatch.
     - Inline `long prefix8` + `int prefixLen` (zero `byte[]` prefix arrays) + `allFastKeys` tracking (skips full-string ASCII scans on `get()` while remaining safe for arbitrary non-ASCII queries).
     - **Result**: Fastest ordered `STRING` (`126.5 / 17.6 ns`) and 127-byte `URL` (`194.6 / 214.5 ns`, **2.9× faster than `HOT_MAP`**, **4.2×–4.9× faster than `JDK_TREE_MAP`**!) lookups, and `3.3×–7.7×` faster than `TreeMap` on `INTEGER`/`STRING`.
     - **Java memory bottleneck exposed by JOL**: Without C++ tagged pointers, every entry requires a **24 B `Leaf<K, V>` wrapper** (~52% of ART's total overhead), yielding **`41.26–47.50 B/ent`** and **`83k–94k` heap objects** at `65k`.
  2. **`ARENA_ART_MAP`** (`ArenaArtMap.java` — chunked `byte[][]` slabs + 32-bit tagged `kind|nodeId` handles + `Node1`):
     - Replaces all `Leaf<K, V>` objects with chunked `Object[][] leafKV` (**24 B → `8 B/ent`**) and packs `Node1` (`24 B`, exact 1..16 B compressed paths), `Node4` (`20 B`), `Node16` (`80 B`), `Node48` (`456 B`), and `Node256` (`1,028 B`) into primitive `byte[][]` slabs accessed via little-endian `VarHandle`s (completely invisible to GC tracing!).
     - Intrusive free-lists stored in freed slab slots yield **`0 B/op`** on `removeAndReinsert` (down from `41.9–43.9 B/op`).
     - Splitting `matchNode1Fast` (`121 B`), `findChild` (`159 B`), `findChildNode16` (`173 B`), and `findChildLarge` (`105 B`) kept every hot method well below C2's 325-byte `FreqInlineSize` limit.
     - **128-bit SIMD `ByteVector` `Node16` Upgrade (`VectorNode16Helper.java`, `VectorArenaArtBenchmark.java`)**:
       - Node-mix profiling at `65,536` revealed that `STRING` (`4,504` `Node16`s), `UUID` (`4,484` `Node16`s), and `URL` (`5,524` `Node16`s) have **`N48 = 0, N256 = 0`**, making `Node16` the primary hot inner node. Because `N16_STRIDE = 80` bytes (a multiple of 16) guarantees 16-byte alignment with zero split cache-line loads, replacing the 2×64-bit branching SWAR search (`if (m0 != 0L)` mispredicts ~50% on uniform hex keys) with a `17 B` `ByteVector.fromArray(SPECIES_128, slab, base).eq((byte) b).toLong()` kernel (`vmovdqu` + `vpcmpeqb` + `vpmovmskb` + `tzcnt`, exact even for `b == 0` NUL bytes) delivered a **-15% to -22% lookup win**:
         - `UUID` `getHit`/`getMiss`: `141.0 / 153.9 ns` (branching SWAR) / `146.3 / 165.9 ns` (branchless SWAR movemask) → **`107.0 / 134.9 ns`** (`ByteVector`, **beating object `ART_MAP` by 19–23 ns**!).
         - `STRING` `getHit`: `150.9 ns` (SWAR) / `143.8 ns` (branchless SWAR) → **`121.8 ns`** (`ByteVector`, **beating object `ART_MAP`'s `126.5 ns`** at 2.36× less RAM!).
         - `STRING` `putUpdate` / `removeAndReinsert` @ 65k: `195.0 → 182.8 ns` / `481.8 → 451.2 ns` (`0 B/op`); `UUID` build `13.68 → 12.79 ms`.
       - Auto-detected via `static final boolean VECTOR_NODE16_ENABLED` (constant-folded by C2; falls back cleanly to zero-flag branchless 16-bit SWAR movemask when `--add-modules jdk.incubator.vector` is absent, verified `2000/2000`).
     - **Result**: Cuts JOL overhead **2.0×–2.36×** down to **`19.65–23.57 B/ent`** and cuts heap objects **~1,150×** down to **`72–83` arrays**; beats object `ART_MAP` on `65k INTEGER` (`54.6 / 44.3 ns`), `STRING` hit (`121.8 ns`), `UUID` (`107.0 / 134.9 ns`), and builds (`6.88 ms / 1.38 MB` `INT`, `12.79 ms / 1.32 MB` `UUID`, `34.55 ms / 1.39 MB` `URL`). On 109-byte `URL` lookups (`300.8 / 329.7 ns`, still **1.9× faster than `HOT`**), exact 7-hop `Node1` verification trades `~106 ns` against `ART_MAP`'s single-jump optimistic skip.

---

### 3.8 Arena-Packed Wormhole (`ARENA_WORMHOLE_MAP` — `byte[][]` Slabs + GC-Invisible `MetaTrieHT`)

- **Motivation**: Directly follows up both the `ARENA_ART_MAP` slab technique and Section 4's finding that ~85% of `WormholeMetaTrie`'s footprint lives in 80-byte `MetaNode` objects plus per-leaf `Leaf`/`keys[]`/`vals[]`/`tags[]`/`anchorBytes[]` object headers (`6,785–9,764` objects at `65k`).
- **Java Implementation**: `ArenaWormholeMap.java` + `ArenaWormholeTrie.java`:
  - **Chunked Leaf Arena**: `Object[][] leafKeys` & `Object[][] leafVals` (`LEAF_SHIFT = 6`, 64 leaves/chunk = 4,096 entries/chunk; leaf 0 starts small at 8/16/32/64 entries), `byte[][] leafSlab` (`88 B/leaf`: `prev`, `next`, `size`, `anchorOff`, `anchorLen`, and 8-byte aligned `tags[64]` for 2× unrolled SWAR scans), intrusive free-list, and a single flat `byte[] anchorArena` (zero per-anchor `byte[]` headers).
  - **GC-Invisible `MetaTrieHT` (`int[] table` + 3 typed `byte[][]` slabs)**: 32-bit tagged handles `(mtag << 29) | id` index `Meta8` (`32 B`, `prefixLen ≤ 8`, `0..4` sorted inline child bytes), `Meta16` (`40 B`, `prefixLen > 8`, `0..4` sorted inline child bytes), and `MetaFull` (`64 B` = 1 cache line, 256-bit bitmap for `5..256` children with in-place promotion on the 5th child byte). Intrusive free-lists keep steady-state churn at **`0 B/op`**.
  - **C2 `FreqInlineSize` Audit**: Initial `javap` inspection caught 6 hot methods above `325 B` (`routeString` 361 B, `findIndexSwar` 401 B, `route8` 346 B, `route16` 385 B, `routeLongAscii` 616 B, `prevSetBitFull` 325 B); splitting helpers (`packAscii8`, `swarZeroBytes`/`matchSwarMask`, `probe8`/`finishRoute8`, `finishRoute16`, `fnvAdvanceAscii`/`finishRouteLongAscii`) brought every hot lookup method below `325 B` (`get` `114 B`, `route8` `155 B`, `route16` `160 B`, `findIndexSwar` `266 B`).
- **Outcome (`N = 65,536`)**:
  - **New all-time ordered memory & GC-object record**: **`10.63 B/ent`** (`66` objects) on `INTEGER`, **`11.87 B/ent`** (`71` objects) on `STRING`/`SFDC_ID18`, **`11.44 B/ent`** (`70` objects) on `UUID`, and **`15.86 B/ent`** (`79` objects) on `URL` (`60.76 B/ent` / `18` objects at `1k URL` vs `WORMHOLE_MAP`'s `86.09 B/ent` / `925` objects) — **18%–29% smaller and 103×–124× fewer heap objects** than `WORMHOLE_MAP`.
  - **Lowest dynamic-build GC allocation of all 12 variants**: `buildFromArraysDynamic` allocates only **`1.06 MB` (`INT`) / `1.27 MB` (`STR`)** (vs `WORMHOLE_MAP`'s `1.61/1.75 MB` and `SWISS`/`CUCKOO`/`FUNNEL`/`ELASTIC`'s `2.36 MB`), while `buildFromArraysPresized` is also faster and leaner than `WORMHOLE_MAP` (`13.94 ms` / `1.52 MB` vs `15.90 ms` / `1.64 MB` on `INT`).
  - **Arena-ART vs. Arena-Wormhole Latency Contrast**: Unlike `ARENA_ART_MAP` (whose 2.06× total shrink lifted inner nodes into L2/L3 and made `INT` lookups 17% *faster*), `WORMHOLE_MAP`'s `MetaTrieHT` was *already* L2-resident (`~120 KB`), so replacing direct `MetaNode` field reads with 3-way tagged-handle slab dispatch (`meta8s`/`meta16s`/`metaFulls`) trades **+6%–17% lookup latency** (`163.1 / 143.3 ns` `INT`, `270.3 / 132.8 ns` `STR`, `236.2 / 243.1 / 881.5 ns` `UUID`/`SFDC`/`URL`) in exchange for **~110× fewer GC objects**, **10.63–11.87 B/ent** RAM, `0 B/op` churn, and `45 µs` sorted scans.

---

### 3.9 Key-Absorbing String ART (`StringArenaArtMap<V>` — Total Retained Heap Compression)

- **Motivation**: Even when structural overhead is shrunk to `11–20 B/ent`, generic `Map<K, V>` implementations still retain every `String` key object (`64–170.5 B` + 2 heap objects per key). On 65k 127-byte `URL`s (`avgLCP = 109.3 B`), 85% of the entire retained heap (`11.2 MB` out of `13.2–14.8 MB`) is duplicated URL prefixes inside the `String` objects themselves.
- **Java Implementation**: `StringArenaArtMap.java` (specialized `Map<String, V>`):
  - **Zero retained `String` objects**: Replaces `Object[][] leafKV` with `Object[][] leafVals` (`4 B/ent`) + `int[][] leafOff` (`4 B/ent`) indexing a compact chunked `byte[][] suffixArena` (`64 KiB` chunks, 1 B length header for `< 128 B` suffixes or 3 B varint for `>= 128 B`).
  - **In-place split trimming & delete collapse**: Splitting a leaf (`< 128 B`) trims its leading prefix bytes in-place (`0 B` allocated) by writing the shortened length byte into the dead branching byte; deleting a sibling collapses `Node4` (`onlyByte != 0`) and `Node1` back onto the surviving leaf suffix, with automatic `suffixArena` compaction when `deadSuffixBytes > liveSuffixBytes && deadSuffixBytes > 64 KiB`.
  - **Lossless fast-ASCII + Unicode/NUL transition**: Printable ASCII (`c in [0x02..0x7F]`) runs zero-allocation `charAt` matching; inserting `\0`, `\1`, or non-ASCII transitions live to escaped UTF-8 (`0x00 -> 0x01 0x01`, `0x01 -> 0x01 0x02`) with zero migration of existing entries. Uses `ByteVector.SPECIES_128` `Node16` (via `VectorNode16Helper`) with automatic branchless SWAR fallback.
- **Outcome (`N = 65,536`, JOL Total Retained Heap + JMH `-prof gc`)**:
  - **4.07× smaller total heap on `URL` (`5.31×` excluding values!)**: Drops total retained heap from `14.84 MB` (`226.51 B/ent`, `TreeMap`/`HashMap`) and `13.57 MB` (`207.10 B/ent`, `ARENA_ART_MAP`) down to **`3.64 MB` (`55.61 B/ent` total; `39.61 B/ent` map+keys — 3.2× smaller than the raw 127.5-byte URL text alone!)** with only **131** map+key heap objects vs `196,609` (**1,501× fewer!**).
  - **2.0×–2.47× smaller total heap even on short/random strings**: `48.67 B/ent` (`STRING`, `3.19 MB`, `122` objs), `48.58 B/ent` (`SFDC_ID18`, `3.18 MB`, `125` objs), and `68.67 B/ent` (`UUID`, `4.50 MB`, `142` objs vs `8.91 MB` / `196,609` objs).
  - **New ordered `getMiss` records**: **`111.1 ns` on `UUID`** (5.0× faster than `TreeMap`, 24 ns faster than `ARENA_ART_MAP`) and **`177.3 ns` on `SFDC_ID18`** (3.2× faster than `TreeMap`, 46 ns faster than `ARENA_ART_MAP`) — direct suffix-byte rejection with zero `String` pointer chase.
  - **Explicit trade-offs**: `getHit` (`167–435 ns`, `0 B/op`) always verifies full suffix bytes (no `lk == k` identity shortcut); `forEach` reconstructs `String`s (`5.61–6.65 ms`, `4.2–16.8 MB` alloc); `removeAndReinsert` incurs `25–95 B/op` auto-compacted suffix churn.

---

### 3.10 HOPE-Compressed Immutable Arena ART (`HopeImmutableArtMap<V>` — Order-Preserving Key Compression)

- **Paper**: Zhang, Lim, Leis, Andersen, Pavlo, *HOPE: A High-speed Order-Preserving Encoder for Fast String Compression* (SIGMOD 2020).
- **Formal Model**: `formal/hope/Hope/{BitCode,SingleChar,Alm}.lean` (**10/10 Lake jobs, 0 warnings, 0 `sorry`s, standard axioms only**):
  - Proves `encodeRanks_lt_iff` & `encodeRanks_injective` for prefix-free order-preserving bit codebooks (`OPCodebook`), `natToBits_lt_of_lt` & `padToByte_lt_of_not_prefix`, `singleCharEncode_lt_iff`, `singleCharEncode_padded_lt_of_lt` (justifying zero-padded byte storage directly inside byte-oriented ART), `singleCharEncode_injective`, and **HOPE Theorem 1 (`almTokenize_lt_iff`, `almEncode_lt_iff`)**: a multi-char dictionary preserves strict lexicographic order iff its dictionary trie is complete and leaves are ordered left-to-right.
- **Java 25 Implementation**: `HopeEncoder.java` + `HopeImmutableArtMap.java`:
  - Supports **`Mode.SINGLE_CHAR`** (exact Hu-Tucker optimal order-preserving codebook over active bytes + `END_OF_KEY`, `1.6–2.5 KB` L1 table) and **`Mode.ALM`** (interval-completed multi-char prefix trie + Hu-Tucker, `2–14 KB` flat table, guaranteeing exact order preservation even on out-of-distribution misses).
  - Exact-fit immutable Arena ART (`byte[][]` slabs + 64-bit `LONG_LE` `Node1` XOR + `ByteVector.SPECIES_128` `Node16` + AVX2 `Arrays.equals` suffix match + dead-suffix compaction and exact last-chunk trimming on build). All ART hot methods compile `<= 199 B`, with `0 B/op` lookups via a `ThreadLocal<byte[]>` scratch buffer.
- **Outcome (`N = 65,536`, JOL Total Retained Heap + JMH `-prof gc`)**:
  - **New all-time total retained heap record on every string dataset**:
    - **`URL`** (`127.5 B`): `HOPE_ALM` compresses keys **2.73×** (`46.7 B`), reaching **`51.95 B/ent`** (`3.40 MB`; `35.95 B/ent` no-val) — **4.36× smaller than `TreeMap`** (`226.5 B`) and **3.90× smaller than `JDK_IMMUTABLE_MAP`** (`202.5 B`).
    - **`UUID`** (`36.0 B`): `HOPE_ALM` compresses keys **1.82×** (`19.8 B`), slashing `StringArenaArtMap` by **-21.5%** (`68.67 → 53.90 B/ent`; **`108.70 → 56.38 B/ent`** at `1k`!) while collapsing sparse `Node16`s into `Node256`s.
    - **`SFDC_ID18`** (`18.0 B`): `HOPE_SINGLE_CHAR` reaches **`45.14 B/ent`** (`2.96 MB`, `29.14 B` no-val).
    - **`STRING`** (`22.0 B`): `HOPE_ALM` (`10.4 B`, `2.12×`) reaches **`47.94 B/ent`** (`3.14 MB`, collapsing `Node16`s `4,504 → 255` into `479` `Node256`s).
  - **Key scientific finding (prefix-compressed ART vs. HOPE entropy coding)**:
    - On low-LCP keys (`UUID`, `avgLCP = 3.3 B`), HOPE delivers a major `-21.5%` heap reduction beyond `StringArenaArtMap` because unshared 32-byte hex tails dominate leaf memory.
    - On deep-LCP keys (`URL`, `avgLCP = 109.3 B`), `StringArenaArtMap`'s `Node1` path compression *already* collapses the 109-byte shared prefix, so HOPE's 2.73× key shrinkage only saves an additional `3.66 B/ent` (`-6.6%`) while paying an eager full-key encoding cost (`979 / 1,402 ns` `URL` hit vs `435 ns` unencoded). On shorter keys (`STR`/`UUID`/`SFDC`), `HOPE_SINGLE_CHAR` still beats `JDK_TREE_MAP` by **1.6×–3.4×** (`215–295 ns` hits, `41–272 ns` misses, `0 B/op`).

---

### 3.11 Two-Level Maps: `TwoLevelArenaArtMap<V>`, `CsrTwoLevelMap<V>`, `HopeCsrTwoLevelMap<V>`, & CSR Accelerators (`SwissCsr` vs. `RadixCsr`)

- **Motivation**: Real-world `Map<String, Map<String, V>>` code allocates a separate inner map instance per outer key `k1`, causing severe small-table fragmentation and GC object explosion when outer fanout is large (`16,384 × 4` → `278,530` map+key objects for `HashMap<HashMap>`). We evaluated five non-nested designs (11 modes) against `JDK_HASH_2LEVEL`, `JDK_TREE_2LEVEL`, and `SWISS_2LEVEL`:
  1. **`TwoLevelArenaArtMap<V>`** (`impl/art/TwoLevelArenaArtMap.java`, mutable, key-absorbing): Composite keys `enc(k1) + 0x01 + enc(k2)` in a single Arena ART with zero-copy, zero-modification `SubMapView` (`0 B/op` via C2; `ByteVector.SPECIES_128` `Node16`).
  2. **`CsrTwoLevelMap<V>`** (`impl/csr/CsrTwoLevelMap.java`, immutable CSR): **5 structural objects** (`String[] first`, `int[] offsets`, `String[] second`, `Object[] values`) with monomorphic `String.compareTo` binary search and stable primitive merge-sort builder.
  3. **`HopeCsrTwoLevelMap<V>`** (`impl/csr/HopeCsrTwoLevelMap.java`, immutable key-absorbing packed CSR in `RAW`, `HOPE_SINGLE_CHAR`, `HOPE_ALM`): Drops ALL `String` objects via flat `byte[]` arenas + per-level `HopeEncoder`s. Upgrading binary search to **register-hoisted 64-bit `LONG_BE` SWAR** sped up `PACKED_CSR_RAW` by **2.2×–4.6×** and `HOPE_CSR_SC`/`HOPE_CSR_ALM` by **1.1×–1.7×**.
  4. **`SwissCsrTwoLevelMap<V>`** (`impl/csr/SwissCsrTwoLevelMap.java`, Option 1 CSR accelerator): Adds flat global 87.5%-load 8-way SWAR Swiss indices (`+1.43 B/ent` on `16k×4` where small-group scan omits the inner table; `+5.73–5.81 B/ent` on `1k×64` / `64×1k`) over `STRING` / `PACKED_RAW` / `HOPE_ALM` CSR, triggering HOPE encoding lazily only on a 7-bit tag match.
  5. **`RadixCsrTwoLevelMap<V>`** (`impl/csr/RadixCsrTwoLevelMap.java`, Option 2 pure-ordered CSR accelerator): Adds a zero-hashing Coarse Block-16 ART forest (`+0.17–0.94 B/ent`, zero leaf suffixes) + 4-step branchless L1 binary search, preserving `floorOuterKey`/`ceilingOuterKey`.
  - Verified by **98/98** repo tests (`TwoLevelArenaArtMapTest`, `CsrTwoLevelMapTest`, `HopeCsrTwoLevelMapTest`, `SwissCsrTwoLevelMapTest`, `RadixCsrTwoLevelMapTest`).
- **Outcome (`N = 65,536` across `16,384×4`, `1,024×64`, `64×1,024` — full 14-way tables in [`docs/two-level-benchmark.md`](two-level-benchmark.md))**:
  - **`SWISS_CSR` is a decisive breakthrough**:
    - **`SWISS_CSR_STRING`** (`107.4 / 94.9 / 93.8 B/ent` — still smaller than both `HashMap<HashMap>` and `SWISS_2LEVEL`) slashes CSR `getDirectHit` by **3.4×–4.2×** (**`109 / 81 / 75 ns`**, `0 B/op`), cuts `subMapBatch4` by **2.1×–3.2×** (`109 / 223 / 195 ns`), and sets **new all-time `iterateSubMap` records across all 3 shapes (`0.039 / 0.074 / 0.479 µs`, `0 B/op` — 3.7× to 33.5× faster than `HashMap<HashMap>`)**!
    - **`SWISS_CSR_RAW`** (`50.9 / 48.3 / 47.8 B/ent`, **12–14 objs**) beats `TwoLevelArenaArtMap` on `getDirectHit` across all 3 shapes (`241 / 249 / 231 ns` vs `285 / 279 / 256 ns`) with ~10× fewer GC objects.
    - **`SWISS_CSR_ALM`** (`34.9 / 36.7 / 36.4 B/ent`, `41–43` objs) cuts `missK1` by **2.0×–6.1×** (`93 / 117 / 41 ns`) and `BALANCED`/`DENSE` `missK2` by **~2×** (`279 / 290 ns`) by skipping HOPE encoding on misses.
  - **`HOPE_CSR_ALM` sets the absolute two-level memory floor**: **`33.46 / 30.89 / 30.71 B/ent` total (`17.46 / 14.89 / 14.71 B/ent` no-val, `1.92–2.09 MB`, `39` objs — 5.1× smaller total / 8.8× no-val than `HashMap<HashMap>`)**.
  - **`RADIX_CSR` (negative/neutral at L2/L3-resident `65k`)**: Only beats plain CSR on large `PACKED_CSR_RAW` slices (`DENSE` `subMapBatch4` `852 → 664 ns`, **1.28×**; `SPARSE` `getDirectHit` `388 → 355 ns`) and adds `~80–140 ns` on `CSR_2LEVEL` `1k×64` because traversing 7 metadata arrays + 4 fixed branchless steps outweighs saving 2–6 L2 AVX2 `String.compareTo` probes. Its payoff lies at DRAM-bound `N >= 1M` or when pure ordered `floor`/`ceiling` queries are required for `< 1 B/ent`.
  - **`TWO_LEVEL_ARENA_ART`** remains the winner for **mutable** ordered 2-level maps (`41.8–56.1 B/ent`, `113–173` objs, `256–285 ns` hits).

---

### 3.12 ART-Backed Wormhole (`ART_WORMHOLE_MAP`: Path-Compressed Anchor ART + Arena Leaves)

- **Hypothesis & Architecture**: Standard Wormhole indexes leaf anchors with a prefix hash table (`MetaTrieHT`), which must materialize a `MetaNode` for every prefix byte (`1..110` on `URL`s → `60.8–86.1 B/ent` at `1k`) and execute 3–7 FNV-1a binary-search hash probes per lookup (`820–882 ns` on `URL`s). Replacing `MetaTrieHT` with a **path-compressed Anchor ART** over only the `~N/64` (`~1,024` at `65k`) leaf anchors while keeping Wormhole's arena-packed 64-entry SWAR doubly-linked leaves aims to eliminate both the `MetaNode` memory explosion and multi-probe hash overhead while preserving `~43 µs` contiguous `forEach`.
- **Lean 4 Formal Model (`formal/artwormhole/`)** — **10/10 Lake jobs, 0 errors, 0 warnings, 0 `sorry`s, standard axioms only**:
  - `ArtWormhole/LexOrder.lean`: strict total order on `ByteKey = List UInt8` + prefix-sandwich (`take_eq_of_le_le`) and suffix-comparison (`lexCmp_drop_of_take_eq`) lemmas.
  - `ArtWormhole/AnchorArt.lean`: path-compressed Anchor ART (`leaf` / `inner`) with zero-backtracking `floorAnchor` and full predecessor-ordering proof (`floorAnchor_root_spec`). Crucially, unlike exact-match `ART.get`, `floorLeaf` **cannot** skip inner prefixes optimistically with `prefix8` because a divergence inside a compressed prefix needs the exact direction (`q < prefix` → `prevLeaf(minLeaf)`, `q > prefix` → `maxLeaf` of predecessor subtree or `prevLeaf`).
  - `ArtWormhole/LeafPartition.lean`: doubly-linked sorted leaf chain invariant (`ChainWF`), lookup completeness (`lookupByFloor_eq_flatten`), and invariant preservation under leaf split (`splitHead_preserves_chainWF`) and leaf merge (`mergeHead_preserves_chainWF`).
- **Java 25 Implementation**:
  - [`ArtWormholeIndex.java`](../src/main/java/io/github/maps/impl/wormhole/ArtWormholeIndex.java): Arena-packed 64-entry doubly-linked leaves (`88 B/leaf` in `byte[][]` slabs with `64 B` SWAR `L_TAGS`, per-leaf `L_LCP` at offset 20, O(1) intrusive free-list) + flat `byte[] anchorArena` (inner nodes store `(prefOff, prefLen)` slices directly into `anchorArena` — zero copied prefix `byte[]` arrays) + Anchor ART (`Node4`/`Node16`/`Node48`/`Node256` with 256-bit `bm0..bm3` bitmaps on `Node48`/`Node256` for O(1) `prevBit`/`firstBit`/`lastBit`) and zero-backtracking `floorLeafInt`/`floorLeafLong`/`floorLeafAscii`/`floorLeafBytes`.
  - [`ArtWormholeMap.java`](../src/main/java/io/github/maps/impl/wormhole/ArtWormholeMap.java) & [`ArtWormholeMapTest.java`](../src/test/java/io/github/maps/impl/wormhole/ArtWormholeMapTest.java) (20k `Integer` fuzz, 15k Unicode `String` fuzz, `UUID`/`SFDC_ID18`/`URL`, `Long` `Node256` growth/shrink; **105/105** repo tests pass).
- **Measured Outcome (JOL & JMH `-prof gc`, `N = 65,536` unless noted)**:
  - **All-time ordered structural-memory records across ALL 5 key types**: **`10.11 B/ent` (`INT`)**, **`10.32 B/ent` (`STR`)**, **`10.20 B/ent` (`UUID`)**, **`10.32 B/ent` (`SFDC_ID18`)**, and **`12.01 B/ent` (`URL`)** at `65k` (`10.40 / 10.51 / 10.45 / 10.84 / 12.48 B/ent` at `1k`). On `URL` @ `1k`, this is **4.87× smaller than `ARENA_WORMHOLE_MAP` (`60.76 B`)** and **6.90× smaller than `WORMHOLE_MAP` (`86.09 B`)**, beating even `HOT_MAP` (`16.05 / 14.88 B`) at both scales!
  - **1.13×–2.62× faster reads than hash-backed Wormhole (`0 B/op`)**:
    - `INTEGER`: **`91.3 / 85.1 ns`** (`1.66×–1.79×` faster than `WORMHOLE_MAP` `151.8 / 134.3 ns` & `ARENA_WORMHOLE_MAP` `163.1 / 143.3 ns`).
    - `STRING`: **`194.1 / 81.5 ns`** (`1.13×–1.63×` faster than hash-backed Wormholes).
    - `UUID`: **`179.8 / 180.0 ns`**; `SFDC_ID18`: **`186.3 / 193.1 ns`** (**new generic ordered `SFDC_ID18` `getMiss` record**).
    - `URL` (`127.5 B`, `avgLCP = 109.3 B`): **`338.9 / 332.5 ns`** — **2.44×–2.62× faster than `WORMHOLE_MAP` (`828.5 / 820.7 ns`) and `ARENA_WORMHOLE_MAP` (`881.5 / 870.5 ns`)**, **1.66×–1.91× faster than `HOT_MAP` (`562.7 / 634.6 ns`)**, and within ~13% of `ARENA_ART_MAP` (`300.8 / 329.7 ns`) at **42% less RAM and 25× faster `forEach`**.
  - **Lowest dynamic-build GC allocation in the repo**: `buildFromArraysDynamic` allocates **`1.03 MB` (`INT`, `22.17 ms`) / `1.07 MB` (`STR`, `38.74 ms`)** (beating `ARENA_WORMHOLE_MAP`'s `1.06 / 1.27 MB`); `iterateForEach` runs in **`42.7 / 43.3 µs`** (`~0.65 ns/ent`, `0 B/op`); `removeAndReinsert` runs in **`474.3 / 927.9 ns`** (`0 B/op`).
  - **Clean Pareto split**: `ART_WORMHOLE_MAP` strictly dominates `WORMHOLE_MAP` and `HOT_MAP` across memory, lookups, and dynamic build allocation; `ARENA_WORMHOLE_MAP` keeps only a GC-traced object-count edge (`66–79` vs `1,205–1,446` Anchor ART node objects at `65k`), while `ARENA_ART_MAP`/`ART_MAP` keep the lead on raw point-lookup speed (`55–195 ns`) and presized build latency at `2×–4×` the structural RAM and `25×` slower `forEach`.

---

### 3.13 Freezing `StringArenaArtMap`: `Node1`-Guided HOPE & 1-Level `SwissCsrStringMap<V>`

- **Hypothesis & Motivation**: Using a mutable [`StringArenaArtMap<V>`](../src/main/java/io/github/maps/impl/art/StringArenaArtMap.java) as a staging structure and freezing it directly into an immutable compressed map eliminates **sorting** (`forEachRawBytes` streams canonical bytes in strict ascending lexicographic order with zero `String` allocations) and **sampling** (one bottom-up DFS collects exact 256-byte histograms + exact `subSize`-weighted coalesced `Node1` chains). We implemented and evaluated both targets head-to-head in [`FreezeAndSwissCsrBenchmark.java`](../src/main/java/io/github/maps/bench/FreezeAndSwissCsrBenchmark.java) (verified by **110/110** repo tests incl. `SwissCsrStringMapTest` and extended `HopeImmutableArtMapTest`):
  1. **`Node1`-Guided `HopeImmutableArtMap<V>` (`toHopeImmutableArtMap`)**: `HopeEncoder.trainSingleCharFromHistogram` (exact histogram) and `trainAlmFromArtSeeds` (seeds ALM from merged `Node1` chains with `subSize >= max(4, N/256)` — filtering out noisy `weight=2` UUID `Node1`s that initially inflated `UUID` from `53.9 → 60.5 B` before fixing it down to `52.72 B`! — plus lightweight suffix-tail expansion).
  2. **1-Level [`SwissCsrStringMap<V>`](../src/main/java/io/github/maps/impl/csr/SwissCsrStringMap.java) (`toSwissCsrMap`)**: Exact-sized 87.5%-load 8-way SWAR Swiss index (Lemire `fastRange32` + linear group probing — **zero power-of-2 sawtooth**, `5.71 B/ent` at every `N`), O(1) cached `String.hashCode()` on fast-ASCII misses, zero-allocation register-streaming `HopeEncoder.matchesEncodedFastAscii`, sorted `forEach`, and `floorKey`/`ceilingKey` across 4 modes: `PACKED_RAW` (`9` objs), `HOPE_ALM` (`25` objs), `BLOCK_PREFIX_RAW` (`11` objs, 16-entry LCP blocks + raw suffixes), and **`BLOCK_PREFIX_SC`** (`21` objs, 16-entry LCP blocks + exact suffix-histogram Hu-Tucker `SINGLE_CHAR` suffixes).
- **Measured Outcome (`N = 65,536`, JOL total / no-val heap & JMH `-prof gc`, `0 B/op` on all reads)**:
  - **`SWISS_CSR_BLK16_SC` sets new all-time 1-level total-heap records across ALL 4 key types in just `21` map+key objects**:
    - `STRING`: **`38.55 B/ent`** (`22.55 B` no-val) — `172.7 / 69.3 ns` hit/miss, `14.0 ms` freeze.
    - `UUID`: **`48.94 B/ent`** (`32.94 B` no-val) — `254.8 / 63.6 ns` hit/miss (**6.7× faster miss** than `HOPE_ART_ALM`), `25.1 ms` freeze.
    - `SFDC_ID18`: **`38.15 B/ent`** (`22.15 B` no-val) — `182.1 / 67.8 ns` hit/miss (**6.5× faster miss**), `13.4 ms` freeze.
    - `URL` (`127.5 B`): **`49.09 B/ent`** (`33.09 B` no-val — **4.61× smaller total / 6.36× no-val** than `TreeMap`/`HashMap`!) — **`289.3 / 86.1 ns`** hit/miss (**4.86× faster hit / 16.3× faster miss** than `HOPE_ART_ALM_NODE1` `1,407 / 1,403 ns`!), `39.3 ms` `forEach` (**2.6× faster**), and **`29.8 ms`** freeze (**6.8× faster** than `HOPE_ART_ALM_SAMPLED` `202.2 ms`!).
  - **`SWISS_CSR_BLK16_RAW`** (`11` objs) is the zero-encoding immutable speed/memory sweet spot: `44.41 / 64.03 / 39.82 / 56.35 B/ent`, **`138.0 / 151.9 / 119.1 / 215.1 ns`** hits (`2.02×` faster than `StringArenaArtMap` on `URL`), `63.8–74.2 ns` misses, `3.4–4.0 ms` `forEach`, and `8.2–21.2 ms` freeze.
  - **`Node1`-guided `HopeImmutableArtMap`** strictly beats sampled `fromArrays` on all 4 key types at `65k` (`SINGLE_CHAR`: `45.10 / 52.79 / 44.34 / 52.91 B`; `ALM`: `46.58 / 52.72 / 45.28 / 51.14 B`) and cuts `URL` `ALM` build time **1.97× (`202.2 → 102.5 ms`)** (`SINGLE_CHAR` `81.9 → 59.0 ms`).
  - **Key architectural insight**: Flat `SWISS_CSR_HOPE_ALM` still repeats compressed shared URL prefixes 65,536 times (`68.71 B/ent`, `1,169 ns` hit), whereas **16-entry block LCP sharing + exact suffix-only `SINGLE_CHAR`** (`SWISS_CSR_BLK16_SC`) eliminates shared-prefix repetition *before* entropy coding — beating both `SWISS_CSR_HOPE_ALM` and `HopeImmutableArtMap` simultaneously on heap size, lookup latency, object count, scan speed, and freeze time.

### 3.14 Concurrent Ordered Maps: ART-OLC (`ConcurrentArtOlcMap` & `ArenaConcurrentArtOlcMap`)
- **Paper & Motivation**: Leis, Scheibner, Kemper, Neumann, *"The ART of Practical Synchronization"* (DaMoN 2016) — Optimistic Lock Coupling (OLC) on Adaptive Radix Trees to beat `java.util.concurrent.ConcurrentSkipListMap` on concurrent ordered workloads without dirtying cache lines on reads.
- **Lean 4 Model** ([`formal/artolc/`](../formal/artolc/)): **12/12 Lake jobs, 0 errors, 0 `sorry`s, standard axioms only** (`VersionLock.lean`, `LockCoupling.lean`, `LeafProtocol.lean`, `ArenaReuse.lean`) — proves optimistic parent→child lock coupling, strict top-down depth-ordered deadlock freedom, linearizable lock-free leaf CAS updates vs. `remove`, and zero-EBR monotonic free-list slot recycling (`OBSOLETE (4k+2)` → `LOCKED|OBSOLETE (4k+3)` → clean `(4k+4)`).
- **Optimizations & Arena Architecture**:
  1. **Object-graph [`ConcurrentArtOlcMap`](../src/main/java/io/github/maps/impl/art/ConcurrentArtOlcMap.java)**: 64-bit `volatile long versionLock`, lock-free `Leaf.value` CAS, `LongAdder` size, optimistic `prefix8` `tryFastUpdateExisting` (**2.18×–2.28×** speedup on `URL` `putUpdate100`: `4.37 → 9.54 ops/µs` at 8T), and flat reusable-stack `forEach` (**1.29×–1.54×** faster and **~400–480× less GC**: `1.67–1.99 MB → 4.18 KB/scan`).
  2. **Why 2-byte (`short`) `versionLock` fails in Arena ART-OLC**: Reserving `LOCKED|OBSOLETE` leaves only 14 bits (`16,384` writes), which wraps in **~3.3 ms** at 5M writes/sec — shorter than a single OS scheduling quantum or minor GC pause (ABA hazard). Moreover, JDK 25 `byteArrayViewVarHandle(int[].class, ...)` throws `UnsupportedOperationException: getAcquire` on `byte[]`, and x86-64 lacks native 16-bit `VarHandle` CAS.
  3. **Arena-packed [`ArenaConcurrentArtOlcMap`](../src/main/java/io/github/maps/impl/art/ArenaConcurrentArtOlcMap.java)**: Stores 32-bit `versionLock` in parallel `int[][] vers` (30-bit generation = `1.07B` writes, native hardware 32-bit `MOV`/`LOCK CMPXCHG`), shrinks inner slab headers to **16 bytes** (`N4=32 B`, `N16=96 B` with `ByteVector` SIMD, `N48=472 B`, `N256=1040 B`), packs leaves in flat `Object[][] leafKV` + `int[][] leafVer`, and uses a lazy 16-stripe cache-line-padded spin `FreeStripePool` (fixing an initial `synchronized` free-list + OLC spinlock convoy!).
- **Measured Outcome (`N = 65,536`, 8 threads, full tables in [`docs/concurrent-benchmark.md`](concurrent-benchmark.md))**:
  - **Memory (JOL)**: `ARENA_CONCURRENT_ART_OLC` beats **both** `ConcurrentSkipListMap` (`36.0–37.8 B/ent`, `~99k` objs) and `ConcurrentHashMap` (`48.0 B/ent`, `65.5k` objs) across all 5 key types at **`28.51 / 29.22 / 29.22 / 33.07 / 30.23 B/ent`** in just **`160–182` objects** (**~550–615× fewer heap objects**).
  - **8T Throughput**: `CONCURRENT_ART_OLC` reaches **`54.9 / 18.8 / 11.5 ops/µs`** `getHit`, **`65.9 / 60.3 / 10.8`** `getMiss`, **`48.8 / 14.8 / 9.5`** `putUpdate100` (**4.0×–10.7×** SkipList; **83% of `ConcurrentHashMap`** on `INT` updates), and **`10.1 / 4.7 / 1.9`** `churnRemoveReinsert` (`39–47 B/op`). `ARENA_CONCURRENT_ART_OLC` **beats object-graph ART-OLC** on 8T `STRING` `getHit` (**`21.54 ops/µs`**) and `STRING`/`URL` `putUpdate100` (**`16.05 / 10.51 ops/µs`** — **4.86×** SkipList) while cutting 100% churn GC allocation to **`~0.01–0.03 B/op`** (`5.60 / 2.28 / 0.79 ops/µs`, trading ~2× churn speed vs. object-graph due to MESI false sharing on densely packed `int[][] vers`).

### 3.15 Concurrent Unordered Map: Optimistic-Read SwissTable (`ConcurrentSwissHashMap`)
- **Motivation**: Beat `java.util.concurrent.ConcurrentHashMap` in heap footprint, GC churn, iteration speed, and read/mixed multi-threaded throughput while preserving full `ConcurrentMap<K, V>` semantics and wait-free reads even during concurrent resizes.
- **Lean 4 Model** ([`formal/concswiss/`](../formal/concswiss/)): **10/10 Lake jobs, 0 errors, 0 `sorry`s, standard axioms only** (`GroupLock.lean`, `ProbeOrder.lean`, `Migration.lean`) — proves 64-bit `verLock` (`LOCKED|MOVED|version`) monotonicity, home-group key serialization + strict ascending 2-lock overflow deadlock freedom, Abseil `WasNeverFull` monotonic-`EMPTY`-elimination, and wait-free readability of `MOVED` groups during cooperative 64-group stride migration.
- **Architecture & Key Engineering Iterations** ([`ConcurrentSwissHashMap.java`](../src/main/java/io/github/maps/impl/openaddr/ConcurrentSwissHashMap.java)):
  1. **Co-located 16-byte group metadata (`long[] meta`)**: Packs `meta[2*g] = ctrl64` and `meta[2*g + 1] = verLock64` into the exact same 16 bytes of one cache line (`10.0 B/slot` including interleaved `Object[] kv`).
  2. **Adversarial collision stress catch**: 8-thread 4-bucket hash-collision testing caught a read-while-locked wait cycle when threads holding `g0` and `g1` spun on each other's `LOCK_BIT` during overflow scans. Adding symmetry-breaking bounded read spins (`64` ascending vs. `4` descending) + `t.nextTable != null` checks eliminated all cycles (`ConcurrentSwissHashMapTest` passes in `0.68 s`).
  3. **Hybrid zero-`verLock` `getMiss` + C2-inlined Probe-0 fast paths**: Reading `ctrl64` via `getAcquire` first allows instant `null` returns on ~97% of misses with zero `verLock` loads (`65k` 8T `INT` `getMiss`: `184.3 → 204.3 ops/µs`; `1M` `STR` `getMiss`: `55.9 → 63.2 ops/µs`). Removing a redundant `meta[mIdx] == word` re-read kept `get()` inside C2's inlining threshold (+21–28% `getHit`), and outlining overflow `put`/`remove` boosted 1T churn by **+31–44%**.
- **Measured Outcome (full tables in [`docs/concurrent-benchmark.md`](concurrent-benchmark.md#7-concurrent-unordered-map-concurrentswisshashmap-vs-concurrenthashmap))**:
  - **Memory (JOL, all 5 key types)**: **`20.00 B/ent`** in **`8` heap objects** at `65k` (vs CHM `48.00 B/ent`, `65,538` objs — **2.40× smaller, 8,192× fewer objects**; `~11.4–11.7 B/ent` at 85–87.5% load; **`8` vs `1,048,578` objs at `1M`**).
  - **Throughput vs. `ConcurrentHashMap`**: Beats CHM on 1T `putUpdate100` (`1.04×–1.21×`), 1T `churnRemoveReinsert` (`1.13×–1.41×`, **`0 B/op` vs `32 B/op`**), `iterateForEach` (**2.01×–2.13× faster**: `561–588 µs` vs `1,173–1,234 µs`), 8T `65k` `INT` `getHit` (`145.3` vs `136.4`), `getMiss` (**`204.3` vs `172.4 ops/µs`**), `readHeavy95` (`127.0` vs `119.5` `INT`; `76.0` vs `75.4` `STR`), `churnRemoveReinsert` (`22.6` vs `20.1`, `0 B/op`), and 8T `1M` `readHeavy95` (**`61.7` vs `45.1` — 1.37× faster**) + `1M` `STR` `getMiss` (`63.2` vs `59.1`).

### 3.16 String Codecs for 1-Level Immutable CSR: FSST / FSST12, OptFSST / OptFSST12, OptHOPE, OnPair / OnPair16 (+DP) & OnPair16-HOPE
- **Motivation**: Explore the full Pareto frontier of non-order-preserving (`FSST`/`FSST12`, `OptFSST`/`OptFSST12`, `OnPair`/`OnPair16`, `OnPair+DP`) and strictly order-preserving (`OptHOPE`/`OptHOPE-12`, `OnPair16-HOPE`) string codecs inside 22-mode 1-level `SwissCsrStringMap` and `HopeImmutableArtMap`.
- **Lean 4 Models** ([`formal/fsst/`](../formal/fsst/) 10/10 Lake jobs, [`formal/hope/Hope/OptHope.lean`](../formal/hope/Hope/OptHope.lean) 12/12 Lake jobs, & [`formal/onpair/`](../formal/onpair/) 6/6 Lake jobs; 0 errors, 0 `sorry`s, standard axioms only):
  - `Fsst8.lean` & `Fsst12.lean`: lossless round-trip for 8-bit escape-framed FSST (`0..254` + `0xFF`) and 12-bit escape-free FSST12 (`packedLen_recovers_codeCount`: `(byteLen * 2) / 3 = codeCount`).
  - `OptParse.lean` & `OnPair16.lean`: proves backward Bellman DP (`dp_lower_bound` / `dpBytes_le_greedyBytes`) yields encoded length ≤ every valid parse (`optLen ≤ greedyLen`), plus `Dict16.mergePair`, `decodeStream_encodeOnPair16`, and dead-token compaction equivalence (`decodeStream_compact`).
  - `OptHope.lean`: proves `numberShape_ordered` (any complete `AlmShape` after 2D/3D expansions, OnPair16 token seeding, and bottom-up dead-branch pruning preserves HOPE Theorem 1 order) AND proves **`dp_lookahead_breaks_order`** (formal counterexample showing lookahead DP inverts `"abc" < "abd"`).
- **Engineering Iterations** ([`FsstEncoder.java`](../src/main/java/io/github/maps/impl/fsst/FsstEncoder.java), [`Fsst12Encoder.java`](../src/main/java/io/github/maps/impl/fsst/Fsst12Encoder.java), [`OnPair16Encoder.java`](../src/main/java/io/github/maps/impl/onpair/OnPair16Encoder.java), [`HopeEncoder.java`](../src/main/java/io/github/maps/impl/hope/HopeEncoder.java), [`SwissCsrStringMap.java`](../src/main/java/io/github/maps/impl/csr/SwissCsrStringMap.java)):
  1. **Zero-alloc decode & fast-ASCII match**: `FsstEncoder.Decoder` (8-byte `LONG_LE.set`) and `OnPair16Encoder.Decoder` (branchless 2×`LONG_LE` 16-byte copy + dead-token compaction) deliver `0 B/op` lookups in just `12–14` total heap objects.
  2. **Residual-frequency discounting in `OptFSST` / `OptFSST12`**: Replacing binary prefix deletion with residual-frequency discounting (`remFreq -= selFreq`) + monotonic best-generation selection unlocked clean `URL` wins (`FSST 62.98 → OPT_FSST 62.02 B/ent`; `BLOCK_PREFIX_FSST 46.51 → BLOCK_PREFIX_OPT_FSST 46.10 B/ent`).
  3. **OnPair threshold sweep (`pct=100%, thr=5`) & unbounded `ONPAIR` (≤128 B)**: Sweeping sample/threshold confirmed `onpair_rs`'s default `threshold = max(5, floor(log2(S_MiB)))` over 100% sample; allowing tokens up to 128 B (`ONPAIR`) collapsed 30–60 B shared URL prefixes into a single 2-byte token (`62.28 → 53.03 B/ent`, `392.8 → 306.8 ns` hit).
  4. **Negative/insightful finding on `OnPair+DP`**: Exact Bellman DP saved only `0.00–0.32 B/ent` (`53.03 → 52.93 B/ent` on `URL`) at +70–84% freeze time because OnPair has uniform 2 B token cost (no escape cliff) and builds its dictionary bottom-up along greedy LPM boundaries — greedy LPM is already 99.5–99.9% optimal!
  5. **Breakthrough hybrid `ONPAIR16_HOPE`**: Using single-pass OnPair16 pair-merging to discover 2–16 B tokens and feeding them into HOPE's 2,048-symbol Hu-Tucker `AlmShape` trie eliminated OnPair16's fixed 16-bit tax while preserving strict lexicographic order.
- **Measured Outcome (full 22-mode tables in [`docs/codec-benchmark.md`](codec-benchmark.md))**:
  - **All-time flat (no-block-prefix) `URL` record — AND strictly order-preserving (`ONPAIR16_HOPE`)**: **`50.43 B/ent` (`34.43 B` no-val, `23` objs, `178 ms` freeze)** — crushes `HOPE_ALM` (`68.71 B`) by **`−18.28 B/ent` (`−34.7%` no-val)** and `OPT_HOPE_12` (`57.49 B`) by **`−7.06 B/ent`**, beats even non-order-preserving unbounded `ONPAIR_DP` (`52.93 B`) and `ONPAIR16` (`62.28 B`), and scans `URL`s **41–62% faster** than `OPT_HOPE_12`/`HOPE_ALM` (`51.91 ms` vs `73.05 / 84.00 ms`)!
  - **Fastest flat `URL` codec (`ONPAIR`, ≤128 B tokens)**: **`53.03 B/ent` (`12` objs)**, **`306.8 ns` `URL` hits (`0 B/op`)** (**40% faster** than flat `OPT_FSST`, **4.0× faster** than `OPT_HOPE_12`), and **`7.94 ms` `URL` scans** (**6.5×–10.6× faster** than HOPE).
  - **All-time 1-level `URL` & `STRING` heap + scan champion (`BLOCK_PREFIX_OPT_FSST`)**: **`46.10 B/ent` `URL`** (**4.91× smaller total / 6.99× no-val** vs `TreeMap`/`HashMap`, **`14` objs**), **`37.90 B/ent` `STRING`**, **`289.6–297.2 ns`** `URL` `getHit` (`0 B/op`), and **`5.23–6.58 ms`** full `URL` `forEach` (**6.0×–16× faster** than HOPE). `BLOCK_PREFIX_FSST` leads `UUID` (`48.65 B`) & `SFDC_ID18` (`37.99 B`), and `BLOCK_PREFIX_OPT_HOPE` (`47.37 B`) / `BLOCK_PREFIX_ONPAIR16_HOPE` (`47.54 B`, `31.44 ms` scan) lead order-preserving 1-level `URL` CSR.

### 3.17 Workload Diversity Study: Heavy-Tailed Zipfian Text (`ZIPF_TEXT`, `ZIPF_URL`), Zipf($\theta=0.99$) Hits & Early vs. Late Misses
- **Motivation**: Benchmark-review critique highlighted two real-world blind spots in synthetic suites: (1) low-template uniform strings (`URL` had only 64 uniform prefix templates) under-stress large-dictionary codecs, and (2) `STRING` misses (`"key-m-..."` vs. `"key-p-..."`) diverged at byte 4, letting prefix tries reject at the root without descending.
- **Added Datasets & Probes** ([`KeyType.java`](../src/main/java/io/github/maps/dataset/KeyType.java), [`Dataset.java`](../src/main/java/io/github/maps/dataset/Dataset.java), [`WorkloadDiversityBenchmark.java`](../src/main/java/io/github/maps/bench/WorkloadDiversityBenchmark.java)):
  - `ZIPF_TEXT` (`avgRaw = 36.4 B`, `len = [17..80]`, 2,048 Zipf($\alpha=1.0$) words) and `ZIPF_URL` (`avgRaw = 65.2 B`, `len = [35..129]`, 256 Zipf hosts × 1,024 Zipf path segments + Zipf queries).
  - `zipfHitProbeKeys` (YCSB Zipf $\theta = 0.99$), `earlyMissProbeKeys` (byte 0..4 divergence), and `lateMissProbeKeys` (last char of real `presentKeys` mutated, sharing `len - 1` prefix bytes).
- **Measured Outcome (full tables in [`docs/workload-diversity.md`](workload-diversity.md))**:
  - **Late misses expose an 8×–19× cliff in pure prefix tries**: `ART_MAP` (`23.4 → 251.7 ns` `STRING`, `19.6 → 372.3 ns` `ZIPF_TEXT`, `28.9 → 417.6 ns` `ZIPF_URL`) and `ARENA_ART_MAP` (`30.0 → 243.9`, `19.9 → 374.7`, `40.3 → 481.3 ns`) must descend to the leaf, whereas **`ART_WORMHOLE_MAP`**'s 1-byte leaf SWAR fingerprint rejects mutated tails early (**`186.5 / 227.0 / 302.7 ns`**, winning every ordered late miss by **1.3×–3.9×**!), and hash / Swiss-CSR maps (`SWISS_HASH_MAP` `19.9–21.7 ns`, `SWISS_CSR_OPT_FSST` `59.3–76.5 ns`) are completely miss-position invariant.
  - **Heavy-tailed Zipfian text flips the codec leaderboard**: 255-symbol 8-bit `FSST` saturates, so large-dictionary codecs take #1 on both datasets — **`BLOCK_PREFIX_ONPAIR16` (`44.94 B`)** & **`BLOCK_PREFIX_OPT_FSST12` (`45.02 B`)** beat `BLOCK_PREFIX_OPT_FSST` (`46.40 B`) on `ZIPF_TEXT`, and flat **`ONPAIR_DP` (`47.30 B`)** / **`ONPAIR` (`47.37 B`, `12` objs)** & **`BLOCK_PREFIX_ONPAIR16` (`47.36 B`)** crush `BLOCK_PREFIX_OPT_FSST` (`50.41 B`) on `ZIPF_URL` while `ONPAIR` also hits faster (`299.0 ns` Zipf / `357.0 ns` uniform vs. `317.3 / 411.2 ns`). Order-preserving **`BLOCK_PREFIX_ONPAIR16_HOPE`** leads both (`47.34 B` `ZIPF_TEXT`, `51.07 B` `ZIPF_URL`).
  - **Zipf($\theta=0.99$) hit skew**: `ART_WORMHOLE_MAP` beats both `ART_MAP` and `ARENA_ART_MAP` on `ZIPF_TEXT` (`189.7 ns` Zipf / `250.4 ns` uniform) at `~18–43 B/ent` less heap, and L1-hot `JDK_HASH_MAP` (`17.0–17.5 ns`) edges out `SWISS_HASH_MAP` (`23.9–26.1 ns`) on hot Zipf hits while `SWISS_HASH_MAP` wins every miss.

### 3.18 Mutable Key-Absorbing, Suffix-HOPE ART-Backed Wormhole (`StringArtWormholeMap<V>`)
- **Motivation**: Bring `HybridArtDiskMap`'s per-leaf LCP + Suffix-HOPE compression into an in-memory, **100% mutable**, strictly ordered `Map<String, V>`, and directly compare converting from a live `StringArenaArtMap` (reusing ART prefix branch depths + extracting exact post-LCP suffix dictionaries) against pre-sampled bulk and dynamic `put()` builds.
- **Lean 4 Proofs** ([`formal/artwormhole/ArtWormhole/SuffixLeaf.lean`](../formal/artwormhole/ArtWormhole/SuffixLeaf.lean), 12/12 Lake jobs, 0 `sorry`s): proves 1-byte leaf SWAR fingerprint soundness (`swarSlotLookup_eq_fullSlotLookup`), per-leaf prefix + Suffix-HOPE order preservation (`prefix_encodedSuffix_order`), and ART subtree-folding LCP bound (`subtreeFold_lcp_ge_path`).
- **Architecture** ([`StringArtWormholeMap.java`](../src/main/java/io/github/maps/impl/wormhole/StringArtWormholeMap.java), [`StringArenaArtMap.java`](../src/main/java/io/github/maps/impl/art/StringArenaArtMap.java)):
  - Path-compressed Anchor ART over `~N/56` leaf anchors + doubly-linked 64-entry leaves storing one shared `byte[] prefix`, `byte[64] tags` (8-way SWAR fingerprints), single packed `int[] sufOffLen` (`(off << 12) | len`), and `byte[] sufArena` in 5 modes (`RAW`, `SUFFIX_HOPE_SC`, `SUFFIX_HOPE_ALM`, `SUFFIX_OPT_HOPE`, `SUFFIX_ONPAIR16_HOPE`) with `universalAscii = true` + seamless `RAW` upgrade on unseen UTF-8/NUL inserts.
- **Measured Outcome (full tables in [`docs/string-artwormhole-benchmark.md`](string-artwormhole-benchmark.md))**:
  - **All-time 1-level `STRING` (`37.22 B/ent`) & `URL` (`43.25 B/ent`) total-heap records — 100% mutable & ordered!**: `ART_PACK64:SUFFIX_ONPAIR16_HOPE` (`43.25 B/ent` `URL` — **5.23× smaller total / 7.72× no-val** vs `TreeMap`, **−12.36 B/ent** vs mutable `StringArenaArtMap`, and **−2.85 B/ent** smaller than even immutable `CSR:BLOCK_PREFIX_OPT_FSST` `46.10 B`!) and `ART_FOLD:SUFFIX_HOPE_ALM` (`43.37 B/ent`, `80.3 ms` conversion). On `ZIPF_TEXT` (`47.10 B`) and `ZIPF_URL` (`50.70 B`), it beats `StringArenaArtMap` (`71.53 / 78.86 B`) by **−24.4 to −28.2 B/ent** and beats every order-preserving immutable CSR map.
  - **ART-extracted vs. pre-sampled**: `fromStringArenaArt` builds **2×–6× faster** than `PRESAMP_BULK` (`27–120 ms` vs `88–361 ms`) with tighter heap (`URL` `43.37` vs `44.13 B`; `ZIPF_URL` `51.45` vs `52.51 B`), and **1.4×–1.6× smaller heap** than `PRESAMP_DYN` (`43.4–51.5 B` vs `63.5–78.7 B`).
  - **Fastest key-absorbing ordered full scan (`SAW_ART_RAW`: `5.28–5.98 ms`)**: **2.1× faster than `StringArenaArtMap`** and faster than immutable `SWISS_CSR_OPT_FSST` / `SWISS_CSR_ONPAIR` (`7.25–9.54 ms`), while beating `StringArenaArtMap` on `ZIPF_TEXT` & `ZIPF_URL` late misses (`325.3 / 411.5 ns`).

### 3.19 Adaptive Burst-ART (`BurstArtMap<V>`: Arena ART + `TAG_NODEWH` Burst Leaf)
- **Motivation**: Combine the best of `StringArenaArtMap` and `StringArtWormholeMap` inside a **single unified tree** (no two-tree lookup penalty, no tombstones, no Anchor ART): use the unused 3-bit node tag `7` (`TAG_NODEWH`) for a Wormhole-style SWAR burst leaf at the bottom of the ART, collapsing ~75–85% of bottom `Node4`/`Node1` pointer chases even with **zero HOPE compression (`RAW`)**.
- **Lean 4 Proofs** ([`formal/burstart/BurstArt/Model.lean`](../formal/burstart/BurstArt/Model.lean), 6/6 Lake jobs, 0 `sorry`s): proves unsorted `NodeWH` SWAR lookup soundness (`swarLookup_eq_fullLookup`), O(1) append/overwrite semantics (`whInsert_lookup`), single-step radix burst termination (`burst_strictly_smaller`), burst/fold lookup equivalence (`burst_lookup_equiv`, `fold_lookup_equiv`), and prefix-stripped lexicographic order preservation (`lexLt_append_left`).
- **Architecture & Two Key Optimizations** ([`BurstArtMap.java`](../src/main/java/io/github/maps/impl/art/BurstArtMap.java)):
  - Compact 2-array `NodeWH` (`Object[] vals` + single `byte[] buf` packing `[tags | sufOffLen | sufArena]`, ~64 B fixed overhead), unsorted `O(1)` append `put()`, 8-way SWAR `0 B/op` `get()`, `O(K)` radix `burst()` (`count == 1 → TAG_LEAF`, `count ≥ 2 → Node1 + NodeWH`), lazy on-demand sort, bottom-up `compact()`, and optional `compact(SuffixMode)`.
  - **Opt 1 (~1.25× smooth `NodeWH` growth)**: cut `BURST_64_DYN` dynamic heap by **−4.7 to −14.0 B/ent** (`STRING` `55.51 → 48.56 B`, `UUID` `84.70 → 70.74 B`, `ZIPF_TEXT` `80.28 → 69.74 B`, `ZIPF_URL` `91.81 → 79.52 B`), beating `StringArenaArtMap` dynamically on `STRING` and `ZIPF_TEXT` while building **1.5×–3.1× faster**.
  - **Opt 2 (raw-suffix SWAR tags + lazy HOPE encoding)**: slashed `BURST_64_COMPACT_HOPE` `getMissLate` by **2.6×–2.8×** (`UUID` `402.9 → 153.0 ns`, `ZIPF_TEXT` `1,012.6 → 364.8 ns`, `ZIPF_URL` `1,100.0 → 407.0 ns`), beating even raw `StringArenaArtMap` on late misses while compressed!
- **Measured Outcome (full tables in [`docs/burstart-benchmark.md`](burstart-benchmark.md))**:
  - **New all-around fastest mutable key-absorbing ordered `Map<String, V>` (`BURST_64_COMPACT` `RAW`)**: beats `StringArenaArtMap` on every latency, late-miss, scan, and 4/5 heap benchmarks (`44.14 B` `STRING`, `63.95 B` `UUID`, `63.81 B` `ZIPF_TEXT`, `71.28 B` `ZIPF_URL`; **`184.7 / 133.7 ns`** `UUID` hits, **`289.2 / 231.3 ns`** `ZIPF_TEXT` hits, **`102.4–212.4 ns`** `UUID`/`ZIPF_TEXT` late misses — **1.8×–1.95× faster**, and **`4.03–7.47 ms`** `forEach` — **1.7×–2.0× faster**), and even beats **immutable** `SWISS_CSR_ONPAIR` on `UUID` (**1.84×–2.08×**), `ZIPF_TEXT` hits, and all 4 full scans!

### 3.20 Pure Arena-ART Node-Geometry Study (`WideArenaArtMap<V>`: `Node8` SWAR, `Node32` SIMD, `Node64P`/`128P` `POPCNT`, `Node64V`)
- **Motivation**: Test whether replacing classic `Node4/16/48/256` with `Node8 (40 B, SWAR)`, `Node32 (160 B, 256b/2×128b SIMD)`, and `Node64P/128P (296/552 B, 256b bitmap + 4 B prefixCnt + 1 POPCNT)` or `Node64V (320 B, 64-lane SIMD)` improves memory, reads, or write/promotion speed on pure arena ART.
- **Lean 4 Proofs** ([`formal/art/Art/WideNodes.lean`](../formal/art/Art/WideNodes.lean), 12/12 Lake jobs, 0 `sorry`s): proves zero-padded SIMD/SWAR lane lookup (`simdLookup_eq_validLookup`, incl. `b = 0`) and single-`POPCNT` rank/monotonicity/in-bounds/insert-shift invariants (`fastPopcntRank_eq_countBelow`, `countBelow_setBit_gt`).
- **Key Findings (full tables in [`docs/wide-node-benchmark.md`](wide-node-benchmark.md))**:
  - **C2 & AVX2 insights**: Outlining `findChild` below C2's 325 B `FreqInlineSize` achieved `0–2 ns` parity with `StringArenaArtMap`; switching `Node32` from `ByteVector.SPECIES_256` to **`2 × ByteVector.SPECIES_128`** saved **12–20 ns/op** on Coffee Lake (same 64 B cache line, zero YMM/`vzeroupper` transition).
  - **Memory**: Dropping `Node4` (`WIDE_8_32_*`) adds `+4.1–9.4 B/ent` in pure ART due to 17k–29k bottom `Node4`s, whereas 5-tier **`HYBRID_4_8_32_128P_256`** beats classic ART on 4 of 5 datasets (`URL` `54.36 vs 55.61 B`, `ZIPF_TEXT` `70.24 vs 71.53 B`, `ZIPF_URL` `76.50 vs 78.86 B`, `DENSE_ASCII94` `56.21 vs 59.33 B`) by eliminating **100% of `Node48`s** and shrinking 70–79% of `Node16`s to `Node8`.
  - **`POPCNT` vs. 64-lane SIMD**: `Node128P`/`Node64P` clearly beat `Node64V` on `DENSE_ASCII94` (smaller, faster hits, and **14 ns faster late misses**: `113.0` vs `127.1 ns`).
  - **Writes & Promotions**: Fewer promotions yield a modest **~5–7% speedup on `ZIPF_TEXT`** (`buildDynamic` `31.3 vs 32.9 ms`, `putUpdateExisting` `510 vs 552 ns`, `removeAndReinsert` `1,155 vs 1,226 ns`) and lowest `buildDynamic` GC allocation in `HYBRID`, but arena promotions are already zero-allocation L1 copies (`< 0.1 ms` total), while `Node16`'s 1-CL packing (`UUID` `142.7 vs 159 ns`) and `Node48`/`Node256`'s non-shifting `DENSE_ASCII94` churn (`445 vs 492–506 ns`) keep classic `Node4/16/48/256` competitive on latency.
  - **`WideBurstArtMap<V>` (`Node8/32/128P/256 + TAG_NODEWH`, full tables in [`docs/burstart-benchmark.md`](burstart-benchmark.md#6-wideburstartmapv-node832128p256--tag_nodewh-head-to-head))**: Combining the 4-tier wide ladder with `TAG_NODEWH = 7` eliminates pure ART's `Node4` regression (since `NodeWH` already collapsed 99% of `Node4`s!). `WIDE_BURST_64_COMPACT` sweeps `ZIPF_TEXT` (`62.47 vs 63.81 B`, `285.7 vs 292.1 ns` uniform, `224.8 vs 230.8 ns` Zipf, `206.1 vs 215.8 ns` late miss) and beats `BURST_64_COMPACT` on `ZIPF_URL` (`70.12 vs 71.28 B`, `363.1 vs 370.3 ns`) & `DENSE_ASCII94` (`49.74 vs 50.20 B`) memory, while `BURST_64_COMPACT` keeps a ~10–15 ns edge on `UUID`/`DENSE_ASCII94`. Adding **`deferredFold`** bulk-build mode (`put()` as pure Arena-ART → single-pass `compact()`) cuts build allocation **6×** (`4.1–5.0 MB` vs `24.7–30.7 MB`) and matches `StringArenaArtMap` insert speed (`13.8–45.2 ms`), delivering compacted `NodeWH` trees in roughly the same wall-clock time as uncompacted eager `put()`.
  - **`PopcntBurstArtMap<V>` (Variable-Capacity `NodeP` + `TAG_NODEWH`, full tables in [`docs/burstart-benchmark.md`](burstart-benchmark.md#7-variable-capacity-nodep-popcntburstartmapv--zero-simd-swar8_varp-sweeps-memory))**: Exploiting the fact that `findChild(TAG_NODEP)` never reads `cap`, a single 4-byte-aligned bump arena (`40 + count×4 B`, trimmed on `compact()`) handles any fanout up to 256 under **one** tag. Zero-SIMD **`SWAR8_VARP`** (`Node8` SWAR + Variable `NodeP(9..256)` + `NodeWH`, using only **6 of 8 tags**) **sweeps all 5/5 datasets on memory** (`UUID 63.76 B`, `URL 55.95 B`, `ZIPF_TEXT 62.20 B`, `ZIPF_URL 69.67 B`, `DENSE_ASCII94 49.47 B`) while beating `WideBurstArtMap` (`Node32` SIMD) on `UUID` (`182.7` vs `189.7 ns`, late miss `97.9` vs `116.8 ns`), `ZIPF_TEXT` (`274.2 / 224.2 / 200.4 ns`), and `DENSE_ASCII94` (`133.7 / 103.6 / 66.0 ns`).
  - **`BitmapBTreeMap<V>` (`NodePR` + `NodeWH` Bitmap B-Tree, Lean 4 [`formal/bitmapbtree/`](../formal/bitmapbtree/), full tables in [`docs/burstart-benchmark.md`](burstart-benchmark.md#8-bitmapbtreemapv-nodepr--nodewh-bitmap-b-tree))**: Standalone two-node-type range-bitmap B-Tree (`KIND_NODEPR` inclusive-rank routing + `KIND_NODEWH` flat leaf). Achieves **63.9%–68.4% dynamic leaf fill** (`3×–5×` fewer leaves than `SWAR8_VARP`), beats `BURST_64_DYN` and `SWAR8_VARP_DYN` on **dynamic memory across all 5/5 datasets** (`URL 52.35 B`, even beating compacted `SWAR8_VARP_COMPACT` `55.95 B`), and runs `iterateForEach` **1.23×–1.84× faster** (`2.36–4.94 ms` vs `3.54–6.28 ms`), while `SWAR8_VARP` stays faster on uniform-key point lookups.

---

## 4. Negative-Result Experiment: Applying Funnel Hashing to Wormhole's `MetaTrieHT`

### Hypothesis
Because Wormhole's `MetaTrieHT` is read-heavy with ~50% misses during longest-prefix binary search, replacing its 50%-load linear-probing `MetaNode[]` table with a ~85%-load `beta = 16` SWAR Funnel table (`byte[] ctrl` + `MetaNode[]`) might shrink memory and reduce `MetaNode` pointer chases on misses.

### Experimental Results (`WORMHOLE_MAP`, JDK 25)

| Metric | Baseline Linear Probing (50% load) | Funnel v1 (`L0 = 33%`, uninlined) | Funnel v2 (`L0 = 50%`, C2-inlined L0) | Delta (Linear → Funnel v2) |
|---|---:|---:|---:|---:|
| **JOL Overhead (`INT` 65k)** | 13.03 B/ent | 12.97 B/ent | **12.97 B/ent** | -0.06 B/ent (-4.1 KB, -0.5%) |
| **JOL Overhead (`STR` 65k)** | 14.65 B/ent | 14.52 B/ent | **14.52 B/ent** | -0.13 B/ent (-8.3 KB, -0.9%) |
| **`getHit` `INT` 1,024** | 75.2 ns | 90.8 ns | 75.5 ns | +0.3 ns (tie) |
| **`getHit` `INT` 65,536** | **151.8 ns** | 237.0 ns | 220.3 ns | **+68.5 ns (1.45× slower)** |
| **`getHit` `STR` 1,024** | **131.4 ns** | 186.6 ns | 169.0 ns | **+37.6 ns (1.29× slower)** |
| **`getHit` `STR` 65,536** | **219.3 ns** | 320.3 ns | 287.7 ns | **+68.4 ns (1.31× slower)** |
| **`getMiss` `INT` 65,536** | **134.3 ns** | 221.4 ns | 204.7 ns | **+70.4 ns (1.52× slower)** |
| **`getMiss` `STR` 65,536** | **118.4 ns** | 209.7 ns | 184.1 ns | **+65.7 ns (1.55× slower)** |
| **`iterateForEach` 65k (`INT`/`STR`)** | 40.6 / 41.8 µs | 39.6 / 40.7 µs | ~40 µs | unchanged *(leaves only)* |

### Root-Cause Analysis
1. **Cache-residency asymmetry**: At `65,536` map entries, Wormhole only creates ~2,000–4,500 `MetaNode`s (~16–32× fewer than map entries). Even at 50% load, the linear-probing `MetaNode[]` array is only **16–32 KB** — already L1d/L2-resident.
2. **Negligible memory leverage**: ~85% of `MetaTrieHT`'s footprint lives inside the 80-byte `MetaNode` objects, not the `MetaNode[]` pointer table. Compressing `MetaNode[]` from 50% → 85% load only saved **4.1–8.3 KB (< 0.9%)** of total map memory.
3. **Multiplicative per-probe overhead**: Wormhole's binary search calls `getNode8`/`getNode16` **3–5 times per `get()`** with ~50% misses.
   - 50%-load linear probing executes ~6 instructions (`hash & mask`, immediate `null` exit on half of misses, ~1.5 probes avg, trivially C2-inlined).
   - Funnel Hashing greedily fills Level 0 toward ~95–100% occupancy, forcing misses to cascade into Levels 1–2 and execute `fastRange32` + 2×64-bit SWAR masks + branches **3–5× per lookup**.
   - Splitting `getNode8Slow`/`getNode16Slow` out of the hot path for C2 inlining and widening Level 0 from 33% → 50% recovered **15–33 ns**, confirming both C2 inlining and greedy Level-0 saturation as the exact bottlenecks, yet linear probing still led by **1.31×–1.55×** at 65k.

### Decision
**Reverted `MetaTrieHT` in `WormholeMetaTrie.java` back to 50%-load linear probing with backward-shift deletion** to preserve Wormhole's `151.8 / 219.3 ns` read latency. This prediction was directly validated in Section 3.8: flattening `MetaNode`s + leaves + anchors into `byte[][]` slabs in `ARENA_WORMHOLE_MAP` cut memory by **18%–29%** (`10.63 B/ent` `INT`, `11.87 B/ent` `STR`) and objects by **~110×** (`66–79` total objects).

---

## 5. Practical Selection Guide

| Workload Priority | Best Variant in Repo | Why |
|---|---|---|
| Tightest memory + fast reads/high-load misses (no pow-2 sawtooth) | **`CUCKOO_HASH_MAP`** | **10.00 B/ent** (3 objects) at every `N`, strictly ≤ 2 probes, beats `HashMap` at `65k` & `900k` misses (`59.0 ns` `INT` / `75.8 ns` `STR`), `CUCKOO_080` leads `1M` hits (`71.6 / 86.5 ns`), `0 B/op` tombstone-free churn |
| Fastest `1k`/`65k`/`512k` reads & 50%-load `1M` misses | **`SWISS_HASH_MAP`** | `9.4 / 7.2 ns` @ 1k, `20.5 / 14.6 ns` @ 65k, `42.0 / 48.1 ns` 1M misses (**1.88×** faster than `HashMap`), 3 objects, `0 B/op` churn |
| Strict No-Reordering at 90% density + fastest compact bulk build | **`FUNNEL_HASH_MAP`** | **10.01 B/ent** (5 objects), `4.75 ms` presized 65k build (`656 KB`), strict slot stability |
| Tombstone-free No-Reordering + fast unordered `forEach` | **`ELASTIC_HASH_MAP`** | **10.13 B/ent** (7 objects), `81.5 µs` `forEach`, zero tombstones |
| Fastest dynamic/presized one-shot build (memory unconstrained) | `JDK_HASH_MAP` | `4.30 ms` presized / `7.68 ms` dynamic build @ 65k, 40 B/ent |
| Ordered map with fastest `INT`/`STR` hit/`UUID` reads, builds & `0 B/op` churn | **`ARENA_ART_MAP`** | **`54.6 / 44.3 ns`** `INT`, **`121.8 ns`** `STR`, **`107.0 / 134.9 ns`** `UUID` (`ByteVector` `Node16`), **`0 B/op`** churn, **`19.65–20.59 B/ent`** (**72–79 GC objects**) |
| Ordered map with fastest `STR` miss & deep-prefix (`URL`) lookups | **`ART_MAP`** | **`17.6 ns`** `STR` miss, **`194.6 / 214.5 ns`** 127 B `URL` (**2.9×** faster than `HOT`, **4.2–4.9×** faster than `TreeMap`) via single-jump optimistic `prefix8` |
| Immutable `Map<String, V>` with absolute minimum **total heap** + fast scans (`URL`/`STR`/`UUID`/`SFDC`) | **`SwissCsrStringMap<V>`** (`BLOCK_PREFIX_OPT_FSST` / `BLOCK_PREFIX_FSST`) | **All-time 1-level total-heap records** in just **14 objs**: **46.10 B** `URL` (**4.91×** vs `TreeMap`), **37.90 B** `STR`, **48.65 B** `UUID`, **37.99 B** `SFDC`, `167–290 ns` hits (`0 B/op`), **`68–78 ns` misses**, **`4.6–6.6 ms`** full `forEach` (**5.9×–12.8× faster** than HOPE) |
| Immutable `Map<String, V>` with strictly **order-preserving** encoded keys (flat or block-prefix HOPE) | **`SwissCsrStringMap<V>`** (`ONPAIR16_HOPE` / `BLOCK_PREFIX_OPT_HOPE`) | **All-time flat `URL` record**: **`ONPAIR16_HOPE`** hits **50.43 B/ent** on `URL` (**−18.28 B/ent** vs `HOPE_ALM`, **−7.06 B/ent** vs `OPT_HOPE_12`, smaller than even unbounded `ONPAIR_DP`!) with 41–62% faster scans (`51.9 ms`); `BLOCK_PREFIX_OPT_HOPE` (`47.37 B`) & `BLOCK_PREFIX_ONPAIR16_HOPE` (`47.54 B`, `31.4 ms` scan) lead order-preserving block CSR |
| Flat (no-block-prefix) fast random-access `URL` compression | **`SwissCsrStringMap<V>`** (`ONPAIR`, ≤128 B tok) | **53.03 B/ent** (`12` objs), **`306.8 ns` `URL` hits (`0 B/op`)** (**40% faster** than flat `OPT_FSST`), **`7.94 ms` `URL` scans** (**6.5×–10.6× faster** than HOPE) |
| Immutable `Map<String, V>` zero-encoding speed + minimal objects | **`SwissCsrStringMap<V>`** (`BLOCK_PREFIX_RAW`) | **11 objs**, `39.8–56.4 B/ent` (`STR`/`SFDC`/`URL`), **`119–215 ns`** hits (**2.0×** faster than `StringArenaArtMap` on `URL`), `64–74 ns` misses, `3.4–4.0 ms` sorted `forEach`, `8–21 ms` freeze |
| Pure-ordered immutable `Map<String, V>` (HOPE ART, no hash index) | **`HopeImmutableArtMap<V>`** (`Node1`-guided freeze) | `toHopeImmutableArtMap`: **44.3–52.9 B/ent** across all 4 types (**2.0× faster** `URL` `ALM` freeze than sampling: `102 ms`), `0 B/op` lookups, pure trie ordering |
| Mutable key-absorbing ordered `Map<String, V>` (all-around fastest reads, late misses, dynamic puts & scans) | **`BurstArtMap<V>`** (`B = 64`, `RAW` / `compact()`) | **New mutable ordered speed champion (zero HOPE!)**: beats `StringArenaArtMap` on every read/late-miss/scan & 4/5 heap benchmarks (`184.7 / 133.7 ns` `UUID`, `289.2 / 231.3 ns` `ZIPF_TEXT` — **beating even immutable `SWISS_CSR_ONPAIR`!**; **1.8×–1.95× faster** late misses; **1.7×–2.0× faster** scans; **1.5×–3.1× faster** dynamic build; `44.1–71.3 B/ent` `RAW`, `39.2–55.4 B/ent` with `ONPAIR16_HOPE`) |
| Mutable key-absorbing ordered `Map<String, V>` (absolute minimum heap & fastest `RAW` scans) | **`StringArtWormholeMap<V>`** (`fromStringArenaArt`) | **All-time 1-level `STRING` (`37.22 B`) & `URL` (`43.25 B`, 5.23× vs `TreeMap`) records — 100% mutable!** Beats `StringArenaArtMap` by **−24 to −28 B/ent** on `ZIPF_TEXT` (`47.10 B`) & `ZIPF_URL` (`50.70 B`); `RAW` scans in **`3.61–6.86 ms`** |
| Mutable key-absorbing ordered `Map<String, V>` (fewest GC objects & zero-sort freeze staging) | **`StringArenaArtMap<V>`** | Drops `String` objects completely in **122–185 objs** (`55.6 B/ent` `URL`), converts cleanly in one zero-sort pass into `BurstArtMap`, `StringArtWormholeMap`, `SwissCsrStringMap`, or `HopeImmutableArtMap` |
| All-around immutable 2-level `Map<String, Map<String, V>>` (fast lookups + scans) | **`SwissCsrTwoLevelMap<V>`** | `STRING`: **`75–109 ns`** hits (`0 B/op`), **all-time record `0.039 / 0.074 / 0.479 µs`** (`0 B/op`) `iterateSubMap`, smaller than `HashMap<HashMap>` & `SWISS_2LEVEL`; `PACKED_RAW`: **47.8–50.9 B/ent** (`12–14` objs), `231–249 ns` hits; `HOPE_ALM`: **34.9–36.7 B/ent** (`41–43` objs), `41–117 ns` `missK1` |
| Absolute minimum heap 2-level `Map<String, Map<String, V>>` (immutable) | **`HopeCsrTwoLevelMap<V>`** | `HOPE_ALM`: **30.7–33.5 B/ent** total (**14.7–17.5 B** no-val, **39 objs** — **5.1× smaller total / 8.8× no-val** than `HashMap<HashMap>`); `RAW`: **42.0–49.5 B/ent** (**10 objs**), `310–388 ns` `LONG_BE` SWAR hits (`0 B/op`) |
| Mutable / ordered 2-level `Map<String, Map<String, V>>` (compact + fast direct hits) | **`TwoLevelArenaArtMap<V>`** | Single flat key-absorbing ART with zero-copy `SubMapView` (`0 B/op` via C2): **41.8–56.1 B/ent** (**~3× smaller total** than `HashMap<HashMap>`, **113–173** objs), fastest mutable ordered `getDirectHit` & `missK2` |
| Mutable unordered 2-level `Map<String, Map<String, V>>` | **`SWISS_2LEVEL`** | `42–68 ns` hits, **2.6×–3.1× faster `iterateSubMap`** than `HashMap<HashMap>` (`0.42 / 5.19 µs`, `0 B/op`), 18% smaller on balanced/dense shapes |
| Ordered map with tightest memory (all 5 key types), lowest dynamic-build alloc & fast scans | **`ART_WORMHOLE_MAP`** | **10.11–10.32 B/ent** (`INT`/`STR`/`UUID`/`SFDC`), **12.01 B/ent** (`URL`, `12.48 B` @ 1k — beats `HOT`!), **`1.03 MB`** dynamic 65k alloc, `91.3 ns` `INT` / `338.9 ns` `URL` hits (**2.5×** vs hash Wormhole), **`42.7 µs`** `forEach`, `0 B/op` churn |
| Ordered map with fewest GC-traced objects (near-zero GC graph) | **`ARENA_WORMHOLE_MAP`** | **66–79** total structural heap objects at `65k` (vs `1.2k–1.4k` in `ART_WORMHOLE_MAP` and `65k` in `TreeMap`), `10.63–11.87 B/ent` (`INT`/`UUID`/`STR`/`SFDC`), `45 µs` `forEach`, `0 B/op` churn |
| Ordered map with absolute fastest full scan | **`WORMHOLE_MAP`** | **40.6 µs** sorted `forEach` (36× faster than `TreeMap`), 13.03 / 14.65 B/ent, `0 B/op` churn *(dominated elsewhere by `ART_WORMHOLE_MAP`)* |
| Concurrent unordered map (2.4×–4.1× smaller heap, zero-GC churn, fast scans & read-heavy `1M`) | **`ConcurrentSwissHashMap`** | **`20.0 B/ent` (`8` heap objects vs `65k–1M` in CHM)**, **`0.001 B/op` churn** (vs `32 B/op`), **2.1× faster `forEach`**, beats `ConcurrentHashMap` at 8T on `65k` `INT` hits/misses/readHeavy/churn (**`204.3 ops/µs`** miss) & `1M` `readHeavy95` (**`61.7` vs `45.1` — 1.37×**), Lean 4 verified |
| Concurrent ordered map (highest multi-thread throughput & churn) | **`ConcurrentArtOlcMap`** | **4.0×–10.7× faster than `ConcurrentSkipListMap`** at 8T (`54.9 / 18.8 / 11.5 ops/µs` hits, `48.8` `INT` updates = 83% of `ConcurrentHashMap`, `10.1 / 4.7 / 1.9` churn), `0 B/op` reads/updates, Lean 4 verified |
| Concurrent ordered map (minimum heap, fewest GC objects & zero-GC churn) | **`ArenaConcurrentArtOlcMap`** | **28.5–33.1 B/ent** in **`160–182` objects** (**~600× fewer objs** and smaller than both `ConcurrentSkipListMap` & `ConcurrentHashMap`), leads 8T `STRING` hits (`21.5 ops/µs`) & `STRING`/`URL` updates (`16.0 / 10.5 ops/µs`), **`~0.01–0.03 B/op` GC on 100% churn** |

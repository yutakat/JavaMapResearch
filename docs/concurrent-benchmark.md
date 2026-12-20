# Concurrent Map Benchmark: ART-OLC & ConcurrentSwissHashMap vs. `ConcurrentSkipListMap` & `ConcurrentHashMap`

This report documents the formal verification, implementation, optimization, OpenJDK **JOL** memory analysis, and multi-threaded (**1, 4, and 8 threads**) OpenJDK **JMH `-prof gc`** benchmarks for our three concurrent `ConcurrentMap<K, V>` implementations:

1. **`CONCURRENT_SWISS`** ([`ConcurrentSwissHashMap.java`](../src/main/java/io/github/maps/impl/openaddr/ConcurrentSwissHashMap.java)) — Unordered lock-free optimistic-read **Concurrent SwissTable** with co-located 16-byte group metadata (`ctrl64` + 64-bit `verLock64`), zero-`verLock` `getMiss` fast path, C2-inlined Probe-0 `put`/`remove`, home-group serialization + ascending 2-lock overflow, Abseil `WasNeverFull` `0 B/op` smart delete, and cooperative 64-group stride resizing.
2. **`CONCURRENT_ART_OLC`** ([`ConcurrentArtOlcMap.java`](../src/main/java/io/github/maps/impl/art/ConcurrentArtOlcMap.java), [`OlcArtNode.java`](../src/main/java/io/github/maps/impl/art/OlcArtNode.java)) — Ordered object-graph ART-OLC (Leis et al., DaMoN 2016) with 64-bit `volatile long versionLock`, optimistic `prefix8` fast-path updates, lock-free `Leaf.value` CAS, flat-stack `forEach`, and `LongAdder` size tracking.
3. **`ARENA_CONCURRENT_ART_OLC`** ([`ArenaConcurrentArtOlcMap.java`](../src/main/java/io/github/maps/impl/art/ArenaConcurrentArtOlcMap.java)) — Ordered arena-packed ART-OLC using chunked `byte[][]` slabs (`N4`/`N16`/`N48`/`N256`), 128-bit `ByteVector` SIMD `Node16`, parallel `int[][]` 32-bit monotonic `versionLock` arrays, flat `Object[][] leafKV` + `int[][] leafVer`, and a lazy 16-stripe cache-line-padded `FreeStripePool` for zero-GC-allocation slot recycling.

Baselines:
- `JDK_CONCURRENT_SKIPLIST` — `java.util.concurrent.ConcurrentSkipListMap` (concurrent ordered baseline)
- `JDK_CONCURRENT_HASH_MAP` — `java.util.concurrent.ConcurrentHashMap` (concurrent unordered baseline)

---

## 1. Environment & Formal Verification

- **Hardware / JVM**: Linux x86-64, Intel Core i7-9750H (6C/12T; 12 MiB L3; AVX2, BMI1, BMI2), OpenJDK 25.0.5.1 (`--add-modules jdk.incubator.vector -Xms2g -Xmx2g`).
- **Benchmark Harness**: [`ConcurrentOrderedMapBenchmark.java`](../src/main/java/io/github/maps/bench/ConcurrentOrderedMapBenchmark.java) (`N = 65,536`, `keyType ∈ {INTEGER, STRING, URL}`, `-t 1/4/8 -wi 2 -w 300ms -i 3 -r 500ms -f 1 -prof gc`, plus warmed-up `-wi 5 -w 500ms` for 8-thread `churnRemoveReinsert` so C2 compiles `putInternal`/`removeInternal` before measurement).
- **Lean 4 Formal Model** ([`formal/artolc/`](../formal/artolc/)): **12/12 Lake jobs, 0 errors, 0 warnings, 0 `sorry`s**, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`):
  - [`ArtOlc/VersionLock.lean`](../formal/artolc/ArtOlc/VersionLock.lean): 2-bit state (`LOCKED = 0x1`, `OBSOLETE = 0x2`) + monotonic version counter (`writeUnlock_clean_and_strict`, `writeUnlockObsolete_sets_obsolete`).
  - [`ArtOlc/LockCoupling.lean`](../formal/artolc/ArtOlc/LockCoupling.lean): Optimistic parent→child lock coupling (`lockCoupling_depth_consistent`), obsolescence blocking (`obsolete_blocks_all_future_reads`), and strict top-down depth-ordered locking (`topDown_no_cycle` — deadlock freedom).
  - [`ArtOlc/LeafProtocol.lean`](../formal/artolc/ArtOlc/LeafProtocol.lean): Linearizable lock-free leaf value CAS vs. `remove` (`putUpdate_then_remove`, `remove_then_putUpdate`, `get_valid_implies_not_yet_removed`).
  - [`ArtOlc/ArenaReuse.lean`](../formal/artolc/ArtOlc/ArenaReuse.lean): Safe zero-EBR free-list slot recycling (`OBSOLETE (4k+2)` → `LOCKED|OBSOLETE (4k+3)` → clean `(4k+4)` — `beginRealloc_blocks_readers`, `finishRealloc_clean_and_strict`, `reallocated_slot_invalidates_stale_reader`).
- **Lean 4 Formal Model — `ConcSwiss`** ([`formal/concswiss/`](../formal/concswiss/)): **10/10 Lake jobs, 0 errors, 0 warnings, 0 `sorry`s**, standard axioms only:
  - [`ConcSwiss/GroupLock.lean`](../formal/concswiss/ConcSwiss/GroupLock.lean): 64-bit per-group `verLock` (`LOCKED = 0x1`, `MOVED = 0x2`, 62-bit monotonic version — `lockGroup_sets_locked`, `unlockGroup_clean_and_strict`, `moved_blocks_all_writes`, `no_write_if_version_unchanged`).
  - [`ConcSwiss/ProbeOrder.lean`](../formal/concswiss/ConcSwiss/ProbeOrder.lean): Home-group key serialization (`homeGroup_serializes_same_key`), strict ascending 2-lock deadlock freedom (`ordered_two_lock_no_deadlock`), and Abseil `WasNeverFull` monotonic-`EMPTY`-elimination (`delete_never_creates_empty_in_full_group`, `insert_preserves_no_empty`).
  - [`ConcSwiss/Migration.lean`](../formal/concswiss/ConcSwiss/Migration.lean): Cooperative 64-group stride partitioning (`strides_disjoint`), publication safety (`published_oldTab_completely_frozen`), and wait-free reads on `MOVED` groups during resize (`moved_group_wait_free_readable`).
- **Correctness Stress Tests**: [`ConcurrentArtOlcMapTest.java`](../src/test/java/io/github/maps/impl/art/ConcurrentArtOlcMapTest.java), [`ArenaConcurrentArtOlcMapTest.java`](../src/test/java/io/github/maps/impl/art/ArenaConcurrentArtOlcMapTest.java), & [`ConcurrentSwissHashMapTest.java`](../src/test/java/io/github/maps/impl/openaddr/ConcurrentSwissHashMapTest.java) — sequential oracle fuzzing, concurrent `ConcurrentMap` atomic contract tests (`putIfAbsent`/`remove(k,v)`/`replace`), 8-thread mixed read/write/remove/resize/scan stress, deep-prefix URL split/collapse stress, and 8-thread 4-bucket adversarial hash-collision overflow deadlock-freedom stress.

---

## 2. Architecture Deep Dive: Why 4-Byte `int[][] vers` (Not 2-Byte `short`)

During design of `ArenaConcurrentArtOlcMap`, we evaluated shrinking `versionLock` from 8 bytes (`long`) down to **2 bytes (`short`)** vs. **4 bytes (`int`)**:

1. **Why 2-byte (`short`) `versionLock` is unsafe**:
   - The OLC version counter counts **cumulative writes** to a node during a single stalled reader's preemption window — *not* concurrent threads.
   - Reserving 2 bits for `LOCKED|OBSOLETE` leaves **14 bits = 16,384 writes**. At ~5M writes/sec on a hot upper node, 14 bits wrap in **~3.3 ms** — shorter than a single Linux CFS scheduling quantum (~4–6 ms) or minor GC pause, creating a real ABA hazard where a preempted reader validates `v == v + 2^16` and reads torn state.
   - Furthermore, on OpenJDK 25:
     - `MethodHandles.byteArrayViewVarHandle(int[].class, ...)` throws `UnsupportedOperationException: getAcquire` on `byte[]` (the JMM only guarantees 1-byte alignment on `byte[]`).
     - x86-64 lacks native 16-bit `VarHandle` CAS on `short[]`.
2. **Why parallel 4-byte `int[][] vers` wins on both safety and density**:
   - Native hardware 32-bit `MOV` / `LOCK CMPXCHG` via `MethodHandles.arrayElementVarHandle(int[].class)`.
   - 30-bit generation counter (**1.07 billion writes** before wraparound = >20–200 s of uninterrupted hot-node hammering).
   - Pulling `versionLock` out of the `byte[]` slab shrinks every node slab header to an 8-byte-aligned **16 bytes** (`[0..7] prefix8`, `[8..11] (count << 23) | prefixLen`, `[12..15] keys4`), giving compact strides (`N4=32 B`, `N16=96 B`, `N48=472 B`, `N256=1040 B`) and letting `VectorNode16Helper.findChildNode16(slab, base + 16, b)` run directly on the `Node16` key lanes.
   - Combined with `Object[][] leafKV` (`8 B/ent`) + `int[][] leafVer` (`4 B/ent`) and lazy 16-stripe `FreeStripePool`, `ArenaConcurrentArtOlcMap` beats `ConcurrentSkipListMap` in **both** bytes and object count (~600× fewer objects).

---

## 3. OpenJDK JOL Structural & Total Heap Memory

Measured with `ConcurrentOrderedMapBenchmark.main` (OpenJDK 25, CompressedOops):

### `N = 65,536` (Steady-State Footprint)

| KeyType | Variant | Total Heap (B/ent) | Structural Ovh (B/ent) | Structural Objects | vs. SkipList (Bytes / Objs) |
|---|---|---:|---:|---:|---|
| **`INTEGER`** | **`ARENA_CONCURRENT_ART_OLC`** | **60.51** | **28.51** | **160** | **−21% bytes / 615× fewer objs** |
| | `JDK_CONCURRENT_SKIPLIST` | 68.06 | 36.06 | 98,454 | baseline |
| | `CONCURRENT_ART_OLC` | 75.42 | 43.42 | 83,719 | +20% bytes / 1.18× fewer objs |
| | `JDK_CONCURRENT_HASH_MAP` | 80.00 | 48.00 | 65,538 | +33% bytes |
| **`STRING`** | **`ARENA_CONCURRENT_ART_OLC`** | **109.22** | **29.22** | **166** | **−19% bytes / 593× fewer objs** |
| | `JDK_CONCURRENT_SKIPLIST` | 116.06 | 36.06 | 98,465 | baseline |
| | `JDK_CONCURRENT_HASH_MAP` | 128.00 | 48.00 | 65,538 | +33% bytes |
| | `CONCURRENT_ART_OLC` | 129.07 | 49.07 | 92,950 | +36% bytes |
| **`UUID`** | **`ARENA_CONCURRENT_ART_OLC`** | **125.22** | **29.22** | **166** | **−19% bytes / 593× fewer objs** |
| | `JDK_CONCURRENT_SKIPLIST` | 132.05 | 36.05 | 98,438 | baseline |
| | `JDK_CONCURRENT_HASH_MAP` | 144.00 | 48.00 | 65,538 | +33% bytes |
| | `CONCURRENT_ART_OLC` | 145.02 | 49.02 | 92,891 | +36% bytes |
| **`SFDC_ID18`** | **`ARENA_CONCURRENT_ART_OLC`** | **113.07** | **33.07** | **182** | **−8% bytes / 539× fewer objs** |
| | `JDK_CONCURRENT_SKIPLIST` | 115.95 | 35.95 | 98,168 | baseline |
| | `JDK_CONCURRENT_HASH_MAP` | 128.00 | 48.00 | 65,538 | +34% bytes |
| | `CONCURRENT_ART_OLC` | 128.52 | 48.52 | 86,155 | +35% bytes |
| **`URL`** | **`ARENA_CONCURRENT_ART_OLC`** | **216.73** | **30.23** | **172** | **−20% bytes / 582× fewer objs** |
| | `JDK_CONCURRENT_SKIPLIST` | 222.42 | 37.84 | 100,099 | baseline |
| | `JDK_CONCURRENT_HASH_MAP` | 234.51 | 48.00 | 65,538 | +27% bytes |
| | `CONCURRENT_ART_OLC` | 236.80 | 50.29 | 93,940 | +33% bytes |

*Note on small `N = 1,024`*: Arena chunk pre-allocation (`LEAF_CHUNK=2048`, `N4_CHUNK=1024`, `N16_CHUNK=256`, `N48_CHUNK=64`, `N256_CHUNK=32`) costs `87.1–149.5 B/ent` in `29–33` objects at `N = 1,024`, amortizing smoothly down to **`28.5–33.1 B/ent`** by `N = 65,536`.

---

## 4. Optimization Delta (`CONCURRENT_ART_OLC` Before → After vs. Arena)

Two targeted optimizations were applied to `ConcurrentArtOlcMap` and carried directly into `ArenaConcurrentArtOlcMap`:
1. **`tryFastUpdateExisting`**: Optimistic `prefix8` descent + `Leaf.value` CAS for `put` on existing keys, skipping full `URL` prefix re-verification when the key already exists.
2. **Flat-Stack `forEach`**: Replaced per-node recursive `Object[]` snapshot allocations (`1.67–1.99 MB/scan`) with a reusable flat DFS stack + `int[256]`/`Object[256]` scratch arrays (`3.14–4.18 KB/scan`).

| Workload (`N = 65,536`) | `CONCURRENT_ART_OLC` (Before) | `CONCURRENT_ART_OLC` (After) | `ARENA_CONCURRENT_ART_OLC` | Delta |
|---|---:|---:|---:|---|
| **`putUpdate100` URL (1T)** | `1.205 ops/us` | **`2.746 ops/us`** | **`2.780 ops/us`** | **2.28× / 2.31×** |
| **`putUpdate100` URL (4T)** | `3.056 ops/us` | **`6.398 ops/us`** | **`6.548 ops/us`** | **2.09× / 2.14×** |
| **`putUpdate100` URL (8T)** | `4.371 ops/us` | **`9.541 ops/us`** | **`10.511 ops/us`** | **2.18× / 2.40×** |
| **`iterateForEach` INT (1T)** | `2,343.7 µs` (`1.67 MB`) | **`1,527.8 µs`** (`4.18 KB`) | `1,728.4 µs` (**`3.14 KB`**) | **1.53× faster, ~400–530× less GC** |
| **`iterateForEach` STR (1T)** | `2,067.4 µs` (`1.90 MB`) | **`1,598.5 µs`** (`4.18 KB`) | `1,648.1 µs` (**`3.14 KB`**) | **1.29× faster, ~450–600× less GC** |
| **`iterateForEach` URL (1T)** | `2,194.4 µs` (`1.99 MB`) | **`1,425.7 µs`** (`4.18 KB`) | `1,611.9 µs` (**`3.14 KB`**) | **1.54× faster, ~480–635× less GC** |

*(For reference, `JDK_CONCURRENT_SKIPLIST` `iterateForEach` runs in `1,087–1,091 µs` (`31 B/op`) via its lock-free leaf linked list, and `JDK_CONCURRENT_HASH_MAP` runs in `1,185–1,207 µs` (`33 B/op`).)*

---

## 5. Multi-Threaded JMH Throughput & GC Allocation (`N = 65,536`)

All throughput values are in **`ops/µs` (millions of ops/sec, higher is better)** with normalized GC allocation (`B/op` from `-prof gc`).

### 5.1 Single-Threaded (`-t 1`)

| Workload | KeyType | `CONCURRENT_ART_OLC` | `ARENA_CONCURRENT_ART_OLC` | `JDK_CONCURRENT_SKIPLIST` | `JDK_CONCURRENT_HASH_MAP` | Best ART vs. SkipList |
|---|---|---:|---:|---:|---:|---:|
| **`getHit`** | `INTEGER` | **14.36** (`0 B`) | 13.74 (`0 B`) | 1.75 (`0 B`) | 38.09 (`0 B`) | **8.21×** |
| **`getHit`** | `STRING` | 5.56 (`0 B`) | **5.98** (`0 B`) | 0.99 (`0 B`) | 29.29 (`0 B`) | **6.04×** |
| **`getHit`** | `URL` | **3.20** (`0 B`) | 3.11 (`0 B`) | 0.59 (`0 B`) | 31.48 (`0 B`) | **5.41×** |
| **`getMiss`** | `INTEGER` | **18.57** (`0 B`) | 17.82 (`0 B`) | 1.63 (`0 B`) | 47.41 (`0 B`) | **11.42×** |
| **`getMiss`** | `STRING` | **15.99** (`0 B`) | 14.68 (`0 B`) | 6.51 (`0 B`) | 37.54 (`0 B`) | **2.46×** |
| **`getMiss`** | `URL` | **2.99** (`0 B`) | 2.94 (`0 B`) | 0.54 (`0 B`) | 42.75 (`0 B`) | **5.53×** |
| **`readHeavy95`** | `INTEGER` | **15.51** (`0 B`) | 13.13 (`0 B`) | 1.80 (`0 B`) | 34.76 (`0 B`) | **8.64×** |
| **`readHeavy95`** | `STRING` | 5.35 (`0 B`) | **5.53** (`0 B`) | 1.06 (`0 B`) | 24.49 (`0 B`) | **5.24×** |
| **`readHeavy95`** | `URL` | **2.97** (`0 B`) | 2.85 (`0 B`) | 0.64 (`0 B`) | 28.79 (`0 B`) | **4.62×** |
| **`putUpdate100`** | `INTEGER` | 13.46 (`0 B`) | **13.77** (`0 B`) | 1.71 (`0 B`) | 20.06 (`0 B`) | **8.04×** |
| **`putUpdate100`** | `STRING` | 4.84 (`0 B`) | **5.00** (`0 B`) | 1.00 (`0 B`) | 12.81 (`0 B`) | **4.99×** |
| **`putUpdate100`** | `URL` | 2.75 (`0 B`) | **2.78** (`0 B`) | 0.59 (`0 B`) | 13.40 (`0 B`) | **4.69×** |
| **`churnRemoveReinsert`** | `INTEGER` | **5.03** (`44.7 B`) | 3.67 (**`0.004 B`**) | 0.66 (`60.0 B`) | 9.63 (`32.0 B`) | **7.69×** (`5.60×` Arena) |
| **`churnRemoveReinsert`** | `STRING` | **1.88** (`46.7 B`) | 1.59 (**`0.009 B`**) | 0.50 (`60.1 B`) | 9.28 (`32.0 B`) | **3.75×** (`3.18×` Arena) |
| **`churnRemoveReinsert`** | `URL` | **0.62** (`39.1 B`) | 0.59 (**`0.024 B`**) | 0.27 (`60.1 B`) | 8.93 (`32.0 B`) | **2.30×** (`2.20×` Arena) |

### 5.2 Four Threads (`-t 4`)

| Workload | KeyType | `CONCURRENT_ART_OLC` | `ARENA_CONCURRENT_ART_OLC` | `JDK_CONCURRENT_SKIPLIST` | `JDK_CONCURRENT_HASH_MAP` | Best ART vs. SkipList |
|---|---|---:|---:|---:|---:|---:|
| **`getHit`** | `INTEGER` | **37.47** (`0 B`) | 34.59 (`0 B`) | 4.41 (`0 B`) | 98.72 (`0 B`) | **8.49×** |
| **`getHit`** | `STRING` | 12.30 (`0 B`) | **13.25** (`0 B`) | 2.49 (`0 B`) | 64.04 (`0 B`) | **5.31×** |
| **`getHit`** | `URL` | **7.50** (`0 B`) | 7.32 (`0 B`) | 1.42 (`0 B`) | 63.81 (`0 B`) | **5.29×** |
| **`getMiss`** | `INTEGER` | **44.81** (`0 B`) | 43.59 (`0 B`) | 4.17 (`0 B`) | 123.69 (`0 B`) | **10.75×** |
| **`getMiss`** | `STRING` | **35.88** (`0 B`) | 32.26 (`0 B`) | 15.90 (`0 B`) | 90.10 (`0 B`) | **2.26×** |
| **`getMiss`** | `URL` | **7.74** (`0 B`) | 6.73 (`0 B`) | 1.36 (`0 B`) | 96.23 (`0 B`) | **5.71×** |
| **`readHeavy95`** | `INTEGER` | **36.89** (`0 B`) | 31.10 (`0 B`) | 4.53 (`0 B`) | 85.84 (`0 B`) | **8.14×** |
| **`readHeavy95`** | `STRING` | **12.85** (`0 B`) | 11.29 (`0 B`) | 2.53 (`0 B`) | 50.70 (`0 B`) | **5.09×** |
| **`readHeavy95`** | `URL` | **7.75** (`0 B`) | 6.76 (`0 B`) | 1.58 (`0 B`) | 60.49 (`0 B`) | **4.89×** |
| **`putUpdate100`** | `INTEGER` | **32.08** (`0 B`) | 30.03 (`0 B`) | 4.08 (`0 B`) | 46.58 (`0 B`) | **7.86×** |
| **`putUpdate100`** | `STRING` | **9.10** (`0 B`) | 8.66 (`0 B`) | 2.33 (`0 B`) | 17.20 (`0 B`) | **3.91×** |
| **`putUpdate100`** | `URL` | 6.40 (`0 B`) | **6.55** (`0 B`) | 1.44 (`0 B`) | 17.85 (`0 B`) | **4.54×** |

### 5.3 Eight Threads (`-t 8`, 6C/12T CPU)

| Workload | KeyType | `CONCURRENT_ART_OLC` | `ARENA_CONCURRENT_ART_OLC` | `JDK_CONCURRENT_SKIPLIST` | `JDK_CONCURRENT_HASH_MAP` | Best ART vs. SkipList |
|---|---|---:|---:|---:|---:|---:|
| **`getHit`** | `INTEGER` | **54.86** (`0 B`) | 48.50 (`0 B`) | 6.75 (`0 B`) | 134.09 (`0 B`) | **8.13×** (`7.19×` Arena) |
| **`getHit`** | `STRING` | 18.78 (`0 B`) | **21.54** (`0 B`) | 3.72 (`0 B`) | 87.08 (`0 B`) | **5.79×** |
| **`getHit`** | `URL` | **11.55** (`0 B`) | 11.06 (`0 B`) | 2.14 (`0 B`) | 89.40 (`0 B`) | **5.39×** (`5.16×` Arena) |
| **`getMiss`** | `INTEGER` | **65.94** (`0 B`) | 62.29 (`0 B`) | 6.17 (`0 B`) | 171.40 (`0 B`) | **10.69×** (`10.10×` Arena) |
| **`getMiss`** | `STRING` | **60.29** (`0 B`) | 51.69 (`0 B`) | 25.09 (`0 B`) | 124.04 (`0 B`) | **2.40×** (`2.06×` Arena) |
| **`getMiss`** | `URL` | **10.77** (`0 B`) | 9.12 (`0 B`) | 2.00 (`0 B`) | 139.48 (`0 B`) | **5.40×** (`4.57×` Arena) |
| **`readHeavy95`** | `INTEGER` | **52.72** (`0 B`) | 48.64 (`0 B`) | 6.83 (`0 B`) | 119.66 (`0 B`) | **7.71×** (`7.12×` Arena) |
| **`readHeavy95`** | `STRING` | **18.98** (`0 B`) | 15.21 (`0 B`) | 3.87 (`0 B`) | 76.99 (`0 B`) | **4.90×** (`3.92×` Arena) |
| **`readHeavy95`** | `URL` | **11.01** (`0 B`) | 8.93 (`0 B`) | 2.34 (`0 B`) | 82.92 (`0 B`) | **4.71×** (`3.82×` Arena) |
| **`putUpdate100`** | `INTEGER` | **48.75** (`0 B`) | 45.27 (`0 B`) | 6.53 (`0 B`) | 58.58 (`0 B`) | **7.47×** (`83%` of CHM!) |
| **`putUpdate100`** | `STRING` | 14.77 (`0 B`) | **16.05** (`0 B`) | 3.67 (`0 B`) | 29.76 (`0 B`) | **4.37×** (`54%` of CHM!) |
| **`putUpdate100`** | `URL` | 9.54 (`0 B`) | **10.51** (`0 B`) | 2.16 (`0 B`) | 34.03 (`0 B`) | **4.86×** |
| **`churnRemoveReinsert`**\* | `INTEGER` | **10.07** (`45.1 B`) | 5.60 (**`0.01 B`**) | 2.49 (`60.0 B`) | 19.90 (`32.0 B`) | **4.05×** (`2.25×` Arena) |
| **`churnRemoveReinsert`**\* | `STRING` | **4.69** (`47.3 B`) | 2.28 (**`0.03 B`**) | 1.68 (`60.0 B`) | 19.24 (`32.0 B`) | **2.80×** (`1.36×` Arena) |
| **`churnRemoveReinsert`**\* | `URL` | **1.89** (`39.4 B`) | 0.79 (**`0.03 B`**) | 0.97 (`60.0 B`) | 20.69 (`32.0 B`) | **1.95×** (`~2,000×` less GC Arena) |

*\*8-thread `churnRemoveReinsert` measured with `-wi 5 -w 500ms` so C2 finishes compiling `putInternal`/`removeInternal`.*

---

## 6. Key Microarchitectural Findings

1. **Multi-core read & update scalability**: Both ART-OLC variants scale smoothly across 1 → 4 → 8 threads on a 6C/12T CPU (**3.6×–3.8×** scaling on reads and existing-key updates, matching `ConcurrentHashMap`'s scaling factor of ~3.5×) because readers perform **zero atomic writes** and never dirty shared cache lines.
2. **Spinlock + blocking mutex lock convoy (fixed in `ArenaConcurrentArtOlcMap`)**: The initial `ArenaConcurrentArtOlcMap` prototype used a single `synchronized` free list inside `SlabPool` and `LeafPool`. Calling `alloc` while holding an OLC node spinlock caused an OS-mutex lock convoy under 8-thread churn (`0.69 ops/us`). Replacing it with a lazy 16-stripe cache-line-padded spin `FreeStripePool` eliminated blocking completely and kept JOL overhead unchanged (`28.5–33.1 B/ent`).
3. **Dense `int[][] vers` MESI duality**:
   - **Reads & updates (`getHit`, `putUpdate100`)**: Packing 16 `versionLock` ints into one 64-byte cache line stays in MESI Shared (`S`) state and boosts L1 cache density — letting `ArenaConcurrentArtOlcMap` **beat object-graph `ConcurrentArtOlcMap`** on 8T `STRING` `getHit` (`21.54` vs `18.78 ops/us`) and `STRING`/`URL` `putUpdate100` (`16.05`/`10.51` vs `14.77`/`9.54 ops/us`).
   - **100% structural churn (`churnRemoveReinsert`)**: Every `remove`+`put` mutates `vers[][]`/`leafVer[][]` with `LOCK CMPXCHG`. Packing 16 unrelated nodes' locks per cache line causes cross-core MESI invalidation bursts, giving object-graph `ConcurrentArtOlcMap` a ~1.8–2.4× churn throughput edge — whereas `ArenaConcurrentArtOlcMap` eliminates **~99.9% of GC churn (`0.01–0.03 B/op` vs `39–60 B/op`)** and cuts retained heap objects by **~550×**.

---

## 7. Concurrent Unordered Map: `ConcurrentSwissHashMap` vs. `ConcurrentHashMap`

### 7.1 Design & Optimization Highlights

1. **Co-located 16-byte group metadata (`long[] meta`)**: Every 8-slot SWAR group packs `meta[2*g] = ctrl64` and `meta[2*g + 1] = verLock64` into 16 contiguous bytes of the exact same 64-byte cache line (`2.0 B/slot` metadata + `8.0 B/slot` interleaved `Object[] kv` = **`10.0 B/slot`** total).
2. **Hybrid zero-`verLock` `getMiss` + C2-inlined Probe-0 fast paths**:
   - Writers publish `ctrl64` via `LONG_ARR.setRelease`. `get()` performs an atomic 64-bit `LONG_ARR.getAcquire(meta, mIdx)` first: when `eq == 0 && matchEmpty != 0` (~97% of misses), it returns `null` immediately with **zero `verLock` loads** (`65k` 8T `INTEGER` `getMiss`: `184.3 → 204.3 ops/µs`; `1M` 8T `STRING` `getMiss`: `55.9 → 63.2 ops/µs`).
   - On hit candidates (`eq != 0`), removing a redundant `meta[mIdx] == word` re-read kept `get()` inside C2's inlining budget and jumped 8T `INTEGER` `getHit` from `119.9 → 145.3 ops/µs` (+21%) and `1M` `getHit` from `48.8 → 62.6 ops/µs` (+28%).
   - Outlining overflow paths into `putInternal`/`removeInternal` let C2 inline Probe-0 `put`/`remove`, jumping 1T `churnRemoveReinsert` by **+31%–44%** (`7.02 → 10.09 ops/µs` `INTEGER`, `5.44 → 7.69` `STRING`, `5.73 → 7.51` `URL`).
3. **Symmetry-breaking bounded overflow read spin**: The adversarial 4-bucket hash-collision stress test caught a read-while-locked wait cycle where threads holding `g0` and `g1` spun indefinitely waiting on each other's `LOCK_BIT`. Bounding optimistic reads while holding a lock (`maxSpins = 64` for ascending `g > g0`, `4` for descending `g < g0`) plus checking `t.nextTable != null` broke every cycle cleanly and cut test runtime to `0.68 s`.

### 7.2 OpenJDK JOL Structural Memory (`CONCURRENT_SWISS` vs. `JDK_CONCURRENT_HASH_MAP`)

| KeyType | Size | `CONCURRENT_SWISS` Ovh (`Tot`) | `CONCURRENT_SWISS` Objs | `JDK_CONCURRENT_HASH_MAP` Ovh (`Tot`) | CHM Objs | Ratio |
|---|---:|---:|---:|---:|---:|---|
| `INTEGER` | 1,024 | **20.23 B/ent** (`52.23 B`) | **8** | 48.08 B/ent (`80.08 B`) | 1,026 | **2.38× smaller / 128× fewer objs** |
| `INTEGER` | 65,536 | **20.00 B/ent** (`52.00 B`) | **8** | 48.00 B/ent (`80.00 B`) | 65,538 | **2.40× smaller / 8,192× fewer objs** |
| `STRING` / `SFDC_ID18` | 65,536 | **20.00 B/ent** (`100.00 B`) | **8** | 48.00 B/ent (`128.00 B`) | 65,538 | **2.40× smaller / 8,192× fewer objs** |
| `UUID` | 65,536 | **20.00 B/ent** (`116.00 B`) | **8** | 48.00 B/ent (`144.00 B`) | 65,538 | **2.40× smaller / 8,192× fewer objs** |
| `URL` | 65,536 | **20.00 B/ent** (`206.51 B`) | **8** | 48.00 B/ent (`234.51 B`) | 65,538 | **2.40× smaller / 8,192× fewer objs** |

*Note*: `N = 65,536` sits at worst-case 50% power-of-2 load (`131,072` slots). At 85–87.5% load (e.g., `N = 56,000`), `CONCURRENT_SWISS` drops to **`~11.4–11.7 B/ent`** (**4.1× smaller** than CHM). At `N = 1,048,576`, it remains **`8` objects** vs CHM's `1,048,578` objects (**131,072× fewer GC-traced objects**).

### 7.3 Single-Threaded (`N = 65,536`, `-t 1`)

| Workload | KeyType | `CONCURRENT_SWISS` | `JDK_CONCURRENT_HASH_MAP` | vs. CHM |
|---|---|---:|---:|---:|
| **`getHit`** | `INT` / `STR` / `URL` | 38.61 / 24.29 / 24.47 (`0 B`) | **40.02 / 29.59 / 33.23** (`0 B`) | 0.96× / 0.82× / 0.74× |
| **`getMiss`** | `INTEGER` | **56.85** (`0 B`) | 49.16 (`0 B`) | **1.16×** |
| **`getMiss`** | `STRING` / `URL` | 36.94 / 36.90 (`0 B`) | **38.65 / 44.23** (`0 B`) | 0.96× / 0.83× |
| **`readHeavy95`** | `INTEGER` | **37.78** (`0 B`) | 36.57 (`0 B`) | **1.03×** |
| **`readHeavy95`** | `STRING` / `URL` | 22.84 / 23.89 (`0 B`) | **27.11 / 30.69** (`0 B`) | 0.84× / 0.78× |
| **`putUpdate100`** | `INT` / `STR` / `URL` | **23.37 / 15.61 / 15.08** (`0 B`) | 22.36 / 12.86 / 14.48 (`0 B`) | **1.04×–1.21×** |
| **`churnRemoveReinsert`** | `INT` / `STR` / `URL` | **10.09 / 7.69 / 7.51** (**`0.002 B`**) | 7.18 / 6.75 / 6.63 (`32.0 B`) | **1.13×–1.41× (0 B/op!)** |
| **`iterateForEach`** | `INT` / `STR` / `URL` | **588 / 561 / 580 µs** (`120 B`) | 1,182 / 1,173 / 1,234 µs (`33 B`) | **2.01×–2.13× faster** |

### 7.4 Eight Threads (`N = 65,536` & `N = 1,048,576`, `-t 8`, 6C/12T CPU)

| Size | Workload | KeyType | `CONCURRENT_SWISS` | `JDK_CONCURRENT_HASH_MAP` | vs. CHM |
|---:|---|---|---:|---:|---:|
| **`65,536`** | **`getHit`** | `INTEGER` | **145.28** (`0 B`) | 136.38 (`0 B`) | **1.07×** |
| | **`getHit`** | `STRING` / `URL` | 82.83 / 85.25 (`0 B`) | **88.29 / 98.46** (`0 B`) | 0.94× / 0.87× |
| | **`getMiss`** | `INTEGER` | **204.35** (`0 B`) | 172.35 (`0 B`) | **1.19× (204M ops/s!)** |
| | **`getMiss`** | `STRING` / `URL` | 115.95 / 120.38 (`0 B`) | **124.49 / 141.89** (`0 B`) | 0.93× / 0.85× |
| | **`readHeavy95`** | `INTEGER` | **126.96** (`0 B`) | 119.51 (`0 B`) | **1.06×** |
| | **`readHeavy95`** | `STRING` / `URL` | **75.95** / 79.08 (`0 B`) | 75.41 / **83.52** (`0 B`) | **1.01×** / 0.95× |
| | **`putUpdate100`** | `INT` / `STR` / `URL` | 44.89 / 27.42 / 28.01 (`0 B`) | **58.98 / 31.52 / 33.49** (`0 B`) | 0.76×–0.87× |
| | **`churnRemoveReinsert`** | `INTEGER` | **22.56** (**`0.001 B`**) | 20.10 (`32.0 B`) | **1.12× (0 B/op!)** |
| | **`churnRemoveReinsert`** | `STRING` / `URL` | 16.99 / 17.30 (**`0.001 B`**) | **21.38 / 21.30** (`32.0 B`) | 0.80× (**0 B/op!**) |
| **`1,048,576`** | **`getHit`** | `INTEGER` / `STRING` | **62.63** / 43.73 (`0 B`) | **62.63 / 45.63** (`0 B`) | **1.00×** / 0.96× |
| | **`getMiss`** | `INTEGER` / `STRING` | 82.49 / **63.22** (`0 B`) | **98.54** / 59.10 (`0 B`) | 0.84× / **1.07×** |
| | **`readHeavy95`** | `INTEGER` | **61.70** (`0 B`) | 45.07 (`0 B`) | **1.37×** |
| | **`readHeavy95`** | `STRING` | **38.33** (`0 B`) | 37.06 (`0 B`) | **1.03×** |
| | **`putUpdate100`** | `INTEGER` / `STRING` | 23.05 / 19.27 (`0 B`) | **26.35 / 20.24** (`0 B`) | 0.87× / 0.95× |
| | **`churnRemoveReinsert`** | `INTEGER` / `STRING` | **15.28** / 13.27 (**`0.002 B`**) | 15.25 / **14.39** (`32.0 B`) | **1.00×** / 0.92× (**0 B/op!**) |

---

## 8. Reproduction Commands

```bash
# 1. Verify Lean 4 formal models (ART-OLC: 12/12 jobs; ConcSwiss: 10/10 jobs; 0 sorrys)
(cd formal/artolc && lake build)
(cd formal/concswiss && lake build)

# 2. Run all unit & 8-thread concurrency stress tests + build shaded jar
mvn clean package

# 3. Run OpenJDK JOL structural & total-heap memory comparison
java --add-modules jdk.incubator.vector -cp target/benchmarks.jar \
     io.github.maps.bench.ConcurrentOrderedMapBenchmark

# 4. Run 8-thread JMH (-prof gc) throughput benchmark (65k & 1M)
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar \
     "ConcurrentOrderedMapBenchmark\.(getHit|getMiss|readHeavy95|putUpdate100|churnRemoveReinsert)$" \
     -p variant=CONCURRENT_SWISS,JDK_CONCURRENT_HASH_MAP \
     -p size=65536,1048576 -p keyType=INTEGER,STRING \
     -t 8 -wi 3 -w 400ms -i 3 -r 500ms -f 1 -prof gc

# 5. Run warmed-up 8-thread ART-OLC structural churn benchmark
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar \
     "ConcurrentOrderedMapBenchmark\.churnRemoveReinsert$" \
     -p variant=CONCURRENT_ART_OLC,ARENA_CONCURRENT_ART_OLC,JDK_CONCURRENT_SKIPLIST \
     -p size=65536 -p keyType=INTEGER,STRING,URL \
     -t 8 -wi 5 -w 500ms -i 3 -r 500ms -f 1 -prof gc
```

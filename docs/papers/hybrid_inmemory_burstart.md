# Hybrid In-Memory Burst-ART: Delta–Main Ordered Indexing with Exact-Fit Flat Arenas and `O(1)` Register-Blocked Bloom Guards

**Implementation:** [`DeltaMainBurstArtMap.java`](../../src/main/java/io/github/maps/impl/art/DeltaMainBurstArtMap.java) (built on [`ImmutableBurstArtMap.java`](../../src/main/java/io/github/maps/impl/art/ImmutableBurstArtMap.java) & [`PopcntBurstArtMap.java`](../../src/main/java/io/github/maps/impl/art/PopcntBurstArtMap.java))  
**Tests & Benchmarks:** [`DeltaMainBurstArtMapTest.java`](../../src/test/java/io/github/maps/impl/art/DeltaMainBurstArtMapTest.java), [`DeltaMainBenchmark.java`](../../src/main/java/io/github/maps/bench/DeltaMainBenchmark.java)

---

## Abstract

Mutable ordered tries on the JVM face an inherent tension between **in-place mutability** and **heap/GC density**: even compacted mutable `PopcntBurstArtMap` (`SWAR8_VARP_COMPACT`) maintains `72k–89k` heap objects for `65,536` entries (`~64 B` of JVM object headers per `NodeWH` leaf), whereas an exact-fit flat-arena `ImmutableBurstArtMap` collapses the entire index into **4 structural heap objects** (`29.79–44.22 B/ent` on `INTEGER`/`URL`, smaller than HOPE-ALM compressed `HopeImmutableArtMap` without any compression).

We present **Hybrid In-Memory Burst-ART (`DeltaMainBurstArtMap<V>`)**, a two-tier **Delta–Main** ordered map that pairs an exact-fit flat-arena **`ImmutableBurstArtMap` Base** with a small mutable **`PopcntBurstArtMap` (`SWAR8_VARP`) Delta** guarded by an **`O(1)` cached `String.hashCode()` 64-bit register-blocked Bloom filter**. Live `put()` and `remove()` calls (using a `TOMBSTONE` sentinel) hit the small L2-resident Delta, while a single-pass `O(N_main + N_delta)` **2-way merge `compact()`** (zero sorting) fuses `(delta, main)` back into a fresh 4-object `ImmutableBurstArtMap` in **`16.7–65.8 ms`**. On `N = 65,536` keys (OpenJDK 25), even with **5% live unmerged mutations (`3,275` ops)**, `DeltaMainBurstArtMap` stays **smaller than compacted mutable `SWAR8_VARP_COMPACT` on all 5/5 datasets** (`48.95` vs `55.95 B/ent` on `URL`, `44.51 B/ent` post-merge), adds only **`+2 to +21 ns`** over pure immutable lookups, and **beats `SWAR8_VARP_COMPACT` on `URL` hits (`359.4` vs `422.3 ns`) and `URL` misses (`300.6` vs `377.1 ns`)** even while actively mutating.

---

## 1. Lineage & Design Motivation

| Predecessor | Core Idea | Trade-Off Addressed by `DeltaMainBurstArtMap` |
| :--- | :--- | :--- |
| **SAP HANA Delta–Main** (Färber et al., *ICDE 2012*) | Separate read-optimized immutable Main store from write-optimized Delta store with periodic merge. | Brings Delta–Main to a general-purpose ordered `java.util.Map<String, V>` using exact-fit flat-arena Burst-ART instead of column dictionaries. |
| **On-Disk LSM-Trees** ([`LsmDiskMap`](../../src/main/java/io/github/maps/impl/lsm/LsmDiskMap.java)) | Mutable MemTable + immutable sorted SSTables + Bloom/SuRF filters. | In RAM, skips multi-level compaction and SuRF overhead in favor of a 2-tier `(Delta, Main)` design with a single 64-bit register-blocked Bloom word load. |
| **Mutable PopART / Burst-ART** ([`popart.md`](popart.md), [`burstart.md`](burstart.md)) | `Node8` SWAR + `NodeP` `POPCNT` + per-leaf `NodeWH` heap objects. | Eliminates `~64 B/leaf` JVM object headers and `72k–89k` GC-traced objects on the read-heavy Main tier (`4` structural objects). |
| **Immutable Burst-ART** ([`ImmutableBurstArtMap.java`](../../src/main/java/io/github/maps/impl/art/ImmutableBurstArtMap.java)) | Exact-fit `byte[] nodeArena` + `byte[] leafArena` (`TAG_LEAF` + `NodeWH` w/ 2B CSR offsets). | Restores full `put()` / `remove()` mutability with only `+2 to +21 ns` read overhead at 5% live delta. |

---

## 2. Architecture

```mermaid
flowchart TD
    Query["get(String key) — 0 B/op"] --> CheckEmpty{"deltaOps == 0?"}
    CheckEmpty -->|"Yes (clean)"| Main["Main: ImmutableBurstArtMap<br/>4 structural heap objects<br/>Exact-fit Node8 / NodeP / TAG_LEAF / NodeWH"]
    CheckEmpty -->|"No (live delta)"| Bloom["O(1) 64-bit Register-Blocked Bloom<br/>SplitMix64(s.hashCode(), s.length())<br/>1 cache-line load (~5 ns)"]
    Bloom -->|"Miss (~97.5%)"| Main
    Bloom -->|"Hit (~2.5%)"| Delta["Delta: PopcntBurstArtMap (SWAR8_VARP)<br/>Stores live V or TOMBSTONE"]
    Delta -->|"Found V"| RetV["Return V"]
    Delta -->|"TOMBSTONE"| RetNull["Return null"]
    Delta -->|"Not in Delta"| Main
    Put["put / remove"] --> Delta
    Delta -.->|"compact() / autoCompactRatio"| Merge["Single-Pass O(N) 2-Way Merge<br/>Streams Main + Delta in unsigned byte order<br/>Drops TOMBSTONEs -> fresh 4-obj Main"]
    Merge -.-> Main
```

### 2.1 Why Register-Blocked Bloom Beats SuRF in RAM
In our on-disk [`LsmDiskMap`](../../src/main/java/io/github/maps/impl/lsm/LsmDiskMap.java), SuRF (`SURF_REAL`) delivered a `3.10×` speedup on empty range scans because skipping a 4 KiB SSTable page read saves `500–2,000 ns`. For an **in-memory mutable Delta**, however, a register-blocked Bloom filter is strictly superior:
1. **Mutability**: SuRF is a static succinct LOUDS trie that cannot accept `O(1)` in-place `put()`/`remove()` updates without rebuilding; Bloom updates in-place with a single `bloom[idx] |= mask`.
2. **Latency**: A SuRF LOUDS bitvector traversal costs `~60–120 ns` in RAM (slower than probing the small L2-resident `PopcntBurstArtMap` Delta directly!), whereas our 3-bit 64-bit register-blocked Bloom filter executes **1 cache-line load** using Java's cached `String.hashCode()` in **`~5 ns`**.

### 2.2 Single-Pass `O(N)` 2-Way Merge (`compact()`)
Both `ImmutableBurstArtMap.forEachRawBytes(...)` and `PopcntBurstArtMap.forEach(...)` stream keys in **exact ascending unsigned-byte order**. `compact()` extracts the small `delta` (≤ 10% of `main`), streams `main` once with a two-pointer merge resolving overwrites and dropping `TOMBSTONE`s, and passes the merged sorted arrays directly into `ImmutableBurstArtMap.buildFromSorted(...)` — zero sorting, zero dead bytes, resetting `delta` and resizing `bloom` for the next cycle.

---

## 3. Experimental Evaluation (`N = 65,536`, OpenJDK 25)

Measured on Linux x86-64, Intel Core i7-9750H (6C/12T, 12 MiB L3), OpenJDK 25.0.5.1, JOL `GraphLayout` + JMH (`-prof gc`, `0.00 B/op` lookups; [`DeltaMainBenchmark.java`](../../src/main/java/io/github/maps/bench/DeltaMainBenchmark.java)). The `5%` live delta workload applies `2.5%` updates + `2.0%` new inserts + `0.5%` deletes (`3,275` unmerged ops in `delta`).

### 3.1 Memory Footprint & 2-Way Merge Time (`N = 65,536`, incl. 16 B values)

| Dataset | `DELTA_MAIN_CLEAN` *(15 struct objs)* | `DELTA_MAIN_5PCT_BLOOM` *(3,275 live ops)* | `POST_MERGE` (`compact()` time) | `SWAR8_VARP_COMPACT` *(ref)* |
| :--- | ---: | ---: | :---: | ---: |
| **UUID** | **57.69 B/ent** | **62.88 B/ent** | 57.58 B/ent (**65.8 ms**) | 63.76 B/ent *(12.3k struct objs)* |
| **URL** | **44.49 B/ent** | **48.95 B/ent** | 44.51 B/ent (**55.9 ms**) | 55.95 B/ent *(23.2k struct objs)* |
| **INTEGER** | **30.06 B/ent** | **34.11 B/ent** | 29.96 B/ent (**19.0 ms**) | 34.52 B/ent *(6.5k struct objs)* |
| **DENSE_ASCII94** | **42.44 B/ent** | **47.04 B/ent** | 42.33 B/ent (**23.5 ms**) | 49.47 B/ent *(11.4k struct objs)* |
| **ZIPF_TEXT** | **53.53 B/ent** | **58.66 B/ent** | 53.43 B/ent (**16.7 ms**) | 62.20 B/ent *(14.1k struct objs)* |

### 3.2 Point Lookups & Impact of `O(1)` Cached `String.hashCode()` Bloom (`N = 65,536`, `0 B/op`)

| Dataset | `CLEAN` (Hit / Miss) | `5%` No-Bloom (Hit / Miss) | `5%` `charAt` Bloom (Hit / Miss) | **`5%` `O(1)` `hashCode` Bloom** (Hit / Miss) | `SWAR8_VARP_COMPACT` (Hit / Miss) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **UUID** | 205 / 128 ns | 263 / 197 ns | 263 / 190 ns | **215 / 143 ns** *(+10/+14 vs clean)* | **190 / 97 ns** |
| **URL** | **341 / 280 ns** | 614 / 565 ns | 560 / 452 ns | **359 / 301 ns** *(+19/+21 vs clean)* | 422 / 377 ns |
| **INTEGER** | **174** / 132 ns | 245 / 183 ns | 199 / 142 ns | **184 / 134 ns** *(+11/+2 vs clean)* | 175 / **104 ns** |
| **DENSE_ASCII94** | 127 / 71 ns | 181 / 122 ns | 171 / 105 ns | **142 / 84 ns** *(+14/+12 vs clean)* | **125 / 65 ns** |
| **ZIPF_TEXT** | 305 / 237 ns | 406 / 349 ns | 363 / 285 ns | **310 / 252 ns** *(+5/+15 vs clean)* | **292 / 198 ns** |

### 3.3 Full Scans (`iterateForEach`, ms/op)

| Dataset | `DELTA_MAIN_CLEAN` | `DELTA_MAIN_5PCT` *(2-way merge scan)* | `SWAR8_VARP_COMPACT` |
| :--- | ---: | ---: | ---: |
| **UUID** | **3.87 ms** | 5.64 ms | 4.32 ms |
| **URL** | **5.65 ms** | 8.68 ms | 5.96 ms |
| **INTEGER** | 3.55 ms | 4.76 ms | **3.55 ms** |
| **DENSE_ASCII94** | **3.87 ms** | 4.94 ms | 4.01 ms |
| **ZIPF_TEXT** | **6.06 ms** | 8.08 ms | 6.12 ms |

---

## 4. Key Takeaways

1. **`O(1)` cached `String.hashCode()` makes the Bloom guard nearly free**: Switching from an `O(L)` `charAt` loop to SplitMix64 over Java's cached `String.hashCode()` cut `URL` `5%`-delta hits by **−201 ns (`560 → 359 ns`)** and misses by **−151 ns (`452 → 301 ns`)**, reducing total live-delta read overhead to **`+2 to +21 ns`** across all 5 datasets.
2. **Smaller than compacted mutable PopART even while mutating**: With 5% unmerged writes/deletes, `DeltaMainBurstArtMap` still beats `SWAR8_VARP_COMPACT` on **all 5/5 memory benchmarks** and beats it on **`URL` hits (`359` vs `422 ns`) and misses (`301` vs `377 ns`)**, while merging back to **15 structural heap objects** in **`16.7–65.8 ms`**.
3. **Ideal workload**: Read-heavy (85%–99% read) or batch-updated ordered maps in GC-sensitive JVMs where keeping 95%+ of keys in 4 flat arrays saves 10–25% RAM and eliminates tens of thousands of GC-traced leaf objects.

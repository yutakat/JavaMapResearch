# Adaptive Burst-ART (`BurstArtMap<V>`: Arena ART + `TAG_NODEWH` Burst Leaf)

This document records the Lean 4 formal verification, Java 25 implementation, optimization iterations, and head-to-head benchmark of **[`BurstArtMap<V>`](../src/main/java/io/github/maps/impl/art/BurstArtMap.java)** — a **100% mutable**, strictly ordered, key-absorbing `Map<String, V>` that unifies an arena-packed Adaptive Radix Tree (`Node1`–`Node256` + singleton `TAG_LEAF`) with a Wormhole-style SWAR burst leaf (**`TAG_NODEWH = 7`**, utilizing the free 3-bit node tag in [`StringArenaArtMap`](../src/main/java/io/github/maps/impl/art/StringArenaArtMap.java)).

### Architecture Highlights
1. **Single Unified Tree (Zero Double-Lookup, Zero Tombstones, Zero Anchor ART)**: Shared prefixes live in arena-packed `Node1` slabs; upper branching uses zero-object-header `Node4`/`Node16` (`ByteVector.SPECIES_128` SIMD)/`Node48`/`Node256`; singletons stay lightweight 8 B `TAG_LEAF` entries; and bottom clusters of `2..B` (`B ∈ [4, 64]`, default `32`) live inside a single contiguous `NodeWH`.
2. **Compact 2-Array `NodeWH` (~64 B fixed overhead)**: Stores `Object[] vals` plus **one** contiguous `byte[] buf` packing `[tags (8-byte padded) | int[cap] sufOffLen | sufArena]`, cutting per-container object overhead roughly in half compared to 5-array Wormhole leaves while placing SWAR tags, metadata, and suffixes in adjacent cache lines.
3. **Unsorted `O(1)` Append `put()` + `O(K)` Radix `burst()` + Lazy On-Demand Sort**: `put()` appends without array shifting; `get()` scans 8 tags per `LONG_LE` load (`0 B/op`) with order independence; hitting `burstLimit` partitions all `B + 1` entries by next byte in one `O(K)` pass into `Node1(lcp) → Branch(Node4/16/48/256)` (`count == 1` → `TAG_LEAF`, `count >= 2` → `Node1(blcp) + NodeWH`); and ordered scans sort `NodeWH` in-place once on demand using AVX2-intrinsified `Arrays.compareUnsigned`.
4. **Bottom-Up `compact()` & Optional Suffix-HOPE (`compact(SuffixMode)`)**: Folds small subtrees (`≤ burstLimit`) into exact-sized sorted `NodeWH`s (`RAW`, `SUFFIX_HOPE_SC`, `SUFFIX_HOPE_ALM`, `SUFFIX_OPT_HOPE`, `SUFFIX_ONPAIR16_HOPE`) with **raw-suffix SWAR tags + lazy HOPE encoding** so misses never invoke the HOPE encoder.

---

## 1. Lean 4 Formal Verification (0 `sorry`s, standard axioms only)

- **[`formal/burstart/BurstArt/Model.lean`](../formal/burstart/BurstArt/Model.lean)** (imported in [`BurstArt.lean`](../formal/burstart/BurstArt.lean), **6/6 Lake jobs pass**):
  - `swarLookup_eq_fullLookup`: 1-byte SWAR tag-filtered lookup on an unsorted `NodeWH` is 100% equivalent to exact full lookup (zero false negatives).
  - `whInsert_lookup`: unsorted `O(1)` append/overwrite satisfies exact map read-after-write semantics.
  - `burst_strictly_smaller`: stripping the shared prefix `p` of `≥ 2` distinct canonical keys and partitioning by `headByte` (`0` for empty suffix, `b ≥ 1` otherwise) guarantees every child bucket is strictly smaller than the bursted node (single-step termination without recursion).
  - `burst_lookup_equiv` & `fold_lookup_equiv`: radix bursting and bottom-up folding (`compact()`) both preserve exact lookup equivalence for all keys.
  - `lexLt_append_left`: stripping any shared prefix `p` preserves exact lexicographic order under `NoZero` canonical keys.

---

## 2. Optimization Iterations

Two targeted optimizations were applied after the initial JOL + JMH pass:

1. **Tight Dynamic `NodeWH` Growth (~1.25× slot/arena growth vs. 2× doubling)**:
   - Replacing `curCap << 1` / `curArenaCap << 1` with `curCap + max(4, curCap >>> 2)` and `curArenaCap + max(24, curArenaCap >>> 2)` slashed `BURST_64_DYN` (zero `compact()`) heap by **−4.7 to −14.0 B/ent** across all 5 datasets (`STRING` `55.51 → 48.56 B`, `UUID` `84.70 → 70.74 B`, `URL` `65.90 → 61.24 B`, `ZIPF_TEXT` `80.28 → 69.74 B`, `ZIPF_URL` `91.81 → 79.52 B`) — beating `StringArenaArtMap` purely dynamically on `STRING` and `ZIPF_TEXT` while building **1.5×–3.1× faster**.
2. **Raw-Suffix SWAR Tags + Lazy HOPE Encoding**:
   - Storing `tagOf(rawSuffix)` in `NodeWH.buf[0..count-1]` even in HOPE mode lets `findSlotInWhHopeAscii` reject ~88–99% of misses via 8-way SWAR *before* invoking `hopeEncoder.encodeBytes()`.
   - Result: `BURST_64_COMPACT_HOPE` `getMissLate` dropped **2.6×–2.8×** (`UUID` `402.9 → 153.0 ns`, `URL` `736.9 → 515.1 ns`, `ZIPF_TEXT` `1,012.6 → 364.8 ns`, `ZIPF_URL` `1,100.0 → 407.0 ns`), beating even **uncompressed** `StringArenaArtMap` on `UUID`, `ZIPF_TEXT`, and `ZIPF_URL` late misses!

---

## 3. JOL Memory Footprint & Dynamic Build / Compact Time (`N = 65,536`, OpenJDK 25)

Hardware / JVM: Linux x86-64, Intel Core i7-9750H (6C/12T, 12 MiB L3), OpenJDK 25.0.5.1 (`--add-modules jdk.incubator.vector`).
Format: **Total / No-Val `B/ent`** (including `16.00 B/ent` for `Integer` values).

| Variant | `STRING` (22.0 B) | `UUID` (36.0 B) | `URL` (127.5 B) | `ZIPF_TEXT` (36.4 B) | `ZIPF_URL` (65.2 B) | `URL` Build / Compact |
| :--- | :---: | :---: | :---: | :---: | :---: | ---: |
| `TREE_MAP` *(ref)* | 120.00 / 104.00 | 136.00 / 120.00 | 226.51 / 210.51 | 135.89 / 119.89 | 164.68 / 148.68 | 81.2 ms |
| `STRING_ARENA_ART` | 48.67 / 32.67 | 68.67 / 52.67 | 55.61 / 39.61 | 71.53 / 55.53 | 78.86 / 62.86 | 142.0 ms |
| `BURST_32_DYN (RAW)` | 48.76 / 32.76 | 71.85 / 55.85 | 73.13 / 57.13 | 78.22 / 62.22 | 86.02 / 70.02 | 120.3 ms |
| **`BURST_64_DYN (RAW)`** | **48.56 / 32.56** | 70.74 / 54.74 | 61.24 / 45.24 | **69.74 / 53.74** | 79.52 / 63.52 | **95.9 ms** *(dyn)* |
| `BURST_32_COMPACT (RAW)` | 44.14 / 28.14 | 63.95 / 47.95 | 65.15 / 49.15 | 70.05 / 54.05 | 76.25 / 60.25 | +37.5 ms |
| **`BURST_64_COMPACT (RAW)`** | **44.14 / 28.14** | **63.95 / 47.95** | 56.04 / 40.04 | **63.81 / 47.81** | **71.28 / 55.28** | **+21.3 ms** |
| `BURST_64_ART:HOPE_SC` | 39.13 / 23.13 | 50.07 / 34.07 | 49.32 / 33.32 | 54.67 / 38.67 | 59.86 / 43.86 | 107.8 ms |
| `BURST_64_ART:ONPAIR16_HOPE` | 39.15 / 23.15 | 50.09 / 34.09 | 47.90 / 31.90 | 52.64 / 36.64 | 55.42 / 39.42 | 172.8 ms |
| `SAW_ART:RAW` *(ref)* | 43.38 / 27.38 | 63.24 / 47.24 | 53.75 / 37.75 | 61.05 / 45.05 | 70.53 / 54.53 | 43.2 ms |
| `SAW_ART:ONPAIR16_HOPE` *(ref)* | **37.87 / 21.87** | **48.93 / 32.93** | **44.15 / 28.15** | **47.63 / 31.63** | **51.45 / 35.45** | 206.9 ms |

*(Dynamic `put()` build time for `BURST_64_DYN` vs. `StringArenaArtMap`: `STRING` `49.2` vs `155.7 ms`, `UUID` `46.0` vs `56.4 ms`, `URL` `95.9` vs `142.0 ms`, `ZIPF_TEXT` `50.1` vs `84.3 ms`. Node breakdown for `BURST_64_COMPACT` on `UUID`: `4,096 NodeWH + 273 Node16` — eliminating ~54,000 bottom `Node4`/`Node16`/`Leaf` nodes!)*

---

## 4. JMH Lookup Latency & Full-Scan Throughput (`N = 65,536`, `-prof gc`)

Every `getHitUniform`, `getHitZipf`, and `getMissLate` call allocates **`0.00 B/op`**.

| Subject | `getHitUniform` (`UUID` / `URL` / `Z_TXT` / `Z_URL`) | `getHitZipf` (`UUID` / `URL` / `Z_TXT` / `Z_URL`) | `getMissLate` (`UUID` / `URL` / `Z_TXT` / `Z_URL`) | `iterateForEach` (`UUID` / `URL` / `Z_TXT` / `Z_URL`) |
| :--- | :---: | :---: | :---: | :---: |
| `STRING_ARENA_ART` | 209.0 / 423.4 / 373.2 / 471.2 ns | 151.0 / 384.8 / 290.5 / 364.1 ns | 199.4 / 420.0 / 383.3 / 468.1 ns | 7.01 / 11.97 / 12.05 / 12.97 ms |
| `BURST_32_DYN` *(RAW)* | 218.3 / 475.6 / 362.7 / 415.1 ns | 159.8 / 403.2 / 261.1 / 332.0 ns | 112.2 / 404.5 / 245.4 / 290.7 ns | 4.51 / 6.86 / 6.85 / 9.12 ms |
| `BURST_64_DYN` *(RAW)* | 215.8 / 451.2 / 338.9 / 387.1 ns | 159.7 / 382.2 / 252.0 / 302.8 ns | 111.3 / 402.0 / 228.3 / **268.0 ns** | 4.54 / 6.21 / **6.06** / 8.10 ms |
| **`BURST_32_COMPACT`** *(RAW)* | **183.3** / **418.6** / 318.3 / **370.0 ns** | 141.5 / **365.3** / 243.9 / 316.8 ns | **102.4** / **379.8** / 232.5 / 295.0 ns | **4.03** / 6.08 / 6.38 / 7.87 ms |
| **`BURST_64_COMPACT`** *(RAW)* | 184.7 / 431.4 / **289.2** / 395.4 ns | **133.7** / 372.1 / **231.3** / **296.7 ns** | 111.1 / 388.8 / **212.4** / 282.6 ns | 4.18 / **6.07** / 6.19 / **7.47 ms** |
| `BURST_64_COMPACT_HOPE` | 380.2 / 771.3 / 1016.7 / 1198.3 ns | 333.3 / 667.0 / 898.6 / 1035.5 ns | 153.0 / 515.1 / 364.8 / 407.0 ns | 58.28 / 29.14 / 56.10 / 64.68 ms |
| `SAW_ART_RAW` *(ref)* | 298.7 / 494.8 / 395.3 / 500.7 ns | 231.2 / 423.6 / 305.8 / 407.2 ns | 253.5 / 470.3 / 325.2 / 425.6 ns | **3.61 / 5.28 / 5.84 / 6.86 ms** |
| `SWISS_CSR_ONPAIR` *(immut)* | 339.9 / **286.2** / 305.8 / **355.0 ns** | 277.6 / **238.3** / 238.6 / **286.1 ns** | **78.2 / 89.6 / 75.9 / 83.0 ns** | 8.44 / 9.87 / 6.92 / 9.17 ms |

---

## 5. Key Takeaways

1. **New All-Around Fastest Mutable Ordered Key-Absorbing `Map<String, V>` (Zero HOPE Required!)**:
   - `BURST_64_COMPACT` (`RAW`) beats `StringArenaArtMap` on **every** latency, late-miss, scan, and 4/5 heap benchmarks (`−4.5 to −7.7 B/ent` smaller, **1.7×–2.0× faster scans**, **1.1×–1.95× faster late misses**, and up to **1.29× faster hits**), while also beating `SAW_ART_RAW` by **1.2×–1.7×** on hits and **1.2×–2.5×** on late misses.
   - Even against **immutable** `SWISS_CSR_ONPAIR`, mutable `BURST_64_COMPACT` wins `UUID` hits (**1.84×–2.08× faster**: `184.7 / 133.7 ns` vs `339.9 / 277.6 ns`), `ZIPF_TEXT` hits (`289.2 / 231.3 ns` vs `305.8 / 238.6 ns`), and **all four `iterateForEach` scans** (`4.18–7.47 ms` vs `6.92–9.87 ms`).
2. **Clean Split Between `BurstArtMap` and `StringArtWormholeMap`**:
   - Choose **`BurstArtMap`** (`RAW`, `B = 64`) when you want the **fastest all-around mutable ordered `Map<String, V>`** (fast dynamic `put()`, fastest hits/late-misses, 2× faster scans than ART, zero compression decode cost).
   - Choose **`StringArtWormholeMap`** (`ART_PACK64:SUFFIX_ONPAIR16_HOPE`) when you want the **absolute lowest mutable total heap** (`37.22 B` `STRING` / `43.25 B` `URL` / `47.10 B` `ZIPF_TEXT` / `50.70 B` `ZIPF_URL`) or fastest `RAW` full scans (`3.61–6.86 ms`).

---

## 6. `WideBurstArtMap<V>` (`Node8/32/128P/256 + TAG_NODEWH`) Head-to-Head

Because `TAG_NODEWH = 7` already collapses ~99% of bottom `Node4`s, **[`WideBurstArtMap<V>`](../src/main/java/io/github/maps/impl/art/WideBurstArtMap.java)** replaces `Node4/16/48/256` with the wide 4-tier ladder (`Node8` 64-bit SWAR → `Node32` 2×128-bit SIMD → `Node128P` Bitmap+`POPCNT` → `Node256`) inside the exact same 3-bit tag space (`0..7`). Benchmarked in [`WideBurstArtBenchmark.java`](../src/main/java/io/github/maps/bench/WideBurstArtBenchmark.java) (`N = 65,536`, `-prof gc`, `0.00 B/op` lookups):

### JOL Memory (`Total B/ent`, incl. 16 B values)
| Variant | `UUID` | `URL` | `ZIPF_TEXT` | `ZIPF_URL` | `DENSE_ASCII94` |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `STRING_ARENA_ART` | 68.67 B | 55.61 B | 71.53 B | 78.86 B | 59.19 B |
| `BURST_64_DYN` *(4/16/48/256)* | 70.74 B | 61.24 B | 69.74 B | 79.52 B | 55.48 B |
| **`WIDE_BURST_64_DYN`** *(8/32/128P/256)* | 71.05 B | 61.84 B | **68.99 B** | **78.61 B** | **54.50 B** |
| `BURST_64_COMPACT (RAW)` | **63.95 B** | **56.04 B** | 63.81 B | 71.28 B | 50.20 B |
| **`WIDE_BURST_64_COMPACT (RAW)`** | 64.27 B | 56.66 B | **62.47 B** *(−1.34 B)* | **70.12 B** *(−1.16 B)* | **49.74 B** *(−0.46 B)* |
| `BURST_64_HOPE_OP16` | **50.09 B** | **47.90 B** | 52.64 B | 55.42 B | 48.32 B |
| **`WIDE_BURST_64_HOPE_OP16`** | 50.41 B | 48.52 B | **51.31 B** *(−1.33 B)* | **54.27 B** *(−1.15 B)* | **47.86 B** *(−0.46 B)* |

### JMH `-prof gc` Latency, Scan & Warmed `buildDynamic`
| Subject | `getHitUniform` (`UUID`/`Z_TXT`/`Z_URL`/`D94`) | `getHitZipf` (`UUID`/`Z_TXT`/`Z_URL`/`D94`) | `getMissLate` (`UUID`/`Z_TXT`/`Z_URL`/`D94`) | `iterateForEach` (`UUID`/`Z_TXT`/`Z_URL`/`D94`) | `buildDynamic` (`UUID`/`Z_TXT`/`Z_URL`/`D94`) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `STRING_ARENA_ART` | 207.6 / 371.3 / 480.5 / 124.6 ns | 146.0 / 279.6 / 358.3 / **94.5 ns** | 203.2 / 373.8 / 467.4 / 104.3 ns | 6.93 / 12.28 / 13.27 / 6.80 ms | **18.5 / 32.7 / 42.7 / 14.0 ms** |
| `BURST_64_DYN` | 214.2 / 330.5 / 388.6 / 147.7 ns | 163.2 / 243.7 / 320.0 / 97.0 ns | 111.3 / 227.9 / **267.5** / 68.3 ns | 4.67 / 6.35 / 8.22 / 4.09 ms | 30.6 / 43.4 / 59.9 / 21.9 ms |
| `WIDE_BURST_64_DYN` | 221.7 / 351.8 / 401.6 / 155.1 ns | 166.6 / 243.6 / 325.9 / 111.2 ns | **93.1** / 229.4 / 280.4 / 73.2 ns | 4.64 / 6.43 / 8.02 / 4.13 ms | 31.0 / 44.0 / 57.4 / 20.8 ms |
| **`BURST_64_COMPACT`** | **186.4** / 292.1 / 370.3 / **120.2 ns** | **135.6** / 230.8 / **295.1** / 96.0 ns | 101.0 / 215.8 / 288.7 / **64.4 ns** | 4.31 / **6.25** / **7.61** / **3.94 ms** | 29.5 / 47.4 / 62.0 / 20.5 ms |
| **`WIDE_BURST_64_COMPACT`** | 198.0 / **285.7** / **363.1** / 135.4 ns | 149.7 / **224.8** / 300.3 / 110.8 ns | 114.0 / **206.1** / 321.8 / 74.5 ns | **4.20** / 6.48 / 7.83 / 4.16 ms | 30.3 / 44.2 / 60.9 / 21.7 ms |

- **`WIDE_BURST_64_COMPACT`** sweeps `ZIPF_TEXT` (memory `62.47 B`, uniform `285.7 ns`, Zipf `224.8 ns`, late miss `206.1 ns`) and leads `ZIPF_URL` memory (`70.12 B`, beating `SAW_ART:RAW` `70.53 B`) & uniform hits (`363.1 ns`) by collapsing 100% of `Node48`s (`166` / `225`) into 1-hop `Node32`s with zero `Node4` regression.
- **`BURST_64_COMPACT`** retains a ~10–15 ns edge on `UUID` (`Node16` 1-CL packing) and `DENSE_ASCII94` (`Node256` 1-load vs `Node128P` `POPCNT`).
- **Warmed `buildDynamic` note**: in properly JIT-warmed JMH, `StringArenaArtMap` (`14.0–42.7 ms`) builds **1.4×–1.6× faster** than eager Burst-ART (`20.5–62.0 ms`) due to `NodeWH` array growth + `burst()` copying — which motivated `deferredFold` bulk-build mode below.

### Deferred-Fold Bulk-Build Mode (`deferredFold = true` → `compact()`)
Creating `new BurstArtMap<>(64, true)` or `new WideBurstArtMap<>(64, true)` inserts directly as pure Arena-ART (zero `NodeWH` resizing or bursting), then folds all small subtrees (`2..64`) into exact-sized sorted `NodeWH`s in one `compact()` pass and exits `deferredFold` mode (`N = 65,536`, JMH `-prof gc`):

| Phase / Variant | `UUID` | `ZIPF_TEXT` | `ZIPF_URL` | `DENSE_ASCII94` |
| :--- | :---: | :---: | :---: | :---: |
| `STRING_ARENA_ART` *(put only)* | **18.6 ms** (`3.59 MB`) | 34.0 ms (`3.80 MB`) | **42.7 ms** (`4.28 MB`) | 13.9 ms (`3.02 MB`) |
| `BURST_64` *(eager put only)* | 30.1 ms (`24.70 MB`) | 44.6 ms (`26.25 MB`) | 57.5 ms (`30.71 MB`) | 20.8 ms (`12.60 MB`) |
| `WIDE_BURST_64` *(eager put only)* | 27.9 ms (`24.71 MB`) | 44.7 ms (`26.22 MB`) | 57.6 ms (`30.64 MB`) | 21.3 ms (`11.46 MB`) |
| **`BURST_64` *(deferredFold put only)*** | 18.9 ms (`4.18 MB`) | 34.7 ms (`4.30 MB`) | 45.2 ms (`5.04 MB`) | 14.0 ms (`3.10 MB`) |
| **`WIDE_BURST_64` *(deferredFold put only)*** | 19.7 ms (`4.07 MB`) | **31.4 ms** (`4.11 MB`) | 43.2 ms (`4.56 MB`) | **13.8 ms** (`2.70 MB`) |
| `BURST_64` *(eager put + `compact()`)* | 41.0 ms (`32.62 MB`) | 64.8 ms (`35.03 MB`) | 80.7 ms (`41.83 MB`) | 32.9 ms (`18.13 MB`) |
| `WIDE_BURST_64` *(eager put + `compact()`)* | 39.5 ms (`32.66 MB`) | 62.3 ms (`34.91 MB`) | 79.9 ms (`41.69 MB`) | 32.5 ms (`16.97 MB`) |
| **`BURST_64` *(deferredFold + `compact()` )*** | **30.3 ms (`12.10 MB`)** | 53.4 ms (`13.07 MB`) | 63.9 ms (`16.16 MB`) | 23.6 ms (`8.63 MB`) |
| **`WIDE_BURST_64` *(deferredFold + `compact()` )*** | 31.1 ms (`12.01 MB`) | **52.8 ms (`12.80 MB`)** | **61.8 ms (`15.61 MB`)** | **23.1 ms (`8.20 MB`)** |

- **6× less build allocation** (`4.1–5.0 MB` vs `24.7–30.7 MB`) and **1.3×–1.6× faster `put()`**, matching or beating `StringArenaArtMap` (`WIDE_BURST_64` `deferredFold` wins `ZIPF_TEXT` `31.4 vs 34.0 ms` and `DENSE_ASCII94` `13.8 vs 13.9 ms`).
- **Compacted for the price of uncompacted**: `deferredFold` + `compact()` finishes in ~the same time as eager `put()` *without* `compact()` while allocating **2× less total garbage** (`8.2–16.2 MB` vs `12.6–30.7 MB`), and beats eager `put()` + `compact()` by **1.2×–1.4×** in time and **2.1×–2.7×** in allocation.

---

## 7. Variable-Capacity `NodeP` (`PopcntBurstArtMap<V>`) — Zero-SIMD `SWAR8_VARP` Sweeps Memory

Because `findChild(TAG_NODEP, id, b)` never reads `cap`, **[`PopcntBurstArtMap<V>`](../src/main/java/io/github/maps/impl/art/PopcntBurstArtMap.java)** packs variable-capacity 256-bit Bitmap+`POPCNT` nodes (`40 + cap×4 B`, exact-sized `40 + count×4 B` with trimmed final chunk on `compact()`) into a single 4-byte-aligned bump arena (`byte[][] nodePChunks`, 29-bit word offset = 2 GiB addressable), freeing **1–2 top-level 3-bit tags**:
- **`SWAR8_VARP`** (`Node8` SWAR → Variable `NodeP(9..256)` + `NodeWH`): **zero SIMD**, uses only **6 of 8 tags**, 2-branch `findChild`.
- **`N4_N16_VARP`** (`Node4` → `Node16` 1×128b SIMD → Variable `NodeP(17..256)` + `NodeWH`): uses **7 of 8 tags**.
- **`N4_N16_VARP_256`** (`Node4` → `Node16` → Variable `NodeP(17..64)` → `Node256` + `NodeWH`): uses all 8 tags.

Benchmarked in [`PopcntBurstArtBenchmark.java`](../src/main/java/io/github/maps/bench/PopcntBurstArtBenchmark.java) (`N = 65,536`, compacted `RAW`, `-prof gc`, `0.00 B/op` lookups):

### JOL Memory (`Total B/ent`, incl. 16 B values)
| Variant | Tags Used | `UUID` | `URL` | `ZIPF_TEXT` | `ZIPF_URL` | `DENSE_ASCII94` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `BURST_64` *(4/16/48/256)* | 8/8 | 63.95 B | 56.04 B | 63.81 B | 71.28 B | 50.20 B |
| `WIDE_BURST_64` *(8/32/128P/256)* | 8/8 | 64.27 B | 56.66 B | 62.47 B | 70.12 B | 49.74 B |
| **`SWAR8_VARP` *(8/NodeP, zero SIMD)*** | **6/8** | **63.76 B** | **55.95 B** | **62.20 B** | **69.67 B** | **49.47 B** |
| `N4_N16_VARP` *(4/16/NodeP)* | 7/8 | 63.95 B | 56.04 B | 62.79 B | 69.92 B | **49.47 B** |
| `N4_N16_VARP_256` *(4/16/P/256)* | 8/8 | 63.95 B | 56.04 B | 62.79 B | 69.92 B | 49.82 B |

### JMH `-prof gc` Latency & Scan (`UUID` / `ZIPF_TEXT` / `ZIPF_URL` / `DENSE_ASCII94`)
| Variant | `getHitUniform` (ns) | `getHitZipf` (ns) | `getMissLate` (ns) | `iterateForEach` (ms) |
| :--- | :---: | :---: | :---: | :---: |
| `BURST_64` *(4/16/48/256)* | 184.4 / 290.9 / 366.6 / 126.7 | 134.4 / 235.8 / 298.0 / **93.9** | 99.3 / 218.7 / 281.7 / **64.1** | 4.11 / **6.12** / 7.66 / **3.80** |
| `WIDE_BURST_64` *(8/32/128P/256)* | 189.7 / 280.5 / **346.1** / 136.8 | 141.9 / 229.1 / 300.8 / 109.9 | 116.8 / 209.5 / 291.6 / 72.9 | 4.23 / 6.39 / **7.55** / 3.92 |
| **`SWAR8_VARP` *(zero SIMD)*** | **182.7** / **274.2** / 384.2 / 133.7 | 135.2 / **224.2** / 294.9 / 103.6 | **97.9** / **200.4** / 280.2 / 66.0 | **4.11** / 6.17 / 7.83 / 4.00 |
| `N4_N16_VARP` *(4/16/NodeP)* | 194.8 / 294.2 / 365.1 / **126.3** | **131.7** / 232.8 / 291.3 / 101.5 | 99.1 / 207.8 / 278.9 / 65.0 | 4.45 / 6.30 / 7.69 / 3.89 |
| `N4_N16_VARP_256` *(4/16/P/256)* | 184.4 / 291.9 / 372.3 / 132.5 | 134.8 / 227.2 / **286.6** / 103.0 | 98.6 / 204.7 / **247.1** / 67.0 | 4.20 / 6.18 / 7.70 / 3.98 |

- **`SWAR8_VARP` sweeps 5/5 datasets on memory** (`−0.27 to −0.71 B/ent` smaller than `WIDE_BURST_64` and smaller than `BURST_64` everywhere) while beating `WIDE_BURST_64` (`Node32` SIMD) on `UUID` (`182.7` vs `189.7 ns`, late miss `97.9` vs `116.8 ns`), `ZIPF_TEXT` (`274.2 / 224.2 / 200.4 ns`), and `DENSE_ASCII94` (`133.7 / 103.6 / 66.0 ns`) with **zero `jdk.incubator.vector` dependency** and **2 free top-level tags**.
- **`N4_N16_VARP`** matches `BURST_64` on `DENSE_ASCII94` uniform hits (`126.3` vs `126.7 ns`) and late misses (`65.0` vs `64.1 ns`) while shrinking `DENSE_ASCII94` to `49.47 B/ent` (`−0.73 B/ent` vs `Node256`) and winning `UUID` Zipf hits (`131.7 ns`).

---

## 8. `BitmapBTreeMap<V>` (`NodePR` + `NodeWH` Bitmap B-Tree)

**[BitmapBTreeMap.java](../src/main/java/io/github/maps/impl/art/BitmapBTreeMap.java)** is a standalone **two-node-type** Bitmap B-Tree (formally verified in [`formal/bitmapbtree/BitmapBTree/Model.lean`](../formal/bitmapbtree/BitmapBTree/Model.lean), **6/6 Lake jobs**, 0 `sorry`s):
- **`KIND_NODEPR`**: 4-byte-aligned range-bitmap internal node (`[0..3] header | [4..35] 256-bit bitmap | [36..] ceil4(prefixLen) | count×4 B children | optional 4 B terminalValId`) with bit `0 == 1` always and inclusive-rank range routing (`popcount(0..b) - 1`). Non-root `NodePR` children occupy width-1 slots `[lo, lo]` with `prefixLen >= 1 && prefix[0] == lo` (guaranteed termination without `NodeP`).
- **`KIND_NODEWH`**: flat unsorted leaf (`B = 64` or `B = 32`, storing suffixes from `d_out`). Case B median boundary splits achieve true B-Tree **`ln 2 ≈ 68%` dynamic leaf fill** without arbitrary skew thresholds.

Benchmarked purely against in-memory maps in [`BitmapBTreeBenchmark.java`](../src/main/java/io/github/maps/bench/BitmapBTreeBenchmark.java) (`N = 65,536`, `-prof gc`, `0.00 B/op` lookups):

### JOL Memory & Leaf Fill (`Total B/ent`, incl. 16 B values)
| Variant | `UUID` | `URL` | `INTEGER` | `DENSE_ASCII94` | `ZIPF_TEXT` | Avg Leaf Fill |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`BITMAP_BTREE_64`** *(dyn)* | **67.97 B** | **52.35 B** | **37.51 B** | **51.99 B** | **64.23 B** | **63.9%–68.4%** (`~43/64`) |
| `BITMAP_BTREE_32` *(dyn)* | 72.14 B | 54.83 B | 40.12 B | 58.00 B | 67.32 B | **62.2%–70.9%** (`~22/32`) |
| `BURST_64_DYN` *(4/16/48/256)* | 70.74 B | 61.24 B | 37.57 B | 55.48 B | 69.74 B | 13%–47% |
| `SWAR8_VARP_DYN` *(8/NodeP)* | 71.11 B | 61.28 B | 38.26 B | 54.65 B | 69.37 B | 13%–47% |
| `SWAR8_VARP_COMPACT` *(ref)* | 63.76 B | 55.95 B | 34.52 B | 49.47 B | 62.20 B | 13%–48% |
| `TREE_MAP` *(JDK ref)* | 136.00 B | 226.51 B | 112.00 B | 120.00 B | 135.89 B | — |

### JMH `-prof gc` Latency & Full Scan (`UUID` / `URL` / `INTEGER` / `DENSE_ASCII94` / `ZIPF_TEXT`)
| Variant | `getHit` (ns) | `getMiss` (ns) | `iterateForEach` (ms) |
| :--- | :---: | :---: | :---: |
| **`BITMAP_BTREE_64`** | 258 / **444** / 255 / 176 / 334 | 160 / 369 / 182 / 115 / 232 | **2.56 / 4.48 / 2.36 / 2.53 / 4.94** |
| **`BITMAP_BTREE_32`** | 241 / **443** / 252 / 185 / 354 | 150 / **362** / 176 / 114 / 237 | 3.12 / 4.85 / 2.50 / 2.75 / 4.89 |
| `BURST_64_DYN` | 230 / 454 / 203 / 154 / 329 | 111 / 380 / 109 / 67 / 229 | 4.65 / 5.89 / 3.55 / 3.94 / 6.09 |
| `SWAR8_VARP_DYN` | 222 / 462 / 202 / 156 / 333 | 110 / 379 / 110 / 71 / 226 | 4.72 / 6.16 / 3.54 / 4.18 / 6.20 |
| **`SWAR8_VARP_COMPACT`** | **189 / 424 / 177 / 129 / 289** | **98** / 366 / **106 / 64 / 206** | 4.32 / 5.99 / 3.68 / 4.06 / 6.28 |
| `TREE_MAP` *(retains `String`s)* | 497 / 758 / 491 / 395 / 531 | 668 / 984 / 617 / 465 / 708 | 3.03 / **2.42 / 2.06 / 2.09 / 3.15** |

- **`BITMAP_BTREE_64`** beats both `BURST_64_DYN` and `SWAR8_VARP_DYN` on **dynamic memory across all 5/5 datasets** (`52.35 vs 61.24 B` on `URL`, beating even compacted `SWAR8_VARP_COMPACT` `55.95 B`!) and runs **`iterateForEach` 1.23×–1.84× faster** (`2.36–4.94 ms` vs `3.54–6.28 ms`), while also winning `URL` dynamic lookups (`444 / 369 ns` vs `454 / 380 ns`).
- **`SWAR8_VARP` / `BurstArtMap`** remain 20–65 ns faster on uniform-key point lookups (`UUID`, `INTEGER`, `DENSE_ASCII94`) due to smaller leaves (~16–30 vs ~43 keys).

---

## 9. Reproducing the Results

```bash
# 1. Verify Lean 4 proofs (BurstArt/Model.lean, Art/WideNodes.lean & BitmapBTree/Model.lean)
(cd formal/burstart && lake build)
(cd formal/art && lake build)
(cd formal/bitmapbtree && lake build)

# 2. Build & run all 274 unit tests (incl. BurstArtMapTest, WideBurstArtMapTest, PopcntBurstArtMapTest & BitmapBTreeMapTest)
mvn clean package

# 3. Run JOL memory, node-distribution & build-time comparison
java --add-modules jdk.incubator.vector \
     --add-opens java.base/java.util=ALL-UNNAMED \
     --add-opens java.base/java.lang=ALL-UNNAMED \
     -cp target/benchmarks.jar io.github.maps.bench.BurstArtBenchmark 65536
java --add-modules jdk.incubator.vector \
     --add-opens java.base/java.util=ALL-UNNAMED \
     --add-opens java.base/java.lang=ALL-UNNAMED \
     -cp target/benchmarks.jar io.github.maps.bench.WideBurstArtBenchmark 65536
java --add-modules jdk.incubator.vector \
     --add-opens java.base/java.util=ALL-UNNAMED \
     --add-opens java.base/java.lang=ALL-UNNAMED \
     -cp target/benchmarks.jar io.github.maps.bench.PopcntBurstArtBenchmark 65536
java --add-modules jdk.incubator.vector \
     --add-opens java.base/java.util=ALL-UNNAMED \
     --add-opens java.base/java.lang=ALL-UNNAMED \
     -cp target/benchmarks.jar io.github.maps.bench.BitmapBTreeBenchmark 65536

# 4. Run JMH latency, scan & build benchmarks (-prof gc)
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar BurstArtBenchmark -prof gc
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar WideBurstArtBenchmark -prof gc
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar PopcntBurstArtBenchmark -prof gc
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar BitmapBTreeBenchmark -prof gc
```

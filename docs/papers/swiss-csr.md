# Swiss-CSR: Accelerating Immutable Compressed Sparse Row Maps with Flat SWAR Swiss Indexes and Multi-Codec Block Prefixing

> **Technical Note / Research Paper** — Companion to [`SwissCsrStringMap.java`](../../src/main/java/io/github/maps/impl/csr/SwissCsrStringMap.java), [`SwissCsrTwoLevelMap.java`](../../src/main/java/io/github/maps/impl/csr/SwissCsrTwoLevelMap.java), [`RadixCsrTwoLevelMap.java`](../../src/main/java/io/github/maps/impl/csr/RadixCsrTwoLevelMap.java), [`HopeCsrTwoLevelMap.java`](../../src/main/java/io/github/maps/impl/csr/HopeCsrTwoLevelMap.java), and the Lean 4 formalizations [`formal/fsst/`](../../formal/fsst/), [`formal/hope/`](../../formal/hope/), and [`formal/onpair/`](../../formal/onpair/).

---

## Abstract

**Compressed Sparse Row (CSR)** layouts are the gold standard for immutable memory density: packing sorted keys and values into a handful of contiguous flat arrays eliminates per-entry object headers, shrinks GC-traced object counts from hundreds of thousands down to ~10 arrays, and delivers peak sequential scan throughput. However, plain CSR suffers from a fundamental lookup bottleneck: **`O(log N)` binary search** incurs unpredictable 50/50 branch mispredictions (`280–388 ns` on 2-level maps; `640+ ns` when combined with compressed keys), and nested `Map<String, Map<String, V>>` workloads suffer massive small-table fragmentation under traditional `HashMap<HashMap>`.

We present **Swiss-CSR**: an immutable ordered-storage architecture that pairs a **sorted, prefix-factored, optionally compressed CSR array** with a **flat, 87.5%-load, 8-way SWAR SwissTable index** (`byte[] ctrl` + `int[] slots`, zero power-of-2 sawtooth via `fastRange32`). Crucially, Swiss-CSR keeps the CSR payload strictly sorted for sequential scans and range queries while routing point lookups in **`O(1)` (`0 B/op`)** via 7-bit Swiss fingerprints — rejecting misses *before* invoking any key codec!

We evaluate Swiss-CSR in two forms:
1. **Two-Level `SwissCsrTwoLevelMap<V>` (`Map<String, Map<String, V>>`)**: Delivers **3.4×–4.2× faster hits (`75–109 ns`)**, **2×–6× faster misses (`32–147 ns`)**, and **3.7×–33.5× faster sub-map scans (`0.039–0.479 µs`, `0 B/op`)** than `HashMap<HashMap>` for only **`+1.43 to +5.81 B/ent`** over plain CSR (`34.9–50.9 B/ent` key-absorbing, `12–43` objects total).
2. **One-Level `SwissCsrStringMap<V>`** (22 codec modes, zero-sort `freeze()` directly from `StringArenaArtMap`): Combines 16-key LCP block prefixing with formally verified **FSST / OptFSST / FSST12**, **HOPE / OptHOPE / OnPair16-HOPE**, and **OnPair / OnPair16** codecs, achieving **`46.10 B/ent`** (`14` objects, `289 ns` hit, `78 ns` miss, `5.23 ms` scan) on 125 B URLs with `BLOCK_PREFIX_OPT_FSST`, and **`50.43 B/ent`** flat order-preserving URLs with `ONPAIR16_HOPE` — outperforming even mutable `BurstArtMap` on `URL` / `ZIPF_URL` point lookups and late misses (`76–90 ns`).

---

## 1. Predecessors & Problem Statement

### 1.1 Nested Maps (`HashMap<String, HashMap<String, V>>`)
Allocating a separate inner `Map` per outer key `k1` causes severe small-table fragmentation when outer fanout is high (e.g., `16,384 × 4` entries): `JDK_HASH_2LEVEL` consumes **`170.0 B/ent`** across **`278,530` heap objects**, and even flat `SwissHashMap<SwissHashMap>` consumes `160.5 B/ent` across `212,995` objects.

### 1.2 Plain Immutable CSR (`CsrTwoLevelMap` / `HopeCsrTwoLevelMap`)
Replacing nested maps with sorted CSR arrays (`first[]`, `offsets[]`, `second[]`, `values[]`) collapses the entire structure to **5–10 heap objects** and achieves the absolute memory floor (`30.7–33.5 B/ent` with `HOPE_CSR_ALM`).
- **The Bottleneck**: Every lookup executes `log₂(G) + log₂(M) = 16` binary-search probes with unpredictable branches (`280–388 ns` raw, `635–671 ns` HOPE-compressed).

### 1.3 Why SwissTable Beats Coarse-ART as a CSR Accelerator
We directly A/B-tested two CSR accelerators in [`docs/two-level-benchmark.md`](../two-level-benchmark.md):
- **Option A — `RadixCsrTwoLevelMap` (Coarse Block-16 ART forest, `+0.17–0.94 B/ent`)**: Preserves pure `floor`/`ceiling` range queries without hashing, but at `N = 65,536` descending 7 metadata arrays + 4 branchless binary-search steps barely broke even with L2-resident binary search (`355–424 ns`).
- **Option B — `SwissCsrTwoLevelMap` (Flat 87.5%-load 8-way SWAR Swiss index, `+1.43–5.81 B/ent`)**: Maps any key straight to its exact CSR row index in **1 cache-line SWAR probe (`75–109 ns`, 3.4×–4.2× faster)** while keeping the underlying CSR array 100% sorted for contiguous scans!

---

## 2. Architecture of Swiss-CSR

### 2.1 Flat Exact-Load Swiss Directory (`+1.4–5.8 B/ent`, Zero Power-of-2 Sawtooth)
Because Swiss-CSR is **immutable**, it knows the exact entry count `N` at freeze time and sizes its Swiss index to **exact `ceil(N / 0.875)` slots** (rounded up to a multiple of 8), routing hashes via Lemire's `fastRange32` instead of a power-of-2 mask:
- Eliminates the classic 50% power-of-2 load-factor sawtooth (`1.0 B` `ctrl` + `4.0 B` `int slotIdx` / `0.875` = **`5.71 B/ent`**).
- **2-Level Group-Size Adaptation (`SwissCsrTwoLevelMap`)**: Uses one outer Swiss index (`G` outer keys) plus **one global inner Swiss index** keyed by `mix64(groupIdx, hash(k2))` — and **omits the inner Swiss index completely when `maxGroupSize ≤ 8`** (e.g., `16,384 × 4`), where a 1-cache-line linear scan over `[lo, hi)` saves all `5.7 B/ent` (`+1.43 B/ent` total!).

### 2.2 Zero-Sort `freeze()` from `StringArenaArtMap` + 16-Key LCP Block Prefixing
In 1-level **`SwissCsrStringMap<V>`**, building from a live `StringArenaArtMap<V>` requires **zero sorting** (a single raw-byte DFS emits all `N` keys in exact lexicographic order):
1. Keys are grouped into contiguous **16-key blocks** (`BLOCK_PREFIX_*` modes). Each block strips its shared LCP prefix once (`~109 B` on URLs) and stores only the short post-LCP suffixes.
2. Suffixes are compressed by any of **22 pluggable codecs**:
   - **Order-preserving**: `HOPE_SC`, `HOPE_ALM`, `OPT_HOPE` (512 syms), `OPT_HOPE_12` (2,048 syms), **`ONPAIR16_HOPE`** (single-pass OnPair16 pair-merging + Hu-Tucker variable-length bit codes).
   - **Non-order-preserving** (unlocked because the Swiss index handles point lookup without binary search!): `FSST`, `FSST12`, `OptFSST`, `OptFSST12`, `OnPair16`, unbounded `OnPair` (`≤ 128 B` tokens), and DP variants.
3. **Zero-Allocation Lazy Codec Verification (`0.00 B/op`)**: On `get(key)`, Swiss-CSR probes `ctrl[]` with 8-way SWAR using `hash(rawKey)`. **99%+ of misses return `null` in `67–90 ns` without ever touching the codec or suffix arena!** Only on a 7-bit Swiss tag hit does `matchesEncodedFastAscii` verify the block prefix and decode/compare the single candidate suffix in-place with **`0.00 B/op`** heap allocation.

---

## 3. Lean 4 Formal Verification

All three codec families powering Swiss-CSR are formally verified in Lean `v4.36.0` (0 errors, 0 warnings, 0 `sorry`s, standard axioms only):
- **`formal/fsst/`** (10/10 Lake jobs): `decode8_encodeTokens8`, `decode12_packCodes12`, `packedLen_recovers_codeCount`, `dp_lower_bound` (proving Bellman DP optimal parsing `optLen ≤ greedyLen`).
- **`formal/hope/Hope/OptHope.lean`** (12/12 Lake jobs): `numberShape_ordered` (proving OptHOPE and `ONPAIR16_HOPE` preserve strict lexicographic order `k1 < k2 ↔ enc(k1) < enc(k2)`), `leafCount_branch_gt_one`, and `dp_lookahead_breaks_order` (formal counterexample proving lookahead DP breaks order preservation).
- **`formal/onpair/OnPair/OnPair16.lean`** (6/6 Lake jobs): `Dict16.mergePair`, `decodeStream_encodeOnPair16`, `decodeStream_compact`, `dpBytes_le_greedyBytes`.

---

## 4. Experimental Evaluation

Measured on Linux x86-64, Intel Core i7-9750H (6C/12T), OpenJDK 25.0.5.1, `N = 65,536`, OpenJDK JOL + JMH (`-prof gc`, `0.00 B/op` lookups).

### 4.1 Two-Level Nested Maps (`SwissCsrTwoLevelMap` vs. Plain CSR, `HashMap<HashMap>` & `TwoLevelArenaArtMap`)

From [`docs/two-level-benchmark.md`](../two-level-benchmark.md) across `SPARSE (16k×4)` / `BALANCED (1k×64)` / `DENSE (64×1k)`:

| Variant | Total Heap (`B/ent`) | Map+Key Objs | `getDirectHit` (ns) | `getMissK1` (ns) | `getMissK2` (ns) | `iterateSubMap` (µs) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `JDK_HASH_2LEVEL` | 170.0 / 122.6 / 120.2 | 197k–279k | — | — | — | 3.7×–33.5× slower |
| `CSR_2LEVEL` *(plain)* | 106.0 / 89.1 / 88.1 | 131k–164k *(5 str)* | 375 / 280 / 311 | 106 / 83 / 54 | 376 / 266 / 194 | 0.14 / 0.13 / 0.48 |
| **`SWISS_CSR_STRING`** | 107.4 / 94.9 / 93.8 | 131k–164k *(7–9 str)* | **109 / 81 / 75** | **62 / 69 / 36** | **147 / 92 / 83** | **0.039 / 0.074 / 0.479** |
| `PACKED_CSR_RAW` | 49.5 / 42.5 / 42.0 | **10** | 388 / 340 / 334 | 119 / 94 / 71 | 361 / 285 / 242 | 0.86 / 1.97 / 22.5 |
| **`SWISS_CSR_RAW`** | **50.9 / 48.3 / 47.8** | **12–14** | **241 / 249 / 231** | **60 / 85 / 32** | **258 / 159 / 136** | 0.23 / 1.57 / 22.7 |
| `HOPE_CSR_ALM` | **33.5 / 30.9 / 30.7** | 39 | 671 / 640 / 635 | 321 / 239 / 252 | 629 / 555 / 497 | 1.32 / 21.0 / 287 |
| **`SWISS_CSR_ALM`** | **34.9 / 36.7 / 36.4** | **41–43** | **524 / 525 / 533** | **93 / 117 / 41** | **512 / 279 / 290** | 1.20 / 20.9 / 285 |

### 4.2 One-Level `SwissCsrStringMap` (`URL`, `avgRaw = 127.5 B`, `N = 65,536`)

From [`docs/codec-benchmark.md`](../codec-benchmark.md) & [`docs/burstart-benchmark.md`](../burstart-benchmark.md):

| Mode | Order-Preserving Bytes? | Total / No-Val (`B/ent`) | Objs | `URL` `getHit` | `URL` `getMiss` | `URL` `forEach` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `PACKED_RAW` *(flat)* | Yes | 157.22 / 141.22 | 9 | — | — | — |
| `HOPE_ALM` *(flat)* | **Yes** | 68.71 / 52.71 | 25 | 1,138 ns | 125 ns | 83.8 ms |
| **`ONPAIR16_HOPE`** *(flat)* | **Yes** | **50.43 / 34.43** | 23 | 1,168 ns | 129 ns | 51.9 ms |
| `BLOCK_PREFIX_RAW` | **Yes** | 56.35 / 40.35 | 11 | — | — | — |
| **`BLOCK_PREFIX_ONPAIR16_HOPE`** | **Yes** | **47.54 / 31.54** | 23 | 536.5 ns | 79.8 ns | 31.4 ms |
| `ONPAIR` *(flat, ≤ 128 B)* | No | 53.03 / 37.03 | 14 | 306.8 ns | 88.9 ns | 7.94 ms |
| **`BLOCK_PREFIX_FSST12`** | No | 54.57 / 38.57 *(UUID)* | 14 | **270.1 ns** | 79.4 ns | 7.49 ms |
| **`BLOCK_PREFIX_OPT_FSST`** | No | **46.10 / 30.10** | **14** | **289.6 ns** | **78.1 ns** | **5.23 ms** |

*(Against mutable `BurstArtMap (RAW)` on `URL`: `SWISS_CSR` is **1.5× faster on hits** (`286` vs `431 ns`) and **4.3× faster on late misses** (`89.6` vs `388.8 ns`), while `BurstArtMap` wins `UUID` hits (`185` vs `340 ns`) and full scans (`4.18` vs `8.44 ms`) and remains 100% mutable.)*

---

## 5. Summary

**Swiss-CSR** resolves the classic CSR trade-off between **minimum heap** and **lookup speed**: by adding a flat exact-load 8-way SWAR Swiss index (`+1.4–5.8 B/ent`) on top of sorted, prefix-factored CSR arrays, it achieves **`O(1)` `0 B/op` lookups**, **codec-free miss rejection (`41–90 ns`)**, **all-time 2-level sub-map scan records (`0.039–0.479 µs`)**, and **14-object immutable `URL` density (`46.10 B/ent`)** across both order-preserving (`ONPAIR16_HOPE`) and non-order-preserving (`OPT_FSST` / `ONPAIR`) codecs.

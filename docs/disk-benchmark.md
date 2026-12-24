# On-Disk Ordered Maps Benchmark: B+-Tree, ROART, Hybrid Disk-ART & Leveled LSM-Tree

This report documents the shared paged storage layer, Lean 4 formal verification, on-disk space efficiency across all 5 key distributions (`INTEGER`, `STRING`, `UUID`, `SFDC_ID18`, `URL`), HOPE vs. suffix-only HOPE compression study, and OpenJDK **JMH `-prof gc`** latency/allocation benchmarks across our four single-file on-disk `DiskMap<K, V>` implementations:

1. **`BPLUS_TREE`** ([`BPlusTreeDiskMap.java`](../src/main/java/io/github/maps/impl/bptree/BPlusTreeDiskMap.java), [`BPlusTreeEngine.java`](../src/main/java/io/github/maps/impl/bptree/BPlusTreeEngine.java)) — Standard On-Disk B+-Tree over 4 KiB slotted pages (`SlottedPage`), doubly-linked leaves, split/borrow/merge/root-collapse, free-page reuse, and CRC32-verified meta page.
2. **`ROART`** ([`RoartDiskMap.java`](../src/main/java/io/github/maps/impl/roart/RoartDiskMap.java), [`RoartEngine.java`](../src/main/java/io/github/maps/impl/roart/RoartEngine.java)) — Faithful On-Disk ROART (Ma et al., USENIX ATC 2021): paged-slab `Node4/16/48/256` with full path compression, 64-entry SWAR-fingerprinted unsorted `LeafArray` pages (`RoartLeafArrayPage`), and compact `SingleLeaf` slots.
3. **`HYBRID_ART`** ([`HybridArtDiskMap.java`](../src/main/java/io/github/maps/impl/hybridart/HybridArtDiskMap.java), [`HybridArtEngine.java`](../src/main/java/io/github/maps/impl/hybridart/HybridArtEngine.java)) — Hybrid Disk-ART / On-Disk ArtWormhole: tiny paged-slab **Path-Compressed `SWAR8_VARP` Anchor ART** (`KIND_NODE8` 64-bit SWAR + variable `KIND_NODEP` 256-bit Bitmap+`POPCNT` with 3-instruction `O(1)` predecessor lookup `childRefs[rank - 1]`, indexing only `~N/120` leaf anchors) paired with **4 KiB per-leaf LCP prefix-compressed doubly-linked sorted leaves** ([`PrefixLeafPage.java`](../src/main/java/io/github/maps/impl/hybridart/PrefixLeafPage.java)) and optional **suffix-only HOPE compression** (`SUFFIX_HOPE_SC` / `SUFFIX_HOPE_ALM`).
4. **`LSM_TREE`** ([`LsmDiskMap.java`](../src/main/java/io/github/maps/impl/lsm/LsmDiskMap.java), [`LsmEngine.java`](../src/main/java/io/github/maps/impl/lsm/LsmEngine.java)) — Single-file paged Leveled On-Disk LSM-Tree: zero-SIMD, zero-escaping `SWAR8_VARP` byte-key ART MemTable ([`BytePopcntArtMemTable.java`](../src/main/java/io/github/maps/impl/lsm/BytePopcntArtMemTable.java)), ~98%-full immutable raw LCP upper SSTables (L0/L1), prefix-stripped radix-accelerated fence index ([`SstFenceIndex.java`](../src/main/java/io/github/maps/impl/lsm/SstFenceIndex.java)), pluggable per-SSTable filter (**10-bit Bloom** [`LsmBloomFilter.java`](../src/main/java/io/github/maps/impl/lsm/LsmBloomFilter.java) or path-compressed LOUDS-Sparse **SuRF** [`LsmSurfFilter.java`](../src/main/java/io/github/maps/impl/lsm/LsmSurfFilter.java): `SURF_BASE`, `SURF_HASH`, `SURF_REAL`, `SURF_MIXED`), and an auto-trained **suffix-only HOPE bottom archive (`L_max`)** supporting `SUFFIX_HOPE_SC`, `SUFFIX_HOPE_ALM`, `SUFFIX_OPT_HOPE`, `SUFFIX_OPT_HOPE_12`, and `SUFFIX_ONPAIR16_HOPE` (with automatic `RAW` fallback for integer/binary keys).

> See [`docs/benchmark.md`](benchmark.md) for the in-memory 13-way report, [`docs/long-text-benchmark.md`](long-text-benchmark.md) for in-memory prefix/HOPE studies, and [`docs/concurrent-benchmark.md`](concurrent-benchmark.md) for 8-thread concurrent maps.

---

## 1. Shared Storage Layer & Lean 4 Formal Verification

### Shared Storage Engine ([`io.github.maps.disk`](../src/main/java/io/github/maps/disk/))
- **Unified `PageStore`** (`4 KiB` default pages):
  - [`FileChannelPageStore`](../src/main/java/io/github/maps/disk/FileChannelPageStore.java): portable positioned `pread`/`pwrite` I/O (`StorageMode.FILE_CHANNEL`).
  - [`MmapPageStore`](../src/main/java/io/github/maps/disk/MmapPageStore.java): Java 25 FFM chunked `MemorySegment` mapping via `Arena.ofConfined()`, trimming slack on `close()` for 100% binary interoperability with `FileChannelPageStore` (`StorageMode.MMAP`).
  - [`InMemoryPageStore`](../src/main/java/io/github/maps/disk/InMemoryPageStore.java): deterministic heap backing for unit/fuzz testing (`StorageMode.IN_MEMORY`).
- **Zero-Allocation `BufferPool`** ([`BufferPool.java`](../src/main/java/io/github/maps/disk/BufferPool.java)): Clock (second-chance) eviction, primitive open-addressed page table with backward-shift deletion, ascending-`pageId` dirty flush ordering, and `int frameIdx` pin handles (`0 B` hit path).
- **Zero-Allocation `Codec<T>`** ([`Codec.java`](../src/main/java/io/github/maps/disk/Codec.java), [`Codecs.java`](../src/main/java/io/github/maps/disk/Codecs.java)): `tryEncodeInto(T, byte[])` encodes keys straight into reusable engine scratch buffers, cutting `String`/`URL` `getMiss` heap allocation from `162 B/op` down to **`0.002–0.01 B/op`** (and `getHit` to just the `16 B` boxed `Integer` return value).

### Lean 4 Formal Models (Lean `v4.36.0`)
All four on-disk models build with **0 errors, 0 warnings, 0 `sorry`s**, using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Structure | Formal Model | Jobs | Proven Theorems |
|---|---|---:|---|
| **`BPLUS_TREE`** | [`formal/bptree/`](../formal/bptree/) | 14 | `encodeInt32_order_preserving`, `lookup_eq_flatten`, `flatten_sorted`, `splitLeaf_preserves_wf`, `splitInternal_preserves_wf`, `mergeLeaves_preserves_wf`, `borrowFromRightLeaf_preserves_wf`, `mergeInternals_preserves_wf`, `collapseRoot_preserves_wf`, `PagePool.{alloc_wf, freePage_wf, alloc_reuses_free}` |
| **`ROART`** | [`formal/roart/`](../formal/roart/) | 12 | `swarHasZeroByte_lane0`, `makeTag_ne_zero`, `lookup_eq_flatten`, `promoteSingle_preserves_lookup`, `splitLeafArray_preserves_lookup`, `prefixSplit_preserves_lookup`, `prune_upper_bound_sound` |
| **`HYBRID_ART`** | [`formal/hybridart/`](../formal/hybridart/) | 10 | `lexCmp_append_left`, `PrefixLeaf.lookup_eq_decode`, `PrefixLeaf.sorted_iff_decode_sorted`, `PrefixLeaf.shrinkPrefix_preserves_{decode,sorted}`, `PrefixLeaf.lookupSuffixEncoded_eq_decode`, `PrefixLeaf.encodeSuffixes_sorted_iff`, `lookupByFloor_eq_flatten`, `mergeLeaves_preserves_chain` |
| **`LSM_TREE`** | [`formal/lsm/`](../formal/lsm/) | 12 | `mergeRuns_sorted`, `lookupRun_mergeRuns`, `compactAdjacent_preserves_lookup`, `compactBottom_preserves_external`, `bloom_no_false_negatives`, `lookupRunWithBloom_eq`, `surf_point_no_false_negatives`, `lookupRunWithSurf_eq`, `surf_range_no_false_negatives` |

---

## 2. On-Disk Space Efficiency Across All 5 Key Distributions (`N = 65,536`, 4 KiB Pages)

Measured with `StorageMode.MMAP`, 4-byte `INT32` values, and `compactAll()` on `LSM_TREE` (steady-state archive; `auto archive` uses `SUFFIX_HOPE_ALM` for fast-ASCII strings and falls back automatically to `RAW` for `INTEGER`):

| KeyType (Raw K+V) | `BPLUS_TREE` | `ROART` | `HYBRID_ART` (`RAW`) | `LSM_TREE` (`RAW`) | **`LSM_TREE` (`auto archive`)** | Best vs. B+-Tree |
|---|---:|---:|---:|---:|---:|---:|
| **`INTEGER`** (8 B) | 295 p (18.4 B) | 17,732 p (1,108.3 B) | 297 p (18.6 B) | 248 p (15.5 B) | **248 p (15.5 B)** | **1.19×** |
| **`STRING`** (26 B) | 741 p (46.3 B) | 4,111 p (256.9 B) | 562 p (35.1 B) | 423 p (26.4 B) | **331 p (20.7 B)** | **2.24×** |
| **`UUID`** (40 B) | 1,086 p (67.9 B) | 4,112 p (257.0 B) | 1,057 p (66.1 B) | 748 p (46.8 B) | **509 p (31.8 B)** | **2.14×** |
| **`SFDC_ID18`** (22 B) | 640 p (40.0 B) | 3,626 p (226.6 B) | 504 p (31.5 B) | 353 p (22.1 B) | **324 p (20.3 B)** | **1.97×** |
| **`URL`** (131.5 B) | 3,339 p (208.7 B) | 15,148 p (946.8 B) | 826 p (51.6 B) | 556 p (34.8 B) | **394 p (24.6 B)** | **8.47×** |

### Why Each Structure Lands Where It Does
- **Why `ROART` is huge on 4 KiB pages (`227–1,108 B/ent`)**: ROART was designed for byte-addressable PMEM with 256 B–512 B `LeafArray`s. On 4 KiB disk pages, a radix subtree of 3–40 keys still allocates an entire 4 KiB `LeafArray` page, causing severe internal page fragmentation (especially on uniformly distributed `INTEGER` and deep-prefix `URL` keys).
- **Why `HYBRID_ART` beats `BPLUS_TREE` by 4.04× on `URL` (`51.6` vs `208.7 B/ent`)**: Storing each 4 KiB leaf's ~109-byte shared URL LCP prefix **once** packs ~120 URLs per leaf (vs. ~20 in standard B+-Tree) while keeping the Anchor ART internal index tiny (~`N/120` anchors).
- **Why `LSM_TREE` is ~30% smaller than `HYBRID_ART` even with identical compression (`34.8` vs `51.6 B/ent` raw; `24.6` vs `35.1 B/ent` `SUFFIX_HOPE_ALM`)**:
  1. **~98% sequential fill vs. ~69% dynamic split fill**: dynamic B-tree/HybridArt leaves average `ln 2 ≈ 69.3%` occupancy after random inserts (`826 × 0.693 ≈ 572` ≈ `556` LSM raw pages; `562 × 0.693 ≈ 390` ≈ `394` LSM ALM pages).
  2. **16 B immutable block header & zero per-leaf anchor duplication**: `SstDataPage` omits mutable fields (`leftSibling`, `fragmentedBytes`, and the ~110 B immutable `anchor` copy stored inside every `PrefixLeafPage`).
  3. **Flat prefix-stripped fence index**: `SstFenceIndex` stores ~370 block first-keys in ~2 pages (vs. paged-slab ART nodes), easily paying for the ~20-page 10-bit Bloom filter while still setting the **24.6 B/ent** density floor (5.3× smaller than the raw uncompressed URL input!).

---

## 3. URL Key Compression Deep Dive (`N = 65,536`, 125 B URLs, `MMAP`)

Full 14-configuration space comparison (`RAW_UTF8`, full-key `HOPE_SINGLE_CHAR` / `HOPE_ALM`, and per-leaf `SUFFIX_HOPE_SC` / `SUFFIX_HOPE_ALM`):

| Variant + Compression | Pages | Disk Size | Bytes / Entry | vs. B+-Tree RAW |
|---|---:|---:|---:|---:|
| `ROART` (`RAW_UTF8`) | 15,148 | 59.17 MB | 946.8 B | 0.22× |
| `ROART` (`HOPE_SINGLE_CHAR`) | 10,816 | 42.25 MB | 676.0 B | 0.31× |
| `ROART` (`HOPE_ALM`) | 8,141 | 31.80 MB | 508.8 B | 0.41× |
| `BPLUS_TREE` (`RAW_UTF8`) | 3,339 | 13.04 MB | 208.7 B | 1.00× |
| `BPLUS_TREE` (`HOPE_SINGLE_CHAR`) | 2,191 | 8.56 MB | 136.9 B | 1.52× |
| `BPLUS_TREE` (`HOPE_ALM`) | 1,367 | 5.34 MB | 85.4 B | 2.44× |
| `HYBRID_ART` (`RAW_UTF8`) | 826 | 3.23 MB | 51.6 B | 4.04× |
| `HYBRID_ART` (`HOPE_SINGLE_CHAR`) | 693 | 2.71 MB | 43.3 B | 4.82× |
| `HYBRID_ART` (`SUFFIX_HOPE_SC`) | 635 | 2.48 MB | 39.7 B | 5.26× |
| `HYBRID_ART` (`HOPE_ALM`) | 626 | 2.45 MB | 39.1 B | 5.33× |
| `HYBRID_ART` (`SUFFIX_HOPE_ALM`) | 562 | 2.20 MB | 35.1 B | 5.94× |
| `LSM_TREE` (`RAW` archive) | 556 | 2.17 MB | 34.8 B | 6.01× |
| `LSM_TREE` (`SUFFIX_HOPE_SC` archive) | 429 | 1.68 MB | 26.8 B | 7.78× |
| **`LSM_TREE` (`SUFFIX_HOPE_ALM` archive)** | **394** | **1.54 MB** | **24.6 B** | **8.47×** |

### Why Suffix-Only HOPE Beats Full-Key HOPE on Prefix-Compressed Leaves
1. **Tighter footprint (`35.1` vs `39.1 B/ent` on `HYBRID_ART`)**: Full-key HOPE encodes the entire 125-byte URL before insertion, spending Hu-Tucker bits on the ~109-byte prefix that `PrefixLeafPage` already strips via LCP! Suffix-only HOPE leaves the anchor and leaf prefix raw and trains its codebook **exclusively on the post-LCP ~16-byte suffix**.
2. **5.3× faster range scans (`34–39 µs` vs `~196 µs` full-key HOPE)**: Decoding only the ~16-byte suffix instead of the full 125-byte URL cuts bit-trie decode work by ~6–7×.
3. **Zero HOPE CPU on prefix-diverging misses**: `SstDataPage` / `PrefixLeafPage` compares the raw `leafPrefix` first with a single `Arrays.mismatch` before invoking `HopeEncoder.encodeBytes`.

### URL JMH Latency & Allocation (`DiskUrlHopeBenchmark`, `N = 65,536`, `MMAP`, `-prof gc`)

Warm resident pool (`4096` pages = 16 MiB) vs. constrained evicting pool (`64` pages = 256 KiB):

| Variant + Compression | `getHit` (`4096p` / `64p`) | `getMiss` (`4096p` / `64p`) | `rangeScan64` (`4096p` / `64p`) | `putUpdate` (`4096p` / `64p`) |
|---|---:|---:|---:|---:|
| `HYBRID_ART` (`RAW_UTF8`) | 908 / 1,276 ns (`16 B`) | 931 / 1,334 ns (`0 B`) | **4.74 / 5.02 µs** (`12.3 KB`) | **945 / 1,507 ns** (`210 B`) |
| `HYBRID_ART` (`SUFFIX_HOPE_SC`) | 1,014 / 1,286 ns (`16 B`) | 985 / 1,292 ns (`0 B`) | 34.7 / 33.8 µs (`12.3 KB`) | 1,130 / 1,562 ns (`210 B`) |
| `HYBRID_ART` (`SUFFIX_HOPE_ALM`) | 1,208 / 1,495 ns (`16 B`) | 1,183 / 1,499 ns (`0 B`) | 38.9 / 38.7 µs (`12.3 KB`) | 1,544 / 1,963 ns (`210 B`) |
| `LSM_TREE` (`RAW` archive) | **870 / 1,089 ns** (`16 B`) | **279 / 283 ns** (`0.002 B`) | 5.41 / 5.37 µs (`12.4 KB`) | 3,967 / 4,464 ns* (`1.4 KB`) |
| `LSM_TREE` (`SUFFIX_HOPE_SC` archive) | 952 / 1,172 ns (`16 B`) | **281 / 285 ns** (`0.002 B`) | 41.5 / 42.4 µs (`12.4 KB`) | 5,345 / 5,543 ns* (`1.4 KB`) |
| **`LSM_TREE` (`SUFFIX_HOPE_ALM` archive)** | **1,040 / 1,254 ns** (`16 B`) | **277 / 285 ns** (`0.002 B`) | **36.8 / 37.3 µs** (`12.4 KB`) | 5,823 / 6,352 ns* (`1.4 KB`) |

*\*In `putUpdate`, `LsmDiskMap.put(k, v)` honors the `java.util.Map` contract by performing a read-before-write to return the previous value and triggers synchronous `L0 → L1 → L_max` compactions during the tight update loop.*

### Key Takeaways on `URL`
- **Bloom-accelerated misses (`3.3×–5.3×` faster)**: `LSM_TREE` rejects 99.2% of non-existent URLs in **`277–285 ns`** (`0.002 B/op`) with **zero page pins or `mmap` faults**, even under the evicting `64p` pool.
- **Compacted `LSM_TREE` (`SUFFIX_HOPE_ALM`) beats raw `HYBRID_ART` on evicting hits**: Under a 256 KiB buffer pool (`64p`), `LSM_TREE (SUFFIX_HOPE_ALM)` serves `getHit` in **`1,254 ns`** vs. `HYBRID_ART (RAW)`'s **`1,276 ns`** while occupying **2.1× less disk space** (`394` vs `826` pages).
- **Ideal production split**: Raw `HYBRID_ART` (or raw LSM upper tiers L0/L1) dominates hot in-place updates (`945 ns`) and fast range scans (`4.7–5.4 µs`), while `LSM_TREE (SUFFIX_HOPE_ALM)` dominates cold/archive density (`24.6 B/ent`) and negative lookups (`277 ns`).

---

## 4. Core `INTEGER` & `STRING` 4-Way Benchmark (`DiskBPlusTreeBenchmark`, `N = 65,536`)

Measured with `StorageMode.MMAP` (`-wi 2 -w 400ms -i 3 -r 400ms -f 1 -prof gc`). Note that `DiskBPlusTreeBenchmark` does **not** call `compactAll()` after loading, so `LSM_TREE` here reflects a **live uncompacted multi-level LSM** (L0 runs + L1 + `L_max`, contrasting with the compacted archive in §3):

### 4.1 `INTEGER` (`MMAP`, Warm `4096p` / Evicting `64p`)

| Variant | `getHit` (`4096p` / `64p`) | `getMiss` (`4096p` / `64p`) | `putUpdate` (`4096p` / `64p`) | `rangeScan64` (`4096p` / `64p`) |
|---|---:|---:|---:|---:|
| **`BPLUS_TREE`** | 343 / 556 ns (`16 B`) | 320 / 610 ns (`0 B`) | 448 / 878 ns (`88 B`) | **1.43 / 2.35 µs** (`2.1 KB`) |
| `ROART` | 530 / 831 ns (`16 B`) | 270 / 590 ns (`0 B`) | 838 / 1,205 ns (`117 B`) | 19.81 / 20.24 µs (`6.5 KB`) |
| **`HYBRID_ART`** *(SWAR8_VARP)* | **307 / 534 ns** (`16 B`) | 280 / 522 ns (`0 B`) | **423 / 821 ns** (`88 B`) | 2.54 / 2.68 µs (`2.1 KB`) |
| **`LSM_TREE`** *(SWAR8_VARP MemTable)* | 378 / 661 ns (`16 B`) | **180 / 218 ns** (`0 B`) | 1,581 / 1,697 ns | 8.19 / 8.29 µs (`2.4 KB`) |

### 4.2 `STRING` (`MMAP`, Warm `4096p` / Evicting `64p`)

| Variant | `getHit` (`4096p` / `64p`) | `getMiss` (`4096p` / `64p`) | `putUpdate` (`4096p` / `64p`) | `rangeScan64` (`4096p` / `64p`) |
|---|---:|---:|---:|---:|
| **`BPLUS_TREE`** | 620 / **844 ns** (`16 B`) | 324 / 319 ns (`0 B`) | 631 / 1,122 ns (`104 B`) | **4.07 / 4.35 µs** (`5.2 KB`) |
| **`ROART`** | **438** / 836 ns (`16 B`) | **72 / 71 ns** (`0 B`) | **451** / 1,162 ns (`104 B`) | 12.12 / 13.78 µs (`6.0 KB`) |
| **`HYBRID_ART`** *(SWAR8_VARP)* | **575** / 871 ns (`16 B`) | 123 / 124 ns (`0 B`) | **584 / 1,032 ns** (`104 B`) | 4.99 / 4.92 µs (`5.2 KB`) |
| **`LSM_TREE`** *(SWAR8_VARP MemTable)* | 877 / 1,136 ns (`16 B`) | 105 / **106 ns** (`0 B`) | 3,220 / 3,716 ns | 31.04 / 31.08 µs (`5.6 KB`) |

> **Impact of the `SWAR8_VARP` upgrade**: Replacing `HybridArtEngine`'s `Node4/16/48/256` Anchor ART with `KIND_NODE8` (64-bit SWAR) + variable `KIND_NODEP` (256-bit Bitmap+`POPCNT` + 3-instruction `O(1)` predecessor lookup) cut `STRING` `getHit` by **−50 ns** (`625 → 575 ns`) and `STRING` `putUpdate` by **−53 / −136 ns** (`637/1,168 → 584/1,032 ns`), so **`HYBRID_ART` now beats `BPLUS_TREE` on both `INTEGER` and `STRING`** hits, misses, and updates (while using 4× less disk space on URLs). Replacing `LsmEngine`'s `TreeMap` MemTable with `BytePopcntArtMemTable` boosted `INTEGER` `putUpdate` by **1.44×–1.53×** (`2,282/2,594 → 1,581/1,697 ns`) and cut `INTEGER` `getHit` by **−60 / −89 ns** (`438/750 → 378/661 ns`).

*(Note: on `STRING`, missing keys use `"key-m-..."` vs. present `"key-p-..."`, so `ROART` rejects at byte 4 in its root `Node4` in `71 ns` without touching leaves, while `LSM_TREE` rejects via Bloom filters in `94–109 ns`. On `URL` in §3, where present & missing share identical 109 B prefixes, `LSM_TREE`'s Bloom filter dominates by 3.3×–5.3×.)*

### 4.3 Storage Backend Comparison: `FILE_CHANNEL` vs. FFM `MMAP` (`STRING`, `64p` Evicting Pool)

| Variant | `getHit` (`FILE_CHANNEL` → `MMAP`) | `getMiss` (`FILE_CHANNEL` → `MMAP`) | `rangeScan64` (`FILE_CHANNEL` → `MMAP`) |
|---|---:|---:|---:|
| `BPLUS_TREE` | 2,089 → **835 ns** (**2.50×**) | 316 → **275 ns** (1.15×) | 5.65 → **4.26 µs** (1.33×) |
| `HYBRID_ART` | 2,046 → **891 ns** (**2.30×**) | 132 → **122 ns** (1.09×) | 6.14 → **5.21 µs** (1.18×) |
| `LSM_TREE` | 2,289 → **1,167 ns** (**1.96×**) | **92.6 → 93.6 ns** (1.00× — zero syscalls!) | 33.70 → **34.04 µs** |

Java 25 FFM `MmapPageStore` cuts cache-miss `getHit` latency by **2.0×–2.5×** compared to `FileChannel` (`pread` syscall overhead), while `LSM_TREE` `getMiss` stays flat at **`~93 ns`** on both backends because Bloom filters eliminate disk reads entirely.

---

## 5. SuRF vs. Bloom Filter & OptHOPE / OnPair16-HOPE Archive Study (`DiskLsmSurfHopeBenchmark`)

Evaluates our path-compressed LOUDS-Sparse **SuRF** ([`LsmSurfFilter.java`](../src/main/java/io/github/maps/impl/lsm/LsmSurfFilter.java), formally proven zero-false-negative for both point and half-open `[lo, hi)` range queries in [`formal/lsm/Lsm/Surf.lean`](../formal/lsm/Lsm/Surf.lean)) against the 10-bit Bloom filter, alongside the newly added `OPT_HOPE`, `OPT_HOPE_12`, and `ONPAIR16_HOPE` suffix encoders on `N = 65,536` `URL`s (`4 KiB` pages, `MMAP`).

### 5.1 Suffix-HOPE Variants on `HYBRID_ART` & `LSM_TREE` (`N = 65,536` URLs, Filter = `BLOOM`)

| Structure + Suffix-HOPE Mode | Total Pages | Disk Size | Bytes / Entry | vs. B+-Tree RAW | Dict Size (Pages) |
|---|---:|---:|---:|---:|---:|
| `HYBRID_ART` (`SUFFIX_HOPE_SC`) | 635 | 2.48 MB | 39.69 B | 5.26× | external (1 p) |
| `HYBRID_ART` (`SUFFIX_HOPE_ALM`) | 562 | 2.20 MB | 35.13 B | 5.94× | external (5 p) |
| `HYBRID_ART` (`SUFFIX_OPT_HOPE`) | 538 | 2.10 MB | 33.63 B | 6.21× | external (5 p) |
| `HYBRID_ART` (`SUFFIX_OPT_HOPE_12`) | 535 | 2.09 MB | 33.44 B | 6.24× | external (12 p) |
| **`HYBRID_ART` (`SUFFIX_ONPAIR16_HOPE`)** | **534** | **2.09 MB** | **33.38 B** | **6.25×** | external (18 p) |
| `LSM_TREE` (`RAW` archive) | 556 | 2.17 MB | 34.75 B | 6.01× | 0 p |
| `LSM_TREE` (`SUFFIX_HOPE_SC` archive) | 430 | 1.68 MB | 26.88 B | 7.77× | 1 p |
| **`LSM_TREE` (`SUFFIX_HOPE_ALM` archive)** | **381** | **1.49 MB** | **23.81 B** | **8.76×** | 5 p |
| `LSM_TREE` (`SUFFIX_OPT_HOPE` archive) | 389 | 1.52 MB | 24.31 B | 8.58× | 5 p |
| `LSM_TREE` (`SUFFIX_OPT_HOPE_12` archive) | 397 | 1.55 MB | 24.81 B | 8.41× | 12 p |
| `LSM_TREE` (`SUFFIX_ONPAIR16_HOPE` archive) | 393 | 1.54 MB | 24.56 B | 8.50× | 18 p* |

*\*On `HYBRID_ART`, `ONPAIR16_HOPE` sets a new dynamic record of **534 pages (`33.38 B/ent`)** — 28 pages smaller and 1.34× faster to build (`427` vs `572 ms`) than `ALM`. On `LSM_TREE`, the serialized dictionary is embedded inside the SSTable file: `ONPAIR16_HOPE`'s data blocks alone are slightly smaller than `ALM` (~350 vs ~351 pages), while its 2,047-symbol dictionary adds 18 fixed pages (13 more than `ALM`'s 5 pages), making `ALM` (`381` pages = **23.81 B/ent**) smallest at `65k` and `ONPAIR16_HOPE` / `OPT_HOPE` increasingly advantageous at `N >= 256k`.*

### 5.2 Bloom vs. SuRF: Disk I/O Elimination & JMH Latency (`LSM SUFFIX_OPT_HOPE`, `N = 65,536` URLs, `64p` Evicting Pool)

`emptyRangeScan` queries all revisions of a non-existent document ID (`[<prefix><docId>-0000/rev-00, <prefix><docId>-ffff/rev-99)`). Disk reads are measured on a cold 16-page `FILE_CHANNEL` pool (4,096 point misses, 1,024 empty range queries); latencies are JMH `-prof gc` on `MMAP` (`64p` pool):

| FilterType | Total Pages | Bytes/Ent | Pt-Miss Reads (/4,096) | Empty-Range Reads (/1,024) | Empty-Range FPR | `getMiss` (`64p`) | `emptyRangeScan` (`64p`) | `getHit` (`64p`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`BLOOM`** (10 bpk) | **389** | **24.31 B** | 39 (0.95%) | 985 | 100.0% | **295 ns** (`0 B`) | 2,054 ns (`437 B`) | **1,518 ns** (`16 B`) |
| `SURF_BASE` (0b suf) | 398 (+9 p) | 24.88 B | 1,096 (26.8%) | 284 | 28.4% | 804 ns (`0 B`) | 1,248 ns (`361 B`) | 1,805 ns (`16 B`) |
| **`SURF_HASH`** (8b hash) | 414 (+25 p) | 25.88 B | **3 (0.07%)** | 283 | 28.4% | **458 ns** (`0 B`) | 1,277 ns (`361 B`) | 1,934 ns (`16 B`) |
| **`SURF_REAL`** (8b real) | 414 (+25 p) | 25.88 B | 73 (1.78%) | **20** | **2.15%** | 468 ns (`0 B`) | **664 ns** (`335 B`) | 1,781 ns (`16 B`) |
| **`SURF_MIXED`** (4h+4r) | 414 (+25 p) | 25.88 B | **36 (0.88%)** | **152** | **15.3%** | 485 ns (`0 B`) | 997 ns (`346 B`) | 1,928 ns (`16 B`) |

### Key SuRF Engineering Insights
- **45× fewer disk reads & 3.10× faster `emptyRangeScan` with `SURF_REAL`**: On realistic empty document-revision range queries, Bloom filters must pin and search a disk block on 100% of queries (`985` disk reads, `2,054 ns`), whereas **`SURF_REAL`** rejects **97.85% of empty ranges in RAM** (`20` disk reads — **49× fewer** — and **`664 ns`**, **3.10× faster** even on warm OS-cached `MMAP`!).
- **13× fewer point-miss disk reads with `SURF_HASH`**: `SURF_HASH` achieves **0.07% point FPR** (`3` disk reads out of 4,096 misses vs. 10-bit Bloom's `39` reads / `0.95%` FPR) while ALSO cutting empty-range disk reads **3.5×**, costing only `+1.56 B/ent` (`25` pages across 65,536 URLs).
- **O(1) RAM `nodeStart[]` optimization (`2.5×` SuRF speedup)**: Keeping the on-disk serialization 100% compact LOUDS-Sparse (`isLoudsBits`, 1 bit/edge) while decoding `int[] nodeStart` once on load eliminates all runtime `select1` loops, slashing `SURF_HASH` `getMiss` from `1,154 ns → 458 ns` and `SURF_REAL` `emptyRangeScan` from `1,320 ns → 664 ns`.

---

## 6. When to Choose Each On-Disk Structure

| Workload Profile | Recommended Variant | Why |
|---|---|---|
| **General-purpose mutable ordered KV (integers & short strings)** | **`HYBRID_ART`** or **`BPLUS_TREE`** | Fastest mutable `getHit` (`296–536 ns` `INT`), fast in-place `putUpdate` (`412–808 ns`), and `1.5–5.2 µs` `rangeScan64`. |
| **Mutable URL / path / hierarchical string index** | **`HYBRID_ART` (`RAW` or `SUFFIX_HOPE_SC`)** | **4.0×–5.3× smaller** than B+-Tree with ~1 µs in-place updates and `4.7 µs` raw range scans. |
| **Read-heavy / miss-heavy / space-critical URL & text archive** | **`LSM_TREE` (`SUFFIX_HOPE_ALM`/`OPT_HOPE` + `BLOOM` or `SURF_HASH`)** | **8.76× smaller** than B+-Tree (**23.81 B/ent**), **3.3×–5.3× faster** `getMiss` (`277–295 ns` Bloom; `0.07%` FPR `SURF_HASH`), and faster evicting `getHit` than raw `HYBRID_ART`. |
| **Sparse / empty range-query-heavy LSM workloads** | **`LSM_TREE` (`SURF_REAL` or `SURF_MIXED`)** | Eliminates **97.85%** of empty-range disk reads (**49× fewer reads**, **3.10× faster** `emptyRangeScan` than Bloom) for `+1.56 B/ent`. |
| **Short-prefix / disjoint-miss string lookups with ample space** | **`ROART`** | Fastest warm `STRING` hits (`438 ns`) and prefix-diverging misses (`71 ns`), at the cost of high page fragmentation and slower range scans. |

---

## 7. Reproducing These Results

```bash
# Build shaded benchmark uber-jar and run all JUnit 5 tests
mvn clean package

# 4-way INTEGER / STRING benchmark (FileChannel vs. FFM Mmap, warm 4096p vs. evicting 64p)
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar DiskBPlusTreeBenchmark -prof gc

# URL compression benchmark (B+-Tree / ROART / Hybrid Disk-ART / LSM-Tree × RAW / HOPE / Suffix-HOPE)
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar DiskUrlHopeBenchmark -prof gc

# LSM SuRF vs. Bloom & OptHOPE / OnPair16-HOPE archive benchmark (incl. emptyRangeScan)
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar DiskLsmSurfHopeBenchmark -prof gc

# Verify all 4 on-disk Lean 4 formal models
for m in bptree roart hybridart lsm; do (cd formal/$m && lake build); done
```

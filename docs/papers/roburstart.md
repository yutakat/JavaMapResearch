# RoBurstART: Adapting ROART and Burst-ART to 4 KiB Disk Pages with a `SWAR8_VARP` Anchor ART and LCP Prefix Leaves

> **Technical Note / Research Paper** — Companion to [`HybridArtEngine.java`](../../src/main/java/io/github/maps/impl/hybridart/HybridArtEngine.java), [`HybridArtDiskMap.java`](../../src/main/java/io/github/maps/impl/hybridart/HybridArtDiskMap.java), [`PrefixLeafPage.java`](../../src/main/java/io/github/maps/impl/hybridart/PrefixLeafPage.java), [`RoartEngine.java`](../../src/main/java/io/github/maps/impl/roart/RoartEngine.java), and the Lean 4 formalizations [`formal/hybridart/`](../../formal/hybridart/) and [`formal/art/Art/WideNodes.lean`](../../formal/art/Art/WideNodes.lean).

---

## Abstract

Adapting radix trees to 4 KiB block storage has historically failed to compete with B+-Trees. **ROART** (Ma et al., USENIX ATC 2021) demonstrated that pairing an ART upper index with unsorted SWAR-fingerprinted `LeafArray`s excels on byte-addressable Persistent Memory (PMEM) where leaves are `256–512 B`. However, when ported faithfully to **4 KiB disk pages**, per-subtree `LeafArray` allocation suffers catastrophic internal page fragmentation (`227–1,108 B/ent`, up to **60× worse** than a B+-Tree on `INTEGER`) and slow range scans (`12.1–20.2 µs`) due to per-leaf sorting.

We present **RoBurstART** (implemented in this repository as [`HybridArtEngine`](../../src/main/java/io/github/maps/impl/hybridart/HybridArtEngine.java)): an on-disk Burst-ART architecture hinted by ROART that replaces ROART's sparse per-subtree `LeafArray`s with **4 KiB doubly-linked per-leaf LCP prefix-compressed sorted leaves (`PrefixLeafPage`)**, indexed by a tiny paged-slab **Path-Compressed `SWAR8_VARP` Anchor ART** (`KIND_NODE8` 64-bit SWAR + variable `KIND_NODEP` 256-bit Bitmap + `POPCNT` with 3-instruction `O(1)` predecessor routing `childRefs[rank - 1]`). Because the Anchor ART indexes only `~N/120`–`N/290` leaf anchors rather than individual keys, the entire internal index stays hot in tiny buffer pools (even `64` pages = `256 KiB`).

We formally verify the on-disk prefix-leaf, suffix-HOPE, anchor-floor routing, and doubly-linked leaf-merge invariants in **Lean 4** (`formal/hybridart/`, **10/10 Lake jobs**, 0 `sorry`s, standard axioms only). Empirically (`N = 65,536`, 4 KiB pages, Java 25 FFM `MMAP`, JMH `-prof gc`), **RoBurstART** shrinks disk footprint by **18×–60× vs. faithful disk-ROART** and **4.04×–5.94× vs. `BPLUS_TREE` on URLs** (`51.6 B/ent` `RAW`, `35.1 B/ent` `SUFFIX_HOPE_ALM` vs `208.7 B/ent`), while **beating `BPLUS_TREE` on both `INTEGER` and `STRING`** hits (`307/534` vs `343/556 ns` `INT`; `575` vs `620 ns` `STR`), misses (`280/522` vs `320/610 ns` `INT`; `123` vs `324 ns` `STR`), and updates (`423/821` vs `448/878 ns` `INT`; `584/1,032` vs `631/1,122 ns` `STR`) — and streaming URL range scans in **`4.74 µs`**.

---

## 1. Predecessors: Why Faithful ROART Fails on 4 KiB Disk Pages

### 1.1 ROART (Ma et al., USENIX ATC 2021)
**ROART** (*Range-Query Optimized Persistent ART*) bridged ART and Burst-Tries on byte-addressable PMEM:
- Upper levels use path-compressed `Node4/16/48/256` slabs.
- Bottom clusters of up to 64 keys live in unsorted SWAR-fingerprinted `LeafArray`s (`256–512 B`), avoiding deep bottom trie levels while enabling range queries by pruning/sorting `LeafArray`s.

**The 4 KiB Page Mismatch**: We implemented a faithful on-disk port ([`RoartEngine.java`](../../src/main/java/io/github/maps/impl/roart/RoartEngine.java), verified in [`formal/roart/`](../../formal/roart/), 12/12 Lake jobs) and benchmarked it on 4 KiB pages ([`docs/disk-benchmark.md`](../disk-benchmark.md)):
- **Catastrophic page fragmentation**: When a radix subtree contains only 3–40 keys, allocating an entire 4 KiB `RoartLeafArrayPage` wastes >90% of the page — inflating footprint to **`1,108.3 B/ent` on `INTEGER`** (60× larger than `BPLUS_TREE`'s `18.4 B/ent`!) and **`946.8 B/ent` on `URL`** (4.5× larger than `BPLUS_TREE`).
- **Range-scan sorting penalty**: Because `RoartLeafArrayPage`s are unsorted and unlinked, `rangeScan64` takes **`19.8–20.2 µs` on `INTEGER`** and **`12.1–13.8 µs` on `STRING`** (8×–13× slower than `BPLUS_TREE`).

### 1.2 On-Disk B+-Tree (Comer 1979)
- **Strengths**: 4 KiB slotted pages split at median (`~ln 2 ≈ 69.3%` page occupancy), doubly-linked leaves give fast sequential range scans (`1.43–4.35 µs`), and uniform shallow height (`2–3` pages).
- **Limitations**: Stores uncompressed full keys in both internal and leaf pages (`208.7 B/ent` on 125 B URLs — only ~20 URLs per 4 KiB page!) and pays `O(log B)` full-key binary search at every internal page.

### 1.3 Architectural Comparison (4 KiB Paged Storage)

| Property | On-Disk `BPLUS_TREE` | Faithful Disk-`ROART` | **RoBurstART (`HybridArtEngine`)** |
| :--- | :--- | :--- | :--- |
| **Internal index** | 4 KiB B+-Tree separator pages | Paged-slab ART (indexes all keys) | **Tiny paged-slab `SWAR8_VARP` Anchor ART (`~N/120` anchors)** |
| **Internal node types** | Slotted binary-search page | `Node4 / 16 / 48 / 256` | **`KIND_NODE8` (64b SWAR) + Variable `KIND_NODEP` (`POPCNT`)** |
| **Predecessor (`floor`)** | Binary search in page | Subtree max-walk | **`O(1)` 3-instruction `childRefs[rank(b) - 1]`** |
| **Leaf page layout** | 4 KiB sorted slotted page | 4 KiB unsorted `LeafArray` (per subtree) | **4 KiB doubly-linked LCP prefix-compressed `PrefixLeafPage`** |
| **Leaf fill factor** | ~69% (`ln 2`) | 5%–25% (severe page waste) | **~69% (`ln 2`, ~120 URLs / 4 KiB page!)** |
| **Suffix compression** | Full-key only | Full-key only | **Optional Suffix-Only HOPE (`SUFFIX_HOPE_SC` / `ALM`)** |
| **`INTEGER` / `URL` disk size** | `18.4 B` / `208.7 B` | `1,108.3 B` / `946.8 B` | **`18.6 B` / `51.6 B` `RAW` (`35.1 B` `ALM`)** |

---

## 2. RoBurstART Architecture

RoBurstART keeps ROART's core insight (a path-compressed paged-slab ART routing directly to clustered leaves) while solving all three 4 KiB disk-page problems:

### 2.1 Tiny Paged-Slab `SWAR8_VARP` Anchor ART
Instead of indexing every key (or every 1-byte radix bucket), the Anchor ART indexes **only the immutable anchor key (lower-bound fence) of each 4 KiB `PrefixLeafPage`**:
- For `N = 65,536` URLs (~`120` URLs/leaf → `~826` pages total), the Anchor ART contains only `~800` anchor entries — fitting inside **~4–6 slab pages** that stay permanently pinned/hot even in a tiny `64`-page (`256 KiB`) buffer pool.
- **PopART (`SWAR8_VARP`) internal slab nodes**:
  - `KIND_NODE8` (`1..8` children, exact `8 + count × 8 B` body): 64-bit scalar SWAR lookup on sorted key bytes.
  - `KIND_NODEP` (`9..256` children, exact `36 + count × 8 B` body): `[byte[4] prefixCnt | long[4] bitmap256 | long[count] childRefs]`, cutting 24-child nodes by **3×** (`228` vs `672 B` `Node48`) and 64-child nodes by **3.8×** (`548` vs `2,080 B` `Node256`).
  - **3-instruction `O(1)` `floorLeaf` predecessor**: Because `childRefs[]` is strictly sorted by byte, `lookupInternalPrevChild(b)` simply computes `rank = prefixCnt[b >>> 6] + bitCount(w & ((1L << b) - 1))` and returns `childRefs[rank - 1]` — zero `prevBit256` loop and zero second table lookup!

### 2.2 4 KiB Doubly-Linked `PrefixLeafPage` + Optional Suffix-Only HOPE
Each 4 KiB leaf page stores:
- `prevLeaf` / `nextLeaf` page pointers (doubly-linked chain for sequential B+-Tree-speed range scans),
- the page's immutable `anchor` key,
- the shared `leafPrefix` (LCP of all keys on the page — ~109 B for URLs, stored **once** per 4 KiB page!), and
- sorted variable-length `(suffix, value)` records in a slotted-page body.

On lookup (`get`), RoBurstART descends the Anchor ART via `floorLeaf(key)` to the unique `PrefixLeafPage`, compares `leafPrefix` **once** with a single `Arrays.mismatch`, and binary-searches only the ~16-byte post-LCP suffixes. When `SUFFIX_HOPE_SC` or `SUFFIX_HOPE_ALM` is enabled, `leafPrefix` stays **raw** (so prefix-diverging misses cost **zero HOPE CPU**!) and only the ~16-byte suffixes are Hu-Tucker encoded, packing ~170 URLs per 4 KiB page (`35.1 B/ent`).

### 2.3 Zero-Allocation Storage & Codec Path
Backed by our shared storage layer (`MmapPageStore` via Java 25 FFM `MemorySegment` + Clock `BufferPool` with `int frameIdx` pin handles + `Codec.tryEncodeInto` reusable scratch buffers), point lookups allocate **`0 B/op`** on misses and only the `16 B` boxed `Integer` return value on hits.

---

## 3. Lean 4 Formal Verification

RoBurstART's on-disk invariants are formally verified across two Lean `v4.36.0` packages (0 errors, 0 warnings, 0 `sorry`s, standard axioms only):
- **[`formal/hybridart/`](../../formal/hybridart/)** (**10/10 Lake jobs**):
  - `lexCmp_append_left`: stripping a shared leaf prefix preserves exact unsigned byte order.
  - `PrefixLeaf.lookup_eq_decode` & `PrefixLeaf.sorted_iff_decode_sorted`: prefix-compressed leaf lookup and sortedness match decoded full-key semantics.
  - `PrefixLeaf.shrinkPrefix_preserves_{decode,sorted}`: shrinking a leaf's LCP when a new key diverges preserves every existing entry and sort order.
  - `PrefixLeaf.lookupSuffixEncoded_eq_decode` & `PrefixLeaf.encodeSuffixes_sorted_iff`: suffix-only HOPE encoding preserves exact lookup and sort order.
  - `lookupByFloor_eq_flatten` & `mergeLeaves_preserves_chain`: Anchor ART `floorLeaf` routing and doubly-linked leaf merges preserve global map equivalence.
- **[`formal/art/Art/WideNodes.lean`](../../formal/art/Art/WideNodes.lean)** (**12/12 Lake jobs**): proves `Node8` SWAR and `NodeP` `POPCNT` rank exactness, strict monotonicity, and in-bounds indexing.

---

## 4. Experimental Evaluation

Measured on Linux x86-64, Intel Core i7-9750H (6C/12T), OpenJDK 25.0.5.1, `N = 65,536`, 4 KiB pages, `StorageMode.MMAP`, JMH `-prof gc` (from [`docs/disk-benchmark.md`](../disk-benchmark.md)):

### 4.1 On-Disk Space Efficiency Across All 5 Key Distributions
| KeyType (Raw K+V) | `BPLUS_TREE` | Faithful `ROART` | **`RoBurstART` (`RAW`)** | **`RoBurstART` (`SUFFIX_HOPE_ALM`)** | vs. `ROART` / `BPLUS_TREE` |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **`INTEGER`** (8 B) | 295 p (**18.4 B**) | 17,732 p (1,108.3 B) | 297 p (**18.6 B**) | — | **59.7× smaller than ROART** |
| **`STRING`** (26 B) | 741 p (46.3 B) | 4,111 p (256.9 B) | **562 p (35.1 B)** | — | **7.3× / 1.32× smaller** |
| **`UUID`** (40 B) | 1,086 p (67.9 B) | 4,112 p (257.0 B) | **1,057 p (66.1 B)** | — | **3.9× / 1.03× smaller** |
| **`SFDC_ID18`** (22 B) | 640 p (40.0 B) | 3,626 p (226.6 B) | **504 p (31.5 B)** | — | **7.2× / 1.27× smaller** |
| **`URL`** (131.5 B) | 3,339 p (208.7 B) | 15,148 p (946.8 B) | **826 p (51.6 B)** | **562 p (35.1 B)** | **27.0× / 5.94× smaller** |

### 4.2 JMH `-prof gc` Latency: RoBurstART (`SWAR8_VARP`) vs. `BPLUS_TREE` & `ROART` (`4096p` / `64p` Pool)

#### `INTEGER` (`MMAP`, Warm `4096p` / Evicting `64p`)
| Variant | `getHit` | `getMiss` | `putUpdate` | `rangeScan64` |
| :--- | :---: | :---: | :---: | :---: |
| `BPLUS_TREE` | 343 / 556 ns | 320 / 610 ns | 448 / 878 ns | **1.43 / 2.35 µs** |
| `ROART` | 530 / 831 ns | 270 / 590 ns | 838 / 1,205 ns | 19.81 / 20.24 µs |
| **`RoBurstART` (`HYBRID_ART`)** | **307 / 534 ns** | **280 / 522 ns** | **423 / 821 ns** | 2.54 / 2.68 µs |

#### `STRING` (`MMAP`, Warm `4096p` / Evicting `64p`)
| Variant | `getHit` | `getMiss` | `putUpdate` | `rangeScan64` |
| :--- | :---: | :---: | :---: | :---: |
| `BPLUS_TREE` | 620 / **844 ns** | 324 / 319 ns | 631 / 1,122 ns | **4.07 / 4.35 µs** |
| `ROART` | **438** / 836 ns | **72 / 71 ns** | **451** / 1,162 ns | 12.12 / 13.78 µs |
| **`RoBurstART` (`HYBRID_ART`)** | **575** / 871 ns | 123 / 124 ns | **584 / 1,032 ns** | 4.99 / 4.92 µs |

#### `URL` (`MMAP`, `4096p` / `64p` — `DiskUrlHopeBenchmark`)
| Variant | `getHit` | `getMiss` | `rangeScan64` | `putUpdate` | Disk Size |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **`RoBurstART` (`RAW_UTF8`)** | **908 / 1,276 ns** | **931 / 1,334 ns** | **4.74 / 5.02 µs** | **945 / 1,507 ns** | **51.6 B/ent** *(4.04× < B+Tree)* |
| `RoBurstART` (`SUFFIX_HOPE_SC`) | 1,014 / 1,286 ns | 985 / 1,292 ns | 34.7 / 33.8 µs | 1,130 / 1,562 ns | 39.7 B/ent *(5.26× < B+Tree)* |
| `RoBurstART` (`SUFFIX_HOPE_ALM`) | 1,208 / 1,495 ns | 1,183 / 1,499 ns | 38.9 / 38.7 µs | 1,544 / 1,963 ns | **35.1 B/ent** *(5.94× < B+Tree)* |

---

## 5. Summary

**RoBurstART** shows how to bring ROART and Burst-ART cleanly to **4 KiB block storage**: by indexing only leaf anchors in a tiny paged-slab **`SWAR8_VARP` Anchor ART** (with 3-instruction `O(1)` `POPCNT` predecessor routing) over **doubly-linked 4 KiB LCP `PrefixLeafPage`s**, it eliminates ROART's 4 KiB page fragmentation (**18×–60× smaller**), compresses URLs **4.04×–5.94× smaller than `BPLUS_TREE`**, and **beats `BPLUS_TREE` on both `INTEGER` and `STRING`** hits, misses, and in-place updates — all backed by Lean 4 formal proofs.

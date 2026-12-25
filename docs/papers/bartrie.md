# B-ARTrie: A Two-Node-Type Bitmap B-Tree Unifying Range-Split Balance with Radix Path Compression

> **Technical Note / Research Paper** — Companion to [`BitmapBTreeMap.java`](../../src/main/java/io/github/maps/impl/art/BitmapBTreeMap.java) (*B-ARTrie* prototype), [`BitmapBTreeMapTest.java`](../../src/test/java/io/github/maps/impl/art/BitmapBTreeMapTest.java), [`BitmapBTreeBenchmark.java`](../../src/main/java/io/github/maps/bench/BitmapBTreeBenchmark.java), and the Lean 4 formalization [`formal/bitmapbtree/BitmapBTree/Model.lean`](../../formal/bitmapbtree/BitmapBTree/Model.lean).

---

## Abstract

Ordered in-memory indexes historically force a choice between **B-Tree balance** and **Radix-Tree prefix compression**: traditional B-Trees maintain `~ln 2 ≈ 69%` leaf occupancy via median splits, but duplicate shared prefixes and perform `O(log B)` full-key comparisons per node; Adaptive Radix Trees (ART) and Burst-ARTs skip shared prefixes in `O(k)` time, but 1-byte-per-slot radix bursting scatters keys across sparse leaves (`13%–25%` fill on wide fanouts); and Height Optimized Tries (HOT) balance trie height via compound discriminative-bit masks, at the cost of complex `PEXT` mask synthesis and rebalancing logic.

We present **B-ARTrie** (*Bitmap Adaptive Radix B-Tree*, prototyped as `BitmapBTreeMap<V>`): a minimal, formally verified index built from **only two node types** — **`NodePR`** (a 4-byte-aligned 256-bit range-bitmap internal node with optional path compression) and **`NodeWH`** (an unsorted flat SWAR leaf, `B = 64` or `32`) — with **zero SIMD**, **zero BMI2 `PEXT`**, and **zero arbitrary skew thresholds**. In a `NodePR`, bit `0` is always `1` and each set bit marks the inclusive start `lo` of a contiguous byte range `[lo, hi]`; inclusive-rank routing (`popcount(0..b) - 1`) maps any byte to its range slot in `O(1)` without consuming the branch byte. When a leaf overflows, **Case B** inserts a single median boundary bit `mid` into the parent `NodePR` (yielding classic B-Tree `~68%` dynamic leaf fill), while **Case A** (all `B + 1` keys share byte `h`) carves out a width-1 slot `[h, h]` linked to a child `NodePR` whose prefix starts with `h` (`prefixLen ≥ 1`, guaranteeing strict depth progress and termination).

We prove all routing, split, termination, and range-scan invariants in **Lean 4** (6/6 Lake jobs, 0 `sorry`s, standard axioms only). In pure in-memory Java 25 benchmarks (`N = 65,536`, OpenJDK JOL + JMH `-prof gc`), **B-ARTrie (`B = 64`)** achieves **63.9%–68.4% dynamic leaf fill** (`3×–5×` fewer leaves than `SWAR8_VARP`), beats both dynamic `BurstArtMap` and `SWAR8_VARP` on memory across **all 5/5 datasets** (`52.35 vs 61.24 B/ent` on `URL`, beating even compacted `SWAR8_VARP`!), runs full ordered scans **1.23×–1.84× faster** (`2.36–4.94 ms`), and outperforms `TreeMap` by **1.6×–2.2×** on hits, **2.7×–4.2×** on misses, and **2.0×–4.3×** on heap.

---

## 1. Predecessors & Comparison

B-ARTrie synthesizes ideas from three classical families of ordered trees:

### 1.1 Traditional B-Tree / B+-Tree (Bayer & McCreight 1972; Comer 1979)
- **Mechanism**: Balanced multi-way search tree storing sorted separator keys in internal nodes and sorted key-value pairs in leaves; median splits guarantee `~ln 2 ≈ 69.3%` average occupancy and shallow uniform height.
- **Limitation on string/prefix keys**: Internal nodes duplicate full variable-length separator keys and perform `O(log B)` full-key binary searches at every level. Even with prefix-compressed leaves, long shared prefixes (e.g., 109-byte URLs) cause repeated prefix comparisons and high memory overhead (`112–227 B/ent` in `TreeMap`; `208.7 B/ent` in raw 4 KiB `BPlusTree`).

### 1.2 B-Trie (Askitis & Zobel, VLDB 2009)
- **Mechanism**: Extends Burst-Trie to disk/cache-conscious buckets: upper trie levels branch by single byte, while bottom buckets hold variable-length string suffixes and burst on overflow.
- **Limitation**: Like Burst-ART (`BurstArtMap` / `SWAR8_VARP`), bursting partitions strictly **1 byte per slot (`[b, b]`)**. On uniform or wide-fanout keys (`UUID`, `URL`, `DENSE_ASCII94`), a single burst of 65 keys scatters into 16–56 tiny child buckets, depressing average leaf fill to **13%–26%** (`4,096–7,804` leaves for 65K keys) and inflating per-container overhead.

### 1.3 HOT — Height Optimized Trie (Binna et al., SIGMOD 2018)
- **Mechanism**: Eliminates sparse trie levels by packing up to 32 discriminative bit positions (across up to 4 byte offsets) into a single compound node (`BiNode`, `SingleMask`, `MultiMask`), extracting the partial key in one x86 BMI2 `PEXT` instruction and using SIMD comparison to route to the child.
- **Limitations**:
  1. **Hardware & implementation complexity**: Requires BMI2 `PEXT` (which had 18-cycle microcoded latency on AMD Zen 1/2 and has no direct Java Vector/VarHandle intrinsic — forcing software bit-gather in [`HotMap.java`](../../src/main/java/io/github/maps/impl/hot/HotMap.java)) plus intricate bi-node split/merge/mask-recomputation logic across 3 compound node layouts.
  2. **Verification difficulty**: Reconstructing multi-byte bit masks during splits makes formal verification substantially harder than byte-aligned radix nodes.

### 1.4 Side-by-Side Comparison

| Property | Traditional B-Tree / `TreeMap` | B-Trie / Burst-ART (`SWAR8_VARP`) | HOT (SIGMOD 2018) | **B-ARTrie (`NodePR` + `NodeWH`)** |
| :--- | :--- | :--- | :--- | :--- |
| **Node types** | Internal + Leaf (full keys) | `Node1/8/P` + `Leaf` + `NodeWH` | `BiNode` / `SingleMask` / `MultiMask` | **Only 2 (`NodePR` + `NodeWH`)** |
| **Routing primitive** | `O(log B)` full-key binary search | 1-byte exact `SWAR`/`POPCNT` | Multi-byte `PEXT` + SIMD | **256b range-bitmap `POPCNT` (`incRank - 1`)** |
| **Prefix compression** | None (or per-page LCP) | `Node1` chains (`≤ 16 B`) | Implicit via discriminative bits | **Inline `NodePR` prefix (`0..255 B`, chainable)** |
| **Dynamic leaf fill** | **~69% (`ln 2`)** | 13%–47% (scatters on burst) | High (~50–70% node fanout) | **62.1%–70.9% (true B-Tree `ln 2` fill!)** |
| **SIMD / `PEXT` needed?** | No | No (`SWAR8_VARP`) | Yes (BMI2 `PEXT` + SIMD) | **No (100% scalar `VarHandle` + `bitCount`)** |
| **Split propagation** | Up to root (re-balances) | Local (never propagates) | Compound node rebalance | **Local (never propagates above parent `NodePR`)** |
| **Formal verification** | Standard | Lean 4 (`BurstArt` + `WideNodes`) | Complex | **Lean 4 (`formal/bitmapbtree/`, 6/6 jobs)** |

---

## 2. Architecture & Five Mandatory Invariants

B-ARTrie stores **only two node types** inside a 4-byte-aligned bump arena (`nodePRChunks`, with word `0` reserved so no valid node ever sits at `REF_EMPTY = 0`) and a `NodeWH[]` leaf table:

### 2.1 `KIND_NODEPR` Layout (`36 + ceil4(prefixLen) + count × 4 + (hasTerminal ? 4 : 0)` bytes)
```text
[0..3]    Header (4 B)    : kind (3b), count (9b: 1..256), prefixLen (8b: 0..255), hasTerminal (1b), flags (11b)
[4..35]   Bitmap (32 B)   : long w0, w1, w2, w3 (256-bit range-boundary bitmap; bit 0 is ALWAYS 1)
[36..]    Prefix          : ceil4(prefixLen) bytes (raw inline prefix, 0..255 B)
[...]     Children        : count * 4 B (32-bit refs: REF_EMPTY, KIND_NODEPR, or KIND_NODEWH)
[...]     Terminal Val ID : optional 4 B (present iff hasTerminal == 1 -> index into Object[] termVals)
```
All 36 bytes of header + 256-bit bitmap fit inside a **single 64-byte cache line**. `KIND_NODEWH` stores **suffixes starting from `d_out = d_in + prefixLen`** using the compact 2-array layout (`Object[] vals` + packed `byte[] buf` `[tags | sufOffLen | sufArena]`, 8-way SWAR lookup at `0 B/op`, `O(1)` unsorted append, lazy on-demand sort for `rangeScan`).

### 2.2 The Five Mandatory Invariants
1. **Bit `0` is always `1` (`w0 & 1L == 1L`)**: Every set bit marks the **inclusive start byte `lo`** of a child range; `hi = (next set bit) - 1` (or `255` for the last child). Thus `routeIdx(bm, b) = popcount(0..b) - 1` maps *every* byte `b ∈ [0, 255]` into `[0, count - 1]` in `O(1)` without consuming the branch byte.
2. **Width-1 rule for internal children (critical)**: Every non-root `KIND_NODEPR` child occupies a **width-1 slot (`lo == hi`)** and satisfies **`child.prefixLen ≥ 1` and `child.prefix[0] == lo`**. Because routing does not advance `depth`, consuming `prefix[0] == lo` inside the child guarantees `d_out_child ≥ d_out_parent + 1` — preventing infinite splits without needing a separate `NodeP`!
3. **Terminal placement**: Keys terminating at `d_out` (`key.length == d_out`) live in that `NodePR`'s terminal slot (`hasTerminal == 1`), never inside a child `NodeWH`. Every key inside a child slot `[lo, hi]` satisfies `key.length > d_out` and `lo ≤ (key[d_out] & 0xFF) ≤ hi`.
4. **Empty sub-range safety (`REF_EMPTY`)**: Carving out `[h, h]` never deletes existing boundary bits (which could widen an adjacent width-1 `NodePR` child and break Invariant 2); empty sides simply store `REF_EMPTY`.
5. **Prefix chains (`> 255` bytes)**: Shared prefixes exceeding `255` bytes store the first `255` bytes in the parent `NodePR`, carve `[h, h]` for `h = common[255] & 0xFF`, and link a child `NodePR` whose prefix starts with `common[255..]` (`prefixLen ≥ 1`, zero overlap).

### 2.3 Two-Case Overflow Split (Zero Skew Thresholds)
When a `NodeWH` overflows (`size > B`):
- **Case B (Median range split — every byte has `count(b) ≤ B`)**: Pick the boundary byte `mid` (`lo < mid ≤ hi`) closest to the median count such that both sides are non-empty and `≤ B`, set bit `mid` in the parent `NodePR`, and partition the leaf into `[lo, mid - 1]` and `[mid, hi]` (**zero suffix trimming** since `d_out` is unchanged). Even on skewed workloads (e.g., 90% single byte `h`), repeated median splits naturally isolate `[h, h]` without scattering the other 10% into tiny leaves!
- **Case A (Single-byte dominance — all `B + 1` keys share byte `h`)**: Carve width-1 slot `[h, h]` in the parent `NodePR` (`REF_EMPTY` on empty sides) and replace it with a child `NodePR` whose prefix is `LCP(keys)` (guaranteed `prefix[0] == h`, `1 ≤ prefixLen ≤ 255`), moving any exact-length key to its terminal slot and stripping `prefixLen` bytes from remaining suffixes. **Splits never propagate above the immediate parent `NodePR`.**

---

## 3. Lean 4 Formal Verification

All core mathematical invariants of B-ARTrie are formally verified in **[`formal/bitmapbtree/BitmapBTree/Model.lean`](../../formal/bitmapbtree/BitmapBTree/Model.lean)** (Lean `v4.36.0`, **6/6 Lake jobs**, **0 errors, 0 warnings, 0 `sorry`s**, standard axioms only):

| Theorem (`BitmapBTree`) | Statement / Guarantee |
| :--- | :--- |
| **`routeIdx_lt_total`** & **`routeIdx_mono`** | When `bm 0 = true`, `routeIdx bm b = popBelow bm (b + 1) - 1 < popBelow bm 256` and `b₁ ≤ b₂ → routeIdx bm b₁ ≤ routeIdx bm b₂`. |
| **`routeIdx_const_on_range`** | If no bits are set in `(lo, b]`, then `routeIdx bm b = routeIdx bm lo` (all bytes in `[lo, hi]` map to the exact same slot). |
| **`routeIdx_setBit_lt`** & **`routeIdx_setBit_ge`** | Setting an unset boundary bit `mid` leaves `routeIdx` unchanged for `b < mid` and shifts `routeIdx` by `+1` for `b ≥ mid`. |
| **`caseB_split_lookup_equiv`** | Partitioning a `NodeWH` at `mid` (`filterLt mid` vs `filterGe mid`) preserves exact lookup equivalence for all non-empty suffixes. |
| **`caseA_prefix_lookup_equiv`** & **`width1_child_strictly_advances_depth`** | Stripping shared prefix `p ≠ []` into a child `NodePR` (terminal + remaining `NodeWH`) preserves exact lookup equivalence and strictly increases depth (`d_in < d_in + prefixLen`), proving termination without `NodeP`. |
| **`stripPrefix_split`**, **`prefixSplit_disjoint_newByte`**, **`prefixSplit_disjoint_terminal`** | Splitting a `NodePR` at mismatch index `c < pLen` preserves exact prefix matching and guarantees slot disjointness between the trimmed old child and the new key. |
| **`terminal_lt_child`**, **`rangeScan_skip_when_prefix_lt`**, **`rangeScan_all_when_start_lt_prefix`** | Proves terminal-first emission order and prefix-based subtree pruning/unconditional-scan soundness in `rangeScan`. |

In addition, `BitmapBTreeMap.validate()` exhaustively verifies all five invariants (`bit 0 == 1`, `count == popcount(bitmap)`, width-1 non-root `NodePR` with `prefix[0] == expectedLo`, `1 ≤ leaf.count ≤ B`, suffix range bounds, and exact key count) after every test batch in [`BitmapBTreeMapTest.java`](../../src/test/java/io/github/maps/impl/art/BitmapBTreeMapTest.java) (including `> 512 B` prefix chains, 90% single-byte skew, word-boundary bytes `0x00/0x3F/0x40/0x7F/0x80/0xFF`, and 4,000-op differential fuzzing vs `TreeMap`).

---

## 4. Experimental Evaluation (Pure In-Memory)

Measured on Linux x86-64, Intel Core i7-9750H (6C/12T, 12 MiB L3), OpenJDK 25.0.5.1, `N = 65,536`, OpenJDK JOL + JMH (`-prof gc`, `0.00 B/op` lookups; [`BitmapBTreeBenchmark.java`](../../src/main/java/io/github/maps/bench/BitmapBTreeBenchmark.java)):

### 4.1 JOL Memory & Dynamic Leaf Fill Factor (`Total B/ent`, incl. 16 B values)
| Variant | `UUID` | `URL` | `INTEGER` | `DENSE_ASCII94` | `ZIPF_TEXT` | Avg Leaf Fill |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`B-ARTrie (B=64)`** *(dyn)* | **67.97 B** | **52.35 B** | **37.51 B** | **51.99 B** | **64.23 B** | **63.9%–68.4%** (`~43/64`) |
| `B-ARTrie (B=32)` *(dyn)* | 72.14 B | 54.83 B | 40.12 B | 58.00 B | 67.32 B | **62.2%–70.9%** (`~22/32`) |
| `BURST_64_DYN` *(4/16/48/256)* | 70.74 B | 61.24 B | 37.57 B | 55.48 B | 69.74 B | 13%–47% |
| `SWAR8_VARP_DYN` *(PopART dyn)* | 71.11 B | 61.28 B | 38.26 B | 54.65 B | 69.37 B | 13%–47% |
| `SWAR8_VARP_COMPACT` *(ref)* | 63.76 B | 55.95 B | 34.52 B | 49.47 B | 62.20 B | 13%–48% |
| `TREE_MAP` *(JDK ref)* | 136.00 B | 226.51 B | 112.00 B | 120.00 B | 135.89 B | — |

### 4.2 JMH `-prof gc` Latency & Full Scan (`UUID` / `URL` / `INTEGER` / `DENSE_ASCII94` / `ZIPF_TEXT`)
| Variant | `getHit` (ns) | `getMiss` (ns) | `iterateForEach` (ms) |
| :--- | :---: | :---: | :---: |
| **`B-ARTrie (B=64)`** | 258 / **444** / 255 / 176 / 334 | 160 / 369 / 182 / 115 / 232 | **2.56 / 4.48 / 2.36 / 2.53 / 4.94** |
| **`B-ARTrie (B=32)`** | 241 / **443** / 252 / 185 / 354 | 150 / **362** / 176 / 114 / 237 | 3.12 / 4.85 / 2.50 / 2.75 / 4.89 |
| `BURST_64_DYN` *(classic Burst-ART)* | 230 / 454 / 203 / 154 / 329 | 111 / 380 / 109 / 67 / 229 | 4.65 / 5.89 / 3.55 / 3.94 / 6.09 |
| `SWAR8_VARP_DYN` *(PopART dyn)* | 222 / 462 / 202 / 156 / 333 | 110 / 379 / 110 / 71 / 226 | 4.72 / 6.16 / 3.54 / 4.18 / 6.20 |
| **`SWAR8_VARP_COMPACT`** *(ref)* | **189 / 424 / 177 / 129 / 289** | **98** / 366 / **106 / 64 / 206** | 4.32 / 5.99 / 3.68 / 4.06 / 6.28 |
| `TREE_MAP` *(retains `String`s)* | 497 / 758 / 491 / 395 / 531 | 668 / 984 / 617 / 465 / 708 | 3.03 / **2.42 / 2.06 / 2.09 / 3.15** |

### 4.3 Key Findings
1. **True B-Tree `~68%` dynamic leaf fill with only 2 node types**: `B-ARTrie (B=64)` maintains `63.9%–68.4%` occupancy (`1,498–1,602` leaves vs `4,274–7,804` in `SWAR8_VARP`) with only `8.4–38.2 KB` of live `NodePR` index bytes (entire internal index fits in L1/L2 cache!).
2. **Beats dynamic `BurstArtMap` & `SWAR8_VARP` on memory 5/5 and on full scans 5/5**: On `URL`, `B-ARTrie (B=64)` hits **`52.35 B/ent`** purely dynamically — beating even *compacted* `SWAR8_VARP_COMPACT` (`55.95 B/ent`) — and runs `iterateForEach` **1.23×–1.84× faster** than all Burst-ARTs (`2.36–4.94 ms`, even beating `TreeMap` on `UUID`!).
3. **Beats `TreeMap` decisively**: **1.6×–2.2× faster hits**, **2.7×–4.2× faster misses**, and **2.0×–4.3× less heap**.
4. **Honest trade-off vs. PopART (`SWAR8_VARP`)**: On uniform-key point lookups (`UUID`, `INTEGER`, `DENSE_ASCII94`), `SWAR8_VARP` stays 20–65 ns faster because its smaller leaves (~16–30 keys vs ~43 keys) scan fewer SWAR tag words. `B-ARTrie` shines whenever **dynamic memory efficiency without `compact()`**, **high leaf fill**, **fast ordered scans**, or **minimal 2-node-type simplicity** is the primary goal.

---

## 5. Extension: `BurstBARTrie` (`Node8R` + `NodePR` + `NodeWH`)

Profiling `B-ARTrie` above reveals that **85%–94%** of internal `NodePR` nodes on `UUID`, `URL`, `INTEGER`, and `ZIPF_TEXT` have `count ≤ 8` children, yet each pays a fixed 32-byte 256-bit bitmap. **`BurstBARTrieMap<V>`** ([`BurstBARTrieMap.java`](../../src/main/java/io/github/maps/impl/art/BurstBARTrieMap.java)) adds a third node tag, **`KIND_NODE8R`** (`count ∈ [1, 8]`), which packs the `count - 1` strictly increasing range start bytes `lo_1 < ... < lo_{count-1}` (`lo_0 = 0` implicit) into a single 8-byte `long` (24 B smaller than `NodePR`) and routes any byte `b` in 1 `long` load + 8 branchless SWAR ALU ops + 1 `POPCNT`:

```java
long x   = (b & 0xFFL) * 0x0101_0101_0101_0101L;
long sub = (x | 0x8080_8080_8080_8080L) - (bounds & 0x7F7F_7F7F_7F7F_7F7FL);
long ge  = ((x & ~bounds) | (~(x ^ bounds) & sub)) & 0x8080_8080_8080_8080L;
int idx  = Long.bitCount(ge & ((1L << ((count - 1) << 3)) - 1L));
```

Exact unsigned-byte `>=` correctness with zero cross-lane borrow across all 8 lanes is formally verified via `bv_decide` in [`formal/bitmapbtree/BitmapBTree/Node8R.lean`](../../formal/bitmapbtree/BitmapBTree/Node8R.lean) (8/8 Lake jobs, 0 `sorry`s). When a `Node8R` grows beyond 8 children, it promotes seamlessly to `NodePR` inside the same shared 4-byte-aligned bump arena.

### 5.1 `BurstBARTrie` vs. `B-ARTrie` & `SWAR8_VARP` (`N = 65,536`, [`BurstBARTrieBenchmark.java`](../../src/main/java/io/github/maps/bench/BurstBARTrieBenchmark.java))

| Dataset | `BURST_BARTRIE_64` (`N8R`/`PR`, live int) | `BITMAP_BTREE_64` | `getHit` (`BBAR_64` / `BBT_64` / `SWAR8_DYN` / `SWAR8_CMP`) | `iterateForEach` (`BBAR_64` / `SWAR8_CMP`) |
| :--- | :--- | ---: | :---: | :---: |
| **UUID** | **66.97 B** (`256`/`17`, **93.8%** `N8R`, `12.1 KB`) | 67.97 B (`18.2 KB`) | 248.7 / 258.8 / 228.4 / **189.0** ns | **2.84** / 4.21 ms |
| **URL** | **51.35 B** (`512`/`68`, **88.3%** `N8R`, `21.7 KB`) | 52.35 B (`34.0 KB`) | **423.2** / 433.0 / 456.6 / 424.0 ns | **4.66** / 6.18 ms |
| **INTEGER** | **36.51 B** (`204`/`37`, **84.6%** `N8R`, `12.0 KB`) | 37.51 B (`16.9 KB`) | 259.4 / 250.5 / 200.5 / **176.1** ns | **2.30** / 3.58 ms |
| **DENSE_ASCII94** | **51.99 B** (`0`/`57`, `8.6 KB`) | 51.99 B (`8.6 KB`) | 182.9 / 182.4 / 154.5 / **129.0** ns | **2.59** / 3.96 ms |
| **ZIPF_TEXT** | **64.23 B** (`636`/`48`, **93.0%** `N8R`, `23.8 KB`) | 64.23 B (`39.1 KB`) | 322.6 / 333.5 / 335.3 / **292.0** ns | **4.71** / 6.15 ms |

`BurstBARTrie (B=64)` cuts live internal-node bytes by **29%–39%**, drops dynamic `URL` total heap to **`51.35 B/ent`** (4.60 B/ent smaller than compacted `SWAR8_VARP_COMPACT`), and beats dynamic `SWAR8_VARP_DYN` on memory, hits, and full scans on both `URL` and `ZIPF_TEXT` (even edging out `SWAR8_VARP_COMPACT` on `URL` `getHit`: `423.2` vs `424.0 ns`).

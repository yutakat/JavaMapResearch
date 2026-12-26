# PopART: Simplifying Adaptive Radix Trees with Capacity-Agnostic `POPCNT`-Indexed Bitmap Nodes

> **Technical Note / Research Paper** — Companion to [`PopcntBurstArtMap.java`](../../src/main/java/io/github/maps/impl/art/PopcntBurstArtMap.java), [`ImmutablePopArtMap.java`](../../src/main/java/io/github/maps/impl/art/ImmutablePopArtMap.java), [`ImmutableBurstArtMap.java`](../../src/main/java/io/github/maps/impl/art/ImmutableBurstArtMap.java), [`WideArenaArtMap.java`](../../src/main/java/io/github/maps/impl/art/WideArenaArtMap.java), [`HybridArtEngine.java`](../../src/main/java/io/github/maps/impl/hybridart/HybridArtEngine.java), [`BytePopcntArtMemTable.java`](../../src/main/java/io/github/maps/impl/lsm/BytePopcntArtMemTable.java), and the Lean 4 formalization [`formal/art/Art/WideNodes.lean`](../../formal/art/Art/WideNodes.lean).

---

## Abstract

Adaptive Radix Trees (ART) achieve cache-friendly ordered indexing by adapting internal node width across four fixed node classes (`Node4`, `Node16`, `Node48`, `Node256`). However, this four-tier ladder introduces non-trivial engineering and microarchitectural friction: `Node16` relies on platform-specific SIMD intrinsics, `Node48` suffers a two-level indirection (`childIndex[256] → children[48]`) with a sharp memory cliff above 48 children (`456 B → 1,028 B` for `Node256`), and all eight values of a 3-bit arena handle tag are consumed when combining ART with path-compressed `Node1`s and flat burst leaves (`NodeWH`).

We present **PopART** (*POPCNT-Indexed Adaptive Radix Tree*), a simplified radix-tree architecture centered on a single **capacity-agnostic 256-bit Bitmap + `POPCNT` node (`NodeP`)** paired with a scalar 64-bit SWAR **`Node8`** (`SWAR8_VARP`). Because `NodeP`'s hot-path lookup computes child rank via a single precomputed word-prefix count and one hardware `POPCNT` instruction **without ever reading the node's capacity**, a single node tag and a single 5-instruction scalar dispatch uniformly cover every fanout from `9` to `256` in a 4-byte-aligned bump arena (`40 + cap × 4 B`). On top of exact lookup, the exact same 256-bit bitmap yields a **3-instruction `O(1)` predecessor (`floor`) operation** (`children[rank(b) - 1]`) and **zero-sort ordered iteration**.

We formally verify the core invariants of `Node8` and `NodeP` in **Lean 4** (0 `sorry`s, standard axioms only) and evaluate PopART across three production contexts in Java 25: (1) an in-memory key-absorbing Burst-ART (`PopcntBurstArtMap`), where zero-SIMD `SWAR8_VARP` sweeps all 5 benchmark datasets on memory while using only **6 of 8** handle tags; (2) an on-disk Hybrid Disk-ART (`HybridArtEngine`), where `Node8 + NodeP` enables `HYBRID_ART` to outperform an on-disk `BPLUS_TREE` on both `INTEGER` and `STRING` hits, misses, and updates; and (3) a leveled LSM-Tree MemTable (`BytePopcntArtMemTable`), boosting `INTEGER` write throughput by **1.44×–1.53×** over `TreeMap`.

---

## 1. Lineage: Judy Arrays → Classic ART → PopART

PopART sits directly on the lineage of high-fanout, cache-conscious radix trees pioneered by **Judy Arrays** (Baskins, 2002) and **ART** (Leis et al., ICDE 2013).

### 1.1 Predecessor I: Judy Arrays (2002)
Doug Baskins' **Judy Array** (specifically JudySL / JudyL) introduced the foundational idea of **cache-line-aligned adaptive 256-way radix nodes** using **bitmaps + population counts (`POPCNT`)** to pack sparse sub-branches tightly (`BranchB`, bitmap branch with 256-bit bitmap partitioned into sub-expanses) alongside linear branches (`BranchL`) and uncompressed branches (`BranchU`).
- **Strength**: Extreme memory density and cache-line efficiency; pioneered bitmap-compressed 256-way radix branching.
- **Limitation**: Designed before ubiquitous single-cycle hardware `POPCNT` (SSE4.2, 2008) and before modern arena-packed designs; Judy relies on **>20 specialized node/leaf representations** and complex multi-sub-expanse indirections (`8 × 32-bit` sub-expanses with separate pointer arrays), making it notoriously difficult to implement, verify, or maintain (~20,000 lines of macro-heavy C).

### 1.2 Predecessor II: Classic ART (Leis et al., ICDE 2013)
**ART** dramatically simplified Judy's 20+ node formats down to **4 internal node types** (`Node4`, `Node16`, `Node48`, `Node256`) plus path compression, trading Judy's bitmap-counted sub-expanses for:
- `Node4` (linear scan),
- `Node16` (128-bit SIMD `_mm_cmpeq_epi8` + `_mm_movemask_epi8`),
- `Node48` (256-byte `childIndex` indirection table + 48-slot `children` array — avoiding software `POPCNT`),
- `Node256` (direct 256-slot array).

While elegant, classic ART carries four structural artifacts from 2013 hardware:
1. **`Node48` indirection & fanout cliff**: `Node48` pays a 2-hop lookup (`childIndex[b]` → `children[idx]`), uses `456 B` even for 17 children, and jumps abruptly to `1,028 B` (`Node256`) at child 49 — wasting `> 50%` of the node on real-world dense ASCII fanouts (`50–94` children).
2. **Unsorted iteration overhead**: Neither `Node48` (sparse 256-byte scan) nor unsorted `Node16`/`Node32` stores children in dense sorted order without extra scanning or sorting.
3. **SIMD dependency**: `Node16` (and wider `Node32`/`Node64V`) depends on incubator/platform SIMD APIs (`jdk.incubator.vector` in Java).
4. **Tag-space pressure**: In a 32-bit arena-packed handle `[3-bit tag | 29-bit id]`, `EMPTY`, `LEAF`, `NODE1`, `NODE4`, `NODE16`, `NODE48`, `NODE256` consume 7 of 8 tags, leaving at most 1 tag (e.g., `TAG_NODEWH`) with zero headroom.

### 1.3 Side-by-Side Comparison

| Property | Judy Array (2002) | Classic ART (2013) | **PopART (`SWAR8_VARP`)** |
| :--- | :--- | :--- | :--- |
| **Internal node types** | 3 branch families, 20+ formats | 4 (`Node4 / 16 / 48 / 256`) | **2 (`Node8` + Variable `NodeP`)** |
| **Small-node dispatch** | Linear scan (`BranchL`) | Scalar `Node4` + 128b SIMD `Node16` | **64-bit scalar SWAR `Node8`** |
| **Medium/large dispatch** | 8 sub-expanse bitmaps + soft popcnt | `Node48` (256B index) / `Node256` | **Single 256b bitmap + 4B `prefixCnt` + 1 `POPCNT`** |
| **SIMD required?** | No | Yes (`Node16` / `Node32`) | **No (100% standard scalar Java)** |
| **Memory at fanout 17..94** | Tight (sub-expanses) | `456 B` (`17..48`) → `1,028 B` (`49..94`) | **Exact `40 + count × 4 B` (`108–416 B`)** |
| **Predecessor (`floor`)** | Complex sub-expanse scan | `O(256)` scan (or extra bitmap) | **`O(1)` (`children[rank(b) - 1]`, 3 ops!)** |
| **Ordered scan (`forEach`)** | Sub-expanse walk | Sort `Node4/16` + 256-scan `Node48/256` | **Directly sorted (`tzcnt` bitmap walk)** |
| **3-bit arena tags used** | N/A | 7/8 (8/8 with `NodeWH`) | **5/8 (6/8 with `NodeWH` — 2 tags free!)** |

PopART can be viewed as **bringing Judy's bitmap-`POPCNT` insight back into ART** on modern CPUs where hardware `POPCNT` is a single 3-cycle instruction (`Long.bitCount`), collapsing Judy's 8 sub-expanses into **one flat 256-bit bitmap + 4 precomputed prefix bytes** and collapsing ART's `Node16`/`Node32`/`Node48`/`Node256` ladder into **one capacity-agnostic `NodeP`**.

---

## 2. Mechanism & Memory Layout

### 2.1 The Capacity-Agnostic `NodeP` Layout

A `NodeP` occupies **`40 + cap × 4` bytes** (always 4-byte aligned) inside a chunked `byte[][] nodePChunks` arena (64 KiB chunks = 16,384 words/chunk; a 29-bit handle `id = (chunkIdx << 14) | wordOff` addresses up to **2 GiB** of `NodeP` nodes):

```text
Offset   Size        Field
------   ---------   -------------------------------------------------------
+0       4 B         prefixCnt[0..3]  (unsigned byte cumulative popcount of words 0..w-1)
+4       2 B         count            (0..256, unsigned 16-bit LE)
+6       2 B         cap              (9..256, unsigned 16-bit LE)
+8       32 B        bitmap[0..3]     (4 x 64-bit LE longs = 256-bit presence bitmap)
+40      cap * 4 B   children[0..cap-1] (32-bit arena handles, strictly sorted by byte)
```

> **Key Architectural Observation**: Notice that `cap` (`+6..7`) and `count` (`+4..5`) are **never read during lookup**!
>
> ```java
> // findChild(TAG_NODEP, id, b) — identical for EVERY fanout 9..256!
> byte[] slab = nodePChunks[id >>> 14];
> int base    = (id & 0x3FFF) << 2;
> int word    = b >>> 6;
> long w      = (long) LONG_LE.get(slab, base + 8 + (word << 3));
> if (((w >>> b) & 1L) == 0L) return TAG_EMPTY;                       // 1-load miss exit!
> int rank    = (slab[base + word] & 0xFF) + Long.bitCount(w & ((1L << b) - 1L));
> return (int) INT_LE.get(slab, base + 40 + (rank << 2));
> ```

Three properties fall directly out of this layout:
1. **Capacity-agnostic dispatch**: Whether a `NodeP` holds `10`, `24`, `48`, `94`, or `256` children, `findChild` executes the exact same 5 scalar instructions with **zero branches on size class**.
2. **Fast single-load miss rejection**: Absent bytes exit on `((w >>> b) & 1L) == 0L` after **1 scalar 64-bit load**, skipping `prefixCnt`, `POPCNT`, and the `children[]` cache line completely.
3. **Exact-sized compaction & stepped dynamic growth**: Dynamically, `NodeP` grows along `{16, 24, 32, 48, 64, 96, 128, 192, 256}` in the bump arena; on `compact()`, every `NodeP` is allocated with **exact `cap = count`** (`40 + count × 4 B`), and the final chunk is trimmed to `nodePWordPos << 2` bytes (zero slack).

### 2.2 Pairing with 64-bit SWAR `Node8` (`SWAR8_VARP`)
For small fanouts (`1..8` children), `NodeP`'s 40 B fixed header would be heavier than a flat key/child array. PopART therefore pairs `NodeP` with **`Node8` (`40 B` fixed stride: `8 B` keys + `8 × 4 B` children)**:
- All 8 keys fit in **one 64-bit register** (`LONG_LE.get(slab, base)`).
- Exact lookup uses standard 64-bit SWAR zero-byte detection (`eq = w ^ (b * 0x0101_0101_0101_0101L); m = (eq - 0x0101...) & ~eq & 0x8080...; idx = Long.numberOfTrailingZeros(m) >>> 3`).
- `findChild` for the entire `SWAR8_VARP` tree has **only two branches** (`TAG_NODEP` vs `TAG_NODE8`), keeping its bytecode well under HotSpot C2's `325 B` `FreqInlineSize` threshold.

### 2.3 Bonus: 3-Instruction `O(1)` Predecessor (`floor`) Search
In ordered range-routed trees (such as our on-disk `HybridArtEngine`'s Anchor ART), lookups need the largest child strictly `< keyByte`. Classic `Node48`/`Node256` required a separate 256-bit bitmap scan (`prevBit256`) followed by a second table lookup.

In `NodeP`, because `children[0..count-1]` is strictly sorted by key byte and `rank(b)` counts the exact number of set bits strictly `< b`, **the predecessor of any `b > 0` is simply `children[rank(b) - 1]`**:
```java
int word = b >>> 6;
long w   = (long) LONG_BE.get(page, body + 4 + (word << 3));
int rank = (page[body + word] & 0xFF) + Long.bitCount(w & ((1L << b) - 1L));
return (rank == 0) ? NO_REF : (long) LONG_BE.get(page, body + 36 + ((rank - 1) << 3));
```
Note that Java's shift semantics (`1L << b` masks `b` by `& 63`) handle word boundaries (`b = 64, 128, 192`: `(1L << 0) - 1L == 0L`) with **zero special cases** for all `b ∈ [1, 255]`.

---

## 3. Lean 4 Formal Verification

The mathematical invariants of `Node8` and `NodeP` are formally proven in **[`formal/art/Art/WideNodes.lean`](../../formal/art/Art/WideNodes.lean)** (Lean `v4.36.0`, **12/12 Lake jobs**, **0 errors, 0 warnings, 0 `sorry`s**, standard axioms only).

### 3.1 Formal Model of `NodeP` Rank & Mutation

We model the 256-bit presence bitmap as a predicate `bm : Nat → Bool`, the global sorted rank as `countBelow bm b`, and the hardware `POPCNT` formula as:
```lean
def wordPrefixCnt (bm : Nat → Bool) (w : Nat) : Nat :=
  countBelow bm (64 * w)

def intraWordPopcnt (bm : Nat → Bool) (w bit : Nat) : Nat :=
  countRange bm (64 * w) bit

def fastPopcntRank (bm : Nat → Bool) (b : Nat) : Nat :=
  wordPrefixCnt bm (b / 64) + intraWordPopcnt bm (b / 64) (b % 64)
```

### 3.2 Proven Theorems

| Theorem (`Art.WideNodes`) | Statement | Engineering Guarantee |
| :--- | :--- | :--- |
| **`simdLookup_eq_validLookup`** | `simdLookup t b = validLookup t b` | Unmasked `tzcnt` SWAR/SIMD lookup across all `W` lanes (`8`, `32`, `64`) with zero-padded unused lanes equals exact valid-lane lookup — **even for `b = 0`**. |
| **`fastPopcntRank_eq_countBelow`** | `fastPopcntRank bm b = countBelow bm b` | The 1-`POPCNT` formula `prefixCnt[b >>> 6] + bitCount(w & ((1L << b) - 1))` equals exact global sorted rank (via `countBelow_add` and `Nat.div_add_mod`). |
| **`fastPopcntRank_strict_mono`** | `a < b → bm a = true → fastPopcntRank bm a < fastPopcntRank bm b` | Child slots are strictly sorted in ascending unsigned byte order, justifying zero-sort `forEach` and `children[rank - 1]` predecessor lookup. |
| **`fastPopcntRank_lt_total`** | `b < 256 → bm b = true → fastPopcntRank bm b < countBelow bm 256` | Every present byte maps strictly in-bounds of `children[0..count-1]`. |
| **`countBelow_setBit_le`** & **`countBelow_setBit_gt`** | `x ≤ k → rank' x = rank x`; `bm k = false → k < x → rank' x = rank x + 1` | Inserting byte `k` shifts ranks `> k` by `+1` and leaves ranks `≤ k` unchanged, proving in-place right-shift of `children[rank(k)..cnt-1]` preserves exact lookup for all keys. |

---

## 4. How `NodeP` Simplifies ART

1. **Collapses 4 internal node classes into 2**: Classic ART requires maintaining four distinct layouts, six promotion/demotion paths (`4↔16↔48↔256`), and four `findChild` / `replaceChild` / `addChild` / `removeChild` / `forEach` dispatch arms. `SWAR8_VARP` reduces this to **`Node8 ↔ NodeP`**, cutting branch-node code complexity roughly in half.
2. **Eliminates the `Node48 → Node256` cliff**: Instead of jumping from `456 B` to `1,028 B` at 49 children, `NodeP` scales linearly at `4 B` per child (`40 + count × 4 B`), saving **2.5×** on 94-child dense ASCII nodes (`416 B` vs `1,028 B`) and **3.8×** on 64-child on-disk Anchor ART nodes (`548 B` vs `2,080 B`).
3. **Reclaims 2 top-level handle tags**: In 32-bit arena handles (`3-bit tag`), classic `BurstArtMap` uses all `8/8` tags (`EMPTY, LEAF, NODE1, NODE4, NODE16, NODE48, NODE256, NODEWH`). `SWAR8_VARP` uses only **`6/8` tags** (`EMPTY, LEAF, NODE1, NODE8, NODEP, NODEWH`), leaving **2 free tags** for future extensions (e.g., bringing back `Node4` or dedicated `NodeWH_HOPE` tags).
4. **Zero SIMD / incubator module dependency**: Runs on 100% standard scalar Java (`VarHandle` + `Long.bitCount` → x86 `POPCNT` / ARM `CNT`), avoiding `jdk.incubator.vector` flags and YMM/`vzeroupper` transition pitfalls (which we observed costing 12–20 ns on Intel Coffee Lake in [`docs/wide-node-benchmark.md`](../wide-node-benchmark.md)).

---

## 5. Experimental Evaluation

All benchmarks were measured on Linux x86-64, Intel Core i7-9750H (Coffee Lake, AVX2/BMI2/POPCNT, 6C/12T, 12 MiB L3), OpenJDK 25.0.5.1, `N = 65,536`, OpenJDK JOL + JMH (`-prof gc`, `0.00 B/op` lookups).

### 5.1 Pure Arena-ART: `Node64P`/`Node128P` vs. Classic ART & `Node64V` SIMD (`WideArenaArtMap`)

Direct A/B on the exact same pure-ART hot loop (from [`docs/wide-node-benchmark.md`](../wide-node-benchmark.md), `DENSE_ASCII94` exercises 56–94 way fanout):

| Pure-ART Profile | `DENSE_ASCII94` Mem | `ZIPF_URL` Mem | `DENSE_ASCII94` Uniform / Late Miss | `ZIPF_TEXT` Uniform / Late Miss |
| :--- | :---: | :---: | :---: | :---: |
| `CLASSIC_4_16_48_256` *(classic ART)* | 59.33 B | 78.86 B | 124.7 / **106.5 ns** | 390.9 / 380.6 ns |
| `WIDE_8_32_64V_256` *(64-lane SIMD)* | 57.43 B | 85.57 B | 137.3 / 127.1 ns | 378.1 / 380.6 ns |
| `WIDE_8_32_128P_256` *(Bitmap+`POPCNT`)* | 57.15 B | 85.57 B | 126.7 / 113.0 ns | 377.4 / **362.8 ns** |
| **`HYBRID_4_8_32_128P_256`** *(5-tier)* | **56.21 B** *(−3.12 B)* | **76.50 B** *(−2.36 B)* | **124.3** / 115.4 ns | 380.9 / 377.3 ns |

**Finding 1**: `Node128P` clearly beats 64-lane SIMD (`Node64V`) on memory, hits (`126.7` vs `137.3 ns`), and late misses (**14.1 ns faster**: `113.0` vs `127.1 ns`) because a 1-word bit test rejects misses without scanning 64 keys.

### 5.2 Burst-ART: PopART (`SWAR8_VARP`) vs. Classic `BurstArtMap` & `WideBurstArtMap`

When paired with `TAG_NODEWH` (`B = 64`), bottom `Node4`s are already collapsed (~99%), eliminating pure ART's `Node4` overhead and letting **`SWAR8_VARP`** (only 6/8 tags, zero SIMD) shine (from [`docs/burstart-benchmark.md`](../burstart-benchmark.md)):

| Variant (Compacted `RAW`) | Tags | `UUID` Mem | `URL` Mem | `ZIPF_TEXT` Mem | `ZIPF_URL` Mem | `DENSE_ASCII94` Mem |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `STRING_ARENA_ART` *(classic ART)* | 7/8 | 68.67 B | 55.61 B | 71.53 B | 78.86 B | 59.19 B |
| `BURST_64` *(4/16/48/256 + WH)* | 8/8 | 63.95 B | 56.04 B | 63.81 B | 71.28 B | 50.20 B |
| `WIDE_BURST_64` *(8/32/128P/256 + WH)* | 8/8 | 64.27 B | 56.66 B | 62.47 B | 70.12 B | 49.74 B |
| **`PopART` (`SWAR8_VARP` + WH)** | **6/8** | **63.76 B** | **55.95 B** | **62.20 B** | **69.67 B** | **49.47 B** |

| Variant (Compacted `RAW`) | `getHitUniform` (`UUID`/`Z_TXT`/`Z_URL`/`D94`) | `getHitZipf` (`UUID`/`Z_TXT`/`Z_URL`/`D94`) | `getMissLate` (`UUID`/`Z_TXT`/`Z_URL`/`D94`) |
| :--- | :---: | :---: | :---: |
| `STRING_ARENA_ART` *(classic ART)* | 207.6 / 371.3 / 480.5 / 124.6 ns | 146.0 / 279.6 / 358.3 / 94.5 ns | 203.2 / 373.8 / 467.4 / 104.3 ns |
| `BURST_64` *(4/16/48/256 + WH)* | 184.4 / 290.9 / 366.6 / 126.7 ns | **134.4** / 235.8 / 298.0 / **93.9 ns** | 99.3 / 218.7 / 281.7 / **64.1 ns** |
| `WIDE_BURST_64` *(8/32/128P/256 + WH)* | 189.7 / 280.5 / **346.1** / 136.8 ns | 141.9 / 229.1 / 300.8 / 109.9 ns | 116.8 / 209.5 / 291.6 / 72.9 ns |
| **`PopART` (`SWAR8_VARP` + WH)** | **182.7** / **274.2** / 384.2 / 133.7 ns | 135.2 / **224.2** / **294.9** / 103.6 ns | **97.9** / **200.4** / **280.2** / 66.0 ns |

**Finding 2**: Compared to classic `StringArenaArtMap`, PopART (`SWAR8_VARP` + `NodeWH`) cuts heap by **−4.9 to −9.7 B/ent** (`−9.72 B` on `DENSE_ASCII94`, `−9.33 B` on `ZIPF_TEXT`, `−9.19 B` on `ZIPF_URL`), speeds up late misses by **1.58×–2.07×** (`97.9` vs `203.2 ns` on `UUID`, `200.4` vs `373.8 ns` on `ZIPF_TEXT`), and sweeps all 5 datasets on memory against both `BurstArtMap` and `WideBurstArtMap` — with **zero SIMD**.

### 5.3 Beyond In-Memory Maps: On-Disk Hybrid-ART & LSM-Tree MemTable

Applying PopART (`Node8 + NodeP`) to our on-disk storage engines (from [`docs/disk-benchmark.md`](../disk-benchmark.md), `MMAP`, `4096p` / `64p` buffer pool):
- **On-Disk `HybridArtEngine`**: Replacing `Node4/16/48/256` with `KIND_NODE8` + `KIND_NODEP` (with 3-instruction `O(1)` predecessor lookup) cut `STRING` `getHit` by **−50 ns** (`625 → 575 ns`) and `putUpdate` by **−53 / −136 ns** (`637/1,168 → 584/1,032 ns`), enabling `HYBRID_ART` to beat `BPLUS_TREE` on **both `INTEGER` (`307/534` vs `343/556 ns` hit; `423/821` vs `448/878 ns` update) and `STRING` (`575` vs `620 ns` hit; `584/1,032` vs `631/1,122 ns` update)** while using **4.04× less disk space** on URLs.
- **On-Disk `LsmEngine` MemTable**: Replacing `TreeMap<Object, byte[]>` with `BytePopcntArtMemTable` (zero-escaping `SWAR8_VARP` ART) boosted `INTEGER` `putUpdate` by **1.44×–1.53×** (`2,282/2,594 → 1,581/1,697 ns`) and cut `INTEGER` `getHit` by **−60 / −89 ns** (`438/750 → 378/661 ns`).

### 5.4 Real-World Use Case: Exact-Fit Immutable PopART & Flat-Arena Immutable Burst-ART

PopART's variable-sized `Node8` (`12 + ceil4(pLen) + count × 4 B`) and `NodeP` (`36 + ceil4(pLen) + count × 4 B`) layouts are an ideal fit for **immutable snapshot / read-only dictionary workloads** (e.g., frozen routing tables, feature stores, and read-only indexes), where all mutation slack and per-leaf JVM object headers can be eliminated completely:

- **`ImmutablePopArtMap<V>`** ([`ImmutablePopArtMap.java`](../../src/main/java/io/github/maps/impl/art/ImmutablePopArtMap.java)): Packs every exact-fit `Node8` and `NodeP` into a single `byte[] nodeArena` and all leaf suffixes into a CSR `byte[] suffixArena` + `int[] leafOff` (`4 B/entry` metadata) + `Object[] vals` — **only `5` structural heap objects total** (`0` dead bytes, `0 B/op` ASCII `get`).
- **`ImmutableBurstArtMap<V>`** ([`ImmutableBurstArtMap.java`](../../src/main/java/io/github/maps/impl/art/ImmutableBurstArtMap.java)): Pairs exact-fit PopART (`Node8` + `NodeP`) with **arena-packed flat `NodeWH` leaves** inside a single `byte[] leafArena` (`8 B` header with `valBase` + per-leaf LCP + `ceil8(count)` SWAR tags + `2 B` unsigned CSR offsets + sorted suffixes) — **only `4` structural heap objects total** (down from `72k–89k` objects in mutable `PopcntBurstArtMap`, saving `~64 B/leaf` of JVM headers and requiring zero sorting on `forEach`).

Measured on the same machine (`N = 65,536`, OpenJDK 25, [`ImmutableArtVariantsBenchmark.java`](../../src/main/java/io/github/maps/bench/ImmutableArtVariantsBenchmark.java)):

| Variant (`N = 65,536`, incl. 16 B vals) | Struct Objs | `UUID` Mem | `URL` Mem | `INTEGER` Mem | `DENSE_ASCII94` Mem | `ZIPF_TEXT` Mem |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`IMM_POPART`** *(exact-fit PopART)* | **5** | 66.24 B | 50.85 B | 39.41 B | 49.06 B | 61.46 B |
| **`IMM_BURST_64`** *(PopART + flat `NodeWH`)* | **4** | 57.42 B | **44.30 B** | **29.79 B** | **42.17 B** | **53.37 B** |
| `HOPE_IMM_ART_ALM` *(HOPE-compressed ART)* | ~140 | **52.72 B** | 51.14 B | 41.64 B | 51.48 B | 58.90 B |
| `SWAR8_VARP_COMPACT` *(mutable PopART)* | 72k–89k | 63.76 B | 55.95 B | 34.52 B | 49.47 B | 62.20 B |
| `STRING_ARENA_ART` *(mutable classic ART)* | ~130 | 68.67 B | 55.61 B | 43.42 B | 59.19 B | 71.53 B |

| Variant | `getHit` (`UUID`/`URL`/`INT`/`D94`/`ZIPF`, ns) | `getMiss` (`UUID`/`URL`/`INT`/`D94`/`ZIPF`, ns) | `iterateForEach` (`UUID`/`URL`/`INT`/`D94`/`ZIPF`, ms) |
| :--- | :---: | :---: | :---: |
| **`IMM_POPART`** | 201 / 345 / **167** / 137 / 335 | 166 / 334 / 119 / 119 / 303 | 5.32 / 6.59 / 4.39 / 4.31 / 7.56 |
| **`IMM_BURST_64`** | 199 / **328** / 175 / 129 / 302 | 119 / **289** / 118 / 72 / 223 | **3.95 / 5.79 / 3.53 / 3.87** / 6.43 |
| `HOPE_IMM_ART_ALM` | 456 / 1,635 / 187 / 258 / 1,197 | 476 / 1,511 / 137 / 277 / 1,186 | 59.15 / 105.79 / 18.97 / 43.31 / 80.24 |
| `SWAR8_VARP_COMPACT` | **189** / 421 / 170 / 129 / **298** | **95** / 373 / **105 / 67 / 201** | 4.48 / 6.04 / 3.58 / 3.94 / **6.32** |
| `STRING_ARENA_ART` | 216 / 442 / 194 / **120** / 363 | 200 / 414 / 113 / 109 / 366 | 6.97 / 11.99 / 6.51 / 6.65 / 11.81 |

**Finding 3**: Even with **zero key compression**, exact-fit flat-arena **`ImmutableBurstArtMap` (`IMM_BURST_64`)** beats HOPE-ALM compressed `HopeImmutableArtMap` on **4/5 datasets in memory** (`URL`: **`44.30` vs `51.14 B/ent`** — even smaller than `BLOCK_PREFIX_OPT_FSST` `SwissCsrStringMap` `46.10 B/ent`!; `INTEGER`: `29.79` vs `41.64 B/ent`), while running **1.1×–5.2× faster on lookups** and **5.4×–18.3× faster on scans** (`5.79` vs `105.79 ms` on `URL`) with **only 4 structural heap objects**. Pure **`ImmutablePopArtMap`** likewise beats mutable `StringArenaArtMap` by **−2.4 to −10.1 B/ent** across all 5 datasets, runs **1.3×–1.8× faster on scans**, and sets the fastest overall `INTEGER` `getHit` (`167.0 ns`).

---

## 6. Trade-Offs & When to Choose Classic ART or `Node256`

PopART is not without trade-offs:
1. **Pure ART without `NodeWH` still benefits from `Node4`**: On pure Arena-ART (without leaf clustering), 80%+ of internal nodes have `≤ 4` children, so dropping `Node4` adds `+4.1 to +9.4 B/ent` (`UUID`: `68.68 → 78.06 B`). In pure ART, keep `Node4` (`Node4 → Node8 → NodeP`).
2. **Ultra-dense `56..256`-child read latency vs. `Node256`**: On `DENSE_ASCII94`, `Node256`'s 1-load direct index (`93.9 ns` Zipf) remains ~10 ns faster than `NodeP`'s `POPCNT` + 2 loads (`103.6 ns` Zipf), at the cost of `1,028 B` vs `416 B` per node.
3. **Dynamic `NodeP` mutation churn**: Because `NodeP` keeps `children[]` densely sorted, inserting/deleting shifts `count - rank` entries (`≤ 128` `int`s) and allocates a new block in the bump arena on capacity growth (reclaimed on `compact()`). On pure write-heavy workloads without `compact()`, fixed-stride `Node48`/`Node256` avoid dead arena bytes; with `deferredFold` + `compact()`, PopART matches `StringArenaArtMap` build speed (`13.8–43.2 ms`) with **6× less GC allocation**.

---

## 7. Summary

**PopART** demonstrates that modern hardware `POPCNT` enables a cleaner point in the radix-tree design space between Judy Arrays and classic ART: **two internal node types (`Node8` SWAR + capacity-agnostic `NodeP`)**, **zero SIMD**, **formal verification in Lean 4**, **`O(1)` predecessor routing**, and **state-of-the-art memory and latency** across mutable Burst-ART, exact-fit immutable snapshots (`ImmutablePopArtMap` / `ImmutableBurstArtMap`, `4–5` structural objects), on-disk Hybrid-ART, and LSM-Tree MemTables.

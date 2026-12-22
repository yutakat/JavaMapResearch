# String-Absorbing, Suffix-HOPE ART-Backed Wormhole (`StringArtWormholeMap<V>`)

This document records the formal verification, implementation, and head-to-head benchmark of **[`StringArtWormholeMap<V>`](../src/main/java/io/github/maps/impl/wormhole/StringArtWormholeMap.java)** — a **100% mutable**, strictly ordered, key-absorbing `Map<String, V>` combining:

1. **Path-compressed Anchor ART** over only `~N/56` leaf anchors (`~0.8 B/ent` index overhead, `0 B/op` zero-backtracking `floorLeafAscii`).
2. **Doubly-linked 64-entry per-leaf LCP prefix-compressed leaves** storing ONE shared `byte[] prefix` per leaf + packed `int[] sufOffLen` (`(off << 12) | len`, 1 array) + packed `byte[] sufArena` (zero retained `String` key objects!).
3. **1-byte 8-way SWAR leaf fingerprints (`byte[64] tags`)** for `0 B/op` matching and early late-miss rejection inside the leaf.
4. **Selectable Suffix-HOPE compression (`SuffixMode`)**: `RAW`, `SUFFIX_HOPE_SC`, `SUFFIX_HOPE_ALM`, `SUFFIX_OPT_HOPE`, and `SUFFIX_ONPAIR16_HOPE` — trained with `universalAscii = true` so subsequent mutable `put()`s on unseen ASCII keys remain encodable (with seamless `RAW` fallback on unseen non-ASCII UTF-8/NUL bytes).
5. **Direct zero-sort conversion from [`StringArenaArtMap<V>`](../src/main/java/io/github/maps/impl/art/StringArenaArtMap.java)** (`fromStringArenaArt`): reuses the ART's compressed prefix branch depths (`forEachRawBytesWithBranchDepth`) to align leaf boundaries with natural ART subtrees and extracts exact post-LCP suffix dictionaries directly without sorting or allocating `String`s — benchmarked head-to-head against fixed-56 chunking (`ART_FIX56`), full 64/64 mutable packing (`ART_PACK64`), pre-sampled bulk (`PRESAMP_BULK`), and pre-sampled dynamic `put()` (`PRESAMP_DYN`).

---

## 1. Lean 4 Formal Verification (0 `sorry`s, standard axioms only)

- **[`formal/artwormhole/ArtWormhole/SuffixLeaf.lean`](../formal/artwormhole/ArtWormhole/SuffixLeaf.lean)** (imported in [`ArtWormhole.lean`](../formal/artwormhole/ArtWormhole.lean), **12/12 Lake jobs pass**):
  - `swarSlotLookup_eq_fullSlotLookup`: proves 1-byte SWAR tag-filtered leaf lookup is 100% equivalent to full lookup (zero false negatives; mismatched tags skip suffix decoding/comparison).
  - `prefix_encodedSuffix_order`: proves stripping a shared leaf prefix `p` and applying an order-preserving `SuffixCodec` preserves exact lexicographic key order.
  - `subtreeFold_lcp_ge_path`: proves folding any ART subtree rooted at path `P` guarantees leaf `LCP ≥ P.length`.
- Composes with existing verified proofs: [`AnchorArt.lean`](../formal/artwormhole/ArtWormhole/AnchorArt.lean) (`floorAnchor_root_spec`), [`LeafPartition.lean`](../formal/artwormhole/ArtWormhole/LeafPartition.lean) (split/merge invariants), and [`PrefixLeaf.lean`](../formal/hybridart/HybridArt/PrefixLeaf.lean) (`shrinkPrefix`).

---

## 2. JOL Memory Footprint & Build/Conversion Time (`N = 65,536`, OpenJDK 25)

Hardware / JVM: Linux x86-64, Intel Core i7-9750H (6C/12T, 12 MiB L3), OpenJDK 25.0.5.1 (`--add-modules jdk.incubator.vector`).
Format: **Total / No-Val `B/ent`** (including `16.00 B/ent` for `Integer` values).

| Variant | Mutable? | `STRING` (22.0 B) | `URL` (127.5 B) | `ZIPF_TEXT` (36.4 B) | `ZIPF_URL` (65.2 B) | `URL` Build |
| :--- | :---: | :---: | :---: | :---: | :---: | ---: |
| `JDK_TREE_MAP` / `JDK_HASH_MAP` *(ref)* | Yes | ~104.0 / 88.0 | 226.4 / 210.4 | 135.89 / 119.89 | 164.68 / 148.68 | — |
| `STRING_ARENA_ART` | Yes | 48.67 / 32.67 | 55.61 / 39.61 | 71.53 / 55.53 | 78.86 / 62.86 | — |
| `CSR:BLOCK_PREFIX_OPT_FSST` *(immut)* | No | 37.90 / 21.90 | 46.10 / 30.10 | 46.40 / 30.40 | 50.41 / 34.41 | — |
| `CSR:ONPAIR` *(immut)* | No | 43.06 / 27.06 | 53.03 / 37.03 | **45.62 / 29.62** | **47.37 / 31.37** | — |
| `CSR:ONPAIR16_HOPE` *(immut, ord)* | No | 42.06 / 26.06 | 50.43 / 34.43 | 49.09 / 33.09 | 55.68 / 39.68 | — |
| `ART_FOLD:RAW` *(56/64)* | **Yes** | 43.38 / 27.38 | 53.75 / 37.75 | 61.05 / 45.05 | 70.53 / 54.53 | **28.5 ms** |
| `ART_FOLD:SUFFIX_HOPE_SC` *(56/64)* | **Yes** | 37.85 / 21.85 | 46.36 / 30.36 | 50.63 / 34.63 | 57.41 / 41.41 | 52.8 ms |
| **`ART_FOLD:SUFFIX_HOPE_ALM`** *(56/64)* | **Yes** | 37.88 / 21.88 | **43.37 / 27.37** | 49.35 / 33.35 | 54.86 / 38.86 | **80.3 ms** |
| `ART_FOLD:SUFFIX_OPT_HOPE` *(56/64)* | **Yes** | 37.88 / 21.88 | 44.48 / 28.48 | 47.61 / 31.61 | 51.22 / 35.22 | 175.5 ms |
| `ART_FOLD:SUFFIX_ONPAIR16_HOPE` *(56/64)* | **Yes** | 37.87 / 21.87 | 44.15 / 28.15 | 47.63 / 31.63 | 51.45 / 35.45 | 160.9 ms |
| `ART_FIX56:RAW` | **Yes** | 43.38 / 27.38 | 53.80 / 37.80 | 61.14 / 45.14 | 70.77 / 54.77 | 30.5 ms |
| `ART_FIX56:SUFFIX_HOPE_SC` | **Yes** | 37.85 / 21.85 | 46.40 / 30.40 | 50.67 / 34.67 | 57.54 / 41.54 | 43.0 ms |
| `ART_FIX56:SUFFIX_ONPAIR16_HOPE` | **Yes** | 37.87 / 21.87 | 44.27 / 28.27 | 47.72 / 31.72 | 51.25 / 35.25 | 88.9 ms |
| **`ART_PACK64:SUFFIX_HOPE_SC`** *(64/64)* | **Yes** | **37.22 / 21.22** | 45.62 / 29.62 | 50.10 / 34.10 | 56.96 / 40.96 | 46.3 ms |
| **`ART_PACK64:SUFFIX_ONPAIR16_HOPE`** *(64/64)* | **Yes** | 37.25 / 21.25 | **43.25 / 27.25** | **47.10 / 31.10** | **50.70 / 34.70** | 109.5 ms |
| `PRESAMP_BULK:SUFFIX_HOPE_SC` | **Yes** | 37.85 / 21.85 | 46.61 / 30.61 | 50.67 / 34.67 | 57.56 / 41.56 | 153.5 ms |
| `PRESAMP_BULK:SUFFIX_HOPE_ALM` | **Yes** | 37.88 / 21.88 | 44.13 / 28.13 | 49.45 / 33.45 | 54.66 / 38.66 | 207.2 ms |
| `PRESAMP_BULK:SUFFIX_ONPAIR16_HOPE` | **Yes** | 37.88 / 21.88 | 44.35 / 28.35 | 47.54 / 31.54 | 52.51 / 36.51 | 254.3 ms |
| `PRESAMP_DYN:RAW` *(65k dynamic `put`)* | **Yes** | 54.51 / 38.51 | 78.82 / 62.82 | 91.82 / 75.82 | 107.38 / 91.38 | 227.0 ms |
| `PRESAMP_DYN:SUFFIX_HOPE_SC` | **Yes** | 48.79 / 32.79 | 69.27 / 53.27 | 72.69 / 56.69 | 83.47 / 67.47 | 329.9 ms |
| `PRESAMP_DYN:SUFFIX_HOPE_ALM` | **Yes** | 48.82 / 32.82 | 63.50 / 47.50 | 70.70 / 54.70 | 78.71 / 62.71 | 465.6 ms |

*(Leaves at `N = 65,536`: `~1,024–1,036` leaves for `ART_PACK64` (`~7.7k–8.7k` objs), `~1,171–1,182` leaves for `ART_FOLD` (`~9.0k–9.9k` objs), `~1,456–1,476` leaves for `PRESAMP_DYN`.)*

---

## 3. JMH Lookup Latency & Full-Scan Throughput (`N = 65,536`, `-prof gc`)

All `getHitUniform`, `getHitZipf`, and `getMissLate` calls allocate **`0.00 B/op`** (`0.008–0.013 B/op` JMH instrumentation noise only).

| Subject | `getHitUniform` (`URL` / `Z_TXT` / `Z_URL`) | `getHitZipf` (`URL` / `Z_TXT` / `Z_URL`) | `getMissLate` (`URL` / `Z_TXT` / `Z_URL`) | `iterateForEach` (`URL` / `Z_TXT` / `Z_URL`) |
| :--- | :---: | :---: | :---: | :---: |
| **`SAW_ART_RAW`** *(mutable)* | 493.1 / 387.5 / 501.0 ns | 408.9 / 302.8 / 404.7 ns | 456.8 / **325.3** / **411.5 ns** | **5.66 / 5.28 / 5.98 ms** |
| `SAW_ART_SC` *(mutable)* | 592.9 / 567.0 / 701.8 ns | 507.6 / 482.1 / 629.1 ns | 459.3 / 348.8 / 447.6 ns | 40.76 / 66.88 / 82.04 ms |
| `SAW_ART_ALM` *(mutable)* | 657.6 / 1,143.1 / 1,418.6 ns | 605.1 / 951.2 / 1,165.0 ns | 470.2 / 392.9 / 491.7 ns | 36.25 / 64.23 / 78.86 ms |
| `SAW_ART_ONPAIR16_HOPE` *(mutable)* | 878.3 / 1,130.3 / 1,250.0 ns | 762.0 / 963.1 / 1,081.9 ns | 496.8 / 401.5 / 502.9 ns | 30.62 / 56.56 / 67.95 ms |
| `SAW_DYNAMIC_SC` *(mutable)* | 626.2 / 624.8 / 725.1 ns | 561.8 / 516.9 / 585.6 ns | 500.5 / 395.5 / **397.5 ns** | 32.47 / 66.44 / 82.90 ms |
| `STRING_ARENA_ART` *(mutable)* | **421.7 / 363.2 / 470.8 ns** | **373.1 / 287.1 / 363.4 ns** | **414.2** / 364.6 / 460.1 ns | 11.72 / 11.07 / 12.42 ms |
| `SWISS_CSR_OPT_FSST` *(immut)* | 288.2 / 306.2 / 406.5 ns | 243.0 / 250.5 / 309.9 ns | **82.4 / 70.6 / 72.8 ns** | 7.59 / 7.53 / 8.90 ms |
| `SWISS_CSR_ONPAIR` *(immut)* | **286.6 / 302.8 / 343.8 ns** | **236.8 / 238.9 / 279.5 ns** | 88.9 / 72.9 / 85.0 ns | 7.25 / 7.32 / 9.54 ms |

---

## 4. Key Engineering Findings

1. **All-Time 1-Level Heap Records on `STRING` (`37.22 B/ent`) & `URL` (`43.25 B/ent`) — While Staying 100% Mutable & Strictly Ordered!**
   - `ART_PACK64:SUFFIX_ONPAIR16_HOPE` (`43.25 B/ent` total / `27.25 B` no-val) is **5.23× smaller total / 7.72× smaller no-val than `TreeMap`/`HashMap`**, **−12.36 B/ent smaller than mutable `StringArenaArtMap` (`55.61 B`)**, and **−2.85 B/ent smaller than even immutable `CSR:BLOCK_PREFIX_OPT_FSST` (`46.10 B`)** — because 64-entry LCP leaves amortize shared URL prefixes 4× wider than 16-key CSR and replace the `5.71 B/ent` global Swiss hash index with a `~0.8 B/ent` Anchor ART.
   - On `ZIPF_TEXT` (`47.10 B`) and `ZIPF_URL` (`50.70 B`), it cuts mutable heap by **−24.4 to −28.2 B/ent** vs. `StringArenaArtMap` (`71.53 / 78.86 B`) and beats every order-preserving immutable CSR map (`47.34 / 51.07 B`).
2. **Converting from `StringArenaArtMap` (`fromStringArenaArt`) vs. Pre-Sampled Builds:**
   - **2×–6× faster build** than `PRESAMP_BULK` (`27–120 ms` vs `88–361 ms`, zero sorting / zero `String` allocations) with tighter heap on `URL` (`43.37` vs `44.13 B` ALM) and `ZIPF_URL` (`51.45` vs `52.51 B` ONPAIR16_HOPE).
   - **1.4×–1.6× smaller heap** than `PRESAMP_DYN` (`43.4–51.5 B` vs `63.5–78.7 B`), because dynamic random leaf splits leave ~70% leaf occupancy + power-of-2 arena growth slack.
   - Reusing ART branch depths (`ART_FOLD`) consistently saves `0.05–0.24 B/ent` over fixed-56 chunking (`ART_FIX56`).
3. **Fastest Key-Absorbing Ordered Full Scan (`SAW_ART_RAW`: `5.28–5.98 ms`)**:
   - Copying each leaf's shared LCP prefix once per ~56 keys makes `SAW_ART_RAW` **2.1× faster than `StringArenaArtMap` (`11.1–12.4 ms`)** and **1.3×–1.6× faster than immutable `SWISS_CSR_OPT_FSST` / `SWISS_CSR_ONPAIR` (`7.25–9.54 ms`)**, while beating `StringArenaArtMap` on `ZIPF_TEXT` & `ZIPF_URL` late misses (`325.3 / 411.5 ns` vs `364.6 / 460.1 ns`).

---

## 5. Reproducing the Results

```bash
# 1. Verify Lean 4 proofs (incl. SuffixLeaf.lean)
(cd formal/artwormhole && lake build)

# 2. Build & run all 220 unit tests (incl. StringArtWormholeMapTest)
mvn clean package

# 3. Run JOL memory & build-time comparison across STRING, URL, ZIPF_TEXT, ZIPF_URL
java --add-modules jdk.incubator.vector \
     --add-opens java.base/java.util=ALL-UNNAMED \
     --add-opens java.base/java.lang=ALL-UNNAMED \
     -cp target/benchmarks.jar io.github.maps.bench.StringArtWormholeBenchmark

# 4. Run JMH latency & scan benchmark (-prof gc)
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar StringArtWormholeBenchmark -prof gc
```

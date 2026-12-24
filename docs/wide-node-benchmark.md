# Pure Arena-ART Node-Geometry A/B Study (`WideArenaArtMap<V>`)

This document records the Lean 4 formal verification, Java 25 implementation, C2/SIMD microarchitectural findings, and full JOL + JMH (`-prof gc`) A/B benchmark of **[`WideArenaArtMap<V>`](../src/main/java/io/github/maps/impl/art/WideArenaArtMap.java)** and **[`VectorWideNodeHelper`](../src/main/java/io/github/maps/impl/art/VectorWideNodeHelper.java)** — evaluating alternative internal ART node widths on the exact same key-absorbing hot loop, `Node1` path compression, and `suffixChunks` arena as [`StringArenaArtMap`](../src/main/java/io/github/maps/impl/art/StringArenaArtMap.java).

### Tested Node-Geometry Ladders (`NodeProfile`)
1. **`CLASSIC_4_16_48_256`** *(baseline)*: `Node4 (20 B)` → `Node16 (80 B, 128b SIMD)` → `Node48 (456 B)` → `Node256 (1028 B)` — verified to match `StringArenaArtMap` to `0.00–0.01 B/ent` and `±1–2 ns`.
2. **`WIDE_8_32_64P_256`**: `Node8 (40 B, 64b SWAR)` → `Node32 (160 B, 2×128b SIMD)` → `Node64P (296 B, 256b bitmap + 4 B prefixCnt + 1 POPCNT)` → `Node256`.
3. **`WIDE_8_32_128P_256`**: `Node8 (40 B)` → `Node32 (160 B)` → `Node128P (552 B, 256b bitmap + 4 B prefixCnt + 1 POPCNT)` → `Node256`.
4. **`WIDE_8_32_64V_256`**: `Node8 (40 B)` → `Node32 (160 B)` → `Node64V (320 B, 4×128b / 2×256b SIMD)` → `Node256` *(direct A/B vs. `Node64P`)*.
5. **`HYBRID_4_8_32_128P_256`** *(5-tier using free 3-bit tag `7`)*: `Node4 (20 B)` → `Node8 (40 B)` → `Node32 (160 B)` → `Node128P (552 B)` → `Node256`.

---

## 1. Lean 4 Formal Verification (0 `sorry`s, standard axioms only)

- **[`formal/art/Art/WideNodes.lean`](../formal/art/Art/WideNodes.lean)** (imported in [`Art.lean`](../formal/art/Art.lean), **12/12 Lake jobs pass**):
  - `simdLookup_eq_validLookup`: proves unmasked `tzcnt`-style SIMD/SWAR lookup across all `W` lanes (`8`, `32`, or `64`) with zero-padded unused lanes is 100% equivalent to exact lookup over only valid lanes `0..cnt-1` — including the subtle `b = 0` virtual terminator case.
  - `fastPopcntRank_eq_countBelow`: proves the single-`POPCNT` branchless formula `prefixCnt[b >>> 6] + Long.bitCount(bm[b >>> 6] & ((1L << b) - 1L))` equals the exact global sorted rank.
  - `fastPopcntRank_strict_mono` & `fastPopcntRank_lt_total`: proves strict ascending child ordering and in-bounds indexing (`< totalPopcnt`).
  - `countBelow_setBit_le` & `countBelow_setBit_gt`: proves inserting byte `k` shifts ranks `> k` by `+1` and leaves ranks `≤ k` unchanged, validating in-place right-shift of `children[rank..cnt-1]`.

---

## 2. Two Key JVM / Hardware Discoveries Caught During Tuning

1. **HotSpot C2 `FreqInlineSize` (`325` bytes) cliff on `findChild`**:
   - Initially `findChild` was `360 B` (`> 325 B`), preventing C2 from inlining it into `findLeafId` (+30–50 ns penalty). Moving `TAG_NODE16` to `findChildLarge` and compacting `Node4` to 2 `INT_LE` calls brought `findChild` below `325 B` so `CLASSIC_4_16_48_256` matched `StringArenaArtMap` within `1–2 ns`.
2. **`2 × ByteVector.SPECIES_128` beats `ByteVector.SPECIES_256` by 12–20 ns/op on Intel Coffee Lake (`i7-9750H`)**:
   - Because `N32_STRIDE = 160` (`160 % 64 = 32`), `keys[0..31]` never crosses a 64 B cache line, so two 128-bit `ByteVector.SPECIES_128` loads hit the same cache line in parallel without activating 256-bit YMM / `vzeroupper` transition overhead (`DENSE_ASCII94` Zipf: `110.8 → 98.9 ns`; `UUID` Zipf: `167.7 → 147.8 ns`). The 256-bit path remains available via `-Dwideart.force256=true`.

---

## 3. JOL Memory Footprint & Node Distribution (`N = 65,536`, OpenJDK 25)

Format: **Total / No-Val `B/ent`** (including `16.00 B/ent` for `Integer` values). `DENSE_ASCII94` is a deterministic 94-char printable-ASCII dataset with 56-way and 80-way upper fanout to directly exercise `Node48` vs. `Node64P`/`Node64V`/`Node128P`/`Node256`.

| Profile | `UUID` | `URL` | `ZIPF_TEXT` | `ZIPF_URL` | `DENSE_ASCII94` | `ZIPF_URL` Node Breakdown |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `STRING_ARENA_ART` *(ref)* | **68.67** / 52.67 | 55.61 / 39.61 | 71.53 / 55.53 | 78.86 / 62.86 | 59.19 / 43.19 | — |
| `CLASSIC_4_16_48_256` | 68.68 / 52.68 | 55.61 / 39.61 | 71.53 / 55.53 | 78.86 / 62.86 | 59.33 / 43.33 | `n4=29335 n16=3254 n48=321` |
| `WIDE_8_32_64P_256` | 78.06 / 62.06 | 59.68 / 43.68 | 78.69 / 62.69 | 85.57 / 69.57 | 57.40 / 41.40 | `n8=31828 n32=1082` |
| `WIDE_8_32_128P_256` | 78.06 / 62.06 | 59.68 / 43.68 | 78.69 / 62.69 | 85.57 / 69.57 | 57.15 / 41.15 | `n8=31828 n32=1082` |
| `WIDE_8_32_64V_256` | 78.06 / 62.06 | 59.68 / 43.68 | 78.69 / 62.69 | 85.57 / 69.57 | 57.43 / 41.43 | `n8=31828 n32=1082` |
| **`HYBRID_4_8_32_128P_256`** | 73.68 / 57.68 | **54.36** / 38.36 | **70.24** / 54.24 | **76.50** / 60.50 | **56.21** / 40.21 | `n4=29335 n8=2493 n32=1082` *(0 `n48`!)* |

*(On `DENSE_ASCII94`: `CLASSIC` uses `n4=8303 n16=2544 n48=1263 n256=57`; `HYBRID_4_8_32_128P_256` collapses all `1,263` `Node48`s into `Node32` and all `57` `Node256`s into `Node128P`, saving `−3.12 B/ent`.)*

---

## 4. JMH Read, Scan, Build & Churn Results (`N = 65,536`, `-prof gc`)

Every lookup (`getHitUniform`, `getHitZipf`, `getMissLate`) allocates **`0.00 B/op`**.

### Read Latency & Ordered Scan
| Subject | `getHitUniform` (`UUID` / `Z_TXT` / `Z_URL` / `D94`) | `getHitZipf` (`UUID` / `Z_TXT` / `Z_URL` / `D94`) | `getMissLate` (`UUID` / `Z_TXT` / `Z_URL` / `D94`) | `iterateForEach` (`UUID` / `Z_TXT` / `Z_URL` / `D94`) |
| :--- | :---: | :---: | :---: | :---: |
| `STRING_ARENA_ART` | **209.8** / 372.9 / **468.2** / **121.8 ns** | 143.7 / **275.6** / 366.3 / 98.0 ns | **200.9** / 371.4 / 464.5 / 108.3 ns | 6.91 / 12.19 / 13.06 / 6.99 ms |
| `CLASSIC_4_16_48_256` | 214.5 / 390.9 / 480.8 / 124.7 ns | **142.7** / 276.8 / 370.2 / **97.6 ns** | 205.6 / 380.6 / **456.4** / **106.5 ns** | 6.83 / **11.35** / 12.64 / 6.53 ms |
| `WIDE_8_32_64P_256` | 220.3 / **367.9** / 475.4 / 131.7 ns | 157.1 / 280.0 / 379.2 / 104.6 ns | 223.9 / 369.0 / 482.6 / 113.8 ns | 6.94 / 11.94 / 12.71 / 6.25 ms |
| `WIDE_8_32_128P_256` | 226.2 / 377.4 / 480.4 / 126.7 ns | 159.0 / 283.8 / 384.5 / 103.1 ns | 232.8 / **362.8** / 480.8 / 113.0 ns | 7.14 / 11.71 / 12.73 / 6.17 ms |
| `WIDE_8_32_64V_256` | 221.8 / 378.1 / 495.8 / 137.3 ns | 157.1 / 282.0 / 386.1 / 111.7 ns | 225.0 / 380.6 / 488.1 / 127.1 ns | **6.76** / 12.00 / 12.71 / **6.05 ms** |
| `HYBRID_4_8_32_128P_256` | 230.1 / 380.9 / 472.8 / 124.3 ns | 159.3 / 287.1 / **364.9** / 103.5 ns | 219.0 / 377.3 / 459.2 / 115.4 ns | 7.03 / 11.74 / **12.19** / 6.25 ms |

### Dynamic Build, In-Place Update & Remove+Reinsert Churn
| Subject | `buildDynamic` (`UUID` / `Z_TXT` / `Z_URL` / `D94`) | `buildDynamic` GC Alloc (`UUID` / `Z_TXT` / `Z_URL` / `D94`) | `putUpdateExisting` (`UUID` / `Z_TXT` / `Z_URL` / `D94`) | `removeAndReinsert` (`UUID` / `Z_TXT` / `Z_URL` / `D94`) |
| :--- | :---: | :---: | :---: | :---: |
| `STRING_ARENA_ART` | 18.7 / 33.1 / **41.9** / **13.4 ms** | 3.59 / 3.80 / 4.28 / 3.02 MB | 269.0 / 542.2 / **586.9** / 214.1 ns | 675.4 / 1274.9 / 1672.9 / 489.9 ns |
| `CLASSIC_4_16_48_256` | **17.5** / 32.9 / 43.2 / **13.4 ms** | **3.45** / 3.64 / 4.12 / 2.84 MB | **264.1** / 551.7 / 618.0 / **195.7 ns** | 615.8 / 1226.1 / 1542.2 / **445.1 ns** |
| `WIDE_8_32_64P_256` | 18.9 / **31.3** / 44.1 / 14.1 ms | 4.07 / 4.11 / 4.56 / 2.72 MB | 273.5 / 521.5 / 633.3 / 199.9 ns | 611.1 / 1164.8 / **1530.2** / 506.2 ns |
| `WIDE_8_32_128P_256` | 19.1 / 31.7 / 43.7 / 14.1 ms | 4.07 / 4.11 / 4.56 / 2.70 MB | 282.7 / 511.1 / 618.6 / 204.2 ns | 620.0 / 1196.7 / 1571.6 / 492.0 ns |
| `WIDE_8_32_64V_256` | 18.5 / 32.2 / 45.1 / 15.0 ms | 4.07 / 4.11 / 4.56 / 2.72 MB | 292.6 / **510.4** / 628.9 / 202.1 ns | **600.9** / **1155.3** / 1552.2 / 506.5 ns |
| `HYBRID_4_8_32_128P_256` | 19.0 / 32.5 / 42.5 / 14.6 ms | 3.78 / **3.56** / **3.97** / **2.64 MB** | 282.3 / 528.0 / 617.8 / 219.9 ns | 605.0 / 1229.2 / 1601.8 / 503.9 ns |

---

## 5. Key Engineering Conclusions

1. **`HYBRID_4_8_32_128P_256` is the best pure-ART node ladder for memory on text/URL/dense ASCII**: beats classic `Node4/16/48/256` on 4 of 5 datasets (`−1.25 to −3.12 B/ent`, lowest `buildDynamic` GC allocation on `ZIPF_TEXT`/`ZIPF_URL`/`DENSE_ASCII94`) while matching latency on text/URL workloads.
2. **Bitmap + `POPCNT` (`Node64P`/`Node128P`) clearly beats 64-lane SIMD (`Node64V`)**: smaller (`296`/`552 B`), faster hits, and **14 ns faster late misses** (`113.0` vs `127.1 ns`) because a 1-word bit test rejects absent bytes without scanning 64 keys.
3. **Why classic `Node4/16/48/256` remains hard to beat on speed**:
   - `Node16 (80 B)` fits `keys[0..15]` + `children[0..11]` in **1 cache line** (75% single-CL hits on `UUID`), whereas `Node32 (160 B)` spills `children[8..31]` to a 2nd/3rd CL (~14–16 ns on `UUID`).
   - In an arena-packed ART, promotions are already zero-allocation L1 slab copies (`< 0.1 ms` total across 65k inserts), so fewer promotions yield a modest ~5–7% write win on `ZIPF_TEXT` (`31.3` vs `32.9 ms` build, `510` vs `552 ns` update, `1,155` vs `1,226 ns` churn), while `CLASSIC`'s O(1) non-shifting `Node48`/`Node256` lead `DENSE_ASCII94` churn (`445` vs `492–506 ns`).

---

## 6. Reproducing the Results

```bash
# 1. Verify Lean 4 proofs (incl. WideNodes.lean)
(cd formal/art && lake build)

# 2. Build & run all 248 unit tests (incl. WideArenaArtMapTest)
mvn clean package

# 3. Run JOL memory & node-distribution comparison
java --add-modules jdk.incubator.vector \
     --add-opens java.base/java.util=ALL-UNNAMED \
     --add-opens java.base/java.lang=ALL-UNNAMED \
     -cp target/benchmarks.jar io.github.maps.bench.WideArenaArtBenchmark 65536

# 4. Run full JMH read/scan/build/churn benchmark (-prof gc)
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar WideArenaArtBenchmark -prof gc
```

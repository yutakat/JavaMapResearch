# String Codec Benchmark: FSST / FSST12, OptFSST / OptFSST12 & OptHOPE / OptHOPE-12

This document records the 3-stage formal verification, implementation, and benchmark study of string compression codecs integrated into 1-level immutable [`SwissCsrStringMap<V>`](../src/main/java/io/github/maps/impl/csr/SwissCsrStringMap.java) (and [`HopeEncoder`](../src/main/java/io/github/maps/impl/hope/HopeEncoder.java) / [`HopeImmutableArtMap<V>`](../src/main/java/io/github/maps/impl/hope/HopeImmutableArtMap.java)):

- **Stage 1 — Classic FSST & FSST12**:
  - [`FsstEncoder`](../src/main/java/io/github/maps/impl/fsst/FsstEncoder.java): 1-byte Fast Static Symbol Table (Boncz, Neumann, Leis, *VLDB 2020*; up to `255` multi-byte symbols up to 8 bytes + `0xFF` literal escape, branchless 8-byte `LONG_LE.set` decoder).
  - [`Fsst12Encoder`](../src/main/java/io/github/maps/impl/fsst/Fsst12Encoder.java): 12-bit escape-free FSST12 (`0..255` literal bytes + up to `3,840` multi-byte symbols, 3-byte pair packing).
- **Stage 2 — OptFSST & OptFSST12**:
  - Extends `FsstEncoder` and `Fsst12Encoder` with **backward Bellman dynamic-programming optimal parsing** (`encodeOptimalInto` with zero-alloc reusable `DpScratch`), **3D triple candidate generation** (`LongIntCounter`), **DP-feedback dictionary training**, **residual-frequency prefix discounting**, and **monotonic best-generation selection**.
- **Stage 3 — OptHOPE & OptHOPE-12**:
  - Extends [`HopeEncoder`](../src/main/java/io/github/maps/impl/hope/HopeEncoder.java) with `Mode.OPT_HOPE` (`512` symbols) and `Mode.OPT_HOPE_12` (`2,048` symbols, up to 16-byte symbols), porting OptFSST's multi-generation 2D/3D merging, exact Hu-Tucker bit-saving scoring, bottom-up dead-branch pruning, and monotonic best-generation selection while **strictly preserving lexicographic key order**.

---

## 1. Test Environment & Methodology

- **Hardware / JVM**: Linux x86-64, Intel Core i7-9750H (6C/12T, 12 MiB L3, AVX2/BMI2), OpenJDK 25.0.5.1 (`--add-modules jdk.incubator.vector`).
- **Datasets (`N = 65,536`, deterministic [`Dataset`](../src/main/java/io/github/maps/dataset/Dataset.java))**:
  - `STRING` (`avgRaw = 22.0 B`): fixed-width structured string keys (`key-0000000001-...`).
  - `UUID` (`avgRaw = 36.0 B`): canonical hyphenated hex UUID strings (high entropy).
  - `SFDC_ID18` (`avgRaw = 18.0 B`): 18-character Salesforce-style base-62 IDs with 3-char object prefix.
  - `URL` (`avgRaw = 127.5 B`): realistic multi-segment HTTPS URLs with shared schemes, domains, API paths, and query parameters.
- **Measurements**:
  - **Memory**: OpenJDK JOL `GraphLayout` reporting total heap (`Tot B/ent`, including `65,536` `Integer` values = `16.00 B/ent`), map+key heap (`NoVal B/ent`), total map+key bytes, total map+key GC-traced heap objects (`Objs`), and single-shot `freeze` time from a live `StringArenaArtMap<V>`.
  - **Latency & Allocation**: JMH (`-wi 2 -i 3 -f 1 -prof gc`) via [`CodecCsrBenchmark`](../src/main/java/io/github/maps/bench/CodecCsrBenchmark.java) measuring `getHit`, `getMiss`, and full `iterateForEach` on `STRING` and `URL`.

---

## 2. Lean 4 Formal Verification (0 `sorry`s, standard axioms only)

### 2.1 FSST / FSST12 / OptFSST (`formal/fsst/` — 10/10 Lake jobs)
Axioms: `[propext, Quot.sound]`.
- [`Fsst/Fsst8.lean`](../formal/fsst/Fsst/Fsst8.lean):
  - `decode8_encodeTokens8`: exact lossless round-trip of arbitrary byte strings (including `0xFF` bytes) under `0..254` symbol codes + `0xFF` escape framing.
  - `encodeTokens8_length`: exact encoded byte length formula (`1` byte per symbol, `2` bytes per escaped literal).
- [`Fsst/Fsst12.lean`](../formal/fsst/Fsst/Fsst12.lean):
  - `unpackPair_packPair`, `unpackSingle_packSingle`, `unpackCodes12_packCodes12`: exact 2×12-bit ↔ 3-byte pair packing round-trip (both even and odd code counts).
  - `packCodes12_length` & `packedLen_recovers_codeCount`: proves `(byteLen * 2) / 3 = codeCount` so no separate length header is needed to distinguish even vs. odd trailing 12-bit codes.
  - `decode12_packCodes12`: end-to-end lossless round-trip for 12-bit escape-free symbol encoding.
- [`Fsst/OptParse.lean`](../formal/fsst/Fsst/OptParse.lean):
  - `validParse_exists_list`: existence of a valid parse for every input byte list when single-byte fallback is available.
  - `dp_lower_bound`: proves backward Bellman DP (`dpCost`) produces a byte-length ≤ *every* valid parse — in particular `optLen ≤ greedyLen` for every key (also verified empirically on 100% of keys in [`FsstEncoderTest`](../src/test/java/io/github/maps/impl/fsst/FsstEncoderTest.java)).

### 2.2 OptHOPE (`formal/hope/Hope/OptHope.lean` — 12/12 Lake jobs)
- [`Hope/OptHope.lean`](../formal/hope/Hope/OptHope.lean) (imported in [`Hope.lean`](../formal/hope/Hope.lean)):
  - `numberShape_ordered`: proves that *any* complete `AlmShape` trie produced after multi-generation 2D pair expansions, 3D triple expansions, and bottom-up dead-branch pruning satisfies `AlmOrdered` — feeding directly into HOPE Theorem 1 (`k1 < k2 ↔ encode(k1) < encode(k2)`).
  - `leafCount_branch_gt_one`: proves bottom-up branch pruning preserves completeness while strictly reducing wasted symbol ranks.
  - **`dp_lookahead_breaks_order`**: **formal counterexample** proving why OptHOPE *cannot* adopt OptFSST's Bellman lookahead DP parser without breaking lexicographic order! Specifically, with dictionary symbols `{"a", "ab", "bc", "bd", "c", "d"}` and ordered codes, lookahead DP can parse `"abc"` as `"a" + "bc"` (2 tokens) while parsing `"abd"` as `"ab" + "d"` (or vice versa), inverting the order of `"abc" < "abd"` because the first emitted symbol of `"abc"` (`"a"`) precedes `"ab"`, whereas a greedy longest-prefix-match (LPM) parser always emits `"ab"` for both keys and preserves strict order.

---

## 3. Full 15-Mode JOL Heap, Object Count & Freeze Time (`N = 65,536`)

All 15 modes live in [`SwissCsrStringMap.Mode`](../src/main/java/io/github/maps/impl/csr/SwissCsrStringMap.java) and freeze directly from a sorted `StringArenaArtMap<V>` via zero-sort raw-byte DFS.

### 3.1 `URL` (`avgRaw = 127.5 B`, `N = 65,536`)

| Mode | Order-Preserving Encoded Bytes? | Total (`B/ent`) | No-Val (`B/ent`) | Map+Key (`B`) | Objs | Freeze (`ms`) |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: |
| `PACKED_RAW` | Yes | 157.22 | 141.22 | 9,254,992 | 9 | 40.2 |
| `HOPE_ALM` (512 syms) | **Yes** | 68.71 | 52.71 | 3,454,672 | 25 | 200.3 |
| `OPT_HOPE` (512 syms) | **Yes** | 70.00 | 54.00 | 3,539,104 | 23 | 146.7 |
| **`OPT_HOPE_12` (2,048 syms)** | **Yes** | **57.49** | **41.49** | **2,719,192** | 23 | 192.5 |
| `BLOCK_PREFIX_RAW` | **Yes** | 56.35 | 40.35 | 2,644,288 | 11 | 25.6 |
| `BLOCK_PREFIX_SC` | **Yes** | 49.09 | 33.09 | 2,168,360 | 21 | 44.6 |
| **`BLOCK_PREFIX_OPT_HOPE`** | **Yes** | **47.37** | **31.37** | **2,055,680** | 27 | 68.0 |
| `FSST` (8-bit) | No | 62.98 | 46.98 | 3,079,032 | 12 | 139.4 |
| `OPT_FSST` (8-bit + DP) | No | 62.02 | 46.02 | 3,015,848 | 12 | 476.4 |
| `FSST12` (12-bit) | No | 67.54 | 51.54 | 3,377,480 | 12 | 97.4 |
| `OPT_FSST12` (12-bit + DP) | No | 68.65 | 52.65 | 3,450,304 | 12 | 431.1 |
| `BLOCK_PREFIX_FSST` | No | 46.51 | 30.51 | 1,999,376 | 14 | 57.7 |
| `BLOCK_PREFIX_FSST12` | No | 48.77 | 32.77 | 2,147,792 | 14 | 56.6 |
| **`BLOCK_PREFIX_OPT_FSST`** | No | **46.10** | **30.10** | **1,972,584** | **14** | 131.9 |
| `BLOCK_PREFIX_OPT_FSST12` | No | 49.00 | 33.00 | 2,162,688 | 14 | 162.8 |

*(Reference baselines on `URL`: `JDK_TREE_MAP` / `JDK_HASH_MAP` = `226.4 B/ent` total / `210.4 B/ent` no-val. `BLOCK_PREFIX_OPT_FSST` is **4.91× smaller total / 6.99× smaller no-val**; `BLOCK_PREFIX_OPT_HOPE` is **4.78× smaller total / 6.71× smaller no-val**.)*

### 3.2 `STRING`, `UUID`, and `SFDC_ID18` (`N = 65,536`)

Format: **Total / No-Val `B/ent`**.

| Mode | `STRING` (22.0 B) | `UUID` (36.0 B) | `SFDC_ID18` (18.0 B) | Objs |
| :--- | :---: | :---: | :---: | ---: |
| `PACKED_RAW` | 51.72 / 35.72 | 65.72 / 49.72 | 47.72 / 31.72 | 9 |
| `HOPE_ALM` | 39.97 / 23.97 | 49.58 / 33.58 | 42.62 / 26.62 | 25 |
| `OPT_HOPE` | 40.89 / 24.89 | 49.67 / 33.67 | **39.88 / 23.88** | 23 |
| `OPT_HOPE_12` | 40.92 / 24.92 | 49.67 / 33.67 | 40.40 / 24.40 | 23 |
| `BLOCK_PREFIX_RAW` | 44.41 / 28.41 | 64.03 / 48.03 | 39.82 / 23.82 | 11 |
| `BLOCK_PREFIX_SC` | 38.55 / 22.55 | 48.94 / 32.94 | 38.15 / 22.15 | 21 |
| `BLOCK_PREFIX_OPT_HOPE` | 38.55 / 22.55 | 48.94 / 32.94 | 38.18 / 22.18 | 27 |
| `FSST` | 39.22 / 23.22 | 49.40 / 33.40 | 39.17 / 23.17 | 12 |
| `OPT_FSST` | 39.29 / 23.29 | 49.70 / 33.70 | 39.18 / 23.18 | 12 |
| `FSST12` | 42.12 / 26.12 | 55.38 / 39.38 | 43.68 / 27.68 | 12 |
| `OPT_FSST12` | 43.05 / 27.05 | 54.10 / 38.10 | 45.08 / 29.08 | 12 |
| `BLOCK_PREFIX_FSST` | 37.91 / 21.91 | **48.65 / 32.65** | **37.99 / 21.99** | 14 |
| `BLOCK_PREFIX_FSST12` | 41.87 / 25.87 | 54.57 / 38.57 | 42.13 / 26.13 | 14 |
| **`BLOCK_PREFIX_OPT_FSST`** | **37.90 / 21.90** | 48.91 / 32.91 | 38.11 / 22.11 | 14 |
| `BLOCK_PREFIX_OPT_FSST12` | 42.70 / 26.70 | 53.08 / 37.08 | 43.10 / 27.10 | 14 |

---

## 4. JMH Lookup Latency & Full-Scan Throughput (`N = 65,536`, `-prof gc`)

Every single `getHit` and `getMiss` across all 15 modes allocates **`0.00 B/op`** (`0.001–0.022 B/op` JMH instrumentation noise only) via zero-alloc `matchesEncodedFastAscii` (FSST/FSST12) and streaming Hu-Tucker decode/compare (HOPE).

| Mode | `getHit` `STRING` (`ns`) | `getHit` `URL` (`ns`) | `getMiss` `STRING` (`ns`) | `getMiss` `URL` (`ns`) | `iterateForEach` `STRING` (`ms`) | `iterateForEach` `URL` (`ms`) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `HOPE_ALM` | 223.3–244.3 | 1,137.0–1,139.4 | 74.1–83.4 | 123.1–127.3 | 29.43–30.55 | 83.51–84.00 |
| `OPT_HOPE` | 464.2 | 1,090.9 | 76.4 | 129.4 | 35.56 | 82.48 |
| `OPT_HOPE_12` | 454.2 | 1,229.5 | 79.3 | 134.0 | 34.83 | **73.05** |
| `BLOCK_PREFIX_SC` | 179.3 | 319.5 | **67.4** | **77.0** | 20.86 | 38.25 |
| **`BLOCK_PREFIX_OPT_HOPE`** | 185.0 | 581.4 | 68.9 | 78.6 | 21.31 | 38.57 |
| `FSST` | 187.1 | 407.1 | 74.5 | 89.9 | **4.33** | 9.88 |
| `FSST12` | 174.6 | 389.8 | 71.9 | 93.9 | 5.67 | 11.29 |
| `OPT_FSST` | 191.3 | 422.3 | 70.8 | 93.0 | **4.33** | 10.35 |
| `OPT_FSST12` | 201.2 | 414.0 | 74.8 | 96.4 | 5.87 | 11.63 |
| `BLOCK_PREFIX_FSST` | 168.1 | 301.0 | 69.2 | 78.1 | 4.76 | 6.64 |
| `BLOCK_PREFIX_FSST12` | **162.9** | **270.1** | 68.8 | 79.4 | 5.82 | 7.49 |
| **`BLOCK_PREFIX_OPT_FSST`** | 166.5 | 289.6 | 70.0 | 78.1 | 4.65 | **6.58** |
| `BLOCK_PREFIX_OPT_FSST12` | 194.0 | 284.1 | 69.0 | 79.7 | 5.96 | 7.22 |

---

## 5. Key Engineering Insights

1. **Why `OPT_HOPE_12` (`57.49 B/ent`) beats even flat non-order-preserving `OPT_FSST` (`62.02 B/ent`) and `OPT_FSST12` (`68.65 B/ent`) on `URL`s — and crushes `HOPE_ALM` (`68.71 B/ent`) by `−11.22 B/ent` (`−21.3%` no-val heap!):**
   - Growing fixed-width FSST from 8-bit (`FSST`) to 12-bit (`FSST12`) imposes a **flat 12-bit cost on *every* symbol**, penalizing ultra-frequent short motifs by +50% bits and capping symbols at 8 bytes. As a result, `FSST12` is `4.5–6.6 B/ent` *larger* than 8-bit `FSST` across all four datasets.
   - Growing `OPT_HOPE` from 512 symbols to 2,048 symbols (`OPT_HOPE_12`) uses **variable-length Hu-Tucker entropy codes** over up to 16-byte symbols: hot URL segments still occupy only ~6–10 bits while rare domain/path tokens take ~13–17 bits — achieving both higher compression *and* **strict lexicographic order preservation** (and 13% faster `URL` scans than `HOPE_ALM`: `73.05` vs `84.00 ms`).
   - Combined with 16-key LCP prefix factoring, **`BLOCK_PREFIX_OPT_HOPE` (`47.37 B/ent`)** sets the new **order-preserving 1-level `URL` record** (`−1.72 B/ent` better than `BLOCK_PREFIX_SC`). On `SFDC_ID18`, `OPT_HOPE` also beats `HOPE_ALM` by **`−2.74 B/ent`** (`39.88` vs `42.62 B/ent`).
2. **Why `BLOCK_PREFIX_OPT_FSST` (`46.10 B/ent`) & `BLOCK_PREFIX_FSST` win on decode/scan throughput AND overall 1-level density:**
   - Inside `SwissCsrStringMap`, keys are already stored in sorted CSR order and located via the Swiss hash index (or sorted block anchors), so the encoded suffix bytes themselves do not need to be order-preserving.
   - Branchless 8-byte `LONG_LE.set` decoding in `FsstEncoder.Decoder` expands up to 8 raw bytes per symbol in a single ALU store instead of walking a bit-by-bit Hu-Tucker decode trie, delivering **5.9× faster full `URL` scans** than `BLOCK_PREFIX_OPT_HOPE` (`6.58` vs `38.57 ms`), **12.8× faster** than `HOPE_ALM` (`84.00 ms`), and **2×–4× faster `URL` `getHit` (`289.6 ns`, `0 B/op`)** in just **14 heap objects**.
3. **Why OptFSST's Bellman DP helps most on long structured strings (`URL`) and needs residual-frequency pruning:**
   - Naive binary prefix deletion during OptFSST training over-prunes shared prefixes (e.g., deleting `"/api/v"` when `"/api/v2/"` is chosen). Replacing it with **residual-frequency discounting** (`remFreq -= selFreq`) plus monotonic best-generation selection yields clean gains on `URL` (`FSST` `62.98 → OPT_FSST 62.02 B/ent`; `BLOCK_PREFIX_FSST` `46.51 → BLOCK_PREFIX_OPT_FSST 46.10 B/ent`, **all-time 1-level `URL` record**), while `BLOCK_PREFIX_FSST` already ties or edges it out by `0.12–0.26 B/ent` on short/high-entropy keys (`UUID`, `SFDC_ID18`) at 2×–3× faster freeze time.

---

## 6. Reproducing the Results

```bash
# 1. Verify Lean 4 formal proofs (FSST/FSST12/OptFSST + HOPE/OptHOPE)
(cd formal/fsst && lake build)
(cd formal/hope && lake build)

# 2. Build & run unit/round-trip/DP-optimality/order-preservation tests
mvn clean package

# 3. Run full 15-mode JOL + freeze-time comparison across STRING, UUID, SFDC_ID18, URL
java --add-modules jdk.incubator.vector \
     --add-opens java.base/java.util=ALL-UNNAMED \
     --add-opens java.base/java.lang=ALL-UNNAMED \
     -cp target/benchmarks.jar io.github.maps.bench.CodecCsrBenchmark

# 4. Run JMH latency & GC allocation benchmark (-prof gc)
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar CodecCsrBenchmark -prof gc
```

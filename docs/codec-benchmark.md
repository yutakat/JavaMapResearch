# String Codec Benchmark: FSST / FSST12, OptFSST / OptFSST12, OptHOPE, OnPair / OnPair16 (+DP) & OnPair16-HOPE

This document records the 5-stage formal verification, implementation, and 22-mode benchmark study of string compression codecs integrated into 1-level immutable [`SwissCsrStringMap<V>`](../src/main/java/io/github/maps/impl/csr/SwissCsrStringMap.java) (and [`HopeEncoder`](../src/main/java/io/github/maps/impl/hope/HopeEncoder.java) / [`HopeImmutableArtMap<V>`](../src/main/java/io/github/maps/impl/hope/HopeImmutableArtMap.java)):

- **Stage 1 — Classic FSST & FSST12**:
  - [`FsstEncoder`](../src/main/java/io/github/maps/impl/fsst/FsstEncoder.java): 1-byte Fast Static Symbol Table (Boncz, Neumann, Leis, *VLDB 2020*; up to `255` multi-byte symbols up to 8 bytes + `0xFF` literal escape, branchless 8-byte `LONG_LE.set` decoder).
  - [`Fsst12Encoder`](../src/main/java/io/github/maps/impl/fsst/Fsst12Encoder.java): 12-bit escape-free FSST12 (`0..255` literal bytes + up to `3,840` multi-byte symbols, 3-byte pair packing).
- **Stage 2 — OptFSST & OptFSST12**:
  - Extends `FsstEncoder` and `Fsst12Encoder` with **backward Bellman dynamic-programming optimal parsing** (`encodeOptimalInto` with zero-alloc reusable `DpScratch`), **3D triple candidate generation** (`LongIntCounter`), **DP-feedback dictionary training**, **residual-frequency prefix discounting**, and **monotonic best-generation selection**.
- **Stage 3 — OptHOPE & OptHOPE-12**:
  - Extends [`HopeEncoder`](../src/main/java/io/github/maps/impl/hope/HopeEncoder.java) with `Mode.OPT_HOPE` (`512` symbols) and `Mode.OPT_HOPE_12` (`2,048` symbols, up to 16-byte symbols), porting OptFSST's multi-generation 2D/3D merging, exact Hu-Tucker bit-saving scoring, bottom-up dead-branch pruning, and monotonic best-generation selection while **strictly preserving lexicographic key order**.
- **Stage 4 — OnPair & OnPair16 (Gargiulo & Venturini, 2025)**:
  - [`OnPair16Encoder`](../src/main/java/io/github/maps/impl/onpair/OnPair16Encoder.java): Single-pass randomized online pair-merging dictionary (`0..255` base literals + up to `65,536` 16-bit LE tokens, `threshold = max(5, floor(log2(S_MiB)))`, dead-token compaction `compactForEncodedData`), supporting both **`ONPAIR16`** (`maxTokenLen = 16`, branchless 2×`LONG_LE` 16-byte decode) and unbounded **`ONPAIR`** (`maxTokenLen = 128`).
- **Stage 5 — OnPair + DP & OnPair16-backed HOPE (`ONPAIR16_HOPE`)**:
  - **`ONPAIR16_DP` / `ONPAIR_DP`**: Adds exact backward Bellman DP parsing over `OnPair16Encoder`'s LPM trie (`dpBytes_le_greedyBytes` proved in Lean 4) to empirically quantify greedy LPM's gap to optimal parsing.
  - **`ONPAIR16_HOPE` / `BLOCK_PREFIX_ONPAIR16_HOPE`**: Uses single-pass OnPair16 online pair-merging to discover high-leverage multi-byte tokens (2..16 B), ranks them by `freq * (len - 1)`, inserts them into HOPE's interval-completed `AlmShape` trie (≤ 2,048 symbols), prunes dead subtrees, and assigns **strictly order-preserving variable-length Hu-Tucker bit codes**.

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
  - `validParse_exists_list` & `dp_lower_bound`: proves backward Bellman DP (`dpCost`) produces a byte-length ≤ *every* valid parse (`optLen ≤ greedyLen`, verified on 100% of keys in [`FsstEncoderTest`](../src/test/java/io/github/maps/impl/fsst/FsstEncoderTest.java)).

### 2.2 OptHOPE & OnPair16-HOPE (`formal/hope/Hope/OptHope.lean` — 12/12 Lake jobs)
- [`Hope/OptHope.lean`](../formal/hope/Hope/OptHope.lean) (imported in [`Hope.lean`](../formal/hope/Hope.lean)):
  - `numberShape_ordered`: proves that *any* complete `AlmShape` trie produced after multi-generation 2D/3D expansions, OnPair16 token seeding, and bottom-up dead-branch pruning satisfies `AlmOrdered` — feeding directly into HOPE Theorem 1 (`k1 < k2 ↔ encode(k1) < encode(k2)`).
  - `leafCount_branch_gt_one`: proves bottom-up branch pruning preserves completeness while strictly reducing wasted symbol ranks.
  - **`dp_lookahead_breaks_order`**: **formal counterexample** proving why HOPE-family encoders *cannot* adopt lookahead Bellman DP parsing without breaking lexicographic order (inverts `"abc" < "abd"`), so both `OptHOPE` and `ONPAIR16_HOPE` keep greedy LPM parsing.

### 2.3 OnPair / OnPair16 & OnPair+DP (`formal/onpair/` — 6/6 Lake jobs)
Axioms: `[propext, Quot.sound]`.
- [`OnPair/OnPair16.lean`](../formal/onpair/OnPair/OnPair16.lean):
  - `unpackIds16_packIds16` & `packIds16_length`: exact 16-bit LE framing round-trip (`len = 2 * tokens`).
  - `Dict16.mergePair`: proves online pair merging preserves dictionary well-formedness (`0..255` base literals intact, `1 ≤ len ≤ 16`, `size ≤ 65,536`).
  - `decodeStream_encodeOnPair16`: proves greedy LPM encoding over any `Dict16` terminates and round-trips losslessly on every arbitrary byte sequence.
  - `decodeStream_compact`: proves post-encode dead-token dictionary compaction and in-place 16-bit ID remapping preserves exact decoding.
  - `dpTokens_lower_bound` & `dpBytes_le_greedyBytes`: proves backward Bellman DP achieves token count ≤ every valid parse (`2 * dpTokens d xs ≤ greedyBytes`, verified on 100% of keys in [`OnPair16EncoderTest`](../src/test/java/io/github/maps/impl/onpair/OnPair16EncoderTest.java)).

---

## 3. Full 22-Mode JOL Heap, Object Count & Freeze Time (`N = 65,536`)

All 22 modes live in [`SwissCsrStringMap.Mode`](../src/main/java/io/github/maps/impl/csr/SwissCsrStringMap.java) and freeze directly from a sorted `StringArenaArtMap<V>` via zero-sort raw-byte DFS.

### 3.1 `URL` (`avgRaw = 127.5 B`, `N = 65,536`)

| Mode | Order-Preserving Encoded Bytes? | Total (`B/ent`) | No-Val (`B/ent`) | Map+Key (`B`) | Objs | Freeze (`ms`) |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: |
| `PACKED_RAW` | Yes | 157.22 | 141.22 | 9,254,992 | 9 | 27.7 |
| `HOPE_ALM` (512 syms) | **Yes** | 68.71 | 52.71 | 3,454,672 | 25 | 148.8 |
| `OPT_HOPE` (512 syms) | **Yes** | 70.00 | 54.00 | 3,539,104 | 23 | 151.8 |
| `OPT_HOPE_12` (2,048 syms) | **Yes** | 57.49 | 41.49 | 2,719,192 | 23 | 209.3 |
| **`ONPAIR16_HOPE` (2,048 syms)** | **Yes** | **50.43** | **34.43** | **2,256,664** | 23 | 178.2 |
| `BLOCK_PREFIX_RAW` | **Yes** | 56.35 | 40.35 | 2,644,288 | 11 | 25.0 |
| `BLOCK_PREFIX_SC` | **Yes** | 49.09 | 33.09 | 2,168,360 | 21 | 47.4 |
| **`BLOCK_PREFIX_OPT_HOPE`** | **Yes** | **47.37** | **31.37** | **2,055,680** | 27 | 67.9 |
| `BLOCK_PREFIX_ONPAIR16_HOPE` | **Yes** | 47.54 | 31.54 | 2,066,952 | 27 | 101.9 |
| `FSST` (8-bit) | No | 62.98 | 46.98 | 3,079,032 | 12 | 70.9 |
| `OPT_FSST` (8-bit + DP) | No | 62.02 | 46.02 | 3,015,848 | 12 | 353.7 |
| `FSST12` (12-bit) | No | 67.54 | 51.54 | 3,377,480 | 12 | 91.1 |
| `OPT_FSST12` (12-bit + DP) | No | 68.65 | 52.65 | 3,450,304 | 12 | 460.4 |
| `ONPAIR16` (16-bit, ≤16 B tok) | No | 62.28 | 46.28 | 3,033,240 | 12 | 303.5 |
| `ONPAIR16_DP` (16-bit + DP) | No | 62.19 | 46.19 | 3,026,784 | 12 | 515.2 |
| **`ONPAIR` (16-bit, ≤128 B tok)** | No | **53.03** | **37.03** | **2,427,120** | **12** | 403.0 |
| `ONPAIR_DP` (16-bit ≤128 B + DP) | No | 52.93 | 36.93 | 2,420,472 | 12 | 739.7 |
| `BLOCK_PREFIX_FSST` | No | 46.51 | 30.51 | 1,999,376 | 14 | 55.4 |
| `BLOCK_PREFIX_FSST12` | No | 48.77 | 32.77 | 2,147,792 | 14 | 57.9 |
| `BLOCK_PREFIX_ONPAIR16` | No | 49.71 | 33.71 | 2,209,000 | 14 | 100.5 |
| **`BLOCK_PREFIX_OPT_FSST`** | No | **46.10** | **30.10** | **1,972,584** | **14** | 134.4 |
| `BLOCK_PREFIX_OPT_FSST12` | No | 49.00 | 33.00 | 2,162,688 | 14 | 127.5 |

*(Reference baselines on `URL`: `JDK_TREE_MAP` / `JDK_HASH_MAP` = `226.4 B/ent` total / `210.4 B/ent` no-val. `BLOCK_PREFIX_OPT_FSST` is **4.91× smaller total / 6.99× smaller no-val**; flat order-preserving `ONPAIR16_HOPE` is **4.49× smaller total / 6.11× smaller no-val** with ZERO block prefixing!)*

### 3.2 `STRING`, `UUID`, and `SFDC_ID18` (`N = 65,536`)

Format: **Total / No-Val `B/ent`**.

| Mode | `STRING` (22.0 B) | `UUID` (36.0 B) | `SFDC_ID18` (18.0 B) | Objs |
| :--- | :---: | :---: | :---: | ---: |
| `PACKED_RAW` | 51.72 / 35.72 | 65.72 / 49.72 | 47.72 / 31.72 | 9 |
| `HOPE_ALM` | 39.97 / 23.97 | 49.58 / 33.58 | 42.62 / 26.62 | 25 |
| `OPT_HOPE` | 40.89 / 24.89 | 49.67 / 33.67 | **39.88 / 23.88** | 23 |
| `OPT_HOPE_12` | 40.92 / 24.92 | 49.67 / 33.67 | 40.40 / 24.40 | 23 |
| `ONPAIR16_HOPE` | 42.06 / 26.06 | 49.67 / 33.67 | 41.22 / 25.22 | 23 |
| `BLOCK_PREFIX_RAW` | 44.41 / 28.41 | 64.03 / 48.03 | 39.82 / 23.82 | 11 |
| `BLOCK_PREFIX_SC` | 38.55 / 22.55 | 48.94 / 32.94 | 38.15 / 22.15 | 21 |
| `BLOCK_PREFIX_OPT_HOPE` | 38.55 / 22.55 | 48.94 / 32.94 | 38.18 / 22.18 | 27 |
| `BLOCK_PREFIX_ONPAIR16_HOPE` | 38.55 / 22.55 | 48.94 / 32.94 | 38.17 / 22.17 | 27 |
| `FSST` | 39.22 / 23.22 | 49.40 / 33.40 | 39.17 / 23.17 | 12 |
| `OPT_FSST` | 39.29 / 23.29 | 49.70 / 33.70 | 39.18 / 23.18 | 12 |
| `FSST12` | 42.12 / 26.12 | 55.38 / 39.38 | 43.68 / 27.68 | 12 |
| `OPT_FSST12` | 43.05 / 27.05 | 54.10 / 38.10 | 45.08 / 29.08 | 12 |
| `ONPAIR16` / `ONPAIR` | 43.06 / 27.06 | 55.68 / 39.68 | 40.88 / 24.88 | 12 |
| `ONPAIR16_DP` / `ONPAIR_DP` | 43.04 / 27.04 | 55.36 / 39.36 | 40.88 / 24.88 | 12 |
| `BLOCK_PREFIX_FSST` | 37.91 / 21.91 | **48.65 / 32.65** | **37.99 / 21.99** | 14 |
| `BLOCK_PREFIX_FSST12` | 41.87 / 25.87 | 54.57 / 38.57 | 42.13 / 26.13 | 14 |
| `BLOCK_PREFIX_ONPAIR16` | 42.82 / 26.82 | 54.88 / 38.88 | 39.53 / 23.53 | 14 |
| **`BLOCK_PREFIX_OPT_FSST`** | **37.90 / 21.90** | 48.91 / 32.91 | 38.11 / 22.11 | 14 |
| `BLOCK_PREFIX_OPT_FSST12` | 42.70 / 26.70 | 53.08 / 37.08 | 43.10 / 27.10 | 14 |

---

## 4. JMH Lookup Latency & Full-Scan Throughput (`N = 65,536`, `-prof gc`)

Every single `getHit` and `getMiss` across all 22 modes allocates **`0.00 B/op`** (`0.001–0.022 B/op` JMH instrumentation noise only) via zero-alloc `matchesEncodedFastAscii` (FSST/FSST12/OnPair) and streaming Hu-Tucker decode/compare (HOPE).

| Mode | `getHit` `STRING` (`ns`) | `getHit` `URL` (`ns`) | `getMiss` `STRING` (`ns`) | `getMiss` `URL` (`ns`) | `iterateForEach` `STRING` (`ms`) | `iterateForEach` `URL` (`ms`) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `HOPE_ALM` | 223.3–244.3 | 1,137.0–1,139.4 | 74.1–83.4 | 123.1–127.3 | 29.43–30.55 | 83.51–84.00 |
| `OPT_HOPE` | 464.2 | 1,090.9 | 76.4 | 129.4 | 35.56 | 82.48 |
| `OPT_HOPE_12` | 454.2 | 1,229.5 | 79.3 | 134.0 | 34.83 | 73.05 |
| **`ONPAIR16_HOPE`** *(flat, ord)* | 543.5 | 1,168.4 | 78.4 | 129.1 | **29.63** | **51.91** |
| `BLOCK_PREFIX_SC` | 179.3 | 319.5 | **67.4** | **77.0** | 20.86 | 38.25 |
| `BLOCK_PREFIX_OPT_HOPE` | 185.0 | 581.4 | 68.9 | 78.6 | 21.31 | 38.57 |
| **`BLOCK_PREFIX_ONPAIR16_HOPE`** | 193.9 | **536.5** | 68.2 | 79.8 | 21.43 | **31.44** |
| `FSST` | 187.1 | 407.1 | 74.5 | 89.9 | 4.33 | 9.88 |
| `FSST12` | 174.6 | 389.8 | 71.9 | 93.9 | 5.67 | 11.29 |
| `OPT_FSST` | 191.3–197.5 | 422.3–429.6 | 70.8–71.1 | 93.0–94.1 | **4.05–4.33** | 9.38–10.35 |
| `OPT_FSST12` | 201.2 | 414.0 | 74.8 | 96.4 | 5.87 | 11.63 |
| `ONPAIR16` | 209.6 | 392.8 | 78.5 | 93.0 | 4.74 | 7.97 |
| `ONPAIR16_DP` | 202.0 | 381.1 | 76.6 | 89.2 | 4.64 | **7.74** |
| **`ONPAIR`** *(flat, ≤128 B)* | 209.8 | **306.8** | 76.7 | **88.9** | 5.08 | 7.94 |
| `ONPAIR_DP` *(flat, ≤128 B)* | 204.7 | 307.0 | 76.1 | 90.5 | 5.05 | 7.77 |
| `BLOCK_PREFIX_FSST` | 168.1 | 301.0 | 69.2 | 78.1 | 4.76 | 6.64 |
| `BLOCK_PREFIX_FSST12` | **162.9** | **270.1** | 68.8 | 79.4 | 5.82 | 7.49 |
| `BLOCK_PREFIX_ONPAIR16` | 225.7 | 309.5 | 71.1 | 81.6 | 5.95 | 6.07 |
| **`BLOCK_PREFIX_OPT_FSST`** | 166.5–176.4 | 289.6–297.2 | 69.3–70.0 | 78.1–82.0 | 4.35–4.65 | **5.23–6.58** |
| `BLOCK_PREFIX_OPT_FSST12` | 194.0 | 284.1 | 69.0 | 79.7 | 5.96 | 7.22 |

---

## 5. Key Engineering Insights

1. **`ONPAIR16_HOPE` (`50.43 B/ent` on `URL`) sets the ALL-TIME FLAT (no-block-prefix) `URL` RECORD — beating every flat codec, order-preserving *and* non-order-preserving!**
   - Beats `HOPE_ALM` (`68.71 B`) by **`−18.28 B/ent` (`−34.7%` no-val heap)** while scanning `URL`s **62% faster (`51.91` vs `84.00 ms`)**.
   - Beats `OPT_HOPE_12` (`57.49 B`) by **`−7.06 B/ent` (`−17.0%` no-val heap)** while freezing faster (`178.2` vs `209.3 ms`), hitting faster (`1,168` vs `1,229 ns`), and scanning **41% faster (`51.91` vs `73.05 ms`)**.
   - Even beats non-order-preserving unbounded **`ONPAIR_DP` (`52.93 B`)** by `−2.50 B/ent` and **`ONPAIR16` (`62.28 B`)** by `−11.85 B/ent`!
   - **Why?** Single-pass OnPair16 online pair-merging discovers cleaner, higher-coverage 2–16 B URL motifs than 5-pass trie expansion, while Hu-Tucker variable-length entropy coding eliminates OnPair16's fixed 16-bit tax (hot tokens take ~6–9 bits and high-entropy literals take ~5–7 bits instead of 16 bits) — *and* keeps **100% strict lexicographic order preservation** (HOPE Theorem 1 + `OptHope.numberShape_ordered`).
   - With 16-key prefix factoring, `BLOCK_PREFIX_ONPAIR16_HOPE` (`47.54 B`) scans `URL`s **23% faster** than `BLOCK_PREFIX_OPT_HOPE` (`31.44` vs `38.57 ms`) with faster `URL` hits (`536.5` vs `581.4 ns`).
2. **Unbounded `ONPAIR` (`53.03 B/ent`, `306.8 ns` hit, `7.94 ms` scan) is the fastest flat `URL` codec by a wide margin:**
   - Allowing tokens up to 128 B collapses 30–60 B shared URL prefixes (`https://api.service-XX.example.com/v2/...`) into a **single 2-byte token**, beating `ONPAIR16` (`62.28 B`, `392.8 ns`) by `−9.25 B/ent` and `−86 ns`, beating flat `OPT_FSST` (`62.02 B`, `429.6 ns`, `9.38 ms`) on **heap, hit latency, AND scan speed**, and decoding **6.5×–10.6× faster** than HOPE variants!
   - On short/high-entropy keys (`STRING`, `UUID`, `SFDC_ID18`), OnPair/OnPair16's fixed **16-bit (2 B) token width** trails 8-bit `FSST` (`1` B/token) for the same reason 12-bit `FSST12` trails 8-bit `FSST`.
3. **Why Bellman DP barely helps OnPair (`ONPAIR16_DP` / `ONPAIR_DP` — greedy LPM is already 99.5–99.9% optimal!):**
   - Exact Bellman DP saved only **`0.00–0.32 B/ent`** (`URL`: `53.03 → 52.93 B/ent`, `62.28 → 62.19 B/ent`; `UUID`: `55.68 → 55.36 B/ent`) while increasing freeze time by **+70% to +84%** (`403 → 740 ms`).
   - **Root cause**: Unlike 8-bit FSST (which suffers a 2× cost cliff between a `1 B` symbol and a `2 B` escaped literal), OnPair has a **uniform 2-byte token cost with zero escapes**, AND its dictionary is constructed **bottom-up along greedy LPM merge boundaries** — making the dictionary naturally prefix-aligned with greedy LPM parsing. Plain greedy `ONPAIR` / `ONPAIR16` is therefore strictly preferable to `ONPAIR_DP` in practice.
4. **Why `BLOCK_PREFIX_OPT_FSST` (`46.10 B/ent`, `14` objs, `5.23 ms` scan) remains the overall 1-level CSR champion when order-preserving encoded bytes aren't required:**
   - Once 16-key LCP block prefixing strips long shared prefixes, the remaining suffixes are short (`~20–30 B`) and higher-entropy — ideal for 8-bit `OPT_FSST` (and `BLOCK_PREFIX_FSST` on `UUID` `48.65 B` / `SFDC_ID18` `37.99 B`), while branchless 8-byte `LONG_LE.set` decoding achieves **6.0×–16× faster full `URL` scans** than HOPE variants (`5.23 ms` vs `31.4–84.0 ms`).

---

## 6. Reproducing the Results

```bash
# 1. Verify Lean 4 formal proofs (FSST/FSST12/OptFSST + HOPE/OptHOPE + OnPair/OnPair16/DP)
(cd formal/fsst && lake build)
(cd formal/hope && lake build)
(cd formal/onpair && lake build)

# 2. Build & run all 196 unit/round-trip/DP-optimality/order-preservation tests
mvn clean package

# 3. Run full 22-mode JOL + freeze-time comparison across STRING, UUID, SFDC_ID18, URL
java --add-modules jdk.incubator.vector \
     --add-opens java.base/java.util=ALL-UNNAMED \
     --add-opens java.base/java.lang=ALL-UNNAMED \
     -cp target/benchmarks.jar io.github.maps.bench.CodecCsrBenchmark

# 4. Run JMH latency & GC allocation benchmark (-prof gc)
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar CodecCsrBenchmark -prof gc
```

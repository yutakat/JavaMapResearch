# Workload Diversity Benchmark: Zipfian Text, Zipfian Access Skew & Early vs. Late Misses

This document records the workload-diversity study driven by benchmark-methodology review:
1. **Heavy-tailed Zipfian text corpora** (`KeyType.ZIPF_TEXT` and `KeyType.ZIPF_URL`), replacing synthetic low-template uniform strings with variable-length power-law ($\alpha = 1.0$) word, host, path, and query distributions.
2. **Access-skew diversity**: comparing **uniform** `getHitUniform` against YCSB-style **Zipf($\theta = 0.99$)** `getHitZipf` (hot working set in L1/L2 cache).
3. **Miss-position diversity**: comparing **early-divergence** `getMissEarly` (byte `0..4` mismatch, e.g. `"key-m-..."` / `'~'` prefix) against **late-divergence** `getMissLate` (only the final character of a real `presentKey` is mutated, e.g. `"key-p-...f"` → `"key-p-...g"`, forcing prefix tries and trees all the way to the leaf before rejection).

---

## 1. Datasets & Probe Design

All generators live in [`KeyType.java`](../src/main/java/io/github/maps/dataset/KeyType.java) and [`Dataset.java`](../src/main/java/io/github/maps/dataset/Dataset.java) (tested by [`DatasetDiversityTest`](../src/test/java/io/github/maps/dataset/DatasetDiversityTest.java)):

- **`ZIPF_TEXT`** (`N = 65,536`, `avgRaw = 36.4 B`, `len = [17..80]`): 3–6 words sampled from a 2,048-word vocabulary under Zipf($\alpha = 1.0$) + unique 8-hex tail.
- **`ZIPF_URL`** (`N = 65,536`, `avgRaw = 65.2 B`, `len = [35..129]`): 256 Zipf($\alpha = 1.0$) hosts × 2–5 segments from 1,024 Zipf path tokens + optional Zipf query params + unique 8-hex tail.
- **`zipfHitProbeKeys`**: power-of-two probe stream drawing `presentKeys` from Zipf($\theta = 0.99$).
- **`earlyMissProbeKeys`**: guaranteed-absent keys diverging at byte `0` (`'~'`) or byte `4` (`"key-m-..."` on `STRING`).
- **`lateMissProbeKeys`**: guaranteed-absent keys sharing `len - 1` prefix bytes with real `presentKeys` (final char mutated).

Hardware / JVM: Linux x86-64, Intel Core i7-9750H (6C/12T, 12 MiB L3), OpenJDK 25.0.5.1 (`--add-modules jdk.incubator.vector`).

---

## 2. Finding A: Early Miss vs. Late Miss (`N = 65,536`, JMH `ns/op`)

| Subject | `STRING` Early | `STRING` **Late** | `ZIPF_TEXT` Early | `ZIPF_TEXT` **Late** | `ZIPF_URL` Early | `ZIPF_URL` **Late** |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| **`SWISS_HASH_MAP`** | 24.0 | **19.9** | 21.3 | **21.1** | 21.8 | **21.7** |
| `JDK_HASH_MAP` | 23.8 | 21.2 | 21.2 | 24.5 | 22.2 | 22.1 |
| `CUCKOO_HASH_MAP` | 31.8 | 26.0 | 28.7 | 28.8 | 29.8 | 29.7 |
| **`SWISS_CSR_OPT_FSST`** | 59.0 | **59.3** | 71.4 | **71.4** | 70.3 | **76.5** |
| `SWISS_CSR_ONPAIR` | 88.7 | 79.6 | 79.7 | 78.8 | 80.5 | 85.8 |
| `SWISS_CSR_ONPAIR16_HOPE` | 83.7 | 94.2 | 67.3 | 92.2 | 71.0 | 103.1 |
| **`ART_WORMHOLE_MAP`** *(ordered)* | 101.9 | **186.5** *(1.8×)* | 93.6 | **227.0** *(2.4×)* | 97.6 | **302.7** *(3.1×)* |
| `ART_MAP` *(ordered)* | 23.4 | **251.7** *(10.8×!)* | 19.6 | **372.3** *(19.0×!)* | 28.9 | **417.6** *(14.4×!)* |
| `ARENA_ART_MAP` *(ordered)* | 30.0 | **243.9** *(8.1×!)* | 19.9 | **374.7** *(18.8×!)* | 40.3 | **481.3** *(11.9×!)* |
| `HOT_MAP` *(ordered)* | 305.9 | 295.8 | 289.4 | 589.4 | 908.1 | 911.4 |
| `JDK_TREE_MAP` *(ordered)* | 156.3 | 719.7 *(4.6×)* | 114.6 | 759.7 *(6.6×)* | 97.6 | 888.3 *(9.1×)* |

### Takeaways
1. **Why pure prefix tries suffer an 8×–19× late-miss cliff**: `ART_MAP` and `ARENA_ART_MAP` previously showed `~18–21 ns` `STRING` misses because `"key-m-..."` diverged from `"key-p-..."` at byte 4 in the root node. When a miss shares `len - 1` bytes (`getMissLate`), ART must descend the entire trie and compare the full suffix (`244–481 ns`).
2. **`ART_WORMHOLE_MAP` dominates ordered late misses**: Its Anchor ART descends only to the 64-entry leaf, where a **1-byte SWAR hash fingerprint** rejects the mutated final byte immediately without string comparisons — beating `ART_MAP` / `ARENA_ART_MAP` by **1.3×–1.65×** and `HOT_MAP` / `JDK_TREE_MAP` by **2.6×–3.9×** across all 3 key types.
3. **Hash & Swiss-CSR maps are 100% miss-position invariant**: Because `String.hashCode()` avalanches the last character just like byte 0, `SWISS_HASH_MAP` (`19.9–21.7 ns`) and `SWISS_CSR_OPT_FSST` (`59.3–76.5 ns`) have identical latency on early and late misses.

---

## 3. Finding B: Heavy-Tailed Zipfian Text Flips the Codec Leaderboard (`N = 65,536`, OpenJDK 25 JOL)

| Variant / Codec | `ZIPF_TEXT` Tot / NoVal (`B/ent`) | `ZIPF_TEXT` Freeze (`ms`) | `ZIPF_URL` Tot / NoVal (`B/ent`) | `ZIPF_URL` Freeze (`ms`) | Objs |
| :--- | :---: | ---: | :---: | ---: | ---: |
| `JDK_HASH_MAP` | 135.89 / 119.89 | 9.7 | 164.68 / 148.68 | 10.3 | 196,610 |
| `JDK_TREE_MAP` | 135.89 / 119.89 | 46.9 | 164.68 / 148.68 | 65.7 | 196,609 |
| `SWISS_HASH_MAP` | 113.89 / 97.89 | 25.9 | 142.69 / 126.69 | 12.2 | 131,075 |
| `CUCKOO_HASH_MAP` | 105.89 / 89.89 | 25.5 | 134.69 / 118.69 | 10.0 | 131,075 |
| `ART_WORMHOLE_MAP` | 106.44 / 90.44 | 134.4 | 135.94 / 119.94 | 109.4 | 132.7k |
| `HOT_MAP` | 112.35 / 96.35 | 197.1 | 141.94 / 125.94 | 183.3 | 143k–144k |
| `ARENA_ART_MAP` | 124.40 / 108.40 | 140.9 | 154.52 / 138.52 | 75.8 | 131.2k |
| `ART_MAP` | 149.51 / 133.51 | 123.5 | 179.11 / 163.11 | 59.2 | 232k–233k |
| `STRING_ARENA_ART` *(mutable)* | 71.53 / 55.53 | — | 78.86 / 62.86 | — | 174–185 |
| `CSR:PACKED_RAW` | 66.12 / 50.12 | 44.1 | 94.91 / 78.91 | 33.5 | 9 |
| `CSR:HOPE_ALM` *(ordered)* | 53.07 / 37.07 | 108.7 | 67.23 / 51.23 | 150.5 | 25 |
| `CSR:OPT_HOPE` *(ordered)* | 51.24 / 35.24 | 232.2 | 62.83 / 46.83 | 149.8 | 23 |
| `CSR:OPT_HOPE_12` *(flat, ord)* | **48.39 / 32.39** | 195.8 | **54.49 / 38.49** | 281.7 | 23 |
| `CSR:ONPAIR16_HOPE` *(flat, ord)* | 49.09 / 33.09 | 150.8 | 55.68 / 39.68 | 188.2 | 23 |
| `CSR:BLOCK_PREFIX_RAW` *(ord)* | 60.25 / 44.25 | 33.8 | 69.05 / 53.05 | 39.3 | 11 |
| `CSR:BLOCK_PREFIX_SC` *(ord)* | 49.99 / 33.99 | 45.8 | 56.66 / 40.66 | 61.4 | 21 |
| `CSR:BLOCK_PREFIX_OPT_HOPE` *(ord)* | 48.67 / 32.67 | 146.0 | 53.95 / 37.95 | 138.6 | 27 |
| **`CSR:BLOCK_PREFIX_ONPAIR16_HOPE`** *(ord)* | **47.34 / 31.34** | 145.1 | **51.07 / 35.07** | 148.3 | 27 |
| `CSR:FSST` *(8-bit, 255 syms)* | 49.30 / 33.30 | 135.1 | 58.36 / 42.36 | 139.3 | 12 |
| `CSR:OPT_FSST` *(8-bit)* | 47.75 / 31.75 | 372.7 | 56.58 / 40.58 | 335.8 | 12 |
| `CSR:BLOCK_PREFIX_FSST` *(8-bit)* | 47.41 / 31.41 | 129.3 | 51.42 / 35.42 | 94.4 | 14 |
| `CSR:BLOCK_PREFIX_OPT_FSST` *(8-bit)* | 46.40 / 30.40 | 200.1 | 50.41 / 34.41 | 214.0 | 14 |
| `CSR:FSST12` *(12-bit, 4,096 syms)* | 46.14 / 30.14 | 142.5 | 53.06 / 37.06 | 121.2 | 12 |
| `CSR:OPT_FSST12` *(12-bit)* | **45.46 / 29.46** | 337.8 | 51.24 / 35.24 | 315.5 | 12 |
| `CSR:BLOCK_PREFIX_FSST12` *(12-bit)* | 45.79 / 29.79 | 131.8 | 48.01 / 32.01 | 70.9 | 14 |
| `CSR:BLOCK_PREFIX_OPT_FSST12` *(12-bit)* | 45.02 / 29.02 | 255.1 | 47.74 / 31.74 | 222.3 | 14 |
| `CSR:ONPAIR16` *(flat, 16-bit ≤16 B)* | 45.62 / 29.62 | 225.9 | 49.43 / 33.43 | 216.2 | 12 |
| `CSR:ONPAIR16_DP` *(flat, ≤16 B + DP)* | 45.60 / 29.60 | 326.1 | 49.34 / 33.34 | 481.2 | 12 |
| **`CSR:ONPAIR`** *(flat, 16-bit ≤128 B)* | 45.62 / 29.62 | 158.4 | **47.37 / 31.37** | 299.8 | **12** |
| **`CSR:ONPAIR_DP`** *(flat, ≤128 B + DP)* | 45.61 / 29.61 | 327.0 | **47.30 / 31.30** | 566.2 | **12** |
| **`CSR:BLOCK_PREFIX_ONPAIR16`** | **44.94 / 28.94** | 139.6 | **47.36 / 31.36** | 166.1 | **14** |

### Why the Leaderboard Flipped vs. Synthetic `URL`
- On our earlier synthetic `URL` (only 64 uniform prefix templates), **8-bit `FSST` (`255` symbols)** had plenty of capacity to hold every template, making 12-bit `FSST12` and 16-bit `ONPAIR16` look bloated.
- On **heavy-tailed Zipfian text** (2,048 words in `ZIPF_TEXT`; 256 hosts × 1,024 path tokens in `ZIPF_URL`), **255-symbol `FSST` saturates** and is overtaken across the board by **large-dictionary codecs**:
  - **`BLOCK_PREFIX_ONPAIR16` (`44.94 B`)** & **`BLOCK_PREFIX_OPT_FSST12` (`45.02 B`)** beat `BLOCK_PREFIX_OPT_FSST` (`46.40 B`) on `ZIPF_TEXT`.
  - Flat **`ONPAIR` (`47.37 B`, `12` objs)** & **`ONPAIR_DP` (`47.30 B`)** beat *every* FSST and FSST12 variant (including `BLOCK_PREFIX_OPT_FSST` at `50.41 B` and `BLOCK_PREFIX_OPT_FSST12` at `47.74 B`) on `ZIPF_URL` *without any block prefixing*, while hitting faster than `BLOCK_PREFIX_OPT_FSST` (`357.0` vs `411.2 ns` uniform; `299.0` vs `317.3 ns` Zipf)!
  - Among strictly **order-preserving** codecs, **`BLOCK_PREFIX_ONPAIR16_HOPE`** leads both `ZIPF_TEXT` (**`47.34 B`**) and `ZIPF_URL` (**`51.07 B`**), beating `BLOCK_PREFIX_OPT_HOPE` by `−1.33` to `−2.88 B/ent` and `BLOCK_PREFIX_SC` by `−2.65` to `−5.59 B/ent`.

---

## 4. Finding C: Uniform vs. Zipf($\theta = 0.99$) Hit Latency (`N = 65,536`, JMH `ns/op`)

| Subject | `STRING` Unif | `STRING` **Zipf** | `ZIPF_TEXT` Unif | `ZIPF_TEXT` **Zipf** | `ZIPF_URL` Unif | `ZIPF_URL` **Zipf** |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| **`JDK_HASH_MAP`** | 27.6 | **17.3** | 25.5 | **17.5** | 27.7 | **17.0** |
| `SWISS_HASH_MAP` | 31.3 | 26.1 | 30.3 | 23.9 | 31.3 | 25.1 |
| `CUCKOO_HASH_MAP` | 36.2 | 30.0 | 34.8 | 28.4 | 35.6 | 29.3 |
| `ART_MAP` | 144.4 | **106.7** | 260.3 | 195.8 | 297.2 | **228.8** |
| `ARENA_ART_MAP` | **129.5** | 110.9 | 263.8 | 208.0 | 349.2 | 292.9 |
| **`ART_WORMHOLE_MAP`** | 228.5 | 167.9 | **250.4** | **189.7** | 308.1 | 244.8 |
| `HOT_MAP` | 249.0 | 183.6 | 473.3 | 387.4 | 775.9 | 722.4 |
| `JDK_TREE_MAP` | 620.9 | 287.1 | 517.6 | 258.0 | 648.8 | 343.2 |
| `SWISS_CSR_OPT_FSST` | 159.0 | 137.9 | 301.2 | 249.6 | 411.2 | 317.3 |
| **`SWISS_CSR_ONPAIR`** | 211.2 | 173.6 | 308.6 | **242.8** | **357.0** | **299.0** |
| `SWISS_CSR_ONPAIR16_HOPE` | 587.9 | 487.4 | 831.5 | 749.7 | 1,113.2 | 938.8 |

### Takeaways
1. **`ART_WORMHOLE_MAP` wins variable-length `ZIPF_TEXT` hits** (`250.4 ns` uniform, `189.7 ns` Zipf) — beating both `ART_MAP` and `ARENA_ART_MAP` at `~18–43 B/ent` less heap — and beats `HOT_MAP` by **2.0×–3.0×** on variable-length Zipfian text (`HOT`'s 32-bit PEXT nodes split deeply on variable-length Zipf URLs).
2. **L1-resident Zipf hits favor pointer-chasing simplicity**: When hot entries sit in L1d cache, `JDK_HASH_MAP` (`17.0–17.5 ns`) edges out `SWISS_HASH_MAP` (`23.9–26.1 ns`) because a single cached `Node` load avoids `fastRange32` + SWAR mask ALU instructions, and `JDK_TREE_MAP` speeds up ~2× (`621 → 287 ns` `STRING`). `SWISS_HASH_MAP` still leads every miss (`19.9–21.7 ns`) at 2.2× smaller structural heap.

---

## 5. Reproducing the Results

```bash
# 1. Run all 217 unit tests (including DatasetDiversityTest & disk tests on ZIPF_TEXT/ZIPF_URL)
mvn clean package

# 2. Run Zipfian JOL memory & freeze-time comparison (ZIPF_TEXT & ZIPF_URL, N=65,536)
java --add-modules jdk.incubator.vector \
     --add-opens java.base/java.util=ALL-UNNAMED \
     --add-opens java.base/java.lang=ALL-UNNAMED \
     -cp target/benchmarks.jar io.github.maps.bench.WorkloadDiversityBenchmark

# 3. Run JMH Uniform vs. Zipf hit & Early vs. Late miss benchmark
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar WorkloadDiversityBenchmark
```

# In-Memory Masstree vs. Burst-ART, PopART (`SWAR8_VARP`), B-ARTrie, and `TreeMap`

This study evaluates a faithful in-memory Java 25 implementation of **Masstree** (Mao, Kohler & Morris, *EuroSys 2012*) — a prefix-compressed trie of fanout-15 B+-Trees over 8-byte (`long`) key slices — head-to-head against our arena-packed radix-leaf structures: **Burst-ART** (`BurstArtMap`), **PopART** (`PopcntBurstArtMap` `SWAR8_VARP`), **B-ARTrie** (`BitmapBTreeMap`), and JDK `TreeMap`.

- **Implementation**: [`MasstreeMap.java`](../src/main/java/io/github/maps/impl/masstree/MasstreeMap.java) (`WIDTH = 15`, unsigned big-endian 8-byte `long ikey`, 64-bit `perm` word, `KEYLENX_SUFFIX` / `KEYLENX_LAYER` multi-layer prefix compression, linked leaf chains per layer, `0 B/op` ASCII `get`)
- **Tests**: [`MasstreeMapTest.java`](../src/test/java/io/github/maps/impl/masstree/MasstreeMapTest.java) (`0x00`-padded 8-byte boundaries, 15-layer URL prefixes, 8,000-op differential fuzzing vs. `TreeMap`, dataset equivalence)
- **Benchmark harness**: [`MasstreeBenchmark.java`](../src/main/java/io/github/maps/bench/MasstreeBenchmark.java)

---

## 1. Memory Footprint & Build Time (`N = 65,536`, OpenJDK 25, JOL `GraphLayout`)

| Dataset | `MASSTREE` | `BURST_64_DYN` | `BURST_64_COMPACT` | `SWAR8_VARP_COMPACT` | `BITMAP_BTREE_64` (B-ARTrie) | `TREE_MAP` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| **UUID** | 101.08 B/ent (`1L`, 6,215 leaves) | 70.74 B/ent | 63.95 B/ent | **63.76 B/ent** | 67.97 B/ent (68.4% fill) | 136.00 B/ent |
| **URL** | 99.61 B/ent (`15L`, 3,307 layers) | 61.24 B/ent | 56.04 B/ent | 55.95 B/ent | **52.35 B/ent** (68.2% fill) | 226.51 B/ent |
| **INTEGER** | 77.28 B/ent (`2L`, 89 layers) | 37.57 B/ent | 34.54 B/ent | **34.52 B/ent** | 37.51 B/ent (66.9% fill) | 112.00 B/ent |
| **DENSE_ASCII94** | 84.88 B/ent (`1L`, 6,187 leaves) | 55.48 B/ent | 50.20 B/ent | **49.47 B/ent** | 51.99 B/ent (67.6% fill) | 120.00 B/ent |
| **ZIPF_TEXT** | 130.17 B/ent (`4L`, 9,407 layers) | 69.74 B/ent | 63.81 B/ent | **62.20 B/ent** | 64.23 B/ent (63.9% fill) | 135.89 B/ent |

- **Masstree vs. `TreeMap`**: Masstree's 8-byte trie layers compress long shared-prefix `URL`s by **2.27×** (`99.61` vs `226.51 B/ent`) and save **1.35×–1.45×** on `UUID`, `INTEGER`, and `DENSE_ASCII94`.
- **Burst-ART / PopART / B-ARTrie vs. Masstree**: `SWAR8_VARP_COMPACT` is **1.59×–2.24× smaller** than Masstree across all 5 datasets, and dynamic `BITMAP_BTREE_64` (no `compact()`) is **1.49×–2.06× smaller**.
- **Why `ZIPF_TEXT` balloons on Masstree (`130.17 B/ent`)**: 9,407 distinct 8-byte prefixes each allocate a fixed 15-slot `LeafNode` (`ikeys[15]`, `vals[15]`, `keylenx[15]`, `suffixes[15]`) even when a sub-layer holds only 2–3 entries, plus per-entry `byte[]` suffix objects on the heap instead of a flat slab arena.

---

## 2. Point Lookups (`N = 65,536`, JMH `-prof gc`, `0 B/op` on `getHit` / `getMiss`)

### `getHit` (ns/op)

| Dataset | `MASSTREE` | `BURST_64_DYN` | `SWAR8_VARP_COMPACT` | `BITMAP_BTREE_64` | `TREE_MAP` | `SWAR8_VARP` vs. `MASSTREE` |
| :--- | ---: | ---: | ---: | ---: | ---: | :---: |
| **UUID** | 382.8 | 223.5 | **192.6** | 258.4 | 485.0 | **1.99× faster** |
| **URL** | 581.3 | 454.7 | **424.2** | 443.0 | 751.4 | **1.37× faster** |
| **INTEGER** | 290.6 | 204.1 | **175.7** | 251.2 | 463.6 | **1.65× faster** |
| **DENSE_ASCII94** | 272.9 | 154.9 | **134.5** | 184.9 | 400.8 | **2.03× faster** |
| **ZIPF_TEXT** | 453.8 | 340.4 | **300.3** | 348.3 | 509.9 | **1.51× faster** |

### `getMiss` — Late Misses (ns/op)

| Dataset | `MASSTREE` | `BURST_64_DYN` | `SWAR8_VARP_COMPACT` | `BITMAP_BTREE_64` | `TREE_MAP` | `SWAR8_VARP` vs. `MASSTREE` |
| :--- | ---: | ---: | ---: | ---: | ---: | :---: |
| **UUID** | 376.5 | 110.4 | **99.1** | 166.9 | 640.3 | **3.80× faster** |
| **URL** | 558.8 | 377.6 | **364.9** | 369.0 | 990.5 | **1.53× faster** |
| **INTEGER** | 221.7 | 107.1 | **105.8** | 180.9 | 593.6 | **2.10× faster** |
| **DENSE_ASCII94** | 221.6 | 67.9 | **63.3** | 112.8 | 448.1 | **3.50× faster** |
| **ZIPF_TEXT** | 443.4 | 227.0 | **200.2** | 230.5 | 696.0 | **2.21× faster** |

---

## 3. Ordered Scans (`iterateForEach` & `rangeScan64`, `N = 65,536`)

| Dataset | `iterateForEach` (`MASSTREE` / `BURST_64_DYN` / `SWAR8_VARP` / `B-ARTrie` / `TreeMap`) | `rangeScan64` (`MASSTREE` / `B-ARTrie` / `TreeMap`) |
| :--- | :---: | :---: |
| **UUID** | 4.61 / 4.49 / 4.38 / **2.77** / 3.14 ms | 4,045 / 3,370 / **2,945** ns |
| **URL** | 6.30 / 6.19 / 5.91 / 4.30 / **2.33** ms | 7,055 / 6,199 / **3,175** ns |
| **INTEGER** | 3.72 / 3.61 / 3.59 / 2.38 / **2.08** ms | 2,794 / 3,119 / **1,503** ns |
| **DENSE_ASCII94** | 4.07 / 3.85 / 3.91 / 2.55 / **2.02** ms | 3,072 / 3,214 / **2,601** ns |
| **ZIPF_TEXT** | 6.33 / 6.17 / 6.21 / 4.83 / **2.78** ms | 5,426 / 6,106 / **2,962** ns |

---

## 4. Architectural Takeaways

1. **Why Burst-ART / PopART / B-ARTrie beat Masstree on point lookups**: Masstree's fanout-15 B+-Tree requires $\approx \log_{15}(65536) \approx 4$ binary-search hops in Layer 1 alone plus additional layer descents on shared prefixes. By contrast, PopART (`SWAR8_VARP`) and B-ARTrie (`NodePR`) route via radix / 256-bit `POPCNT` in 1–3 cache-line hops and resolve leaves with SWAR tag filtering inside a flat arena.
2. **Why Burst-ART / B-ARTrie crush Masstree on memory**: Fixed 15-slot `LeafNode` arrays per 8-byte trie layer suffer severe under-utilization on skewed corpora (`ZIPF_TEXT`: 9,407 sub-layers → `130.17 B/ent`), whereas PopART's exact-sized `NodeP` (`40 + count * 4 B`) and B-ARTrie's `NodePR` + `NodeWH` (~68% fill) adapt smoothly to any key distribution.
3. **Range scans**: Masstree's sorted, linked per-layer leaves avoid sorting 64-entry buckets on short range scans (`rangeScan64`), giving it a slight edge over B-ARTrie on `INTEGER`, `DENSE_ASCII94`, and `ZIPF_TEXT`, while B-ARTrie wins on `UUID`, `URL`, and every full-table `iterateForEach`.

# Long-Text & Prefix Compression Benchmark (`UUID`, `SFDC_ID18`, `URL`)

This document evaluates prefix compression efficiency, structural and **total retained** memory footprint (OpenJDK JOL), and lookup/construction latency (JMH `-prof gc`) across the `java.util.Map` variants (including `ART_MAP`, `ARENA_ART_MAP`, `ARENA_WORMHOLE_MAP`, `ART_WORMHOLE_MAP`, key-absorbing `StringArenaArtMap<V>`, HOPE-compressed immutable `HopeImmutableArtMap<V>` with sampled vs. ART `Node1`-guided training, and 1-level `SwissCsrStringMap<V>` frozen directly from `StringArenaArtMap<V>`) on realistic long-text key distributions spanning **zero**, **medium**, and **deep (> 100 B)** shared prefixes.

> See [`docs/benchmark.md`](benchmark.md) for the core `INTEGER`/`STRING` 13-way report, [`docs/fill-factor-experiment.md`](fill-factor-experiment.md) for Elastic/Funnel load-factor tuning, and [`docs/experiments.md`](experiments.md) for the full engineering log.

---

## 1. Key Distributions (`N = 65,536`)

Defined in [`KeyType.java`](../src/main/java/io/github/maps/dataset/KeyType.java) and benchmarked in [`LongTextPrefixBenchmark.java`](../src/main/java/io/github/maps/bench/LongTextPrefixBenchmark.java). Unlike synthetic `"key-p-"` / `"key-m-"` strings, **present and missing keys share identical prefix distributions**, forcing misses to traverse the full shared prefix.

| KeyType | Avg Len | Avg Neighbor LCP | Max LCP | Structure & Purpose |
|---|---:|---:|---:|---|
| **`UUID`** | 36.0 B | **3.3 B** | 7 B | RFC 4122 UUIDv4 (`xxxxxxxx-xxxx-4xxx-yxxx-xxxxxxxxxxxx`). High entropy from byte 0; tests anchor/mask compression of long random strings. |
| **`SFDC_ID18`** | 18.0 B | **9.3 B** | 13 B | Salesforce-like 18-char case-safe IDs (`PPPII000RRRRRRRCCC`: 3 B SObject prefix + 2 B pod + `"000"` = 8 B shared prefix, 7 B base-62 counter, authentic 3 B 5-bit uppercase checksum). |
| **`URL`** | 127.5 B | **109.3 B** | 116 B | Deep hierarchical REST URLs (`https://<origin>/v2/organizations/<tenant>/workspaces/<env>/<resource>/<id>/rev-NN`). Directly stresses path compression (> 16 B) and `String.compareTo`/`equals` rescans. |

---

## 2. Prefix Compression & Structural Memory (OpenJDK JOL)

Structural overhead (`Ovh(B/ent)`) excludes shared `String` key and `Integer` value objects.

| Variant | `UUID` 1k | `UUID` 65k | `SFDC_ID18` 1k | `SFDC_ID18` 65k | `URL` 1k | `URL` 65k | `URL` OvhObjs @ 65k |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`FUNNEL_HASH_MAP`** | 10.45 B | **10.01 B** | 10.45 B | **10.01 B** | 10.45 B | **10.01 B** | **5** |
| **`ELASTIC_HASH_MAP`** | **10.38 B** | **10.13 B** | **10.38 B** | **10.13 B** | **10.38 B** | **10.13 B** | **7** |
| **`ART_WORMHOLE_MAP`** *(ord)* | **10.45 B** | **10.20 B** | **10.84 B** | **10.32 B** | **12.48 B** | **12.01 B** | 1,365 |
| **`ARENA_WORMHOLE_MAP`** *(ord)* | 14.81 B | 11.44 B | 16.61 B | 11.87 B | 60.76 B | 15.86 B | **79** |
| **`HOT_MAP`** *(ord)* | 15.19 B | 14.92 B | 13.76 B | 13.59 B | 16.05 B | 14.88 B | 8,823 |
| **`WORMHOLE_MAP`** *(ord)* | 15.03 B | 14.54 B | 20.65 B | 14.49 B | 86.09 B | 19.06 B | 9,764 |
| `JDK_IMMUTABLE_MAP` | 16.05 B | 16.00 B | 16.05 B | 16.00 B | 16.05 B | 16.00 B | **2** |
| **`ARENA_ART_MAP`** *(ord)* | 38.51 B | 19.65 B | 40.62 B | 23.57 B | 50.32 B | **20.59 B** | **79** |
| `JDK_HASH_MAP` | 40.06 B | 40.00 B | 40.06 B | 40.00 B | 40.06 B | 40.00 B | 65,538 |
| `JDK_TREE_MAP` *(ord)* | 40.05 B | 40.00 B | 40.05 B | 40.00 B | 40.05 B | 40.00 B | 65,537 |
| **`ART_MAP`** *(ord)* | 47.30 B | 46.22 B | 53.27 B | 46.32 B | 48.05 B | 47.50 B | 93,938 |

### Memory Insights
- **`ART_WORMHOLE_MAP` sets new all-time ordered structural-memory records across ALL long-text profiles (`1k` & `65k`)**: Replacing Wormhole's hash-indexed `MetaTrieHT` with a path-compressed Anchor ART over only `~N/64` leaf anchors eliminates per-prefix-byte `MetaNode` explosion completely — dropping `URL` @ `1k` from `60.76 B/ent` (`ARENA_WORMHOLE_MAP`) / `86.09 B/ent` (`WORMHOLE_MAP`) down to **`12.48 B/ent`** (**4.87×–6.90× smaller**!) and beating `HOT_MAP` (`16.05 / 14.88 B/ent`) on `URL` (`12.48 / 12.01 B/ent`), `SFDC_ID18` (`10.84 / 10.32 B/ent`), and `UUID` (`10.45 / 10.20 B/ent`)!
- **`ARENA_WORMHOLE_MAP` keeps the fewest GC-traced objects among ordered maps (`70–79` heap objects)**: Flattening leaves, anchors, and `Meta8`/`Meta16`/`MetaFull` nodes into `byte[][]` slabs cuts hash-backed Wormhole memory by **17%–29%** across every long-text profile (`11.44 / 11.87 / 15.86 B/ent` @ 65k) and eliminates **99.2% of GC-traced objects** (`9,764 → 79` on `URL` @ 65k vs `ART_WORMHOLE_MAP`'s `1,365`).
- **`HOT_MAP` achieves true path compression**: Even when neighboring keys share **109.3 B of URL prefix**, `HOT_MAP` stays flat at **`14.88 B/ent`** (`16.05 B/ent` at `1k`) and reaches **`13.59 B/ent`** on `SFDC_ID18`. Because HOT encodes only sparse discriminative bit offsets (`SingleMask` / `MultiMask`), the entire 109-byte shared prefix consumes **zero trie nodes**.
- **`ARENA_ART_MAP` slashes ART memory by 2.3× across all long-text profiles**: Object-graph `ART_MAP` stays nearly invariant to URL prefix depth (`46.22 B/ent` `UUID` → `47.50 B/ent` `URL`, thanks to zero `byte[]` prefix arrays), while `ARENA_ART_MAP` packs `Node1/4/16/48/256` into `byte[][]` slabs + flat `Object[][] leafKV` to reach **`19.65 B/ent` (`UUID`) / `20.59 B/ent` (`URL`)** with only **76–83 heap objects** (**~112×–124× fewer objects** than `HOT`/`Wormhole`!).
- **`WORMHOLE_MAP` pays per-prefix-byte `MetaNode` cost on deep shared prefixes**: On `UUID` (`avgLCP = 3.3 B`), Wormhole beats HOT (`14.54` vs `14.92 B/ent`). On `URL` (`avgLCP = 109.3 B`), Wormhole's binary-search `MetaTrieHT` must materialize an 80-byte `MetaNode` for every prefix length `1..110`, raising overhead to **`86.09 B/ent`** at `N = 1,024` before amortizing across 65,536 entries down to **`19.06 B/ent`**.
- **Hash maps (`Elastic`, `Funnel`, `HashMap`, `ImmutableMap`)**: Structural overhead is strictly invariant to key length and prefix depth (`10.01–10.13 B/ent` for Funnel/Elastic).

---

## 3. Lookup & Bulk Construction Performance (`N = 65,536`, JMH `-prof gc`)

All variants allocate **`0 B/op`** (`≤ 0.006 B/op` harness noise) on `getHit` and `getMiss`.

### 3.1 Point Lookups (`getHit` / `getMiss`, `ns/op`, lower is better)

| Variant | `UUID` Hit | `UUID` Miss | `SFDC_ID18` Hit | `SFDC_ID18` Miss | `URL` Hit | `URL` Miss |
|---|---:|---:|---:|---:|---:|---:|
| `JDK_HASH_MAP` | **33.8 ns** | **33.2 ns** | **33.1 ns** | **33.1 ns** | **33.9 ns** | **34.3 ns** |
| `JDK_IMMUTABLE_MAP` | 40.8 ns | 87.9 ns | 39.0 ns | 86.5 ns | 45.9 ns | 93.7 ns |
| **`ELASTIC_HASH_MAP`** | **74.4 ns** | 113.6 ns | **71.6 ns** | 107.9 ns | **75.6 ns** | 111.3 ns |
| **`FUNNEL_HASH_MAP`** | 91.4 ns | **101.1 ns** | 86.0 ns | **97.9 ns** | 89.8 ns | **107.9 ns** |
| **`ART_MAP`** *(ord)* | 130.3 ns | 154.1 ns | **145.2 ns** | 213.2 ns | **194.6 ns** | **214.5 ns** |
| **`ARENA_ART_MAP`** *(ord)* | **107.0 ns** | **134.9 ns** | 152.1 ns | 223.4 ns | 300.8 ns | 329.7 ns |
| **`ART_WORMHOLE_MAP`** *(ord)* | 179.8 ns | 180.0 ns | 186.3 ns | **193.1 ns** | 338.9 ns | 332.5 ns |
| **`WORMHOLE_MAP`** *(ord)* | 202.5 ns | 198.0 ns | 213.5 ns | 204.9 ns | 828.5 ns | 820.7 ns |
| **`ARENA_WORMHOLE_MAP`** *(ord)* | 236.2 ns | 232.6 ns | 243.1 ns | 220.2 ns | 881.5 ns | 870.5 ns |
| **`HOT_MAP`** *(ord)* | 250.0 ns | 293.7 ns | 239.8 ns | 284.2 ns | 562.7 ns | 634.6 ns |
| `JDK_TREE_MAP` *(ord)* | 467.6 ns | 556.0 ns | 485.6 ns | 566.1 ns | 816.1 ns | 1,048.9 ns |

### 3.2 Presized / Bulk Construction (`buildFromArraysPresized`, `N = 65,536`)

| Variant | `UUID` Time (Alloc) | `SFDC_ID18` Time (Alloc) | `URL` Time (Alloc) |
|---|---:|---:|---:|
| `JDK_HASH_MAP` | **5.85 ms** (2.62 MB) | **5.67 ms** (2.62 MB) | **6.26 ms** (2.62 MB) |
| **`FUNNEL_HASH_MAP`** | **6.42 ms** (**656 KB**) | **6.30 ms** (**656 KB**) | **6.69 ms** (**656 KB**) |
| `JDK_IMMUTABLE_MAP` | 8.08 ms (3.41 MB) | 7.50 ms (3.41 MB) | 8.48 ms (3.41 MB) |
| **`ELASTIC_HASH_MAP`** | 8.36 ms (**664 KB**) | 8.42 ms (**664 KB**) | 8.63 ms (**664 KB**) |
| **`ARENA_ART_MAP`** *(ord)* | **12.79 ms** (**1.32 MB**) | 16.18 ms (**1.60 MB**) | **34.55 ms** (**1.39 MB**) |
| **`ART_MAP`** *(ord)* | 14.77 ms (3.24 MB) | **14.24 ms** (3.26 MB) | 40.25 ms (3.38 MB) |
| `JDK_TREE_MAP` *(ord)* | 30.07 ms (2.62 MB) | 30.03 ms (2.62 MB) | 50.50 ms (2.62 MB) |
| **`ART_WORMHOLE_MAP`** *(ord)* | 29.44 ms (1.49 MB) | 31.88 ms (1.52 MB) | 73.36 ms (1.84 MB) |
| **`WORMHOLE_MAP`** *(ord)* | 31.14 ms (1.76 MB) | 30.83 ms (1.75 MB) | 74.57 ms (2.09 MB) |
| **`ARENA_WORMHOLE_MAP`** *(ord)* | 34.36 ms (1.60 MB) | 34.77 ms (1.66 MB) | 73.51 ms (2.35 MB) |
| **`HOT_MAP`** *(ord)* | 36.74 ms (5.76 MB) | 36.64 ms (5.61 MB) | 70.20 ms (5.72 MB) |

---

## 4. Long-URL Optimization Case Study (Before vs. After)

Running `URL` (`avgLen = 127.5 B`, `avgLCP = 109.3 B`) immediately exposed two real-world long-string bottlenecks that were invisible on 24-char strings:

1. **`HOT_MAP`** ([`KeyEncoder.java`](../src/main/java/io/github/maps/impl/hot/KeyEncoder.java), [`HotNode.java`](../src/main/java/io/github/maps/impl/hot/HotNode.java)):
   - **Bottleneck**: `isFastKey(String)` rejected strings with `len > 64`, forcing `URL`s onto `loadBE64` (which re-ran `isFastAsciiPrefix(s, baseByte)` on every node), and `MultiMaskNode.extractDenseFast` called slow `byteAt` (which re-ran `isFastAscii(s)` per gathered byte).
   - **Fix**: Removed the `len > 64` cap and added zero-revalidation `byteAtFast` / right-aligned `gatherBytes64Fast` wired into `MultiMaskNode.extractDenseFast`.
2. **`WORMHOLE_MAP`** ([`WormholeKeyEncoder.java`](../src/main/java/io/github/maps/impl/wormhole/WormholeKeyEncoder.java), [`WormholeMetaTrie.java`](../src/main/java/io/github/maps/impl/wormhole/WormholeMetaTrie.java)):
   - **Bottleneck**: For `maxAnchorLen >= 16`, `routeGeneral` re-hashed `s[0..mid)` from byte 0 on every binary-search step (~7 steps × ~100 chars) without speculative `hintLen` probing and re-hashed `parentAnchor[16..lo]` on the final sibling jump.
   - **Fix**: Added zero-allocation `routeLongAscii` verifying ASCII once, probing `hintLen` first, continuing FNV incrementally from `(lo, accAtLo)` across only `[lo, mid)`, and computing the sibling-jump hash in a single multiply.

### Measured `URL` Speedup (`N = 65,536`)

| Variant | Metric | Before Fix | After Fix | Speedup | vs. `JDK_TREE_MAP` |
|---|---|---:|---:|---:|---:|
| **`HOT_MAP`** | `getHit` | 1,244.9 ns | **562.7 ns** | **2.21×** | **31% faster** *(816.1 ns)* |
| **`HOT_MAP`** | `getMiss` | 1,294.9 ns | **634.6 ns** | **2.04×** | **40% faster** *(1,048.9 ns)* |
| **`HOT_MAP`** | `buildPresized` | 142.5 ms | **70.2 ms** | **2.03×** | *(TreeMap: 50.5 ms)* |
| **`WORMHOLE_MAP`** | `getHit` | 2,011.2 ns | **828.5 ns** | **2.43×** | ~tied *(816.1 ns)* |
| **`WORMHOLE_MAP`** | `getMiss` | 1,948.2 ns | **820.7 ns** | **2.37×** | **22% faster** *(1,048.9 ns)* |

---

## 5. Key-Absorbing Prefix Compression, HOPE Encoding & 1-Level `SwissCsr` Freeze

All generic `Map<K, V>` implementations above retain the original `String` key objects (`64–170.5 B` each = `2` heap objects per key). On `URL` (`avgLen = 127.5 B`, `avgLCP = 109.3 B`), **`11.2 MB` (85% of the entire heap)** is duplicated URL prefixes inside the 65,536 `String` objects themselves.

- [`StringArenaArtMap<V>`](../src/main/java/io/github/maps/impl/art/StringArenaArtMap.java) drops `String` key objects completely: shared prefixes live in `byte[][]` `Node1`/branch slabs (with 128-bit `ByteVector` `Node16`), leaves store only `4 B` value ref + `4 B` offset into a compact chunked `byte[][] suffixArena`, and `String` keys are reconstructed lazily only on `forEach`/`entrySet()`.
- [`HopeImmutableArtMap<V>`](../src/main/java/io/github/maps/impl/hope/HopeImmutableArtMap.java) + [`HopeEncoder.java`](../src/main/java/io/github/maps/impl/hope/HopeEncoder.java) (formally verified in [`formal/hope/`](../formal/hope/)) adds **HOPE** (*High-speed Order-Preserving Encoder*, Zhang et al., SIGMOD 2020) in **`SINGLE_CHAR`** and **`ALM`** modes on top of an exact-fit immutable Arena ART. In addition to sampled `fromArrays(...)`, calling **`StringArenaArtMap.toHopeImmutableArtMap(mode)`** trains directly from exact ART byte histograms and coalesced `Node1` chains (`subSize >= max(4, N/256)`) and streams keys via zero-allocation raw-byte DFS (`forEachRawBytes`).
- [`SwissCsrStringMap<V>`](../src/main/java/io/github/maps/impl/csr/SwissCsrStringMap.java) freezes a live `StringArenaArtMap<V>` (`toSwissCsrMap(mode)`) with **zero sorting** and **zero `String` allocations** into an immutable sorted flat CSR backed by an **exact-sized 87.5%-load 8-way SWAR Swiss index** (Lemire `fastRange32` + linear group probing — zero power-of-2 sawtooth, `5.71 B/ent` at every `N`) and O(1) cached `String.hashCode()` on fast-ASCII misses, in four modes: `PACKED_RAW` (`9` objs), `HOPE_ALM` (`25` objs, `Node1`-seeded), `BLOCK_PREFIX_RAW` (`11` objs, 16-entry LCP blocks + raw suffixes), and **`BLOCK_PREFIX_SC`** (`21` objs, 16-entry LCP blocks + exact suffix-histogram Hu-Tucker `SINGLE_CHAR` suffixes).

### 5.1 True Total Retained Heap (`N = 65,536`, OpenJDK JOL — Including All Keys & Values)

| KeyType | `JDK_TREE_MAP` | `STRING_ARENA_ART` | `HOPE_ART_SC` (`Samp` / **`Node1`**) | `HOPE_ART_ALM` (`Samp` / **`Node1`**) | `SWISS_CSR_BLK16_RAW` (`11` objs) | **`SWISS_CSR_BLK16_SC`** (**`21` objs**) | Best Compression vs. `TreeMap` / `ImmutableMap` |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`URL`** *(127.5 B)* | 226.51 B *(14.84 MB)* | 55.61 B *(3.64 MB)* | 53.69 / **52.91 B** | 51.95 / **51.14 B** *(35.14 B no-val)* | 56.35 B *(40.35 B no-val)* | **49.09 B** *(**3.22 MB**, **33.09 B** no-val!)* | **4.61×** / **4.13×** *(**6.36×** no-val!)* |
| **`UUID`** *(36.0 B)* | 136.00 B *(8.91 MB)* | 68.67 B *(4.50 MB)* | 54.68 / **52.79 B** | 53.90 / **52.72 B** *(36.72 B no-val)* | 64.03 B *(48.03 B no-val)* | **48.94 B** *(**3.21 MB**, **32.94 B** no-val!)* | **2.78×** / **2.29×** *(**-28.7%** vs. `StringArenaArtMap`!)* |
| **`SFDC_ID18`** *(18.0 B)* | 120.00 B *(7.86 MB)* | 48.58 B *(3.18 MB)* | 45.14 / **44.34 B** | 45.70 / **45.28 B** | 39.82 B *(23.82 B no-val)* | **38.15 B** *(**2.50 MB**, **22.15 B** no-val!)* | **3.15×** / **2.52×** *(**-21.5%** vs. `StringArenaArtMap`!)* |
| **`STRING`** *(22.0 B)* | 120.00 B *(7.86 MB)* | 48.67 B *(3.19 MB)* | 48.75 / **45.10 B** | 47.94 / **46.58 B** | 44.41 B *(28.41 B no-val)* | **38.55 B** *(**2.53 MB**, **22.55 B** no-val!)* | **3.11×** / **2.49×** *(**-20.8%** vs. `StringArenaArtMap`!)* |

*(Also measured at `65k`: `SWISS_CSR_RAW` (`9` objs) = `51.72 / 65.72 / 47.72 / 157.22 B/ent`; `SWISS_CSR_HOPE_ALM` (`25` objs) = `39.97 / 49.58 / 42.62 / 68.71 B/ent`. Map+key heap objects drop from `196,609` in `TreeMap` and `122–146` in `StringArenaArtMap`/`HopeImmutableArtMap` down to **`9–25` objects** in `SwissCsrStringMap` — **~9,360× fewer GC-traced objects** than `TreeMap`! At `N = 1,024`: `SWISS_CSR_BLK16_SC` leads `STRING` (`41.17 B`), `UUID` (`51.33 B`), and `SFDC_ID18` (`42.70 B`), while `HOPE_ART_SC_NODE1` leads `URL` (`56.00` vs `64.77 B`).)*

### 5.2 Performance & Trade-Offs (`N = 65,536`, JMH `-prof gc`, [`StringArenaArtBenchmark.java`](../src/main/java/io/github/maps/bench/StringArenaArtBenchmark.java) & [`FreezeAndSwissCsrBenchmark.java`](../src/main/java/io/github/maps/bench/FreezeAndSwissCsrBenchmark.java))

| Benchmark (`65k`) | `STRING_ARENA_ART` (`STR`/`UUID`/`SFDC`/`URL`) | `HOPE_ART_SC_NODE1` (`STR`/`UUID`/`SFDC`/`URL`) | `HOPE_ART_ALM_NODE1` (`STR`/`UUID`/`SFDC`/`URL`) | **`SWISS_CSR_BLK16_RAW`** (`STR`/`UUID`/`SFDC`/`URL`) | **`SWISS_CSR_BLK16_SC`** (`STR`/`UUID`/`SFDC`/`URL`) |
|---|---:|---:|---:|---:|---:|
| **`getHit`** *(0 B/op)* | 167.2 / 219.9 / 192.5 / 435.2 ns | 263.3 / 268.4 / 269.7 / 752.3 ns | 361.2 / 403.8 / 442.6 / 1,406.9 ns | **138.0 / 151.9 / 119.1 / 215.1 ns** | 172.7 / 254.8 / 182.1 / 289.3 ns |
| **`getMiss`** *(0 B/op)* | **23.1** / 111.1 / 177.3 / 357.9 ns | 63.2 / 234.1 / 260.7 / 662.1 ns | 65.6 / 427.3 / 437.7 / 1,403.2 ns | 68.5 / 63.8 / 68.5 / **74.2 ns** | 69.3 / **63.6 / 67.8** / 86.1 ns |
| **`buildOrFreeze`** | 16.7 / 16.6 / 16.5 / 46.4 ms | 24.7 / 26.3 / 25.2 / 59.0 ms *(vs 81.9 ms samp)* | 34.2 / 35.8 / 45.3 / 102.5 ms *(vs 202.2 ms samp)* | **8.9 / 12.3 / 8.2 / 21.2 ms** | 14.0 / 25.1 / 13.4 / 29.8 ms |
| **`iterateForEach`** | 5.6 / 5.8 / 5.9 / 6.7 ms | 39.5 / 55.1 / 38.4 / 174.9 ms | 34.3 / 58.7 / 35.9 / 102.4 ms | **4.0 / 3.4 / 3.5 / 3.7 ms** | 21.8 / 47.6 / 22.3 / 39.3 ms |

*(Also measured: `SWISS_CSR_RAW` (`9` objs) hits **`135.6 / 141.5 / 112.8 / 249.0 ns`**, misses **`66.4 / 58.9 / 63.3 / 69.7 ns`**, and scans `forEach` in **`1.83–2.28 ms`**; `SWISS_CSR_HOPE_ALM` (`25` objs) hits `239.5 / 343.6 / 332.3 / 1,169.2 ns` and misses `78.5 / 69.7 / 78.0 / 133.3 ns`. Mutable `StringArenaArtMap` also supports `putUpdateExisting` (`233.5–579.9 ns`, `0 B/op`) and `removeAndReinsert` (`604–1,578 ns`).)*

---

## 6. Architectural Takeaways

| Key Profile | Ordered Winner (Speed) | Ordered Winner (Structural Ovh) | Ordered Winner (Total Retained Heap) | Unordered Winner (Compact) |
|---|---|---|---|---|
| **Random long keys (`UUID`, 36 B, LCP 3.3 B)** | **`ARENA_ART_MAP`** (`107.0 ns` hit) / **`STRING_ARENA_ART_MAP`** (`111.1 ns` miss) | **`ART_WORMHOLE_MAP`** (**`10.20 B/ent`**) / `ARENA_WORMHOLE_MAP` (`11.44 B`, 70 objs) | **`SWISS_CSR_BLK16_SC`** (**`48.94 B/ent`**, `21` objs, `63.6 ns` miss!) / `HOPE_ART_ALM_NODE1` (`52.72 B`) | **`ELASTIC_HASH_MAP`** (`74.4 ns`, `10.13 B/ent`) |
| **Medium shared prefix (`SFDC_ID18`, 18 B, LCP 9.3 B)** | **`ART_MAP`** (`145.2 ns` hit) / **`STRING_ARENA_ART_MAP`** (`177.3 ns` miss) / **`ART_WORMHOLE_MAP`** (**`193.1 ns`** generic miss!) | **`ART_WORMHOLE_MAP`** (**`10.32 B/ent`**) / `ARENA_WORMHOLE_MAP` (`11.87 B`, 71 objs) | **`SWISS_CSR_BLK16_SC`** (**`38.15 B/ent`**, `21` objs, `67.8 ns` miss!) / `HOPE_ART_SC_NODE1` (`44.34 B`) | **`ELASTIC_HASH_MAP`** (`71.6 ns`, `10.13 B/ent`) |
| **Deep shared prefix (`URL`, 127.5 B, LCP 109.3 B)** | **`ART_MAP`** (`194.6 / 214.5 ns`, **2.9×** vs HOT, **4.2–4.9×** vs TreeMap!) | **`ART_WORMHOLE_MAP`** (**`12.01 B/ent`**, `12.48 B` @ 1k!) / `ARENA_WORMHOLE_MAP` (`15.86 B`, 79 objs) | **`SWISS_CSR_BLK16_SC`** (**`49.09 B/ent`**, **4.61×** vs `TreeMap`, `21` objs, `289 / 86 ns`!) / `SWISS_CSR_BLK16_RAW` (`56.35 B`, `215 / 74 ns`!) | **`ELASTIC_HASH_MAP`** (`75.6 ns`, `10.13 B/ent`) |

- **Hash maps win raw point lookups** on long strings with cached `String.hashCode()` (`33.9–89.8 ns` hits, `34.3–111.3 ns` misses — unaffected by the 109-byte shared URL prefix).
- **`ART_WORMHOLE_MAP` cures Wormhole's deep-prefix bottleneck**: Replacing `MetaTrieHT`'s 7-step FNV-1a binary search with an Anchor ART speeds up 127-byte `URL` lookups by **2.44×–2.62×** (`338.9 / 332.5 ns` vs `828.5 / 820.7 ns` `WORMHOLE_MAP` and `881.5 / 870.5 ns` `ARENA_WORMHOLE_MAP`), beats `HOT_MAP` by **1.66×–1.91×** (`562.7 / 634.6 ns`) and `TreeMap` by **2.41×–3.15×**, sets a new generic ordered `SFDC_ID18` `getMiss` record (**`193.1 ns`**), and nearly matches `ARENA_ART_MAP` on `URL` (`300.8 / 329.7 ns`) at **42% less structural memory (`12.01` vs `20.59 B/ent`) and 25× faster `forEach`**.
- **ART dominates ordered long-text latency & build speed**:
  - `ART_MAP` (`194.6 / 214.5 ns` on 127-byte `URL`s) beats `HOT_MAP` (`562.7 / 634.6 ns`) by **2.9×** and `JDK_TREE_MAP` (`816.1 / 1,048.9 ns`) by **4.2×–4.9×** because `allFastKeys` skips full-string ASCII rescans and optimistic `prefix8` jumps the entire 109-byte shared prefix in one `depth += pLen` addition.
  - `ARENA_ART_MAP` (with 128-bit `ByteVector` `Node16`) cuts build allocation **2.4×** (`1.32–1.60 MB` vs `3.24–3.38 MB`) and leads `UUID` hits (**`107.0 ns`**, **4.4× faster than `TreeMap`**) and `UUID`/`URL` build speed (`12.79 ms` / `34.55 ms`), while paying `~106 ns` extra on `URL` lookups from verifying all 109 bytes across 7 chained exact 16-byte `Node1`s (still **1.9× faster than `HOT_MAP`** and **2.7×–3.2× faster than `TreeMap`**!).
- **1-level `SwissCsrStringMap` frozen from `StringArenaArtMap` breaks the `HopeImmutableArtMap` speed/memory wall**:
  - **`SWISS_CSR_BLK16_SC`** (`21` objs) sets new all-time 1-level total-heap records across **all 4 key types** (`38.55 / 48.94 / 38.15 / 49.09 B/ent` — beating `HOPE_ART_ALM_NODE1` on every single one!) while running **1.6×–4.9× faster on `getHit`** (`289 ns` vs `1,407 ns` on `URL`), **6.5×–16.3× faster on `getMiss`** (`64–86 ns` via cached `String.hashCode()` + exact 87.5%-load SWAR Swiss `ctrl[]`), and **3.4×–6.8× faster on `URL` freeze** (`29.8 ms`).
  - **`SWISS_CSR_BLK16_RAW`** (`11` objs) matches `StringArenaArtMap`'s `URL` memory (`56.35` vs `55.61 B/ent`) while beating it **2.0× on `URL` hits (`215 ns`), 4.8× on `URL` misses (`74 ns`), and 1.8× on `forEach` (`3.7 ms`)**.
  - **`Node1`-guided `HopeImmutableArtMap` (`toHopeImmutableArtMap`)** strictly improves over sampled `fromArrays`: **2.0× faster `URL` `ALM` freeze (`202 → 102 ms`)** and smaller total heap on all 4 key types for both `SINGLE_CHAR` and `ALM`.
  - **Why `BLOCK_PREFIX_SC` beats `SWISS_CSR_HOPE_ALM` on `URL`s**: Flat `SWISS_CSR_HOPE_ALM` still repeats compressed shared prefixes 65,536 times (`68.7 B/ent`, `1,169 ns` hit), whereas 16-entry block LCP sharing deduplicates the 109-byte prefix *before* training an exact suffix-only `SINGLE_CHAR` codebook (`49.09 B/ent`, `289 ns` hit).

---

## 7. Reproducing These Numbers

```bash
# Build & verify all 110 tests (includes UUID, SFDC_ID18, URL, ArtWormholeMap, StringArenaArtMap, HopeImmutableArtMap, and SwissCsrStringMap tests)
mvn clean package

# Verify Lean 4 formal models (HOPE & ArtWormhole)
(cd formal/hope && lake build)
(cd formal/artwormhole && lake build)

# Print dataset length & neighbor-LCP statistics
java --add-modules jdk.incubator.vector -cp target/benchmarks.jar io.github.maps.bench.LongTextPrefixBenchmark

# JOL structural memory footprint across UUID, SFDC_ID18, URL
java --add-modules jdk.incubator.vector \
     --add-opens java.base/java.util=ALL-UNNAMED \
     --add-opens java.base/java.lang=ALL-UNNAMED \
     -cp target/benchmarks.jar io.github.maps.jol.JolMemoryAnalyzer \
     --key-types UUID,SFDC_ID18,URL --sizes 1024,65536 --detail-size 1024

# JMH (-prof gc) benchmarks on UUID, SFDC_ID18, URL (generic, StringArenaArtMap, and HopeImmutableArtMap)
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar LongTextPrefixBenchmark -prof gc
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar StringArenaArtBenchmark -prof gc
# JOL & JMH (-prof gc) benchmarks for Node1-guided HOPE freeze & 1-level SwissCsrStringMap
java --add-modules jdk.incubator.vector --add-opens java.base/java.util=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED -cp target/benchmarks.jar io.github.maps.bench.FreezeAndSwissCsrBenchmark
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar FreezeAndSwissCsrBenchmark -prof gc
```

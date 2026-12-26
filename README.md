# Cutting-Edge `java.util.Map` Implementations & Formal Verification Lab

**English** | [日本語](README_ja.md)

An experimental lab for formally modeling, optimizing, implementing, and benchmarking cutting-edge `java.util.Map` data structures in **Java 25** against JDK baselines.

Every non-JDK structure follows a **formal-first pipeline**:
1. **Lean 4 formal model** — prove core invariants, bit-level encodings, and algebraic/SWAR optimizations with zero `sorry`s and standard axioms only.
2. **Java 25 implementation & tuning** — translate verified designs into flat, cache-conscious, `VarHandle` SWAR / BMI2 (`Long.compress`) zero-allocation hot paths.
3. **Rigorous verification & measurement** — JUnit 5 contract, fuzz & 8-thread concurrency stress tests (**274 tests**), OpenJDK **JOL** structural & total-heap memory analysis, and OpenJDK **JMH** latency/throughput + GC allocation (`-prof gc`) benchmarks (from `N = 16` up to `N = 1,048,576`).

> - **Full 13-way benchmark & JOL results (incl. 512k/900k/1M L3→DRAM crossover)**: [`docs/benchmark.md`](docs/benchmark.md)
> - **Design log, optimization history & negative-result experiments**: [`docs/experiments.md`](docs/experiments.md)
> - **Fill-factor sweep (`0.90` vs `0.80` vs `0.75` on Elastic & Funnel)**: [`docs/fill-factor-experiment.md`](docs/fill-factor-experiment.md)
> - **Long-text prefix compression benchmark (`UUID`, `SFDC_ID18`, `URL`)**: [`docs/long-text-benchmark.md`](docs/long-text-benchmark.md)
> - **String codec benchmark (`FSST`/`FSST12`, `OptFSST`/`OptFSST12`, `OptHOPE`, `OnPair`/`OnPair16` (+DP), `OnPair16-HOPE` — 22-mode CSR study)**: [`docs/codec-benchmark.md`](docs/codec-benchmark.md)
> - **Mutable key-absorbing Suffix-HOPE ArtWormhole (`StringArtWormholeMap<V>`)**: [`docs/string-artwormhole-benchmark.md`](docs/string-artwormhole-benchmark.md)
> - **Adaptive Burst-ART (`BurstArtMap<V>`: Arena ART + `TAG_NODEWH` burst leaf)**: [`docs/burstart-benchmark.md`](docs/burstart-benchmark.md)
> - **In-memory Masstree vs. Burst-ART / PopART / B-ARTrie (`MasstreeMap<V>`)**: [`docs/masstree-benchmark.md`](docs/masstree-benchmark.md)
> - **Pure Arena-ART node-geometry study (`WideArenaArtMap<V>`: `Node8` SWAR, `Node32` SIMD, `Node64P/128P` `POPCNT`, `Node64V`)**: [`docs/wide-node-benchmark.md`](docs/wide-node-benchmark.md)
> - **Workload diversity benchmark (`ZIPF_TEXT`, `ZIPF_URL`, Zipf($\theta=0.99$) hits, Early vs. Late misses)**: [`docs/workload-diversity.md`](docs/workload-diversity.md)
> - **Two-level map benchmark (`Map<String, Map<String, Object>>`)**: [`docs/two-level-benchmark.md`](docs/two-level-benchmark.md)
> - **Concurrent maps benchmark (`ConcurrentSwissHashMap`, `ConcurrentArtOlcMap` & `ArenaConcurrentArtOlcMap` vs. `ConcurrentHashMap` & `ConcurrentSkipListMap`)**: [`docs/concurrent-benchmark.md`](docs/concurrent-benchmark.md)
> - **On-disk ordered maps benchmark (`BPlusTreeDiskMap`, `RoartDiskMap`, `HybridArtDiskMap` & `LsmDiskMap` + HOPE/Suffix-HOPE URL study)**: [`docs/disk-benchmark.md`](docs/disk-benchmark.md)

---

## Implemented `Map` Variants

All 13 variants are registered in [`MapVariant`](src/main/java/io/github/maps/variant/MapVariant.java):

| Variant | Ordering | Reference / Paper | Formal Model | Java Implementation |
|---|---|---|---|---|
| `JDK_HASH_MAP` | Unordered | JDK `java.util.HashMap` (mutable baseline) | — | JDK |
| `JDK_IMMUTABLE_MAP` | Unordered | JDK `Map.ofEntries` / `MapN` (immutable baseline) | — | JDK |
| `JDK_TREE_MAP` | Ordered | JDK `java.util.TreeMap` (ordered baseline) | — | JDK |
| **`ART_MAP`** | Ordered | Leis, Kemper, Neumann, *ART* (ICDE 2013; optimistic `prefix8`, inline `Node4` + SWAR `Node16`) | [`formal/art/`](formal/art/) | [`impl/art/ArtMap.java`](src/main/java/io/github/maps/impl/art/ArtMap.java) |
| **`ARENA_ART_MAP`** | Ordered | Arena-packed *ART* (32-bit tagged `kind\|nodeId`, `byte[][]` slabs + `Node1` + `ByteVector` `Node16`, intrusive free-lists) | [`formal/art/`](formal/art/) | [`impl/art/ArenaArtMap.java`](src/main/java/io/github/maps/impl/art/ArenaArtMap.java) |
| `ConcurrentArtOlcMap<K, V>` *(concurrent)* | Ordered | Leis et al., *ART-OLC* (DaMoN 2016; 64-bit `versionLock`, optimistic `prefix8` fast-path updates, lock-free leaf CAS, flat-stack `forEach`) | [`formal/artolc/`](formal/artolc/) | [`impl/art/ConcurrentArtOlcMap.java`](src/main/java/io/github/maps/impl/art/ConcurrentArtOlcMap.java) |
| `ArenaConcurrentArtOlcMap<K, V>` *(concurrent)* | Ordered | Arena-packed *ART-OLC* (`byte[][]` slabs + `ByteVector` `Node16` + parallel 32-bit `int[][] vers` + 16-stripe zero-GC `FreeStripePool`) | [`formal/artolc/`](formal/artolc/) | [`impl/art/ArenaConcurrentArtOlcMap.java`](src/main/java/io/github/maps/impl/art/ArenaConcurrentArtOlcMap.java) |
| `StringArenaArtMap<V>` *(specialized)* | Ordered | Key-absorbing `Map<String, V>` (drops `String` objects via `byte[][] suffixArena` + `ByteVector` `Node16`) | [`formal/art/`](formal/art/) | [`impl/art/StringArenaArtMap.java`](src/main/java/io/github/maps/impl/art/StringArenaArtMap.java) |
| `BurstArtMap<V>` *(specialized)* | Ordered | Adaptive Burst-ART (Arena ART + `TAG_NODEWH = 7` 2-array SWAR burst leaf, O(1) unsorted `put`, O(K) radix `burst`, bottom-up `compact` & lazy Suffix-HOPE) | [`formal/burstart/`](formal/burstart/) | [`impl/art/BurstArtMap.java`](src/main/java/io/github/maps/impl/art/BurstArtMap.java) |
| `WideBurstArtMap<V>` *(specialized)* | Ordered | Wide Adaptive Burst-ART (`Node8` SWAR / `Node32` 2×128b SIMD / `Node128P` `POPCNT` / `Node256` + `TAG_NODEWH = 7`) | [`formal/burstart/`](formal/burstart/), [`formal/art/Art/WideNodes.lean`](formal/art/Art/WideNodes.lean) | [`impl/art/WideBurstArtMap.java`](src/main/java/io/github/maps/impl/art/WideBurstArtMap.java) |
| `PopcntBurstArtMap<V>` *(specialized)* | Ordered | Variable-`NodeP` Burst-ART (zero-SIMD `SWAR8_VARP` 6/8 tags & `N4_N16_VARP` 7/8 tags; `40 + count×4 B` exact-sized `POPCNT` + `TAG_NODEWH`) | [`formal/burstart/`](formal/burstart/), [`formal/art/Art/WideNodes.lean`](formal/art/Art/WideNodes.lean) | [`impl/art/PopcntBurstArtMap.java`](src/main/java/io/github/maps/impl/art/PopcntBurstArtMap.java) |
| `ImmutablePopArtMap<V>` *(immutable)* | Ordered | Exact-fit flat-arena immutable PopART (`Node8` SWAR + `NodeP` `POPCNT` + CSR `Leaf`, **5 structural objs**, `50.85 B/ent` `URL`, `167 ns` `INT` hit) | [`formal/art/Art/WideNodes.lean`](formal/art/Art/WideNodes.lean) | [`impl/art/ImmutablePopArtMap.java`](src/main/java/io/github/maps/impl/art/ImmutablePopArtMap.java) |
| `ImmutableBurstArtMap<V>` *(immutable)* | Ordered | Exact-fit flat-arena immutable Burst-ART (`Node8` + `NodeP` + flat `leafArena` `TAG_LEAF`/`NodeWH` w/ 2B CSR offsets & leaf LCP, **4 structural objs**, `44.22 B/ent` `URL`, `29.79 B/ent` `INT`) | [`formal/art/Art/WideNodes.lean`](formal/art/Art/WideNodes.lean), [`formal/burstart/`](formal/burstart/) | [`impl/art/ImmutableBurstArtMap.java`](src/main/java/io/github/maps/impl/art/ImmutableBurstArtMap.java) |
| `DeltaMainBurstArtMap<V>` *(hybrid)* | Ordered | Delta–Main hybrid Burst-ART (`ImmutableBurstArtMap` Base + mutable `PopcntBurstArtMap` Delta + `O(1)` cached-`hashCode` 64-bit Bloom + `O(N)` 2-way merge `compact()`) | [`formal/art/Art/WideNodes.lean`](formal/art/Art/WideNodes.lean), [`formal/burstart/`](formal/burstart/) | [`impl/art/DeltaMainBurstArtMap.java`](src/main/java/io/github/maps/impl/art/DeltaMainBurstArtMap.java) |
| `BitmapBTreeMap<V>` *(specialized)* | Ordered | Two-node-type Bitmap B-Tree (`KIND_NODEPR` range-bitmap inclusive-rank routing + `KIND_NODEWH` flat leaf; ~68% dynamic fill) | [`formal/bitmapbtree/`](formal/bitmapbtree/) | [`impl/art/BitmapBTreeMap.java`](src/main/java/io/github/maps/impl/art/BitmapBTreeMap.java) |
| `BurstBARTrieMap<V>` *(specialized)* | Ordered | Two-regime BurstBARTrie (PopART `Node8`/`NodeP` on top + Virtual Wormhole `NodePR`/`NodeWH` at bottom; bursts at `T=12`; `50.80 B/ent` `URL`, eliminates 512K radix sawtooth: `48.61` vs `80.96 B/ent` `DENSE_ASCII94`) | [`formal/bitmapbtree/`](formal/bitmapbtree/) | [`impl/art/BurstBARTrieMap.java`](src/main/java/io/github/maps/impl/art/BurstBARTrieMap.java) |
| `MasstreeMap<V>` *(baseline)* | Ordered | Mao, Kohler & Morris, *Masstree* (EuroSys 2012; trie of fanout-15 8-byte `long ikey` B+-Trees + 64-bit `perm` word, `0 B/op` ASCII `get`) | — | [`impl/masstree/MasstreeMap.java`](src/main/java/io/github/maps/impl/masstree/MasstreeMap.java) |
| `WideArenaArtMap<V>` *(study)* | Ordered | Pure Arena-ART node-geometry testbed (`CLASSIC_4_16_48_256` vs. `Node8` SWAR, `Node32` 2×128b/256b SIMD, `Node64P/128P` Bitmap+`POPCNT`, `Node64V`, & 5-tier `HYBRID_4_8_32_128P_256`) | [`formal/art/Art/WideNodes.lean`](formal/art/Art/WideNodes.lean) | [`impl/art/WideArenaArtMap.java`](src/main/java/io/github/maps/impl/art/WideArenaArtMap.java) |
| `TwoLevelArenaArtMap<V>` *(specialized)* | Ordered | Single-trie `Map<String, Map<String, V>>` (`k1+0x01+k2`, zero-copy `SubMapView` scalar-replaced to `0 B/op`) | [`formal/art/`](formal/art/) | [`impl/art/TwoLevelArenaArtMap.java`](src/main/java/io/github/maps/impl/art/TwoLevelArenaArtMap.java) |
| `CsrTwoLevelMap<V>` *(specialized)* | Ordered | Immutable CSR `Map<String, Map<String, V>>` (`first[]`, `offsets[]`, `second[]`, `values[]` — 5 objects, 2 binary searches) | — | [`impl/csr/CsrTwoLevelMap.java`](src/main/java/io/github/maps/impl/csr/CsrTwoLevelMap.java) |
| `HopeCsrTwoLevelMap<V>` *(specialized)* | Ordered | Key-absorbing byte-packed / HOPE (`RAW`, `SINGLE_CHAR`, `ALM`) CSR + 64-bit `LONG_BE` SWAR binary search | [`formal/hope/`](formal/hope/) | [`impl/csr/HopeCsrTwoLevelMap.java`](src/main/java/io/github/maps/impl/csr/HopeCsrTwoLevelMap.java) |
| `SwissCsrTwoLevelMap<V>` *(specialized)* | Sorted rows / Hash | CSR (`STRING`, `PACKED_RAW`, `HOPE_ALM`) + flat global 87.5%-load SWAR Swiss indices (zero per-group tables) | [`formal/openaddr/`](formal/openaddr/) | [`impl/csr/SwissCsrTwoLevelMap.java`](src/main/java/io/github/maps/impl/csr/SwissCsrTwoLevelMap.java) |
| `RadixCsrTwoLevelMap<V>` *(specialized)* | Ordered | CSR (`STRING`, `PACKED_RAW`, `HOPE_ALM`) + Coarse Block-16 ART forest & branchless L1 binary search | [`formal/art/`](formal/art/) | [`impl/csr/RadixCsrTwoLevelMap.java`](src/main/java/io/github/maps/impl/csr/RadixCsrTwoLevelMap.java) |
| `HopeImmutableArtMap<V>` *(specialized)* | Ordered | HOPE (SIGMOD 2020; Hu-Tucker `SINGLE_CHAR`, `ALM`, `OPT_HOPE` 512, `OPT_HOPE_12` 2048 & `ONPAIR16_HOPE` 2048, sampled or ART `Node1`-guided freeze) + exact-fit immutable Arena ART | [`formal/hope/`](formal/hope/), [`formal/onpair/`](formal/onpair/) | [`impl/hope/HopeImmutableArtMap.java`](src/main/java/io/github/maps/impl/hope/HopeImmutableArtMap.java) |
| `SwissCsrStringMap<V>` *(specialized)* | Sorted / Hash | 22-mode 1-level immutable key-absorbing CSR (`PACKED_RAW`, `HOPE_ALM`, `OPT_HOPE`/`12`, `ONPAIR16_HOPE`, `FSST`/`12`, `OPT_FSST`/`12`, `ONPAIR`/`16` (+DP) + 16-key `BLOCK_PREFIX_*`) frozen from `StringArenaArtMap` + 87.5% SWAR Swiss index | [`formal/fsst/`](formal/fsst/), [`formal/onpair/`](formal/onpair/), [`formal/hope/`](formal/hope/) | [`impl/csr/SwissCsrStringMap.java`](src/main/java/io/github/maps/impl/csr/SwissCsrStringMap.java) |
| **`HOT_MAP`** | Ordered | Binna et al., *HOT* (SIGMOD 2018) | [`formal/hot/`](formal/hot/) | [`impl/hot/HotMap.java`](src/main/java/io/github/maps/impl/hot/HotMap.java) |
| **`WORMHOLE_MAP`** | Ordered | Wu, Ni, Jiang, *Wormhole* (EuroSys 2019) | [`formal/wormhole/`](formal/wormhole/) | [`impl/wormhole/WormholeMap.java`](src/main/java/io/github/maps/impl/wormhole/WormholeMap.java) |
| **`ARENA_WORMHOLE_MAP`** | Ordered | Arena-packed *Wormhole* (chunked `byte[][]` leaf/`Meta8`/`Meta16`/`MetaFull` slabs + flat `anchorArena`) | [`formal/wormhole/`](formal/wormhole/) | [`impl/wormhole/ArenaWormholeMap.java`](src/main/java/io/github/maps/impl/wormhole/ArenaWormholeMap.java) |
| **`ART_WORMHOLE_MAP`** | Ordered | ART-backed *Wormhole* (path-compressed Anchor ART + arena-packed 64-entry SWAR leaves) | [`formal/artwormhole/`](formal/artwormhole/) | [`impl/wormhole/ArtWormholeMap.java`](src/main/java/io/github/maps/impl/wormhole/ArtWormholeMap.java) |
| `StringArtWormholeMap<V>` *(specialized)* | Ordered | Mutable key-absorbing *ArtWormhole* (Anchor ART + 64-entry SWAR per-leaf LCP + Suffix-HOPE `RAW`/`SC`/`ALM`/`OPT`/`ONPAIR16_HOPE`, zero-sort ART conversion) | [`formal/artwormhole/`](formal/artwormhole/) | [`impl/wormhole/StringArtWormholeMap.java`](src/main/java/io/github/maps/impl/wormhole/StringArtWormholeMap.java) |
| **`ELASTIC_HASH_MAP`** | Unordered | Farach-Colton, Krapivin, Kuszmaul (arXiv:2501.02305 §2, 2025) | [`formal/openaddr/`](formal/openaddr/) | [`impl/openaddr/ElasticHashMap.java`](src/main/java/io/github/maps/impl/openaddr/ElasticHashMap.java) |
| **`FUNNEL_HASH_MAP`** | Unordered | Farach-Colton, Krapivin, Kuszmaul (arXiv:2501.02305 §3, 2025) | [`formal/openaddr/`](formal/openaddr/) | [`impl/openaddr/FunnelHashMap.java`](src/main/java/io/github/maps/impl/openaddr/FunnelHashMap.java) |
| **`SWISS_HASH_MAP`** | Unordered | Kulukundis, *SwissTable* (`absl::flat_hash_map`, CppCon 2017) | [`formal/openaddr/OpenAddr/Swiss.lean`](formal/openaddr/OpenAddr/Swiss.lean) | [`impl/openaddr/SwissHashMap.java`](src/main/java/io/github/maps/impl/openaddr/SwissHashMap.java) |
| `ConcurrentSwissHashMap<K, V>` *(concurrent)* | Unordered | Optimistic-Read Concurrent SwissTable (co-located 16 B `ctrl64`+`verLock64`, zero-`verLock` `getMiss`, cooperative 64-group resize) | [`formal/concswiss/`](formal/concswiss/) | [`impl/openaddr/ConcurrentSwissHashMap.java`](src/main/java/io/github/maps/impl/openaddr/ConcurrentSwissHashMap.java) |
| **`CUCKOO_HASH_MAP`** | Unordered | Dietzfelbinger & Weidling (2007); 8-slot 2-choice Cuckoo (Reordering) | [`formal/openaddr/OpenAddr/Cuckoo.lean`](formal/openaddr/OpenAddr/Cuckoo.lean) | [`impl/openaddr/CuckooHashMap.java`](src/main/java/io/github/maps/impl/openaddr/CuckooHashMap.java) |
| `BPlusTreeDiskMap<K, V>` *(on-disk)* | Ordered | Standard On-Disk B+-Tree (4 KiB slotted pages, Clock `BufferPool`, `FileChannel` & FFM `MmapPageStore`, free-page reuse, `DiskMap`/`Codec`) | [`formal/bptree/`](formal/bptree/) | [`impl/bptree/BPlusTreeDiskMap.java`](src/main/java/io/github/maps/impl/bptree/BPlusTreeDiskMap.java) |
| `RoartDiskMap<K, V>` *(on-disk)* | Ordered | Ma et al., *ROART* (USENIX ATC 2021; paged-slab `Node4/16/48/256` with full prefix compression + 64-entry SWAR-fingerprinted `LeafArray` pages + compact `SingleLeaf`, `FileChannel`/`Mmap`) | [`formal/roart/`](formal/roart/) | [`impl/roart/RoartDiskMap.java`](src/main/java/io/github/maps/impl/roart/RoartDiskMap.java) |
| `HybridArtDiskMap<K, V>` *(on-disk)* | Ordered | Hybrid Disk-ART / On-Disk ArtWormhole (paged-slab Anchor ART with 256-bit O(1) predecessor bitmaps + 4 KiB per-leaf LCP prefix-compressed doubly-linked sorted leaves + optional suffix-only HOPE compression) | [`formal/hybridart/`](formal/hybridart/) | [`impl/hybridart/HybridArtDiskMap.java`](src/main/java/io/github/maps/impl/hybridart/HybridArtDiskMap.java) |
| `LsmDiskMap<K, V>` *(on-disk)* | Ordered | Single-file paged Leveled On-Disk LSM-Tree (MemTable + ~98%-full raw LCP L0/L1 SSTables + radix-accelerated fence index + pluggable Bloom / path-compressed **SuRF** range filters + auto-trained suffix-HOPE `L_max` archive: `SC`/`ALM`/`OPT_HOPE`/`OPT_HOPE_12`/`ONPAIR16_HOPE`) | [`formal/lsm/`](formal/lsm/) | [`impl/lsm/LsmDiskMap.java`](src/main/java/io/github/maps/impl/lsm/LsmDiskMap.java) |

---

## Headline Results (`N = 65,536`, JDK 25, x86-64)

| Variant | JOL Ovh (`INT`/`STR`) | `getHit` (`INT`/`STR`) | `getMiss` (`INT`/`STR`) | `forEach` (`INT`/`STR`) | `remove+reinsert` Alloc | `buildPresized` `INT` (Alloc) |
|---|---:|---:|---:|---:|---:|---:|
| **`SWISS_HASH_MAP`** | 18.00 B *(10.29 B @ 87.5%)* | **20.5 / 26.9 ns** | **14.6 / 19.7 ns** | 243.8 / 247.2 µs | **0 B/op** | 5.71 ms (1.18 MB) |
| **`CUCKOO_HASH_MAP`** | **10.00 / 10.00 B** *(3 objs)* | **23.8 / 33.1 ns** | **18.2 / 31.1 ns** | 133.3 / 135.2 µs | **0 B/op** | 5.78 ms (**656 KB**) |
| `JDK_HASH_MAP` | 40.00 / 40.00 B | 28.9 / 34.4 ns | 25.9 / 31.3 ns | 939.6 / 919.1 µs | 32 B/op | **4.30 ms** (2.62 MB) |
| `JDK_IMMUTABLE_MAP` | 16.00 / 16.00 B | 32.3 / 42.0 ns | 42.0 / 86.9 ns | 670.3 / 662.7 µs | — | 6.32 ms (3.41 MB) |
| **`ELASTIC_HASH_MAP`** | 10.13 / 10.13 B | 49.7 / 71.8 ns | 68.9 / 101.6 ns | 81.5 / 83.1 µs | **0 B/op** | 6.10 ms (664 KB) |
| **`FUNNEL_HASH_MAP`** | 10.01 / 10.01 B | 69.8 / 87.1 ns | 76.0 / 100.8 ns | 83.8 / 83.5 µs | **0 B/op** | **4.75 ms (656 KB)** |
| **`ARENA_ART_MAP`** *(ord)* | 20.00 / 19.65 B *(72–76 objs)* | **54.6 / 121.8 ns** | **44.3** / 20.8 ns | 1,125.3 / 1,026.2 µs | **0 B/op** | **6.88 ms (1.38 MB)** |
| **`ART_MAP`** *(ord)* | 41.26 / 46.28 B | 61.2 / 126.5 ns | 47.1 / **17.6 ns** | 1,068.8 / 893.6 µs | 41.9 / 43.9 B/op | 6.88 ms (2.90 MB) |
| **`ART_WORMHOLE_MAP`** *(ord)* | **10.11 / 10.32 B** *(1.4k objs)* | 91.3 / 194.1 ns | 85.1 / 81.5 ns | 42.7 / 43.3 µs | **0 B/op** | 13.11 ms (1.48 MB) |
| **`ARENA_WORMHOLE_MAP`** *(ord)* | 10.63 / 11.87 B *(**66–71 objs**)* | 163.1 / 270.3 ns | 143.3 / 132.8 ns | 45.3 / 44.7 µs | **0 B/op** | 13.94 ms (1.52 MB) |
| **`WORMHOLE_MAP`** *(ord)* | 13.03 / 14.65 B | 151.8 / 219.3 ns | 134.3 / 118.4 ns | **40.6 / 41.8 µs** | **0 B/op** | 15.90 ms (1.64 MB) |
| **`HOT_MAP`** *(ord)* | 13.20 / 14.94 B | 153.8 / 214.2 ns | 159.3 / 275.6 ns | 152.3 / 151.5 µs | 0 / 12.9 B/op | 22.26 ms (5.61 MB) |
| `JDK_TREE_MAP` *(ord)* | 40.00 / 40.00 B | 315.9 / 491.7 ns | 363.8 / 141.6 ns | 1,482.8 / 1,492.7 µs | 40 B/op | 23.36 ms (2.62 MB) |

- **On-disk ordered stores (`BPlusTreeDiskMap`, `RoartDiskMap`, `HybridArtDiskMap`, `LsmDiskMap`)**: Shared single-file paged storage layer (`FileChannel` + Java 25 FFM chunked `MmapPageStore` + Clock `BufferPool`, all 4 formally verified in `formal/{bptree,roart,hybridart,lsm}/`). On `65,536` 125-byte `URL`s (`4 KiB` pages, `MMAP`), **`HybridArtDiskMap`** compresses disk footprint **4.0× (`51.6 B/ent`)** raw and **6.25× (`33.38 B/ent`)** with `ONPAIR16_HOPE` suffix compression vs. `BPlusTreeDiskMap` (`208.7 B/ent`), while **`LsmDiskMap`** (~98%-full raw L0/L1 + auto-trained suffix-HOPE bottom archive `L_max`) reaches **`23.81 B/ent` (`381` pages, `1.49 MB` — 8.76× smaller than B+-Tree)** with `SUFFIX_HOPE_ALM` (`24.31–24.56 B/ent` with `OPT_HOPE`/`ONPAIR16_HOPE`), accelerates `getMiss` **3.3×–5.3× (`277–295 ns`)** via Bloom filters or achieves **0.07% point FPR** with `SURF_HASH`, and eliminates **97.85% of empty-range disk reads (`3.10×` faster `emptyRangeScan`, `664` vs `2,054 ns`)** with path-compressed **`SURF_REAL`**. See [`docs/disk-benchmark.md`](docs/disk-benchmark.md).
- **Concurrent unordered map beating `ConcurrentHashMap` at 2.4× less memory & `8` heap objects (`ConcurrentSwissHashMap`)**: Formally verified (`formal/concswiss/`, 10/10 Lake jobs, 0 `sorry`s) optimistic-read 8-slot SWAR SwissTable with co-located 16-byte `ctrl64`+`verLock64`, zero-`verLock` `getMiss`, C2-inlined Probe-0 `put`/`remove`, and cooperative 64-group stride resizing. Uses **`20.00 B/ent`** in just **`8` heap objects** at `65k` (vs `ConcurrentHashMap`'s `48.00 B/ent` / `65,538` objs — **8,192× fewer objs**, and **`8` vs `1,048,578` objs at `1M`**!), eliminates **100% of churn GC allocation (`0.001 B/op` vs `32 B/op`)**, scans **2.1× faster** (`561–588 µs` vs `1,173–1,234 µs`), and **beats `ConcurrentHashMap` at 8 threads** on `65k` `INT` `getHit` (`145.3` vs `136.4`), `getMiss` (**`204.3` vs `172.4 ops/µs`**), `readHeavy95` (`127.0` vs `119.5` `INT`; `76.0` vs `75.4` `STR`), `churnRemoveReinsert` (`22.6` vs `20.1`), and `1M` `readHeavy95` (**`61.7` vs `45.1` — 1.37× faster**) + `1M` `STR` `getMiss` (`63.2` vs `59.1`). See [`docs/concurrent-benchmark.md`](docs/concurrent-benchmark.md).
- **Concurrent ordered maps beating `ConcurrentSkipListMap` by 4×–11× in throughput AND beating both `ConcurrentSkipListMap` and `ConcurrentHashMap` in heap footprint**: Formally verified ART-OLC (`formal/artolc/`, 12/12 Lake jobs, 0 `sorry`s). At 8 threads (`N = 65,536`), **`ConcurrentArtOlcMap`** reaches **`54.9 / 18.8 / 11.5 ops/µs`** `getHit`, **`65.9 / 60.3 / 10.8 ops/µs`** `getMiss`, **`48.8 / 14.8 / 9.5 ops/µs`** `putUpdate100` (`INTEGER`/`STRING`/`URL` — **4.0×–10.7× faster than `ConcurrentSkipListMap`**, reaching **83% of `ConcurrentHashMap`** on `INTEGER` updates!), and **`10.1 / 4.7 / 1.9 ops/µs`** on 100% structural churn. Arena-packed **`ArenaConcurrentArtOlcMap`** shrinks structural memory to **`28.5–33.1 B/ent`** in only **`160–182` heap objects** (**~550–615× fewer objects** and **8–21% smaller** than `ConcurrentSkipListMap`'s `36.0–37.8 B/ent` / `~99k` objs, and **31–41% smaller** than `ConcurrentHashMap`'s `48.0 B/ent`), beats object-graph ART-OLC on 8T `STRING` hits (`21.5 ops/µs`) and `STRING`/`URL` updates (`16.0 / 10.5 ops/µs`), and cuts 100% structural churn GC allocation to **`~0.01–0.03 B/op`** (vs `60 B/op` SkipList). See [`docs/concurrent-benchmark.md`](docs/concurrent-benchmark.md).
- **2-level maps (14-way study): `SwissCsrTwoLevelMap<V>` (`75–109 ns` hits, `0.039–0.479 µs` scans), `HopeCsrTwoLevelMap<V>` (`5.1×` smaller heap), & `TwoLevelArenaArtMap<V>` (mutable `~3×` smaller)**: Across `16,384×4` / `1,024×64` / `64×1,024` (`65k` entries), adding flat global 87.5%-load SWAR Swiss indices (`SwissCsrTwoLevelMap`) accelerates CSR lookups **3.4×–4.2×** (**`109 / 81 / 75 ns`** `SWISS_CSR_STRING`, `231–249 ns` `SWISS_CSR_RAW` in `12–14` objs), cuts `HOPE_ALM` misses **2×–6×** (`41–117 ns` `missK1`, zero HOPE encoding on miss), and sets **all-time `iterateSubMap` records (`0.039 / 0.074 / 0.479 µs`, `0 B/op` — up to 33.5× faster than `HashMap<HashMap>`)**; **`HOPE_CSR_ALM`** sets the all-time memory floor at **`33.5 / 30.9 / 30.7 B/ent` total (`17.5 / 14.9 / 14.7 B/ent` no-val, `39` objs — 5.1× smaller total / 8.8× no-val than `HashMap<HashMap>`)**; and mutable **`TwoLevelArenaArtMap<V>`** delivers **`56.1 / 42.6 / 41.8 B/ent`** (`113–173` objs). See [`docs/two-level-benchmark.md`](docs/two-level-benchmark.md).
- **New all-around mutable ordered key-absorbing speed champion (`BurstArtMap<V>`: Arena ART + `TAG_NODEWH = 7`)**: Formally verified (`formal/burstart/BurstArt/Model.lean`, 6/6 Lake jobs). Uses the free 3-bit ART tag `7` for a compact 2-array Wormhole-style SWAR burst leaf (~64 B fixed overhead, unsorted O(1) append `put`, O(K) radix `burst`, lazy sort, bottom-up `compact()`, optional lazy-HOPE). Even with **zero HOPE (`RAW`)**, `BURST_64_COMPACT` beats `StringArenaArtMap` on every latency, late-miss, scan, and 4/5 heap benchmarks (`44.14 B` `STR`, `63.95 B` `UUID`, `63.81 B` `ZIPF_TEXT`, `71.28 B` `ZIPF_URL`; **1.8×–1.95× faster** late misses `102–212 ns`; **1.7×–2.0× faster** scans `4.03–7.47 ms`; **1.5×–3.1× faster** dynamic build) — and beats **immutable** `SWISS_CSR_ONPAIR` on `UUID` (**1.84×–2.08× faster**: `184.7 / 133.7 ns`), `ZIPF_TEXT` (`289.2 / 231.3 ns`), and all 4 full scans! With raw-suffix SWAR tags + lazy HOPE, `BURST_64_COMPACT_HOPE` drops late misses **2.6×–2.8×** (`153–407 ns`, beating raw `StringArenaArtMap`). See [`docs/burstart-benchmark.md`](docs/burstart-benchmark.md).
- **All-time 1-level `STRING` (`37.22 B/ent`) & `URL` (`43.25 B/ent`) total-heap records — 100% mutable & strictly ordered (`StringArtWormholeMap<V>`)**: Formally verified (`formal/artwormhole/ArtWormhole/SuffixLeaf.lean`, 12/12 Lake jobs). Combines a path-compressed Anchor ART over `~N/56` anchors with 64-entry SWAR-fingerprinted per-leaf LCP + Suffix-HOPE leaves (`RAW`, `SC`, `ALM`, `OPT_HOPE`, `ONPAIR16_HOPE`), converted directly from `StringArenaArtMap` via ART-branch-aligned folding (2×–6× faster build & tighter heap than pre-sampled bulk; 1.4×–1.6× smaller than dynamic `put()`). Sets **all-time 1-level total-heap records** on `STRING` (**`37.22 B/ent`**) and `URL` (**`43.25 B/ent`** — **5.23× smaller total / 7.72× no-val vs. `TreeMap`**, beating even immutable `CSR:BLOCK_PREFIX_OPT_FSST` `46.10 B`!), beats mutable `StringArenaArtMap` by **−24 to −28 B/ent** on `ZIPF_TEXT` (`47.10 B`) & `ZIPF_URL` (`50.70 B`), and `SAW_ART_RAW` sets the **fastest key-absorbing ordered scan (`5.28–5.98 ms` — 2.1× faster than `StringArenaArtMap`)**. See [`docs/string-artwormhole-benchmark.md`](docs/string-artwormhole-benchmark.md).
- **Workload diversity study (`ZIPF_TEXT`, `ZIPF_URL`, Zipf($\theta=0.99$) hits, Early vs. Late misses)**: Introducing realistic heavy-tailed Zipfian text corpora and last-character-mutated late misses revealed two key shifts: (1) on **late misses**, `ART_MAP` / `ARENA_ART_MAP` slow down **8×–19×** (`244–481 ns` vs `20–40 ns` early root misses), whereas **`ART_WORMHOLE_MAP`**'s 1-byte leaf SWAR fingerprint rejects mutated tails early (**`186.5 / 227.0 / 302.7 ns`** — winning every ordered late miss by **1.3×–3.9×**!), and hash / Swiss-CSR maps (`SWISS_HASH_MAP` `19.9–21.7 ns`, `SWISS_CSR_OPT_FSST` `59.3–76.5 ns`) are 100% miss-position invariant; (2) on **heavy-tailed Zipfian text**, 255-symbol 8-bit `FSST` saturates and large-dictionary codecs take over #1 (**`BLOCK_PREFIX_ONPAIR16` `44.94 B/ent`** on `ZIPF_TEXT`; flat **`ONPAIR` `47.37 B/ent`**, **`ONPAIR_DP` `47.30 B`**, & **`BLOCK_PREFIX_ONPAIR16` `47.36 B`** crushing `BLOCK_PREFIX_OPT_FSST` `50.41 B` on `ZIPF_URL`, with `ONPAIR` also winning `ZIPF_URL` CSR hit latency at `299.0 ns` Zipf / `357.0 ns` uniform!). See [`docs/workload-diversity.md`](docs/workload-diversity.md).
- **5-stage string codec study (`FSST`/`12`, `OptFSST`/`12`, `OptHOPE`, `OnPair`/`OnPair16` (+DP), `OnPair16-HOPE` — 22-mode CSR)**: Formally verified in [`formal/fsst/`](formal/fsst/) (10/10 jobs), [`formal/onpair/`](formal/onpair/) (6/6 jobs, incl. `decodeStream_compact` & `dpBytes_le_greedyBytes`), and [`formal/hope/Hope/OptHope.lean`](formal/hope/Hope/OptHope.lean) (12/12 jobs, incl. `dp_lookahead_breaks_order`). Inside 22-mode `SwissCsrStringMap<V>`: (1) **`ONPAIR16_HOPE`** (OnPair16 single-pass token discovery + 2,048-symbol Hu-Tucker order-preserving coding) sets the **all-time flat (no-block-prefix) `URL` record at `50.43 B/ent` (`34.43 B` no-val, strictly order-preserving!)**, crushing `HOPE_ALM` (`68.71 B`) by **−18.28 B/ent (−34.7% no-val)** and `OPT_HOPE_12` (`57.49 B`) by **−7.06 B/ent** while scanning **41–62% faster (`51.9 ms`)** and beating even non-order-preserving unbounded `ONPAIR_DP` (`52.93 B`); (2) unbounded **`ONPAIR`** (`53.03 B/ent`, `12` objs) leads **flat `URL` speed** (**`306.8 ns` hits, `7.94 ms` scans** — 40% faster hits than flat `OPT_FSST`, 6.5×–10.6× faster scans than HOPE; `ONPAIR_DP` saves ≤0.10 B/ent since greedy LPM is already 99.5–99.9% optimal); and (3) **`BLOCK_PREFIX_OPT_FSST`** holds the **overall 1-level `URL` (`46.10 B/ent` — 4.91× smaller total / 6.99× no-val vs `TreeMap`, `14` objs) and `STRING` (`37.90 B/ent`) records** with **`5.23 ms` `URL` scans** (`BLOCK_PREFIX_FSST` leads `UUID` `48.65 B` & `SFDC_ID18` `37.99 B`; `BLOCK_PREFIX_OPT_HOPE` `47.37 B` leads order-preserving block CSR). See [`docs/codec-benchmark.md`](docs/codec-benchmark.md).
- **1-level `SwissCsrStringMap<V>` freeze & `Node1`-guided HOPE**: Freezing a live `StringArenaArtMap<V>` via zero-sort, zero-`String`-alloc raw-byte DFS into 1-level `SwissCsrStringMap` (`BLOCK_PREFIX_SC` `21` objs, `49.09 B/ent` `URL`, `173–289 ns` hits, `64–86 ns` misses, `29.8 ms` freeze) beats `HopeImmutableArtMap` by **1.6×–4.9× on `getHit`** and **6.5×–16.3× on `getMiss`**. Seeding `HopeImmutableArtMap` directly from ART `Node1` chains (`toHopeImmutableArtMap`) cuts `URL` `ALM` build time **2.0× (`202 → 102 ms`)** and trims total heap on all 4 key types (`45.10 / 52.72 / 44.34 / 51.14 B/ent`). Mutable **`StringArenaArtMap<V>`** remains the mutable key-absorbing winner (`55.6 B/ent` on `URL`). See [`docs/long-text-benchmark.md`](docs/long-text-benchmark.md#5-key-absorbing-prefix-compression-hope-encoding--1-level-swisscsr-freeze).
- **All-time ordered structural-memory & dynamic-build-alloc record (`ART_WORMHOLE_MAP`)**: Replacing Wormhole's hash-indexed `MetaTrieHT` with a formally verified path-compressed **Anchor ART** (`formal/artwormhole/`) over only `~N/64` leaf anchors sets new ordered structural-memory records across **all 5 key types** (**`10.11 B` `INT` / `10.32 B` `STR` / `10.20 B` `UUID` / `10.32 B` `SFDC_ID18` / `12.01 B` `URL`** at `65k` — **4.87×–6.90× smaller than hash-backed Wormhole on `URL` @ `1k`** and smaller than `HOT_MAP` everywhere!), speeds up lookups **1.13×–2.62×** over hash-backed Wormhole (`91.3 / 85.1 ns` `INT`, **`338.9 / 332.5 ns` on 127 B `URL`s** — **2.5× faster than `WORMHOLE_MAP`**, **1.7×–1.9× faster than `HOT_MAP`**, and a new generic ordered `SFDC_ID18` miss record of **`193.1 ns`**), sets the repo's lowest dynamic-build GC allocation (**`1.03 MB` `INT` / `1.07 MB` `STR`** at 65k), and keeps `42.7 µs` sorted scans (`0 B/op` churn). `ARENA_WORMHOLE_MAP` (`10.63–15.86 B/ent`) still holds the fewest GC-traced objects among ordered maps (**`66–79` objects** vs `1,205–1,446`).
- **Ordered point-lookup & write-throughput king (`ARENA_ART_MAP` & `ART_MAP`)**: `ARENA_ART_MAP` packs `Node1/4/16/48/256` into GC-invisible `byte[][]` slabs (**20.00 / 19.65 B/ent**, only **72–76 heap objects** vs `ART_MAP`'s 84k–93k) with 128-bit `ByteVector` SIMD `Node16` (auto-detected, zero-flag branchless SWAR fallback), leading **`INT` (`54.6 / 44.3 ns`), `STRING` (`121.8 ns`), and `UUID` (`107.0 / 134.9 ns`)** (**4.0×–8.2× faster than `TreeMap`**) with **`0 B/op` churn** and `1.32–1.38 MB` builds. Object-graph `ART_MAP` still leads 127-byte `URL` lookups (**`194.6 / 214.5 ns` — 2.9× faster than `HOT`, 4.2×–4.9× faster than `TreeMap`**) via single-jump optimistic `prefix8` skipping.
- **Reordering (`CuckooHashMap`) wins the 90%-load density/speed Pareto corner**: At **`10.00 B/entry`** (4.0× smaller than `HashMap`, 37% smaller than `ImmutableMap`, **3 heap objects**, zero power-of-2 sawtooth), `CuckooHashMap` is **2.1×–4.2× faster than No-Reordering `Elastic`/`Funnel`** at the exact same 90% density, beats `JDK_HASH_MAP` on 65k hits/misses (`23.8 / 18.2 ns` `INT`, `33.1 / 31.1 ns` `STR`), and sets the lab record for high-load `900k` misses (**`59.0 ns` `INT` / `75.8 ns` `STR`**) with zero incubator flags.
- **Faster than `java.util.HashMap` across every scale (`1k` → `1M`)**: `SwissHashMap` beats `JDK_HASH_MAP` on `getHit` at `1k` (`9.4` vs `11.6 ns`), `56k` at **85.4% load / 10.53 B/ent** (`22.8` vs `28.0 ns`), `65k` (`20.5` vs `28.9 ns`, **1.41×**), `900k` (`71.2` vs `99.1 ns`, **1.39×**), and `1M` (`74.3` vs `96.4 ns`, **1.30×**), while crushing 50%-load `1M` misses (**`42.0` vs `78.3 ns` `INT`, `48.1` vs `90.6 ns` `STR` — 1.88× faster**) with only **3 heap objects** and `0 B/op` churn.
- **36× faster ordered iteration**: `WormholeMap` streams 65,536 entries in **40.6 µs** (~0.62 ns/entry) with `13.03 B/ent` overhead and >2× faster reads than `TreeMap`.
- **5.2× lower bulk-build GC allocation**: `FunnelHashMap` (`4.75 ms`, `656 KB`) and `CuckooHashMap` (`5.78 ms`, `656 KB`) both build `65k` `Integer` entries faster than `JDK_IMMUTABLE_MAP` (`6.32 ms`) while allocating **5.2× less GC garbage** (`656 KB` vs `3.41 MB`).

See [`docs/benchmark.md`](docs/benchmark.md) for the full multi-size tables (`N = 16 .. 1,048,576`) and [`docs/experiments.md`](docs/experiments.md) for optimization deltas and lessons learned (including why applying Funnel Hashing inside Wormhole's L1-resident `MetaTrieHT` slowed lookups by 1.3–1.55× and was reverted).

---

## Technical Papers (`docs/papers/`)

Self-contained paper-style design notes covering lineage, formal Lean 4 proofs, and experimental evaluations of the primary structures developed in this repository:

| Paper | Topic | Predecessors Compared | Key Highlights |
| :--- | :--- | :--- | :--- |
| **[PopART](docs/papers/popart.md)** | `Node8` SWAR + Variable `NodeP` (`POPCNT`) | Judy Array, Classic ART | Capacity-agnostic 5-op scalar lookup, 3-op `O(1)` predecessor, zero SIMD, 6/8 tags; sweeps 5/5 Burst-ART memory benchmarks. |
| **[Burst-ART](docs/papers/burstart.md)** | Unified Arena-ART + `TAG_NODEWH` (`RAW`) & ART-OLC | Burst-Trie, Classic ART, Wormhole (`MetaTrieHT`), `ConcurrentSkipListMap` | Drops `MetaTrieHT` for single-tree `O(1)` unsorted append + 8-way SWAR + lazy sort; ART-OLC beats `ConcurrentSkipListMap` 4.4×–10.7× at 8T. |
| **[B-ARTrie](docs/papers/bartrie.md)** | Two-node-type `NodePR` + `NodeWH` Bitmap B-Tree | Traditional B-Tree, B-Trie, HOT | Inclusive-rank range bitmap + Width-1 rule (`prefix[0] == lo`); ~68% dynamic leaf fill, beats dynamic Burst-ART on 5/5 memory & scans. |
| **[BurstBARTrie](docs/papers/burstbartrie.md)** | PopART (`Node8`/`NodeP`) over Virtual-Wormhole `NodePR`/`NodeWH` | Prefix B-Tree, B-Trie, Masstree, PopART, B-ARTrie | Adaptive `N_distinct*E` burst guard keeps fill ≥57% across `10K..200K`, eliminates 512K sawtooth (`49.36` vs `80.96 B/ent` dyn `DENSE_ASCII94`), beats `B-ARTrie` on 5/5 512K hits. |
| **[Hybrid In-Memory Burst-ART](docs/papers/hybrid_inmemory_burstart.md)** | Delta–Main (`ImmutableBurstArtMap` Base + Mutable PopART Delta + `O(1)` Bloom) | SAP HANA Delta–Main, LSM-Tree, Mutable PopART | `+2–21 ns` overhead at 5% live mutations, beats compacted PopART on 5/5 memory (`48.95` vs `55.95 B/ent` `URL`) & `URL` lookups (`359`/`301` vs `422`/`377 ns`), `16.7–65.8 ms` 2-way merge. |
| **[BurstART-C](docs/papers/burstart-c.md)** | Suffix-only compressed Burst-ART (HOPE & FSST) | Full-key HOPE, FSST / OptFSST, OnPair16 | Raw-suffix SWAR tags + lazy encode cut late misses 2.6×–2.8× (beating uncompressed ART); unlocks both HOPE and non-order-preserving FSST/OnPair16. |
| **[RoBurstART](docs/papers/roburstart.md)** | On-disk Burst-ART (`HybridArtEngine` + `PrefixLeafPage`) | ROART, On-Disk B+-Tree | `SWAR8_VARP` Anchor ART over 4 KiB doubly-linked LCP leaves; 18×–60× smaller than disk-ROART, 4.0×–5.9× smaller than B+-Tree on URLs, beats B+-Tree on INT & STR. |
| **[Swiss-CSR](docs/papers/swiss-csr.md)** | 1-Level & 2-Level SwissTable-Accelerated CSR | Nested `HashMap<HashMap>`, Plain CSR, Coarse-ART CSR | Flat 87.5%-load SWAR directory (`+1.4–5.8 B/ent`) gives `75–109 ns` 2-level hits, `0.039–0.479 µs` sub-map scans, and `46.10 B/ent` (`14` objs) immutable URLs. |

---

## Repository Layout

```text
.
├── docs/
│   ├── papers/                     # Paper-style technical notes: popart.md, burstart.md, bartrie.md, burstart-c.md, roburstart.md, swiss-csr.md
│   ├── benchmark.md                # Full current 13-way JOL + JMH (-prof gc) benchmark results (16..1M)
│   ├── burstart-benchmark.md       # Adaptive Burst-ART (BurstArtMap: Arena ART + TAG_NODEWH SWAR burst leaf, JOL + JMH)
│   ├── codec-benchmark.md          # 5-stage string codec study: FSST/12, OptFSST/12, OptHOPE, OnPair/16 (+DP) & OnPair16-HOPE (22-mode CSR JOL + JMH)
│   ├── concurrent-benchmark.md     # ConcurrentSwissHashMap, ART-OLC & Arena ART-OLC vs. ConcurrentHashMap & ConcurrentSkipListMap (1/4/8T, 65k/1M)
│   ├── disk-benchmark.md           # On-disk B+-Tree, ROART, Hybrid Disk-ART & Leveled LSM-Tree benchmark (footprint, FileChannel vs. FFM Mmap, HOPE/Suffix-HOPE URL study)
│   ├── experiments.md              # Engineering log, before/after optimizations, ART/ArenaART, ART-OLC, ConcurrentSwiss, Wormhole/ArtWormhole, Codecs & Vector/Cuckoo studies
│   ├── fill-factor-experiment.md   # Elastic vs. Funnel fill-factor sweep (0.90 vs. 0.80 vs. 0.75)
│   ├── long-text-benchmark.md      # Prefix compression study on UUID, SFDC_ID18, and URL keys
│   ├── string-artwormhole-benchmark.md # Mutable key-absorbing Suffix-HOPE StringArtWormholeMap (ART-fold vs. pre-sampled bulk/dynamic)
│   ├── two-level-benchmark.md      # Two-level Map<String, Map<String, Object>> study (sparse/balanced/dense)
│   ├── wide-node-benchmark.md      # Pure Arena-ART node-geometry study (Node8 SWAR, Node32 SIMD, Node64P/128P POPCNT, Node64V)
│   └── workload-diversity.md       # Zipfian text (ZIPF_TEXT, ZIPF_URL), Zipf(0.99) access skew & Early vs. Late miss study
├── formal/
│   ├── art/                        # Lean 4 model for Adaptive Radix Tree (Node4/16/48/256, optimistic prefix8, collapse)
│   ├── artolc/                     # Lean 4 model for Concurrent ART-OLC (VersionLock, LockCoupling, LeafProtocol, ArenaReuse)
│   ├── artwormhole/                # Lean 4 model for ArtWormhole (Anchor ART floorAnchor + LeafPartition split/merge)
│   ├── bitmapbtree/                # Lean 4 model for B-ARTrie / BitmapBTreeMap (inclusive-rank routing, Case A/B splits, Width-1 termination, rangeScan)
│   ├── bptree/                     # Lean 4 model for On-Disk B+-Tree (order-preserving Int32 codec, routing, split/borrow/merge/collapse, PagePool free-list conservation)
│   ├── burstart/                   # Lean 4 model for BurstArtMap (NodeWH SWAR lookup, O(1) insert, single-step radix burst termination & fold equivalence)
│   ├── concswiss/                  # Lean 4 model for ConcurrentSwissHashMap (GroupLock, ProbeOrder, Migration)
│   ├── fsst/                       # Lean 4 model for FSST / FSST12 / OptFSST (8-bit escape framing, 12-bit 3-byte pair packing, Bellman DP lower bound)
│   ├── hope/                       # Lean 4 model for HOPE & OptHOPE (OPCodebook, Single-Char, ALM Theorem 1, OptHope ordering & DP lookahead counterexample)
│   ├── hot/                        # Height Optimized Trie (PEXT, SWAR, SPK-direct split)
│   ├── hybridart/                  # Lean 4 model for Hybrid On-Disk ART (PrefixLeaf LCP + suffix-HOPE compression, shrinkPrefix, Anchor-ART floorLeaf routing & merge)
│   ├── lsm/                        # Lean 4 model for Leveled On-Disk LSM-Tree (shadow-override levels, mergeRuns, bottom tombstone reclamation, Bloom & SuRF point/range zero-false-negatives)
│   ├── onpair/                     # Lean 4 model for OnPair / OnPair16 (+DP) (16-bit LE framing, mergePair, LPM round-trip, dead-token compaction, Bellman DP lower bound)
│   ├── roart/                      # Lean 4 model for On-Disk ROART (SWAR fingerprint matcher, lookup equivalence, LeafArray split, prefix split, subtree pruning)
│   ├── wormhole/                   # Lean 4 model for Wormhole (Bitmap256, Prefix16, incremental split/merge)
│   └── openaddr/                   # Lean 4 model for Elastic, Funnel, SwissTable, and Bucketed Cuckoo
├── src/main/java/io/github/maps/
│   ├── bench/                      # JMH suites (Access, Iteration, Construction, Mutation, LargeScale, LongText, VectorSwiss, HOPE, FreezeAndSwissCsr, CodecCsr, StringArtWormhole, BurstArt, WideArenaArt, WideBurstArt, WorkloadDiversity, TwoLevel, ConcurrentOrdered, DiskBPlusTree, DiskUrlHope)
│   ├── dataset/                    # Deterministic KeyType / Dataset generators (INT, STR, UUID, SFDC_ID18, URL, ZIPF_TEXT, ZIPF_URL; uniform/Zipf/early-miss/late-miss probes)
│   ├── disk/                       # Shared on-disk storage layer (DiskMap, OrderedByteStore, Codec/Codecs, HopeStringCodec, PageStore, FileChannel/Mmap/InMemoryPageStore, BufferPool, SlottedPage, SlabPage, DiskMapVariant)
│   ├── impl/
│   │   ├── art/                    # ArtMap, ArtNode, ArenaArtMap, StringArenaArtMap, BurstArtMap, WideBurstArtMap, PopcntBurstArtMap, BitmapBTreeMap, WideArenaArtMap, TwoLevelArenaArtMap, ConcurrentArtOlcMap, OlcArtNode, ArenaConcurrentArtOlcMap, VectorNode16Helper, VectorWideNodeHelper
│   │   ├── bptree/                 # BPlusTreeEngine, BPlusTreeDiskMap, BPlusTreeConfig
│   │   ├── csr/                    # SwissCsrStringMap (22-mode 1-level), CsrTwoLevelMap, HopeCsrTwoLevelMap, SwissCsrTwoLevelMap, RadixCsrTwoLevelMap
│   │   ├── fsst/                   # FsstEncoder (FSST & OptFSST), Fsst12Encoder (FSST12 & OptFSST12)
│   │   ├── hope/                   # HopeEncoder (Single-Char, ALM, OptHOPE/12 & OnPair16-HOPE), HopeImmutableArtMap
│   │   ├── hot/                    # HotMap, HotNode, KeyEncoder
│   │   ├── hybridart/              # HybridArtEngine, HybridArtDiskMap, HybridArtConfig, PrefixLeafPage
│   │   ├── lsm/                    # LsmEngine, LsmDiskMap, LsmConfig, BytePopcntArtMemTable, SstTable, SstBuilder, SstDataPage, SstFenceIndex, LsmFilter, LsmBloomFilter, LsmSurfFilter
│   │   ├── onpair/                 # OnPair16Encoder (OnPair, OnPair16 & Bellman DP optimal parsing)
│   │   ├── roart/                  # RoartEngine, RoartDiskMap, RoartConfig, RoartSlabPage, RoartLeafArrayPage
│   │   ├── wormhole/               # WormholeMap, WormholeMetaTrie, ArenaWormholeMap, ArenaWormholeTrie, ArtWormholeMap, ArtWormholeIndex, StringArtWormholeMap, WormholeKeyEncoder
│   │   └── openaddr/               # ElasticHashMap, FunnelHashMap, SwissHashMap, ConcurrentSwissHashMap, CuckooHashMap, ByteVector/VectorSwissHashMap
│   ├── jol/                        # JolMemoryAnalyzer
│   └── variant/                    # MapVariant registry
└── src/test/java/io/github/maps/   # Contract tests + ART / HOT / Wormhole / ArenaWormhole / ArtWormhole / OpenAddr randomized fuzz tests
```

---

## Quick Start

### 1. Build & Run All Tests (Java 25 + Maven)

```bash
mvn clean package
```

Runs all 274 JUnit 5 contract, fuzz, codec, diversity, persistence/reopen, and 8-thread concurrency stress tests and builds the shaded uber-jar `target/benchmarks.jar`.

### 2. Verify Lean 4 Formal Models (Lean `v4.36.0`)

All fifteen models build cleanly with **0 errors, 0 warnings, 0 `sorry`s**, using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
(cd formal/art && lake build)
(cd formal/artolc && lake build)
(cd formal/artwormhole && lake build)
(cd formal/bptree && lake build)
(cd formal/burstart && lake build)
(cd formal/concswiss && lake build)
(cd formal/fsst && lake build)
(cd formal/hope && lake build)
(cd formal/hot && lake build)
(cd formal/hybridart && lake build)
(cd formal/lsm && lake build)
(cd formal/onpair && lake build)
(cd formal/roart && lake build)
(cd formal/wormhole && lake build)
(cd formal/openaddr && lake build)
```

### 3. Run OpenJDK JOL Structural Memory Analysis

```bash
java --add-opens java.base/java.util=ALL-UNNAMED \
     --add-opens java.base/java.lang=ALL-UNNAMED \
     -cp target/benchmarks.jar io.github.maps.jol.JolMemoryAnalyzer \
     --sizes 16,256,1024,16384,65536 --detail-size 1024
```

Optional flags: `--variants ...`, `--key-types INTEGER,STRING`, `--csv results/jol.csv`, and `-XX:+UseCompactObjectHeaders` (JEP 519 on JDK 25).

### 4. Run JMH Latency & GC Allocation Benchmarks

```bash
# Quick smoke run via convenience runner (enables -prof gc by default)
java -cp target/benchmarks.jar io.github.maps.bench.BenchmarkRunner --quick

# Full 13-way suite matching docs/benchmark.md
java -jar target/benchmarks.jar \
     -p size=1024,65536 -p keyType=INTEGER,STRING \
     -wi 2 -i 3 -f 1 -w 500ms -r 1s -prof gc

# Large-scale L3->DRAM crossover (512k, 900k, 1M)
java -jar target/benchmarks.jar LargeScaleBenchmark \
     -p variant=JDK_HASH_MAP,SWISS_HASH_MAP,CUCKOO_090,CUCKOO_080 -p size=524288,900000,1048576 -prof gc

# Vector API + 64-byte-aligned MemorySegment SwissTable A/B/C study
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar VectorSwissBenchmark -prof gc

# 22-mode 1-level CSR string codec benchmark (FSST/12, OptFSST/12, OptHOPE, OnPair/16 +DP, OnPair16-HOPE)
java --add-modules jdk.incubator.vector --add-opens java.base/java.util=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED -cp target/benchmarks.jar io.github.maps.bench.CodecCsrBenchmark
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar CodecCsrBenchmark -prof gc

# Mutable key-absorbing Suffix-HOPE StringArtWormholeMap benchmark (ART-fold vs. pre-sampled bulk/dynamic)
java --add-modules jdk.incubator.vector --add-opens java.base/java.util=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED -cp target/benchmarks.jar io.github.maps.bench.StringArtWormholeBenchmark
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar StringArtWormholeBenchmark -prof gc

# Adaptive Burst-ART (BurstArtMap: Arena ART + TAG_NODEWH burst leaf) JOL & JMH benchmark
java --add-modules jdk.incubator.vector --add-opens java.base/java.util=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED -cp target/benchmarks.jar io.github.maps.bench.BurstArtBenchmark 65536
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar BurstArtBenchmark -prof gc

# Pure Arena-ART node-geometry study (Node8 SWAR, Node32 SIMD, Node64P/128P POPCNT, Node64V)
java --add-modules jdk.incubator.vector --add-opens java.base/java.util=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED -cp target/benchmarks.jar io.github.maps.bench.WideArenaArtBenchmark 65536
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar WideArenaArtBenchmark -prof gc

# Workload diversity benchmark (ZIPF_TEXT / ZIPF_URL JOL + Uniform vs. Zipf hits & Early vs. Late misses)
java --add-modules jdk.incubator.vector --add-opens java.base/java.util=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED -cp target/benchmarks.jar io.github.maps.bench.WorkloadDiversityBenchmark
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar WorkloadDiversityBenchmark

# Two-level Map<String, Map<String, Object>> benchmark (16k×4, 1k×64, 64×1k)
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar TwoLevelMapBenchmark -prof gc

# Concurrent ordered map benchmark (1/4/8 threads) & JOL memory comparison
java --add-modules jdk.incubator.vector -cp target/benchmarks.jar io.github.maps.bench.ConcurrentOrderedMapBenchmark
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar ConcurrentOrderedMapBenchmark -t 8 -prof gc

# On-disk B+-Tree vs. ROART vs. Hybrid Disk-ART vs. LSM-Tree benchmark (FileChannel vs. FFM Mmap, warm vs. evicting BufferPool)
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar DiskBPlusTreeBenchmark -prof gc

# URL key compression benchmark (B+-Tree / ROART / Hybrid Disk-ART / LSM-Tree × Raw UTF-8 / HOPE / Suffix-HOPE)
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar DiskUrlHopeBenchmark -prof gc

# Single suite or variant filter
java -jar target/benchmarks.jar MapAccessBenchmark \
     -p variant=JDK_HASH_MAP,SWISS_HASH_MAP,ELASTIC_HASH_MAP,FUNNEL_HASH_MAP -prof gc
```

---

## Adding a New `Map` Variant

1. (Recommended) Create a Lean 4 formal model under `formal/<name>/` and prove invariants + optimization rewrites.
2. Implement `java.util.Map<K, V>` under `src/main/java/io/github/maps/impl/<name>/`.
3. Register the variant in [`MapVariant`](src/main/java/io/github/maps/variant/MapVariant.java) and add it to the `@Param` lists in the JMH benchmark classes (`MapAccessBenchmark`, `MapIterationBenchmark`, `MapConstructionAndAllocationBenchmark`, and `MapMutationBenchmark` if mutable).
4. Add targeted/fuzz unit tests under `src/test/java/io/github/maps/impl/<name>/`, run `mvn clean package`, and measure with JOL + JMH `-prof gc`.

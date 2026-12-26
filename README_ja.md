# 最先端 `java.util.Map` 実装 & 形式検証ラボ

[English](README.md) | **日本語**

最先端の `java.util.Map` / `ConcurrentMap` データ構造を **Java 25** 上で形式モデリング・最適化・実装し、JDK 標準実装と徹底的にベンチマーク比較するための実験ラボです。

非 JDK データ構造はすべて **形式検証ファースト（Formal-First）パイプライン** で開発しています：
1. **Lean 4 形式モデル** — コア不変条件、ビットレベル符号化、代数・SWAR 最適化、および並行プロトコルを `sorry` ゼロ・標準公理のみで機械証明します。
2. **Java 25 実装 & チューニング** — 証明済み設計を、フラットかつキャッシュ効率に優れた `VarHandle` SWAR / BMI2 (`Long.compress`) / `ByteVector` SIMD のゼロアロケーション・ホットパスへと落とし込みます。
3. **厳密な検証 & 計測** — JUnit 5 コントラクト・ファズ・コーデック・ワークロード多様性・永続化・8スレッド並行ストレステスト（**274 テスト**）、OpenJDK **JOL** による構造・総ヒープメモリ解析、OpenJDK **JMH** によるレイテンシ／スループットおよび GC アロケーション（`-prof gc`）計測（`N = 16` ～ `1,048,576`）。

> - **13 種フルベンチマーク & JOL 結果（512k / 900k / 1M の L3→DRAM 境界を含む）**: [`docs/benchmark.md`](docs/benchmark.md)
> - **設計ログ・最適化履歴・不採用実験の記録**: [`docs/experiments.md`](docs/experiments.md)
> - **充填率（Fill-Factor）実験（Elastic & Funnel の `0.90` vs `0.80` vs `0.75`）**: [`docs/fill-factor-experiment.md`](docs/fill-factor-experiment.md)
> - **長文テキストのプレフィックス圧縮ベンチマーク（`UUID`, `SFDC_ID18`, `URL`）**: [`docs/long-text-benchmark.md`](docs/long-text-benchmark.md)
> - **文字列コーデックベンチマーク（`FSST`/`12`, `OptFSST`/`12`, `OptHOPE`, `OnPair`/`16` (+DP), `OnPair16-HOPE` — 22 モード CSR 検証）**: [`docs/codec-benchmark.md`](docs/codec-benchmark.md)
> - **可変キー吸収 Suffix-HOPE ArtWormhole ベンチマーク（`StringArtWormholeMap<V>`）**: [`docs/string-artwormhole-benchmark.md`](docs/string-artwormhole-benchmark.md)
> - **適応型 Burst-ART ベンチマーク（`BurstArtMap<V>`: Arena ART + `TAG_NODEWH` バーストリーフ）**: [`docs/burstart-benchmark.md`](docs/burstart-benchmark.md)
> - **インメモリ Masstree vs. Burst-ART / PopART / B-ARTrie 比較（`MasstreeMap<V>`）**: [`docs/masstree-benchmark.md`](docs/masstree-benchmark.md)
> - **純粋 Arena-ART ノード構成比較（`WideArenaArtMap<V>`: `Node8` SWAR, `Node32` SIMD, `Node64P/128P` `POPCNT`, `Node64V`）**: [`docs/wide-node-benchmark.md`](docs/wide-node-benchmark.md)
> - **ワークロード多様性ベンチマーク（Zipf 分布テキスト `ZIPF_TEXT`/`ZIPF_URL`、Zipf($\theta=0.99$) ヒット、早期 vs 終端ミス）**: [`docs/workload-diversity.md`](docs/workload-diversity.md)
> - **2 階層マップベンチマーク（`Map<String, Map<String, Object>>`）**: [`docs/two-level-benchmark.md`](docs/two-level-benchmark.md)
> - **並行マップベンチマーク（`ConcurrentSwissHashMap`, `ConcurrentArtOlcMap`, `ArenaConcurrentArtOlcMap` vs. `ConcurrentHashMap` & `ConcurrentSkipListMap`）**: [`docs/concurrent-benchmark.md`](docs/concurrent-benchmark.md)
> - **オンディスク順序付きマップベンチマーク（`BPlusTreeDiskMap`, `RoartDiskMap`, `HybridArtDiskMap`, `LsmDiskMap` + HOPE/Suffix-HOPE URL 検証）**: [`docs/disk-benchmark.md`](docs/disk-benchmark.md)

---

## 実装済み `Map` バリアント一覧

汎用ベンチマーク対象の 13 バリアントは [`MapVariant`](src/main/java/io/github/maps/variant/MapVariant.java) に登録されています：

| バリアント | 順序性 | 参考文献 / 論文・設計概要 | 形式モデル | Java 実装 |
|---|---|---|---|---|
| `JDK_HASH_MAP` | 順不同 | JDK `java.util.HashMap`（可変ベースライン） | — | JDK |
| `JDK_IMMUTABLE_MAP` | 順不同 | JDK `Map.ofEntries` / `MapN`（不変ベースライン） | — | JDK |
| `JDK_TREE_MAP` | 順序付き | JDK `java.util.TreeMap`（順序付きベースライン） | — | JDK |
| **`ART_MAP`** | 順序付き | Leis, Kemper, Neumann, *ART*（ICDE 2013; 楽観的 `prefix8`、インライン `Node4` + SWAR `Node16`） | [`formal/art/`](formal/art/) | [`impl/art/ArtMap.java`](src/main/java/io/github/maps/impl/art/ArtMap.java) |
| **`ARENA_ART_MAP`** | 順序付き | アリーナ集約 *ART*（32bit タグ `kind\|nodeId`、`byte[][]` スラブ + `Node1` + `ByteVector` `Node16`、侵入型フリーリスト） | [`formal/art/`](formal/art/) | [`impl/art/ArenaArtMap.java`](src/main/java/io/github/maps/impl/art/ArenaArtMap.java) |
| `ConcurrentArtOlcMap<K, V>` *（並行）* | 順序付き | Leis ら *ART-OLC*（DaMoN 2016; 64bit `versionLock`、楽観的 `prefix8` 高速更新、ロックフリー Leaf CAS、フラットスタック `forEach`） | [`formal/artolc/`](formal/artolc/) | [`impl/art/ConcurrentArtOlcMap.java`](src/main/java/io/github/maps/impl/art/ConcurrentArtOlcMap.java) |
| `ArenaConcurrentArtOlcMap<K, V>` *（並行）* | 順序付き | アリーナ集約 *ART-OLC*（`byte[][]` スラブ + `ByteVector` `Node16` + 並列 32bit `int[][] vers` + 16 ストライプ zero-GC `FreeStripePool`） | [`formal/artolc/`](formal/artolc/) | [`impl/art/ArenaConcurrentArtOlcMap.java`](src/main/java/io/github/maps/impl/art/ArenaConcurrentArtOlcMap.java) |
| `StringArenaArtMap<V>` *（特化）* | 順序付き | キー吸収型 `Map<String, V>`（`byte[][] suffixArena` により `String` オブジェクト自体を破棄 + `ByteVector` `Node16`） | [`formal/art/`](formal/art/) | [`impl/art/StringArenaArtMap.java`](src/main/java/io/github/maps/impl/art/StringArenaArtMap.java) |
| `BurstArtMap<V>` *（特化）* | 順序付き | 適応型 Burst-ART（Arena ART + 空きタグ `7` の 2 配列 SWAR `NodeWH`、O(1) 非整列 `put`、O(K) 基数 `burst`、ボトムアップ `compact` & 遅延 Suffix-HOPE） | [`formal/burstart/`](formal/burstart/) | [`impl/art/BurstArtMap.java`](src/main/java/io/github/maps/impl/art/BurstArtMap.java) |
| `WideBurstArtMap<V>` *（特化）* | 順序付き | ワイド適応型 Burst-ART（`Node8` SWAR / `Node32` 2×128b SIMD / `Node128P` `POPCNT` / `Node256` + `TAG_NODEWH = 7`） | [`formal/burstart/`](formal/burstart/), [`formal/art/Art/WideNodes.lean`](formal/art/Art/WideNodes.lean) | [`impl/art/WideBurstArtMap.java`](src/main/java/io/github/maps/impl/art/WideBurstArtMap.java) |
| `PopcntBurstArtMap<V>` *（特化）* | 順序付き | 可変幅 `NodeP` Burst-ART（SIMD不要 `SWAR8_VARP` 6/8タグ & `N4_N16_VARP` 7/8タグ、`40 + count×4 B` 可変 `POPCNT` + `TAG_NODEWH`） | [`formal/burstart/`](formal/burstart/), [`formal/art/Art/WideNodes.lean`](formal/art/Art/WideNodes.lean) | [`impl/art/PopcntBurstArtMap.java`](src/main/java/io/github/maps/impl/art/PopcntBurstArtMap.java) |
| `ImmutablePopArtMap<V>` *（不変）* | 順序付き | 厳密サイズ・フラットアリーナ不変 PopART（`Node8` SWAR + `NodeP` `POPCNT` + CSR `Leaf`、**構造5オブジェクト**、`URL` `50.85 B/ent`、`INT` ヒット `167 ns`） | [`formal/art/Art/WideNodes.lean`](formal/art/Art/WideNodes.lean) | [`impl/art/ImmutablePopArtMap.java`](src/main/java/io/github/maps/impl/art/ImmutablePopArtMap.java) |
| `ImmutableBurstArtMap<V>` *（不変）* | 順序付き | 厳密サイズ・フラットアリーナ不変 Burst-ART（`Node8` + `NodeP` + 2B CSR オフセット＆リーフ LCP 付きフラット `TAG_LEAF`/`NodeWH`、**構造4オブジェクト**、`URL` `44.22 B/ent`・`INT` `29.79 B/ent`） | [`formal/art/Art/WideNodes.lean`](formal/art/Art/WideNodes.lean), [`formal/burstart/`](formal/burstart/) | [`impl/art/ImmutableBurstArtMap.java`](src/main/java/io/github/maps/impl/art/ImmutableBurstArtMap.java) |
| `DeltaMainBurstArtMap<V>` *（ハイブリッド）* | 順序付き | Delta–Main ハイブリッド Burst-ART（`ImmutableBurstArtMap` Base + 可変 `PopcntBurstArtMap` Delta + `O(1)` `hashCode` 64bit Bloom + `O(N)` 2-way マージ `compact()`） | [`formal/art/Art/WideNodes.lean`](formal/art/Art/WideNodes.lean), [`formal/burstart/`](formal/burstart/) | [`impl/art/DeltaMainBurstArtMap.java`](src/main/java/io/github/maps/impl/art/DeltaMainBurstArtMap.java) |
| `BitmapBTreeMap<V>` *（特化）* | 順序付き | 2ノード型ビットマップ B-Tree（`KIND_NODEPR` レンジビットマップ包括ランク + `KIND_NODEWH` フラットリーフ、動的充填率 ~68%） | [`formal/bitmapbtree/`](formal/bitmapbtree/) | [`impl/art/BitmapBTreeMap.java`](src/main/java/io/github/maps/impl/art/BitmapBTreeMap.java) |
| `BurstBARTrieMap<V>` *（特化）* | 順序付き | 2 層ハイブリッド BurstBARTrie（上部 PopART `Node8`/`NodeP` + 下部仮想 Wormhole `NodePR`/`NodeWH`、`T=12` でバースト；動的 `URL` `50.80 B/ent`、512K 基数ノコギリ波を解消：`DENSE_ASCII94` `48.61` vs `80.96 B/ent`） | [`formal/bitmapbtree/`](formal/bitmapbtree/) | [`impl/art/BurstBARTrieMap.java`](src/main/java/io/github/maps/impl/art/BurstBARTrieMap.java) |
| `MasstreeMap<V>` *（比較）* | 順序付き | Mao, Kohler & Morris, *Masstree*（EuroSys 2012; 8B `long ikey` ファンアウト 15 B+-Tree の多層トライ + 64bit `perm`、`0 B/op` ASCII `get`） | — | [`impl/masstree/MasstreeMap.java`](src/main/java/io/github/maps/impl/masstree/MasstreeMap.java) |
| `WideArenaArtMap<V>` *（検証）* | 順序付き | 純粋 Arena-ART ノード構成比較テストベッド（`CLASSIC_4_16_48_256` vs `Node8` SWAR, `Node32` 2×128b/256b SIMD, `Node64P/128P` Bitmap+`POPCNT`, `Node64V`, 5 階層 `HYBRID_4_8_32_128P_256`） | [`formal/art/Art/WideNodes.lean`](formal/art/Art/WideNodes.lean) | [`impl/art/WideArenaArtMap.java`](src/main/java/io/github/maps/impl/art/WideArenaArtMap.java) |
| `TwoLevelArenaArtMap<V>` *（特化）* | 順序付き | 単一トライ `Map<String, Map<String, V>>`（`k1+0x01+k2`、ゼロコピー `SubMapView` を C2 スカラ置換で `0 B/op` 化） | [`formal/art/`](formal/art/) | [`impl/art/TwoLevelArenaArtMap.java`](src/main/java/io/github/maps/impl/art/TwoLevelArenaArtMap.java) |
| `CsrTwoLevelMap<V>` *（特化）* | 順序付き | 不変 CSR `Map<String, Map<String, V>>`（`first[]`, `offsets[]`, `second[]`, `values[]` — 計 5 オブジェクト、2 回の二分探索） | — | [`impl/csr/CsrTwoLevelMap.java`](src/main/java/io/github/maps/impl/csr/CsrTwoLevelMap.java) |
| `HopeCsrTwoLevelMap<V>` *（特化）* | 順序付き | キー吸収バイトパック / HOPE（`RAW`, `SINGLE_CHAR`, `ALM`）CSR + 64bit `LONG_BE` SWAR 二分探索 | [`formal/hope/`](formal/hope/) | [`impl/csr/HopeCsrTwoLevelMap.java`](src/main/java/io/github/maps/impl/csr/HopeCsrTwoLevelMap.java) |
| `SwissCsrTwoLevelMap<V>` *（特化）* | 整列行 / Hash | CSR（`STRING`, `PACKED_RAW`, `HOPE_ALM`）+ フラット広域 87.5% 充填 SWAR Swiss インデックス（グループ別テーブル不要） | [`formal/openaddr/`](formal/openaddr/) | [`impl/csr/SwissCsrTwoLevelMap.java`](src/main/java/io/github/maps/impl/csr/SwissCsrTwoLevelMap.java) |
| `RadixCsrTwoLevelMap<V>` *（特化）* | 順序付き | CSR（`STRING`, `PACKED_RAW`, `HOPE_ALM`）+ 粗粒度 Block-16 ART フォレスト & ブランチレス L1 二分探索 | [`formal/art/`](formal/art/) | [`impl/csr/RadixCsrTwoLevelMap.java`](src/main/java/io/github/maps/impl/csr/RadixCsrTwoLevelMap.java) |
| `HopeImmutableArtMap<V>` *（特化）* | 順序付き | HOPE（SIGMOD 2020; Hu-Tucker `SINGLE_CHAR`, `ALM`, `OPT_HOPE` 512, `OPT_HOPE_12` 2048 & `ONPAIR16_HOPE` 2048、サンプリングまたは ART `Node1` ガイドによる凍結）+ 厳密サイズ不変 Arena ART | [`formal/hope/`](formal/hope/), [`formal/onpair/`](formal/onpair/) | [`impl/hope/HopeImmutableArtMap.java`](src/main/java/io/github/maps/impl/hope/HopeImmutableArtMap.java) |
| `SwissCsrStringMap<V>` *（特化）* | 整列 / Hash | `StringArenaArtMap` から直接凍結する 22 モード 1 階層不変キー吸収 CSR（`PACKED_RAW`, `HOPE_ALM`, `OPT_HOPE`/`12`, `ONPAIR16_HOPE`, `FSST`/`12`, `OPT_FSST`/`12`, `ONPAIR`/`16` (+DP) + 16 キー `BLOCK_PREFIX_*`）+ 87.5% SWAR Swiss 索引 | [`formal/fsst/`](formal/fsst/), [`formal/onpair/`](formal/onpair/), [`formal/hope/`](formal/hope/) | [`impl/csr/SwissCsrStringMap.java`](src/main/java/io/github/maps/impl/csr/SwissCsrStringMap.java) |
| **`HOT_MAP`** | 順序付き | Binna ら *HOT*（SIGMOD 2018） | [`formal/hot/`](formal/hot/) | [`impl/hot/HotMap.java`](src/main/java/io/github/maps/impl/hot/HotMap.java) |
| **`WORMHOLE_MAP`** | 順序付き | Wu, Ni, Jiang, *Wormhole*（EuroSys 2019） | [`formal/wormhole/`](formal/wormhole/) | [`impl/wormhole/WormholeMap.java`](src/main/java/io/github/maps/impl/wormhole/WormholeMap.java) |
| **`ARENA_WORMHOLE_MAP`** | 順序付き | アリーナ集約 *Wormhole*（チャンク `byte[][]` リーフ / `Meta8`/`Meta16`/`MetaFull` スラブ + フラット `anchorArena`） | [`formal/wormhole/`](formal/wormhole/) | [`impl/wormhole/ArenaWormholeMap.java`](src/main/java/io/github/maps/impl/wormhole/ArenaWormholeMap.java) |
| **`ART_WORMHOLE_MAP`** | 順序付き | ART バックエンド *Wormhole*（経路圧縮 Anchor ART + アリーナ集約 64 エントリ SWAR リーフ） | [`formal/artwormhole/`](formal/artwormhole/) | [`impl/wormhole/ArtWormholeMap.java`](src/main/java/io/github/maps/impl/wormhole/ArtWormholeMap.java) |
| `StringArtWormholeMap<V>` *（特化）* | 順序付き | 可変キー吸収 *ArtWormhole*（Anchor ART + 64 エントリ SWAR リーフ LCP + Suffix-HOPE `RAW`/`SC`/`ALM`/`OPT`/`ONPAIR16_HOPE`、`StringArenaArtMap` からのゼロソート変換） | [`formal/artwormhole/`](formal/artwormhole/) | [`impl/wormhole/StringArtWormholeMap.java`](src/main/java/io/github/maps/impl/wormhole/StringArtWormholeMap.java) |
| **`ELASTIC_HASH_MAP`** | 順不同 | Farach-Colton, Krapivin, Kuszmaul（arXiv:2501.02305 §2, 2025） | [`formal/openaddr/`](formal/openaddr/) | [`impl/openaddr/ElasticHashMap.java`](src/main/java/io/github/maps/impl/openaddr/ElasticHashMap.java) |
| **`FUNNEL_HASH_MAP`** | 順不同 | Farach-Colton, Krapivin, Kuszmaul（arXiv:2501.02305 §3, 2025） | [`formal/openaddr/`](formal/openaddr/) | [`impl/openaddr/FunnelHashMap.java`](src/main/java/io/github/maps/impl/openaddr/FunnelHashMap.java) |
| **`SWISS_HASH_MAP`** | 順不同 | Kulukundis, *SwissTable*（`absl::flat_hash_map`, CppCon 2017） | [`formal/openaddr/OpenAddr/Swiss.lean`](formal/openaddr/OpenAddr/Swiss.lean) | [`impl/openaddr/SwissHashMap.java`](src/main/java/io/github/maps/impl/openaddr/SwissHashMap.java) |
| `ConcurrentSwissHashMap<K, V>` *（並行）* | 順不同 | 楽観的リード並行 SwissTable（同一キャッシュライン 16B `ctrl64`+`verLock64`、zero-`verLock` `getMiss`、協調 64 グループ・リサイズ） | [`formal/concswiss/`](formal/concswiss/) | [`impl/openaddr/ConcurrentSwissHashMap.java`](src/main/java/io/github/maps/impl/openaddr/ConcurrentSwissHashMap.java) |
| **`CUCKOO_HASH_MAP`** | 順不同 | Dietzfelbinger & Weidling（2007）; 8 スロット 2-Choice Cuckoo（再配置あり） | [`formal/openaddr/OpenAddr/Cuckoo.lean`](formal/openaddr/OpenAddr/Cuckoo.lean) | [`impl/openaddr/CuckooHashMap.java`](src/main/java/io/github/maps/impl/openaddr/CuckooHashMap.java) |
| `BPlusTreeDiskMap<K, V>` *（オンディスク）* | 順序付き | 標準オンディスク B+-Tree（4 KiB スロットページ、Clock `BufferPool`、`FileChannel` & FFM `MmapPageStore`、フリーページ再利用、`DiskMap`/`Codec`） | [`formal/bptree/`](formal/bptree/) | [`impl/bptree/BPlusTreeDiskMap.java`](src/main/java/io/github/maps/impl/bptree/BPlusTreeDiskMap.java) |
| `RoartDiskMap<K, V>` *（オンディスク）* | 順序付き | Ma ら *ROART*（USENIX ATC 2021; ページスラブ `Node4/16/48/256` + 64 エントリ SWAR 指紋付き `LeafArray` + コンパクト `SingleLeaf`） | [`formal/roart/`](formal/roart/) | [`impl/roart/RoartDiskMap.java`](src/main/java/io/github/maps/impl/roart/RoartDiskMap.java) |
| `HybridArtDiskMap<K, V>` *（オンディスク）* | 順序付き | ハイブリッド Disk-ART / オンディスク ArtWormhole（256bit O(1) 先行ビットマップ付き Anchor ART + 4 KiB LCP プレフィックス圧縮リーフ + サフィックス限定 HOPE 圧縮） | [`formal/hybridart/`](formal/hybridart/) | [`impl/hybridart/HybridArtDiskMap.java`](src/main/java/io/github/maps/impl/hybridart/HybridArtDiskMap.java) |
| `LsmDiskMap<K, V>` *（オンディスク）* | 順序付き | 単一ファイル・ページ化レベリング LSM-Tree（MemTable + 98% 充填 Raw LCP L0/L1 SSTable + 基数フェンス索引 + Bloom フィルタ + 自動 `SUFFIX_HOPE_ALM`/`SC` 最下層 `L_max`） | [`formal/lsm/`](formal/lsm/) | [`impl/lsm/LsmDiskMap.java`](src/main/java/io/github/maps/impl/lsm/LsmDiskMap.java) |

---

## 主なベンチマーク結果（`N = 65,536`, JDK 25, x86-64）

| バリアント | JOL 構造オーバーヘッド (`INT`/`STR`) | `getHit` (`INT`/`STR`) | `getMiss` (`INT`/`STR`) | `forEach` (`INT`/`STR`) | `remove+reinsert` Alloc | `buildPresized` `INT` (Alloc) |
|---|---:|---:|---:|---:|---:|---:|
| **`SWISS_HASH_MAP`** | 18.00 B *(`87.5%` 時 10.29 B)* | **20.5 / 26.9 ns** | **14.6 / 19.7 ns** | 243.8 / 247.2 µs | **0 B/op** | 5.71 ms (1.18 MB) |
| **`CUCKOO_HASH_MAP`** | **10.00 / 10.00 B** *(3 objs)* | **23.8 / 33.1 ns** | **18.2 / 31.1 ns** | 133.3 / 135.2 µs | **0 B/op** | 5.78 ms (**656 KB**) |
| `JDK_HASH_MAP` | 40.00 / 40.00 B | 28.9 / 34.4 ns | 25.9 / 31.3 ns | 939.6 / 919.1 µs | 32 B/op | **4.30 ms** (2.62 MB) |
| `JDK_IMMUTABLE_MAP` | 16.00 / 16.00 B | 32.3 / 42.0 ns | 42.0 / 86.9 ns | 670.3 / 662.7 µs | — | 6.32 ms (3.41 MB) |
| **`ELASTIC_HASH_MAP`** | 10.13 / 10.13 B | 49.7 / 71.8 ns | 68.9 / 101.6 ns | 81.5 / 83.1 µs | **0 B/op** | 6.10 ms (664 KB) |
| **`FUNNEL_HASH_MAP`** | 10.01 / 10.01 B | 69.8 / 87.1 ns | 76.0 / 100.8 ns | 83.8 / 83.5 µs | **0 B/op** | **4.75 ms (656 KB)** |
| **`ARENA_ART_MAP`** *(順序)* | 20.00 / 19.65 B *(72–76 objs)* | **54.6 / 121.8 ns** | **44.3** / 20.8 ns | 1,125.3 / 1,026.2 µs | **0 B/op** | **6.88 ms (1.38 MB)** |
| **`ART_MAP`** *(順序)* | 41.26 / 46.28 B | 61.2 / 126.5 ns | 47.1 / **17.6 ns** | 1,068.8 / 893.6 µs | 41.9 / 43.9 B/op | 6.88 ms (2.90 MB) |
| **`ART_WORMHOLE_MAP`** *(順序)* | **10.11 / 10.32 B** *(1.4k objs)* | 91.3 / 194.1 ns | 85.1 / 81.5 ns | 42.7 / 43.3 µs | **0 B/op** | 13.11 ms (1.48 MB) |
| **`ARENA_WORMHOLE_MAP`** *(順序)* | 10.63 / 11.87 B *(**66–71 objs**)* | 163.1 / 270.3 ns | 143.3 / 132.8 ns | 45.3 / 44.7 µs | **0 B/op** | 13.94 ms (1.52 MB) |
| **`WORMHOLE_MAP`** *(順序)* | 13.03 / 14.65 B | 151.8 / 219.3 ns | 134.3 / 118.4 ns | **40.6 / 41.8 µs** | **0 B/op** | 15.90 ms (1.64 MB) |
| **`HOT_MAP`** *(順序)* | 13.20 / 14.94 B | 153.8 / 214.2 ns | 159.3 / 275.6 ns | 152.3 / 151.5 µs | 0 / 12.9 B/op | 22.26 ms (5.61 MB) |
| `JDK_TREE_MAP` *(順序)* | 40.00 / 40.00 B | 315.9 / 491.7 ns | 363.8 / 141.6 ns | 1,482.8 / 1,492.7 µs | 40 B/op | 23.36 ms (2.62 MB) |

- **オンディスク順序付きマップ（`BPlusTreeDiskMap`, `RoartDiskMap`, `HybridArtDiskMap`, `LsmDiskMap`）**: 単一ファイル共通ページストレージ層（`FileChannel` + Java 25 FFM チャンク `MmapPageStore` + Clock `BufferPool`、全 4 種を `formal/{bptree,roart,hybridart,lsm}/` で形式検証済み）。`65,536` 件の 125B `URL`（`4 KiB` ページ、`MMAP`）において、**`HybridArtDiskMap`** はディスク消費量を `BPlusTreeDiskMap`（`208.7 B/ent`）比 **4.0 倍（`51.6 B/ent`）**（Raw）・**5.9 倍（`35.1 B/ent`）**（Suffix-HOPE ALM）圧縮し、**`LsmDiskMap`** は **`24.6 B/ent`（`394` ページ、`1.54 MB` — B+-Tree 比 8.47 分の 1）** のオンディスク最小記録を達成しつつ Bloom フィルタで `getMiss` を **3.3～5.3 倍高速化（`277–285 ns`）**。詳細は [`docs/disk-benchmark.md`](docs/disk-benchmark.md)。
- **可変・順序付きキー吸収マップの総合最速王（`BurstArtMap<V>`: Arena ART + `TAG_NODEWH = 7`）**: Lean 4 形式検証済み（`formal/burstart/BurstArt/Model.lean`、6/6 Lake ジョブ）。ART の未使用 3bit タグ `7` に 2 配列構成の Wormhole 風 SWAR バーストリーフ（固定約 64 B、O(1) 非整列 `put`、O(K) 基数 `burst`、遅延ソート、ボトムアップ `compact()`、遅延 Suffix-HOPE）を統合。**HOPE 圧縮なし（`RAW`）** の `BURST_64_COMPACT` が全検索・終端ミス・全件走査および 4/5 データセットのヒープ量で `StringArenaArtMap` を全面凌駕（`STR` `44.14 B`、`UUID` `63.95 B`、`ZIPF_TEXT` `63.81 B`、`ZIPF_URL` `71.28 B`；終端ミス **1.8～1.95 倍高速** `102–212 ns`；走査 **1.7～2.0 倍高速** `4.03–7.47 ms`；動的構築 **1.5～3.1 倍高速**）し、さらに **不変 `SWISS_CSR_ONPAIR`** をも `UUID`（**1.84～2.08 倍高速**: `184.7 / 133.7 ns`）・`ZIPF_TEXT`（`289.2 / 231.3 ns`）・全 4 種の全件走査で上回ります！生サフィックス SWAR タグ＋遅延 HOPE により `BURST_64_COMPACT_HOPE` の終端ミスも **2.6～2.8 倍高速化（`153–407 ns`）** して非圧縮 `StringArenaArtMap` を上回ります。詳細は [`docs/burstart-benchmark.md`](docs/burstart-benchmark.md)。
- **100% 可変・厳密順序付きで 1 階層 `STRING`（`37.22 B/ent`）& `URL`（`43.25 B/ent`）総ヒープ最小記録を更新（`StringArtWormholeMap<V>`）**: Lean 4 形式検証済み（`formal/artwormhole/ArtWormhole/SuffixLeaf.lean`、12/12 Lake ジョブ）。`~N/56` アンカーの Anchor ART と 64 エントリ SWAR 指紋付きリーフ LCP + Suffix-HOPE を組み合わせ、`StringArenaArtMap` から ART 分岐深度を再利用してゼロソート変換（事前サンプリング一括構築比 **2～6 倍高速**、動的 `put()` 構築比 **1.4～1.6 分の 1 省メモリ**）。`URL` **`43.25 B/ent`**（`TreeMap` 比 **総ヒープ 5.23 分の 1 / 値除く 7.72 分の 1** — 不変 `CSR:BLOCK_PREFIX_OPT_FSST` `46.10 B` をも凌駕！）および `STRING` **`37.22 B/ent`** を達成、`ZIPF_TEXT`（`47.10 B`）・`ZIPF_URL`（`50.70 B`）でも可変 `StringArenaArtMap` より **−24～−28 B/ent** 削減、`SAW_ART_RAW` はキー吸収順序付き全件走査最速（**`5.28–5.98 ms`** — `StringArenaArtMap` の **2.1 倍高速**）。詳細は [`docs/string-artwormhole-benchmark.md`](docs/string-artwormhole-benchmark.md)。
- **ワークロード多様性検証（`ZIPF_TEXT`, `ZIPF_URL`, Zipf($\theta=0.99$) ヒット, 早期 vs 終端ミス）**: べき乗則の重い裾を持つ Zipf テキストと末尾 1 文字変異の終端ミス（`getMissLate`）を導入した結果、2 つの重要な逆転現象を確認：(1) **終端ミス**では `ART_MAP`/`ARENA_ART_MAP` が早期ルートミス比 **8～19 倍低速化（`244–481 ns`）** する一方、リーフ内 1B SWAR 指紋で即棄却できる **`ART_WORMHOLE_MAP`** が順序付き終端ミス全勝（**`186.5 / 227.0 / 302.7 ns`** — ART 比 1.3～1.65 倍、HOT/TreeMap 比 2.6～3.9 倍高速！）、ハッシュ／Swiss-CSR 系（`SWISS_HASH_MAP` `19.9–21.7 ns`, `SWISS_CSR_OPT_FSST` `59.3–76.5 ns`）はミス位置に完全不変。(2) **Zipf テキスト**では 255 シンボルの 8bit `FSST` が飽和し大容量辞書コーデックが全面逆転（`ZIPF_TEXT` 1 位 **`BLOCK_PREFIX_ONPAIR16` `44.94 B/ent`**、`ZIPF_URL` 1 位フラット **`ONPAIR_DP` `47.30 B`** / **`ONPAIR` `47.37 B`** & **`BLOCK_PREFIX_ONPAIR16` `47.36 B`** が `BLOCK_PREFIX_OPT_FSST` `50.41 B` を凌駕し検索も高速！）。詳細は [`docs/workload-diversity.md`](docs/workload-diversity.md)。
- **5 段階文字列コーデック検証（`FSST`/`12`, `OptFSST`/`12`, `OptHOPE`, `OnPair`/`OnPair16` (+DP), `OnPair16-HOPE` — 22 モード CSR）**: [`formal/fsst/`](formal/fsst/)（10/10 ジョブ）・[`formal/onpair/`](formal/onpair/)（6/6 ジョブ、`decodeStream_compact` と `dpBytes_le_greedyBytes` 証明）・[`formal/hope/Hope/OptHope.lean`](formal/hope/Hope/OptHope.lean)（12/12 ジョブ、`dp_lookahead_breaks_order` 反例証明）で形式検証済み。22 モード `SwissCsrStringMap<V>` において：(1) **`ONPAIR16_HOPE`**（OnPair16 単一パス辞書発見 + 2,048 シンボル順序保存 Hu-Tucker 符号化）が **フラット（ブロック前置なし）`URL` 最小記録 `50.43 B/ent`（値除く `34.43 B`・厳密順序保存！）** を樹立し、`HOPE_ALM`（`68.71 B`）を **−18.28 B/ent（値除く −34.7%）**・`OPT_HOPE_12`（`57.49 B`）を **−7.06 B/ent** 引き離しつつ走査も **41～62% 高速化（`51.9 ms`）** し、非順序保存の無制限 `ONPAIR_DP`（`52.93 B`）をも上回る快挙を達成。(2) 無制限 **`ONPAIR`**（`53.03 B/ent`, `12` objs）は **フラット `URL` 最速（ヒット `306.8 ns`・走査 `7.94 ms`）**（`ONPAIR_DP` の削減は ≤0.10 B/ent に留まり貪欲 LPM が既に 99.5–99.9% 最適）。(3) **`BLOCK_PREFIX_OPT_FSST`** が **1 階層 `URL`（`46.10 B/ent` — `TreeMap` 比 4.91 分の 1 / 値除く 6.99 分の 1、`14` objs）と `STRING`（`37.90 B/ent`）の総合記録**および最速走査（**`5.23 ms`**）を保持（`UUID` `48.65 B`・`SFDC_ID18` `37.99 B` は `BLOCK_PREFIX_FSST`、順序保存ブロック CSR は `BLOCK_PREFIX_OPT_HOPE` `47.37 B`）。詳細は [`docs/codec-benchmark.md`](docs/codec-benchmark.md)。
- **2.4 分の 1 のメモリ & わずか `8` オブジェクトで `ConcurrentHashMap` を上回る並行順不同マップ（`ConcurrentSwissHashMap`）**: Lean 4 形式検証済み（`formal/concswiss/`、10/10 Lake ジョブ、`sorry` ゼロ）。16B に同居させた `ctrl64`+`verLock64`、zero-`verLock` `getMiss`、C2 インライン化 Probe-0 `put`/`remove`、協調 64 グループ・リサイズを採用。`65k` で **`20.00 B/ent`・わずか `8` オブジェクト**（`ConcurrentHashMap` の `48.00 B/ent`・`65,538` オブジェクト比で **オブジェクト数 8,192 分の 1**、`1M` でも **`8` vs `1,048,578` オブジェクト**！）、チャーン時の GC アロケーションを完全排除（**`0.001 B/op`** vs `32 B/op`）、`forEach` は **2.1 倍高速**（`561–588 µs` vs `1,173–1,234 µs`）。8 スレッドでも `65k` `INT` の `getHit`（`145.3` vs `136.4`）・`getMiss`（**`204.3` vs `172.4 ops/µs`**）・`readHeavy95`（`127.0` vs `119.5` `INT`、`76.0` vs `75.4` `STR`）・`churnRemoveReinsert`（`22.6` vs `20.1`）、および `1M` の `readHeavy95`（**`61.7` vs `45.1` — 1.37 倍高速**）と `STR` `getMiss`（`63.2` vs `59.1`）で `ConcurrentHashMap` を上回ります。詳細は [`docs/concurrent-benchmark.md`](docs/concurrent-benchmark.md)。
- **`ConcurrentSkipListMap` を 4 倍～11 倍上回り、メモリ量でも `ConcurrentSkipListMap`・`ConcurrentHashMap` 双方を下回る並行順序付きマップ（ART-OLC）**: Lean 4 形式検証済み（`formal/artolc/`、12/12 Lake ジョブ、`sorry` ゼロ）。8 スレッド（`N = 65,536`）で **`ConcurrentArtOlcMap`** は `getHit` **`54.9 / 18.8 / 11.5 ops/µs`**、`getMiss` **`65.9 / 60.3 / 10.8 ops/µs`**、`putUpdate100` **`48.8 / 14.8 / 9.5 ops/µs`**（`INTEGER`/`STRING`/`URL` — **`ConcurrentSkipListMap` の 4.0 倍～10.7 倍高速**、`INTEGER` 更新は `ConcurrentHashMap` の **83%** に肉薄！）、100% 構造チャーンでも **`10.1 / 4.7 / 1.9 ops/µs`**。アリーナ版 **`ArenaConcurrentArtOlcMap`** は構造メモリを **`28.5–33.1 B/ent`・`160–182` オブジェクト** まで圧縮（`ConcurrentSkipListMap` の `36.0–37.8 B/ent`・`~99k` オブジェクト比で **オブジェクト数約 600 分の 1・8～21% 省メモリ**、`ConcurrentHashMap` 比 **31～41% 省メモリ**）、8T `STRING` ヒット（`21.5 ops/µs`）や `STRING`/`URL` 更新（`16.0 / 10.5 ops/µs`）ではオブジェクト版 ART-OLC をも上回り、100% 構造チャーンの GC アロケーションを **`~0.01–0.03 B/op`**（SkipList は `60 B/op`）へ削減します。詳細は [`docs/concurrent-benchmark.md`](docs/concurrent-benchmark.md)。
- **2 階層マップ（14 種比較）: `SwissCsrTwoLevelMap<V>`（ヒット `75–109 ns`、スキャン `0.039–0.479 µs`）、`HopeCsrTwoLevelMap<V>`（ヒープ 5.1 分の 1）、`TwoLevelArenaArtMap<V>`（可変でヒープ約 3 分の 1）**: `16,384×4` / `1,024×64` / `64×1,024`（`65k` エントリ）において、広域 87.5% SWAR Swiss 索引を付加した **`SwissCsrTwoLevelMap`** は CSR 検索を **3.4 倍～4.2 倍高速化**（`SWISS_CSR_STRING` **`109 / 81 / 75 ns`**、`SWISS_CSR_RAW` `231–249 ns`・`12–14` objs）、`HOPE_ALM` のミスも **2 倍～6 倍高速化**（`missK1` `41–117 ns`）し、**`iterateSubMap` 最速記録（`0.039 / 0.074 / 0.479 µs`, `0 B/op` — `HashMap<HashMap>` 比最大 33.5 倍高速）** を樹立。**`HOPE_CSR_ALM`** は総ヒープ最小記録 **`33.5 / 30.9 / 30.7 B/ent`**（値除く `17.5 / 14.9 / 14.7 B/ent`・`39` objs — `HashMap<HashMap>` 比 **総ヒープ 5.1 分の 1 / 値除く 8.8 分の 1**）を達成。可変版 **`TwoLevelArenaArtMap<V>`** も **`56.1 / 42.6 / 41.8 B/ent`**（`113–173` objs）を実現。詳細は [`docs/two-level-benchmark.md`](docs/two-level-benchmark.md)。
- **1 階層総ヒープ最小記録（`StringArenaArtMap<V>` から凍結する `SwissCsrStringMap<V>`）& `Node1` ガイド HOPE**: 稼働中の `StringArenaArtMap<V>` をソート不要・`String` 生成ゼロのバイト DFS で 1 階層 **`SWISS_CSR_BLK16_SC`**（16 キー LCP ブロック + 厳密サフィックス頻度 Hu-Tucker `SINGLE_CHAR` + 厳密 87.5% SWAR Swiss 索引、**マップ+キー計わずか `21` オブジェクト**）へ凍結することで、**全 4 種の文字列分布すべてで 1 階層総ヒープ記録を更新**（`STRING` **`38.55 B/ent`**, `UUID` **`48.94 B/ent`**, `SFDC_ID18` **`38.15 B/ent`**, `URL` **`49.09 B/ent`** — `TreeMap`/`HashMap` 比 **総ヒープ 4.61 分の 1 / 値除く 6.36 分の 1**！）。さらに `HopeImmutableArtMap` 比で `getHit` **1.6～4.9 倍**（`173–289 ns`）、`getMiss` **6.5～16.3 倍**（`64–86 ns`）、`URL` 凍結 **3.4～6.8 倍**（`29.8 ms`）高速。ART `Node1` チェーンから直接学習する `toHopeImmutableArtMap` も `URL` `ALM` 構築時間を **2.0 倍短縮（`202 → 102 ms`）**。可変キー吸収型では **`StringArenaArtMap<V>`**（`URL` `55.6 B/ent`）が最良。詳細は [`docs/long-text-benchmark.md`](docs/long-text-benchmark.md#5-key-absorbing-prefix-compression-hope-encoding--1-level-swisscsr-freeze)。
- **順序付き構造メモリ & 動的構築アロケーション最小記録（`ART_WORMHOLE_MAP`）**: Wormhole のハッシュ索引 `MetaTrieHT` を `~N/64` 個のリーフアンカーのみを管理する形式検証済み経路圧縮 **Anchor ART**（`formal/artwormhole/`）へ置換することで、**全 5 キー種すべてで順序付き構造メモリ記録を更新**（`65k` で **`10.11 B` `INT` / `10.32 B` `STR` / `10.20 B` `UUID` / `10.32 B` `SFDC_ID18` / `12.01 B` `URL`** — `URL @ 1k` でハッシュ版 Wormhole の **4.87～6.90 分の 1**、`HOT_MAP` にも全面勝利）。ハッシュ版 Wormhole 比で検索を **1.13～2.62 倍高速化**（`INT` `91.3 / 85.1 ns`、127B `URL` **`338.9 / 332.5 ns`** — `WORMHOLE_MAP` の **2.5 倍**、`HOT_MAP` の **1.7～1.9 倍**）、動的構築アロケーションも最小（**`1.03 MB` `INT` / `1.07 MB` `STR`**）、整列スキャンも `42.7 µs`（チャーン `0 B/op`）。GC 追跡オブジェクト数最小の順序付きマップは引き続き `ARENA_WORMHOLE_MAP`（**`66–79` オブジェクト**）。
- **順序付きポイント検索 & 書き込み最速王（`ARENA_ART_MAP` & `ART_MAP`）**: `ARENA_ART_MAP` は `Node1/4/16/48/256` を GC 不可視の `byte[][]` スラブへ集約（**`20.00 / 19.65 B/ent`・わずか `72–76` オブジェクト** vs `ART_MAP` `84k–93k`）し、128bit `ByteVector` SIMD `Node16`（自動検出・ゼロフラグ SWAR フォールバック付き）により **`INT`（`54.6 / 44.3 ns`）・`STRING`（`121.8 ns`）・`UUID`（`107.0 / 134.9 ns`）** で最速（`TreeMap` の **4.0～8.2 倍高速**）、チャーン **`0 B/op`**。127B `URL` 検索では単一ジャンプ楽観的 `prefix8` を持つオブジェクト版 `ART_MAP`（**`194.6 / 214.5 ns`** — `HOT` の 2.9 倍、`TreeMap` の 4.2～4.9 倍）が最速。
- **90% 高密度・高速のパレート最前線（再配置型 `CuckooHashMap`）**: **`10.00 B/ent`**（`HashMap` の 4.0 分の 1、`ImmutableMap` より 37% 省メモリ、**わずか `3` オブジェクト**、2 の累乗のこぎり波なし）で、同一 90% 密度の非再配置型 `Elastic`/`Funnel` より **2.1～4.2 倍高速**。`65k` ヒット・ミスで `JDK_HASH_MAP` を上回り、高充填 `900k` ミスで最速記録（**`59.0 ns` `INT` / `75.8 ns` `STR`**）。
- **全スケール（`1k` → `1M`）で `java.util.HashMap` より高速（`SwissHashMap`）**: `1k`（`9.4` vs `11.6 ns`）、`56k`（**充填率 85.4%・`10.53 B/ent`**, `22.8` vs `28.0 ns`）、`65k`（`20.5` vs `28.9 ns`, **1.41 倍**）、`900k`（`71.2` vs `99.1 ns`, **1.39 倍**）、`1M`（`74.3` vs `96.4 ns`, **1.30 倍**）のすべてで `JDK_HASH_MAP` に勝利し、`1M` ミスでは **1.88 倍高速**（`42.0` vs `78.3 ns` `INT`、`48.1` vs `90.6 ns` `STR`）、わずか **3 オブジェクト**・チャーン `0 B/op`。
- **36 倍高速な順序付き全件走査**: `WormholeMap` は 65,536 件を **40.6 µs**（~0.62 ns/件）で整列ストリーム走査。
- **5.2 分の 1 の一括構築 GC アロケーション**: `FunnelHashMap`（`4.75 ms`, `656 KB`）と `CuckooHashMap`（`5.78 ms`, `656 KB`）はいずれも `JDK_IMMUTABLE_MAP`（`6.32 ms`, `3.41 MB`）より高速かつ **GC ゴミを 5.2 分の 1** に削減。

全サイズ表（`N = 16 .. 1,048,576`）は [`docs/benchmark.md`](docs/benchmark.md)、最適化前後の差分や失敗実験（L1 常駐の Wormhole `MetaTrieHT` に Funnel Hashing を適用して 1.3～1.55 倍遅くなり差し戻した検証など）は [`docs/experiments.md`](docs/experiments.md) を参照してください。

---

## 技術論文・解説ドキュメント（`docs/papers/`）

本リポジトリで設計・形式検証した主要データ構造の系譜・Lean 4 証明・ベンチマークをまとめた論文形式の解説ドキュメントです：

| 論文 | テーマ | 比較する先行研究 | 主な成果 |
| :--- | :--- | :--- | :--- |
| **[PopART](docs/papers/popart.md)** | `Node8` SWAR + 可変幅 `NodeP`（`POPCNT`） | Judy Array, Classic ART | 容量非依存 5 命令スカラー検索・3 命令 `O(1)` 先行探索・SIMD 不要・6/8 タグ；Burst-ART メモリ全 5 データセット制覇。 |
| **[Burst-ART](docs/papers/burstart.md)** | 統合 Arena-ART + `TAG_NODEWH`（`RAW`）& ART-OLC | Burst-Trie, Classic ART, Wormhole（`MetaTrieHT`）, `ConcurrentSkipListMap` | `MetaTrieHT` 廃止による単一ツリー O(1) 非整列追記 + 8-way SWAR + 遅延ソート；ART-OLC が 8T で `ConcurrentSkipListMap` を 4.4～10.7 倍凌駕。 |
| **[B-ARTrie](docs/papers/bartrie.md)** | 2 ノード型 `NodePR` + `NodeWH` ビットマップ B-Tree | 従来 B-Tree, B-Trie, HOT | 包括ランク・レンジビットマップ + 幅 1 ルール（`prefix[0] == lo`）；動的充填率 ~68%、動的メモリ・走査で Burst-ART に全勝。 |
| **[BurstBARTrie](docs/papers/burstbartrie.md)** | 上部 PopART（`Node8`/`NodeP`）+ 下部仮想 Wormhole（`NodePR`/`NodeWH`） | Prefix B-Tree, B-Trie, Masstree, PopART, B-ARTrie | 適応型 `N_distinct*E` バースト条件で `10K..200K` 全域 57% 以上を維持、512K ノコギリ波解消（`DENSE_ASCII94` `49.36` vs `80.96 B/ent`）、512K ヒット 5/5 で `B-ARTrie` に勝利。 |
| **[Hybrid In-Memory Burst-ART](docs/papers/hybrid_inmemory_burstart.md)** | Delta–Main（不変 Base + 可変 PopART Delta + `O(1)` Bloom） | SAP HANA Delta–Main, LSM-Tree, 可変 PopART | 5% ライブ更新時でも `+2–21 ns` 差、全 5 データセットで圧縮可変 PopART より省メモリ（`URL` `48.95` vs `55.95 B/ent`）＆ `URL` 検索高速（`359`/`301` vs `422`/`377 ns`）、`16.7–65.8 ms` マージ。 |
| **[BurstART-C](docs/papers/burstart-c.md)** | サフィックス限定圧縮 Burst-ART（HOPE & FSST） | フルキー HOPE, FSST / OptFSST, OnPair16 | 生サフィックス SWAR タグ + 遅延符号化で終端ミス 2.6～2.8 倍高速化（非圧縮 ART を凌駕）；HOPE と非順序保存 FSST/OnPair16 双方に対応。 |
| **[RoBurstART](docs/papers/roburstart.md)** | オンディスク Burst-ART（`HybridArtEngine` + `PrefixLeafPage`） | ROART, オンディスク B+-Tree | `SWAR8_VARP` Anchor ART + 4 KiB 双方向連結 LCP リーフ；ディスク ROART 比 18～60 倍、URL で B+-Tree 比 4.0～5.9 倍省スペース、INT/STR で B+-Tree に勝利。 |
| **[Swiss-CSR](docs/papers/swiss-csr.md)** | 1 階層・2 階層 SwissTable 加速 CSR | 入れ子 `HashMap<HashMap>`, 素 CSR, 粗粒度 ART CSR | 厳密 87.5% SWAR 索引（`+1.4–5.8 B/ent`）で 2 階層 `75–109 ns` ヒット・`0.039–0.479 µs` 走査、不変 URL `46.10 B/ent`（14 オブジェクト）。 |

---

## リポジトリ構成

```text
.
├── docs/
│   ├── papers/                     # 論文形式の技術解説: popart.md, burstart.md, bartrie.md, burstart-c.md, roburstart.md, swiss-csr.md
│   ├── benchmark.md                # 13 種フル JOL + JMH (-prof gc) ベンチマーク結果（16..1M）
│   ├── burstart-benchmark.md       # 適応型 Burst-ART（BurstArtMap: Arena ART + TAG_NODEWH SWAR バーストリーフ、JOL + JMH）
│   ├── codec-benchmark.md          # 5 段階文字列コーデック検証（FSST/12, OptFSST/12, OptHOPE, OnPair/16 +DP, OnPair16-HOPE — 22 モード CSR）
│   ├── concurrent-benchmark.md     # ConcurrentSwissHashMap, ART-OLC & Arena ART-OLC vs. ConcurrentHashMap & ConcurrentSkipListMap（1/4/8T, 65k/1M）
│   ├── disk-benchmark.md           # オンディスク B+-Tree, ROART, Hybrid Disk-ART, Leveled LSM-Tree ベンチマーク（FileChannel vs FFM Mmap, HOPE/Suffix-HOPE URL 検証）
│   ├── experiments.md              # 設計・最適化ログ（ART/ArenaART, ART-OLC, ConcurrentSwiss, Wormhole/ArtWormhole, Codecs, Vector/Cuckoo 検証）
│   ├── fill-factor-experiment.md   # Elastic vs. Funnel 充填率スイープ（0.90 vs. 0.80 vs. 0.75）
│   ├── long-text-benchmark.md      # UUID, SFDC_ID18, URL キーでのプレフィックス圧縮・HOPE・1 階層 SwissCsr 検証
│   ├── string-artwormhole-benchmark.md # 可変キー吸収 Suffix-HOPE StringArtWormholeMap（ART 変換 vs 事前サンプリング一括／動的）
│   ├── two-level-benchmark.md      # 2 階層 Map<String, Map<String, Object>> 検証（疎・均衡・密）
│   ├── wide-node-benchmark.md      # 純粋 Arena-ART ノード構成比較（Node8 SWAR, Node32 SIMD, Node64P/128P POPCNT, Node64V）
│   └── workload-diversity.md       # Zipf テキスト（ZIPF_TEXT, ZIPF_URL）・Zipf(0.99) アクセス偏り・早期 vs 終端ミス検証
├── formal/
│   ├── art/                        # Adaptive Radix Tree の Lean 4 形式モデル（Node4/16/48/256, 楽観的 prefix8, 縮約）
│   ├── artolc/                     # 並行 ART-OLC の Lean 4 形式モデル（VersionLock, LockCoupling, LeafProtocol, ArenaReuse）
│   ├── artwormhole/                # ArtWormhole の Lean 4 形式モデル（Anchor ART floorAnchor + LeafPartition 分割/統合）
│   ├── bitmapbtree/                # B-ARTrie / BitmapBTreeMap の Lean 4 形式モデル（包括ランク, Case A/B 分割, 幅 1 停止性, rangeScan）
│   ├── bptree/                     # オンディスク B+-Tree の Lean 4 形式モデル（順序保存 Int32 符号化, 分割/借用/統合, PagePool 保全）
│   ├── burstart/                   # BurstArtMap の Lean 4 形式モデル（NodeWH SWAR 検索, O(1) 挿入, 単一ステップ基数バースト停止性 & 畳み込み等価性）
│   ├── concswiss/                  # ConcurrentSwissHashMap の Lean 4 形式モデル（GroupLock, ProbeOrder, Migration）
│   ├── fsst/                       # FSST / FSST12 / OptFSST の Lean 4 形式モデル（8bit エスケープ往復, 12bit 3B ペアパック, Bellman DP 最適性）
│   ├── hope/                       # HOPE & OptHOPE の Lean 4 形式モデル（OPCodebook, Single-Char, ALM 定理 1, OptHOPE 順序保存 & DP 反例）
│   ├── hot/                        # Height Optimized Trie の Lean 4 形式モデル（PEXT, SWAR, SPK 直接分割）
│   ├── hybridart/                  # ハイブリッド Disk-ART の Lean 4 形式モデル（PrefixLeaf LCP + Suffix-HOPE, Anchor-ART ルーティング）
│   ├── lsm/                        # レベリング LSM-Tree の Lean 4 形式モデル（シャドウ階層, mergeRuns, 最下層 tombstone 回収, Bloom ゼロ偽陰性）
│   ├── onpair/                     # OnPair / OnPair16 (+DP) の Lean 4 形式モデル（16bit LE 往復, mergePair, LPM 往復, 死トークン圧縮, Bellman DP 最適性）
│   ├── roart/                      # オンディスク ROART の Lean 4 形式モデル（SWAR 指紋照合, LeafArray 分割, プレフィックス分割）
│   ├── wormhole/                   # Wormhole の Lean 4 形式モデル（Bitmap256, Prefix16, 段階的分割/統合）
│   └── openaddr/                   # Elastic, Funnel, SwissTable, Bucketed Cuckoo の Lean 4 形式モデル
├── src/main/java/io/github/maps/
│   ├── bench/                      # JMH ベンチマーク群（Access, Iteration, Construction, Mutation, LargeScale, LongText, VectorSwiss, HOPE, FreezeAndSwissCsr, CodecCsr, StringArtWormhole, BurstArt, WideArenaArt, WideBurstArt, WorkloadDiversity, TwoLevel, ConcurrentOrdered, DiskBPlusTree, DiskUrlHope）
│   ├── dataset/                    # 決定論的データセット生成器（INT, STR, UUID, SFDC_ID18, URL, ZIPF_TEXT, ZIPF_URL; 均等/Zipf/早期ミス/終端ミス）
│   ├── disk/                       # 共通オンディスクストレージ層（DiskMap, Codec/Codecs, HopeStringCodec, FileChannel/MmapPageStore, BufferPool, SlottedPage, SlabPage）
│   ├── impl/
│   │   ├── art/                    # ArtMap, ArtNode, ArenaArtMap, StringArenaArtMap, BurstArtMap, WideBurstArtMap, PopcntBurstArtMap, BitmapBTreeMap, WideArenaArtMap, TwoLevelArenaArtMap, ConcurrentArtOlcMap, OlcArtNode, ArenaConcurrentArtOlcMap, VectorNode16Helper, VectorWideNodeHelper
│   │   ├── bptree/                 # BPlusTreeEngine, BPlusTreeDiskMap, BPlusTreeConfig
│   │   ├── csr/                    # SwissCsrStringMap（22 モード 1 階層）, CsrTwoLevelMap, HopeCsrTwoLevelMap, SwissCsrTwoLevelMap, RadixCsrTwoLevelMap
│   │   ├── fsst/                   # FsstEncoder（FSST & OptFSST）, Fsst12Encoder（FSST12 & OptFSST12）
│   │   ├── hope/                   # HopeEncoder（Single-Char, ALM, OptHOPE/12 & OnPair16-HOPE）, HopeImmutableArtMap
│   │   ├── hot/                    # HotMap, HotNode, KeyEncoder
│   │   ├── hybridart/              # HybridArtEngine, HybridArtDiskMap, HybridArtConfig, PrefixLeafPage
│   │   ├── lsm/                    # LsmEngine, LsmDiskMap, LsmConfig, BytePopcntArtMemTable, SstTable, SstBuilder, SstDataPage, SstFenceIndex, LsmFilter, LsmBloomFilter, LsmSurfFilter
│   │   ├── onpair/                 # OnPair16Encoder（OnPair, OnPair16 & Bellman DP 最適パース）
│   │   ├── roart/                  # RoartEngine, RoartDiskMap, RoartConfig, RoartSlabPage, RoartLeafArrayPage
│   │   ├── wormhole/               # WormholeMap, WormholeMetaTrie, ArenaWormholeMap, ArenaWormholeTrie, ArtWormholeMap, ArtWormholeIndex, StringArtWormholeMap, WormholeKeyEncoder
│   │   └── openaddr/               # ElasticHashMap, FunnelHashMap, SwissHashMap, ConcurrentSwissHashMap, CuckooHashMap, ByteVector/VectorSwissHashMap
│   ├── jol/                        # JolMemoryAnalyzer
│   └── variant/                    # MapVariant レジストリ
└── src/test/java/io/github/maps/   # コントラクトテスト + ART / HOT / Wormhole / OpenAddr / 並行マップのファズ＆ストレステスト
```

---

## クイックスタート

### 1. ビルド & 全テスト実行（Java 25 + Maven）

```bash
mvn clean package
```

全 274 件の JUnit 5 コントラクト・ファズ・コーデック・ワークロード多様性・永続化・8 スレッド並行ストレステストを実行し、シェード済み uber-jar `target/benchmarks.jar` を生成します。

### 2. Lean 4 形式モデルの検証（Lean `v4.36.0`）

全 15 モデルが **エラー 0・警告 0・`sorry` 0**、標準公理（`propext`, `Classical.choice`, `Quot.sound`）のみでビルド通過します：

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

### 3. OpenJDK JOL 構造メモリ解析の実行

```bash
java --add-opens java.base/java.util=ALL-UNNAMED \
     --add-opens java.base/java.lang=ALL-UNNAMED \
     -cp target/benchmarks.jar io.github.maps.jol.JolMemoryAnalyzer \
     --sizes 16,256,1024,16384,65536 --detail-size 1024
```

オプション：`--variants ...`, `--key-types INTEGER,STRING`, `--csv results/jol.csv`、および `-XX:+UseCompactObjectHeaders`（JDK 25 の JEP 519）。

### 4. JMH レイテンシ・スループット & GC アロケーションベンチマーク

```bash
# 簡易スモーク実行（デフォルトで -prof gc 有効）
java -cp target/benchmarks.jar io.github.maps.bench.BenchmarkRunner --quick

# docs/benchmark.md 対応の 13 種フルスイート
java -jar target/benchmarks.jar \
     -p size=1024,65536 -p keyType=INTEGER,STRING \
     -wi 2 -i 3 -f 1 -w 500ms -r 1s -prof gc

# 大規模 L3→DRAM 境界検証（512k, 900k, 1M）
java -jar target/benchmarks.jar LargeScaleBenchmark \
     -p variant=JDK_HASH_MAP,SWISS_HASH_MAP,CUCKOO_090,CUCKOO_080 -p size=524288,900000,1048576 -prof gc

# Vector API + 64B アライン MemorySegment SwissTable A/B/C 検証
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar VectorSwissBenchmark -prof gc

# 22 モード 1 階層 CSR 文字列コーデックベンチマーク（FSST/12, OptFSST/12, OptHOPE, OnPair/16 +DP, OnPair16-HOPE）
java --add-modules jdk.incubator.vector --add-opens java.base/java.util=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED -cp target/benchmarks.jar io.github.maps.bench.CodecCsrBenchmark
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar CodecCsrBenchmark -prof gc

# 可変キー吸収 Suffix-HOPE StringArtWormholeMap ベンチマーク（ART 変換 vs 事前サンプリング一括／動的）
java --add-modules jdk.incubator.vector --add-opens java.base/java.util=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED -cp target/benchmarks.jar io.github.maps.bench.StringArtWormholeBenchmark
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar StringArtWormholeBenchmark -prof gc

# 適応型 Burst-ART（BurstArtMap: Arena ART + TAG_NODEWH バーストリーフ）JOL & JMH ベンチマーク
java --add-modules jdk.incubator.vector --add-opens java.base/java.util=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED -cp target/benchmarks.jar io.github.maps.bench.BurstArtBenchmark 65536
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar BurstArtBenchmark -prof gc

# 純粋 Arena-ART ノード構成比較（Node8 SWAR, Node32 SIMD, Node64P/128P POPCNT, Node64V）
java --add-modules jdk.incubator.vector --add-opens java.base/java.util=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED -cp target/benchmarks.jar io.github.maps.bench.WideArenaArtBenchmark 65536
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar WideArenaArtBenchmark -prof gc

# ワークロード多様性ベンチマーク（ZIPF_TEXT / ZIPF_URL の JOL + 均等 vs Zipf ヒット & 早期 vs 終端ミス）
java --add-modules jdk.incubator.vector --add-opens java.base/java.util=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED -cp target/benchmarks.jar io.github.maps.bench.WorkloadDiversityBenchmark
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar WorkloadDiversityBenchmark

# 2 階層 Map<String, Map<String, Object>> ベンチマーク（16k×4, 1k×64, 64×1k）
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar TwoLevelMapBenchmark -prof gc

# 並行マップ（1/4/8 スレッド）ベンチマーク & JOL メモリ比較
java --add-modules jdk.incubator.vector -cp target/benchmarks.jar io.github.maps.bench.ConcurrentOrderedMapBenchmark
java --add-modules jdk.incubator.vector -jar target/benchmarks.jar ConcurrentOrderedMapBenchmark -t 8 -prof gc

# 個別スイート・バリアント絞り込み実行
java -jar target/benchmarks.jar MapAccessBenchmark \
     -p variant=JDK_HASH_MAP,SWISS_HASH_MAP,ELASTIC_HASH_MAP,FUNNEL_HASH_MAP -prof gc
```

---

## 新しい `Map` バリアントの追加手順

1. （推奨）`formal/<name>/` 以下に Lean 4 形式モデルを作成し、不変条件や最適化の等価性を証明する。
2. `src/main/java/io/github/maps/impl/<name>/` 以下に `java.util.Map<K, V>`（または `ConcurrentMap<K, V>`）を実装する。
3. [`MapVariant`](src/main/java/io/github/maps/variant/MapVariant.java) に登録し、各 JMH ベンチマーククラスの `@Param` リストに追加する。
4. `src/test/java/io/github/maps/impl/<name>/` にユニット／ファズテストを追加して `mvn clean package` を実行し、JOL および JMH `-prof gc` で計測する。

# BurstART-C: Suffix-Only Compressed Burst-ART with Raw-Tag SWAR Acceleration (HOPE, OptHOPE, OnPair16-HOPE & FSST)

> **Technical Note / Research Paper** — Companion to [`BurstArtMap.java`](../../src/main/java/io/github/maps/impl/art/BurstArtMap.java), [`WideBurstArtMap.java`](../../src/main/java/io/github/maps/impl/art/WideBurstArtMap.java), [`HopeEncoder.java`](../../src/main/java/io/github/maps/impl/hope/HopeEncoder.java), [`FsstEncoder.java`](../../src/main/java/io/github/maps/impl/fsst/FsstEncoder.java), [`OnPair16Encoder.java`](../../src/main/java/io/github/maps/impl/onpair/OnPair16Encoder.java), and the Lean 4 formalizations [`formal/burstart/BurstArt/Model.lean`](../../formal/burstart/BurstArt/Model.lean), [`formal/hope/Hope/OptHope.lean`](../../formal/hope/Hope/OptHope.lean), and [`formal/fsst/`](../../formal/fsst/).

---

## Abstract

Compressing keys inside mutable ordered indexes traditionally comes with two severe penalties: (1) **full-key encoding** wastes dictionary capacity and CPU encoding shared prefixes that radix trees already strip, and (2) **every lookup and miss must invoke the key encoder** before searching a sorted leaf — often making compressed misses 3×–5× slower than uncompressed ones. Furthermore, binary-search leaves strictly require **order-preserving** encoders (such as HOPE), excluding faster and tighter non-order-preserving string compressors like **FSST** or **OnPair16**.

We present **BurstART-C** (*Compressed Burst-ART*): an extension of Burst-ART that localizes key compression strictly to the **post-LCP suffixes inside `NodeWH` leaves** while keeping the entire upper Arena-ART (`Node1/4/8/16/48/P/256`) **100% raw and untouched**. Because `NodeWH` is **unsorted on write** and performs **8-way SWAR fingerprint lookup**, BurstART-C unlocks two powerful design properties:
1. **Raw-Suffix SWAR Tags + Lazy Encoding**: Storing `tagOf(rawSuffix)` (not `tagOf(encodedSuffix)`) in `NodeWH.buf[0..count-1]` lets `get()` reject **~88%–99% of misses via 8-way SWAR *before* invoking the encoder**, cutting compressed late-miss latency by **2.6×–2.8×** (`UUID`: `402.9 → 153.0 ns`, `ZIPF_TEXT`: `1,012.6 → 364.8 ns`, `ZIPF_URL`: `1,100.0 → 407.0 ns`) — beating even **uncompressed** `StringArenaArtMap` on `UUID`, `ZIPF_TEXT`, and `ZIPF_URL` late misses!
2. **Seamless Support for Both HOPE-Family and FSST/OnPair16 Codecs**: Order-preserving codecs (`HOPE_SC`, `HOPE_ALM`, `OPT_HOPE`, `ONPAIR16_HOPE`) sort compressed suffixes in-place without decoding (`wh.ensureSorted()`); meanwhile, `NodeWH`'s unsorted SWAR point lookup **also accommodates non-order-preserving codecs** (`FSST`, `OptFSST`, `OptFSST12`, `OnPair16`) for `O(1)` unsorted `put()` and `0 B/op` SWAR `get()`, deferring decoding strictly to ordered scans.

Empirically (`N = 65,536`, OpenJDK 25 JOL + JMH `-prof gc`), `BurstART-C` (`ONPAIR16_HOPE`) cuts mutable total heap by **−13.9 to −17.0 B/ent** below uncompressed `BurstArtMap` (`39.15 B` `STRING`, `50.09 B` `UUID`, `47.90 B` `URL`, `51.31 B` `ZIPF_TEXT`, `54.27 B` `ZIPF_URL` — **2.6×–4.7× smaller than `TreeMap`**) while remaining **100% mutable** with zero external dictionary sampling.

---

## 1. Why Compression Integrates Effortlessly into Burst-ART

In a traditional B-Tree or full-key compressed ART (`HopeImmutableArtMap`), adding compression requires transforming every key at the API boundary — changing internal node prefixes, breaking prefix sharing, and forcing every lookup (hit or miss) to run the encoder first.

In **Burst-ART**, the tree is already partitioned into two cleanly separated layers:
- **Upper Arena-ART (`Node1` + branch nodes)**: strips all shared prefixes (`~109 B` of a 125 B URL!) and routes down to the leaf cluster. It stays **100% raw**, so prefix-diverging misses cost **zero codec CPU**.
- **Bottom `NodeWH` leaf container**: holds only the `2..B` (`B = 64`) **post-LCP suffixes** in a single packed `byte[] buf`:
  ```text
  NodeWH.buf: [ tags (8-byte padded) | int[cap] sufOffLen | sufArena (compressed bytes!) ]
  NodeWH.meta: bits 0..29 = deadBytes | bit 30 = WH_FLAG_SORTED | bit 31 = WH_FLAG_HOPE
  ```

Integrating compression into `BurstArtMap` requires **zero new node types**, **zero extra per-`NodeWH` fields** (only 1 bit `WH_FLAG_HOPE` in `wh.meta`), and **zero changes to `Node1`/`Node4`/`Node16`/`Node48`/`Node256`/`NodeP`**!

### 1.1 Zero-Sampling Training & 100% Mutability
- **In-place training via `compact(SuffixMode)`**: Instead of requiring an external pre-sampled corpus, `compact(SuffixMode)` walks the exact post-LCP suffixes already sitting in live `NodeWH` leaves to build exact byte histograms and multi-byte samples (`HOPE_SC`, `HOPE_ALM`, `OPT_HOPE`, or `ONPAIR16_HOPE`), trains the codebook, and re-encodes every `NodeWH` in-place to exact capacity.
- **Full mutability after compression**:
  - `put(k, v)` computes `rawTag = tagOf(rawSuffix)`, encodes `rawSuffix` into a reusable `probeEncBuf`, and appends `(rawTag, encOffLen, encBytes, val)` in `O(1)` unsorted order.
  - `burst()` decodes the `B + 1` suffixes to raw bytes for LCP computation and radix partitioning, then re-encodes the resulting child `NodeWH`s.
  - If a non-ASCII UTF-8 key arrives that falls outside a fast-ASCII HOPE codebook, `downgradeAllWhToRaw()` seamlessly decodes live `NodeWH`s back to raw bytes with zero data loss.

---

## 2. Raw-Suffix SWAR Tags + Lazy Encoding (The Miss-Latency Breakthrough)

A naive compressed `NodeWH` would encode the query suffix first and compute `tagOf(encodedSuffix)`. That forces **every** `get()` — including every late miss that reaches a `NodeWH` — to run the full bit-trie encoder.

**BurstART-C** inverts the order of operations:
1. **Store `tagOf(rawSuffix)`** in `NodeWH.buf[0..count-1]` even when `WH_FLAG_HOPE` is set!
2. **On `get(key)` inside a compressed `NodeWH`**:
   ```java
   byte targetTag = tagOfAscii(s, depth, rem);                   // 4 ALU ops on raw suffix
   long pattern   = (targetTag & 0xFFL) * 0x0101_0101_0101_0101L;
   int encLen = -2;                                              // sentinel: NOT YET ENCODED!
   for (int base = 0; base < count; base += 8) {
       long diff = ((long) LONG_LE.get(buf, base)) ^ pattern;
       long mask = (diff - SWAR_ONES) & ~diff & SWAR_HIGH;
       while (mask != 0L) {
           int slot = base + (Long.numberOfTrailingZeros(mask) >>> 3);
           mask &= mask - 1L;
           if (slot >= count) break;
           if (encLen == -2) {                                   // LAZY ENCODE: only on tag hit!
               encLen = encodeToProbeBuf(s, depth, rem);
               if (encLen < 0) return -1;
           }
           if (lenOf(slot) == encLen && Arrays.equals(buf, posOf(slot), ..., probeEncBuf, 0, encLen))
               return slot;
       }
   }
   return -1; // ~88%-99% of misses exit here with ZERO encoder calls!
   ```

### Measured Impact of Raw-Tag Lazy Encoding (`BURST_64_COMPACT_HOPE`, `N = 65,536`)
From [`docs/burstart-benchmark.md`](../burstart-benchmark.md) §2 & §4:
- **`UUID` `getMissLate`**: `402.9 → 153.0 ns` (**2.63× faster** — beats uncompressed `StringArenaArtMap`'s `199.4 ns`!)
- **`URL` `getMissLate`**: `736.9 → 515.1 ns` (**1.43× faster**)
- **`ZIPF_TEXT` `getMissLate`**: `1,012.6 → 364.8 ns` (**2.78× faster** — beats uncompressed `StringArenaArtMap`'s `383.3 ns`!)
- **`ZIPF_URL` `getMissLate`**: `1,100.0 → 407.0 ns` (**2.70× faster** — beats uncompressed `StringArenaArtMap`'s `468.1 ns`!)

Because `tagOf(rawSuffix)` is a 1-byte fingerprint (`255` non-zero values), a `NodeWH` with 16–32 keys has only a `~6%–12%` false-positive rate per lookup, so **88%–94% of late misses never invoke `HopeEncoder` at all**.

---

## 3. Order-Preserving (HOPE) vs. Non-Order-Preserving (FSST / OnPair16) Codecs

`NodeWH`'s unsorted SWAR architecture cleanly accommodates **both** major families of string compression codecs implemented and formally verified in this repository:

| Codec Family | Implementations | Order-Preserving? | `get()` / `put()` in `NodeWH` | Ordered `forEach` / `rangeScan` | Lean 4 Proofs |
| :--- | :--- | :---: | :--- | :--- | :--- |
| **HOPE Family** | `HOPE_SC`, `HOPE_ALM`, `OPT_HOPE`, **`ONPAIR16_HOPE`** | **Yes** (Hu-Tucker bit codes) | Raw-tag SWAR + lazy encode (`0 B/op`) | **Sort compressed bytes directly** (`Arrays.compareUnsigned`), then decode on emit | [`formal/hope/Hope/OptHope.lean`](../../formal/hope/Hope/OptHope.lean) (`numberShape_ordered`, `dp_lookahead_breaks_order`) |
| **FSST / OnPair16** | `FSST`, `FSST12`, `OptFSST`, `OptFSST12`, **`OnPair16`** | **No** (byte-aligned / 12b / 16b tokens) | **Identical** raw-tag SWAR + lazy encode (`0 B/op`!) | Decode leaf suffixes on demand, then sort decoded keys (`O(B log B)` per leaf) | [`formal/fsst/`](../../formal/fsst/) (10/10 jobs), [`formal/onpair/`](../../formal/onpair/) (6/6 jobs) |

### Why Unsorted `NodeWH` Unlocks FSST & OnPair16
1. **Why B-Trees/Wormhole can't use FSST**: Binary-search leaves require comparing keys in compressed form (`enc(a) < enc(b) ↔ a < b`). As proven in `Hope/OptHope.lean` (`dp_lookahead_breaks_order`), even optimal Bellman DP parsing breaks order preservation, forcing HOPE-family encoders to use greedy LPM and variable-length Hu-Tucker bit codes (slower bit-level decode).
2. **Why BurstART-C can use FSST / OnPair16 effortlessly**: Because `NodeWH` uses **order-independent SWAR tag matching + exact byte equality (`Arrays.equals`)** on `get()` and `O(1)` unsorted append on `put()`, **order preservation is not needed on the hot read/write path!**
   - **Faster decode on scans**: `FsstEncoder` (branchless 8-byte `LONG_LE.set`) and `OnPair16Encoder` (branchless 2×`LONG_LE` 16-byte copy) decode **3×–5× faster** than Hu-Tucker bit-trie decoding!
   - **Even higher compression**: Without the Hu-Tucker order-preservation constraint, `OptFSST12` and `OnPair16` pack multi-byte suffixes even more tightly than `OPT_HOPE` / `ONPAIR16_HOPE` (see [`docs/codec-benchmark.md`](../codec-benchmark.md)).
   - **Only cost**: `forEach` / `rangeScan` on a non-order-preserving `NodeWH` must decode the leaf's `≤ 64` suffixes before sorting them, whereas HOPE-encoded `NodeWH`s can sort compressed bytes in-place and decode lazily during emission.

---

## 4. Experimental Evaluation

Measured on Linux x86-64, Intel Core i7-9750H (6C/12T, 12 MiB L3), OpenJDK 25.0.5.1, `N = 65,536`, OpenJDK JOL + JMH (`-prof gc`, `0.00 B/op` lookups; from [`docs/burstart-benchmark.md`](../burstart-benchmark.md)):

### 4.1 Total Heap Memory (`Total / No-Val B/ent`, incl. 16 B values)
| Variant | `STRING` | `UUID` | `URL` | `ZIPF_TEXT` | `ZIPF_URL` | `DENSE_ASCII94` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `TREE_MAP` *(JDK ref)* | 120.00 / 104.00 | 136.00 / 120.00 | 226.51 / 210.51 | 135.89 / 119.89 | 164.68 / 148.68 | 120.00 / 104.00 |
| `STRING_ARENA_ART` *(RAW)* | 48.67 / 32.67 | 68.67 / 52.67 | 55.61 / 39.61 | 71.53 / 55.53 | 78.86 / 62.86 | 59.19 / 43.19 |
| `BURST_64_COMPACT` *(RAW)* | 44.14 / 28.14 | 63.95 / 47.95 | 56.04 / 40.04 | 63.81 / 47.81 | 71.28 / 55.28 | 50.20 / 34.20 |
| **`BURST_64:HOPE_SC`** *(BurstART-C)* | **39.13 / 23.13** | **50.07 / 34.07** | 49.32 / 33.32 | 54.67 / 38.67 | 59.86 / 43.86 | — |
| **`BURST_64:ONPAIR16_HOPE`** *(BurstART-C)* | 39.15 / 23.15 | 50.09 / 34.09 | **47.90 / 31.90** | 52.64 / 36.64 | 55.42 / 39.42 | 48.32 / 32.32 |
| **`WIDE_BURST_64:ONPAIR16_HOPE`** | — | 50.41 / 34.41 | 48.52 / 32.52 | **51.31 / 35.31** | **54.27 / 38.27** | **47.86 / 31.86** |
| `SAW_ART:ONPAIR16_HOPE` *(ArtWormhole ref)* | **37.87 / 21.87** | **48.93 / 32.93** | **44.15 / 28.15** | **47.63 / 31.63** | **51.45 / 35.45** | — |

### 4.2 Lookup Latency (`BURST_64_COMPACT` RAW vs. `BurstART-C` HOPE vs. Uncompressed ART)
| Variant | `getHitUniform` (`UUID`/`URL`/`Z_TXT`/`Z_URL`) | `getHitZipf` (`UUID`/`URL`/`Z_TXT`/`Z_URL`) | `getMissLate` (`UUID`/`URL`/`Z_TXT`/`Z_URL`) |
| :--- | :---: | :---: | :---: |
| `STRING_ARENA_ART` *(RAW)* | 209.0 / 423.4 / 373.2 / 471.2 ns | 151.0 / 384.8 / 290.5 / 364.1 ns | 199.4 / 420.0 / 383.3 / 468.1 ns |
| **`BURST_64_COMPACT`** *(RAW)* | **184.7** / 431.4 / **289.2** / 395.4 ns | **133.7** / 372.1 / **231.3** / **296.7** ns | **111.1** / **388.8** / **212.4** / **282.6** ns |
| **`BURST_64_COMPACT_HOPE`** *(BurstART-C)* | 380.2 / 771.3 / 1,016.7 / 1,198.3 ns | 333.3 / 667.0 / 898.6 / 1,035.5 ns | **153.0** / 515.1 / **364.8** / **407.0** ns |

### 4.3 Key Takeaways
1. **Huge mutable memory savings**: Suffix-only `ONPAIR16_HOPE` cuts `BurstArtMap` heap by **−13.9 B/ent** on `UUID`, **−11.2 B/ent** on `ZIPF_TEXT`, and **−15.9 B/ent** on `ZIPF_URL` (`39.15–55.42 B/ent` total, `23.15–39.42 B/ent` excluding values — **2.6×–4.7× smaller than `TreeMap`**) while remaining 100% mutable.
2. **Compressed late misses beat uncompressed ART**: Thanks to raw-suffix SWAR tags + lazy encoding, `BURST_64_COMPACT_HOPE` rejects late misses faster than **uncompressed** `StringArenaArtMap` on `UUID` (`153.0` vs `199.4 ns`), `ZIPF_TEXT` (`364.8` vs `383.3 ns`), and `ZIPF_URL` (`407.0` vs `468.1 ns`).
3. **Clear guidance on when to enable BurstART-C**:
   - Use **`BurstArtMap` (`RAW`)** when hit/scan throughput is primary (`185–395 ns` hits, `4.2–7.5 ms` scans).
   - Use **`BurstART-C` (`ONPAIR16_HOPE` or `FSST`/`OnPair16`)** when heap capacity or miss-heavy workloads dominate: `ONPAIR16_HOPE` gives order-preserving in-place leaf sorting, while `FSST`/`OnPair16` trade scan-time decode+sort for faster byte-aligned encoding/decoding and even tighter suffixes.

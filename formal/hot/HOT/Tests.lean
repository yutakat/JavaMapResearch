/-
  HOT/Tests.lean

  Executable test vectors and stress checks for the optimized formal HOT model:
  - `SingleMask` `pext` (`Long.compress`) & Byte-Gather `MultiMask` (`gatherBytes`)
  - 8-bit, 16-bit, and 32-bit SWAR SPK matching + `Long.compress` movemask
  - BiNode-free `spkDirectSplit` and `pdep` (`Long.expand`) SingleMask shrinking
  - 40-key insert/update/delete stress test exercising 32-fanout splits,
    height-optimal root absorption, and delete-time sibling merging (height 2 → 1).
-/

import HOT.Swar
import HOT.SpkDirect
import HOT.Tree

namespace HOT.Tests

/-- Encodes an ASCII string as a NUL-terminated `ByteKey`. -/
def encodeCString (s : String) : ByteKey :=
  (s.toUTF8.toList) ++ [0]

/-! ### 1. Bit-Level `pext` (`Long.compress`), `MultiMask`, & Byte-Gather `gatherBytes` -/

def sampleStringKey : ByteKey := encodeCString "hot-trie-prefix-example-key"

#guard
  let D := [5, 13, 21, 37, 45, 59]
  pext (loadBE64 sampleStringKey 0) (buildSingleMask D 0) 64 ==
    extractDense D sampleStringKey

#guard
  let chunks := [[2, 7], [81, 86], [160, 165]]
  extractMultiMask chunks sampleStringKey == extractDense chunks.flatten sampleStringKey

#guard
  -- Byte-Gather MultiMask: 4 arbitrary distant bytes [0, 5, 12, 22] extracted in ONE `pext`
  let offsets := [0, 5, 12, 22]
  let D := [3, 6, 41, 47, 98, 177, 183]
  pext (gatherBytes sampleStringKey offsets) (buildGatherMask D offsets) (8 * offsets.length) ==
    extractDense D sampleStringKey

/-! ### 2. SWAR 8/16/32-Bit SPK Matching & `Long.compress` Movemask -/

#guard
  -- Pack 8 8-bit SPKs into one UInt64 and verify `Long.compress(swarMatch8, 0x8080...)`
  let spks : List UInt8 := [0x00, 0x05, 0x0A, 0x0F, 0x55, 0x80, 0xAA, 0xFF]
  let packed : UInt64 := UInt64.ofNat (packLanes 8 (fun i => (spks[i]?.getD 0).toNat) 8)
  let dense : UInt8 := 0x5F
  let mm := pext (swarMatch8 packed dense).toNat 0x8080808080808080 64
  (List.range 8).all (fun i =>
    Nat.testBit mm i == spkMatches (spks[i]?.getD 0).toNat dense.toNat)

#guard
  -- Pack 4 16-bit SPKs and verify `swarMatch16`
  let spks : List UInt16 := [0x0000, 0x1234, 0x8001, 0xFFFF]
  let packed : UInt64 := UInt64.ofNat (packLanes 16 (fun i => (spks[i]?.getD 0).toNat) 4)
  let dense : UInt16 := 0x9235
  (List.range 4).all (fun i =>
    Nat.testBit (swarMatch16 packed dense).toNat (16 * i + 15) ==
      spkMatches (spks[i]?.getD 0).toNat dense.toNat)

#guard
  -- Pack 2 31-bit SPKs (MSB = 0) and verify fast 2-instruction `swarMatch32`
  let spk0 : UInt32 := 0x12345678
  let spk1 : UInt32 := 0x70000001
  let packed : UInt64 := UInt64.ofNat (spk0.toNat + spk1.toNat * 2 ^ 32)
  let dense : UInt32 := 0x56345679
  Nat.testBit (swarMatch32 packed dense).toNat 31 == spkMatches spk0.toNat dense.toNat &&
  Nat.testBit (swarMatch32 packed dense).toNat 63 == spkMatches spk1.toNat dense.toNat

/-! ### 3. BiNode-Free SPK-Direct Split & `Long.expand` (`pdep`) SingleMask Shrink -/

#guard
  let bi : BiNode String :=
    .branch 5
      (.branch 12 (.leaf "a") (.branch 20 (.leaf "b") (.leaf "c")))
      (.branch 15 (.leaf "d") (.leaf "e"))
  let cnode := CompoundNode.ofBiNode bi
  let (lNode, rNode) := spkDirectSplit cnode
  lNode == CompoundNode.ofBiNode (.branch 12 (.leaf "a") (.branch 20 (.leaf "b") (.leaf "c"))) &&
  rNode == CompoundNode.ofBiNode (.branch 15 (.leaf "d") (.leaf "e"))

#guard
  -- Verify `Long.expand` (`pdep`) shrinks a 64-bit SingleMask to match `filterDiscBits`
  let D := [5, 12, 15, 20, 33, 50]
  let usedMask := 0b101101
  pdep usedMask (buildSingleMask D 0) 64 == buildSingleMask (filterDiscBits D usedMask) 0

/-! ### 4. 40-Key Split, Lookup, Update, and Delete-Time Sibling Merge (Height 2 → 1) -/

def build40 : HotTree Nat :=
  (List.range 40).foldl (fun acc i =>
    acc.insert (encodeCString s!"key-prefix-{i}-suffix") (i * 10)) .empty

def check40Lookups : Bool :=
  let t := build40
  let hitsOk := (List.range 40).all (fun i =>
    t.lookupCompiled (encodeCString s!"key-prefix-{i}-suffix") == some (i * 10))
  let missesOk := (List.range 10).all (fun i =>
    t.lookupCompiled (encodeCString s!"key-prefix-{i + 100}-suffix") == none)
  let heightOk := match t with
    | .empty => false
    | .nonEmpty r => r.height == 2
  hitsOk && missesOk && heightOk

/-- Deleting 20 of 40 keys triggers delete-time sibling merging (`inlineCompounds`),
    collapsing the tree from height 2 back down to height 1! -/
def check40DeletesAndMerge : Bool :=
  let t0 := build40
  let t1 := (List.range 20).foldl (fun acc i =>
    acc.delete (encodeCString s!"key-prefix-{i}-suffix")) t0
  let goneOk := (List.range 20).all (fun i =>
    t1.lookupCompiled (encodeCString s!"key-prefix-{i}-suffix") == none)
  let keptOk := (List.range 20).all (fun j =>
    let i := j + 20
    t1.lookupCompiled (encodeCString s!"key-prefix-{i}-suffix") == some (i * 10))
  let mergedToHeight1 := match t1 with
    | .empty => false
    | .nonEmpty r => r.height == 1
  goneOk && keptOk && mergedToHeight1

def checkUpdate : Bool :=
  let t0 := build40
  let k := encodeCString "key-prefix-17-suffix"
  let t1 := t0.insert k 9999
  t1.lookupCompiled k == some 9999 &&
  t1.lookupCompiled (encodeCString "key-prefix-16-suffix") == some 160 &&
  t1.lookupCompiled (encodeCString "key-prefix-18-suffix") == some 180

def checkSignedInt32 : Bool :=
  let vals : List Int32 := [-100000, -1, 0, 1, 42, 100000, 2147483647, -2147483648]
  let t : HotTree Int32 := vals.foldl (fun acc x => acc.insert (encodeInt32 x) x) .empty
  vals.all (fun x => t.lookupCompiled (encodeInt32 x) == some x) &&
  t.lookupCompiled (encodeInt32 7) == none

#guard check40Lookups == true
#guard check40DeletesAndMerge == true
#guard checkUpdate == true
#guard checkSignedInt32 == true

end HOT.Tests

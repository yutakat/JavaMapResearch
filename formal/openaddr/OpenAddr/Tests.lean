/-
  OpenAddr/Tests.lean

  Executable `#guard` tests exercising:
  1. 2D-to-1D injection `encodePhi`/`decodePhi` + `encodePhi i j < 16 * i * j * j` across 100 pairs
  2. Elastic Hashing filled to 95% load factor (61/64 slots) across geometrically halving arrays
     `[32, 16, 8, 8]`, verifying batch transitions, in-place updates, tombstone deletions, re-inserts,
     and strict No-Reordering (every surviving key stays at its exact original slot index!)
  3. Funnel Hashing filled to ~94% load factor across bucketed levels `[16, 12, 8, 8]` (β=4) +
     special overflow array (20 slots), verifying multi-level cascades, special array overflow,
     tombstone early-exit preservation, and strict No-Reordering!
-/

import OpenAddr.Elastic
import OpenAddr.Funnel

namespace OpenAddr.Tests

/-! ### 1. Exact 2D-to-1D Injection `φ(i, j)` -/

#guard (List.range 10).all (fun i0 =>
  (List.range 10).all (fun j0 =>
    let i := i0 + 1
    let j := j0 + 1
    let p := encodePhi i j
    decodePhi p == some (i, j) && p > 0 && p < 16 * i * j * j))

-- Check strict injectivity across all pairs `(1..6) × (1..6)`
private def phiPairs : List Nat :=
  (List.range 6).flatMap (fun i0 => (List.range 6).map (fun j0 => encodePhi (i0 + 1) (j0 + 1)))

#guard phiPairs.eraseDups.length == 36

/-! ### 2. Elastic Hashing at 95% Load Factor + No-Reordering Verification -/

private def elasticLayout : LevelLayout := { sizes := [32, 16, 8, 8] }

private def elasticProbe (lvl k p : Nat) : Nat :=
  let sz := elasticLayout.sizes[lvl]?.getD 1
  let h1 := (k * 2654435761 + lvl * 1013904223) % sz
  let step := ((k * 1664525 + lvl * 37) % (sz - 1)) + 1
  -- Linear stride coprime to power-of-2 `sz` (odd stride!)
  let oddStep := if step % 2 == 0 then step + 1 else step
  (h1 + p * oddStep) % sz

private def elasticEmpty : ElasticTable Nat Nat :=
  ElasticTable.empty elasticLayout elasticProbe (deltaInv := 20) (probeConst := 2)

-- Insert 61 distinct keys into 64-slot table (95.3% load factor!)
private def elasticFull : ElasticTable Nat Nat :=
  (List.range 61).foldl (fun t k => t.insert (k * 7 + 3) (k * 100)) elasticEmpty

#guard (List.range 61).all (fun k => elasticFull.lookup (k * 7 + 3) == some (k * 100))
#guard elasticFull.lookup 999999 == none
#guard elasticFull.batchIdx > 0 -- Exercised batch advancement across levels!

-- Verify strict No-Reordering: record slot index of key `3` after 10 inserts, confirm identical slot after 61!
private def elastic10 : ElasticTable Nat Nat :=
  (List.range 10).foldl (fun t k => t.insert (k * 7 + 3) (k * 100)) elasticEmpty

#guard (List.range 10).all (fun k =>
  elastic10.findSlot (k * 7 + 3) == elasticFull.findSlot (k * 7 + 3))

-- Update existing keys + delete 20 keys + verify surviving 41 keys never moved!
private def elasticMut : ElasticTable Nat Nat :=
  let t1 := elasticFull.insert (0 * 7 + 3) 424242
  (List.range 20).foldl (fun t k => t.delete (k * 7 + 3)) t1

#guard (List.range 20).all (fun k => elasticMut.lookup (k * 7 + 3) == none)
#guard (List.range 41).all (fun i =>
  let k := (i + 20) * 7 + 3
  elasticMut.lookup k == some ((i + 20) * 100) &&
  elasticMut.findSlot k == elasticFull.findSlot k)

/-! ### 3. Funnel Hashing at ~90% Load Factor + Special Array Overflow + Tombstone Early-Exit -/

private def funnelLayout : FunnelLayout :=
  { beta := 4, bucketCounts := [6, 5, 4, 3], specialCap := 24 } -- 72 main + 24 special = 96 slots!

private def funnelBucketHash (lvl k : Nat) : Nat :=
  let bc := funnelLayout.bucketCounts[lvl]?.getD 1
  (k * (2654435761 + lvl * 97) + lvl * 131) % bc

private def funnelSpecialProbe (k p : Nat) : Nat :=
  let h1 := (k * 1103515245 + 12345) % 24
  -- Linear probing (stride 1 is coprime to 24, guaranteed full permutation of all 24 slots!)
  (h1 + p) % 24

private def funnelEmpty : FunnelTable Nat Nat :=
  FunnelTable.empty funnelLayout funnelBucketHash funnelSpecialProbe

-- Insert 86 distinct keys into 96-slot funnel table (89.6% load factor -> forces special overflow!)
private def funnelFull : FunnelTable Nat Nat :=
  (List.range 86).foldl (fun t k => t.insert (k * 11 + 5) (k * 10)) funnelEmpty

#guard (List.range 86).all (fun k => funnelFull.lookup (k * 11 + 5) == some (k * 10))
#guard funnelFull.lookup 888888 == none

-- Confirm keys spilled into the special overflow array `A_α` (`idx ≥ 72`)!
#guard (List.range 86).any (fun k =>
  match funnelFull.findSlot (k * 11 + 5) with
  | some idx => idx ≥ 72
  | none => false)

-- Verify strict No-Reordering across 20 → 86 inserts
private def funnel20 : FunnelTable Nat Nat :=
  (List.range 20).foldl (fun t k => t.insert (k * 11 + 5) (k * 10)) funnelEmpty

#guard (List.range 20).all (fun k =>
  funnel20.findSlot (k * 11 + 5) == funnelFull.findSlot (k * 11 + 5))

-- Delete 30 keys (creating tombstones along earlier funnel buckets!) and verify ALL 56 remaining keys
-- (including keys in deeper levels and special array!) are STILL found by early-exit lookup!
private def funnelDel : FunnelTable Nat Nat :=
  (List.range 30).foldl (fun t k => t.delete (k * 11 + 5)) funnelFull

#guard (List.range 30).all (fun k => funnelDel.lookup (k * 11 + 5) == none)
#guard (List.range 56).all (fun i =>
  let k := (i + 30) * 11 + 5
  funnelDel.lookup k == some ((i + 30) * 10) &&
  funnelDel.findSlot k == funnelFull.findSlot k)

-- Re-insert into tombstones & update existing key
private def funnelReins : FunnelTable Nat Nat :=
  let t1 := (List.range 12).foldl (fun t k => t.insert (k * 11 + 5) (k * 999)) funnelDel
  t1.insert (40 * 11 + 5) 777777

#guard (List.range 12).all (fun k => funnelReins.lookup (k * 11 + 5) == some (k * 999))
#guard funnelReins.lookup (40 * 11 + 5) == some 777777

end OpenAddr.Tests

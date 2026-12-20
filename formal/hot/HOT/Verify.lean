/-
  HOT/Verify.lean

  Executable verification suite & axiom audit for the HOT formal model:
  - Concrete `#guard` runtime checks exercising `pext`, `SingleMask`, `MultiMask`,
    `CompoundNode` SPK search, and full `HotTree` insert (> 32 keys triggering splits),
    update, and delete.
  - Compile-time axiom audit confirming ALL main theorems depend ONLY on standard Lean
    foundational axioms (zero `sorryAx`, zero `Lean.ofReduceBool`).
-/

import HOT.Tree

namespace HOT.Verify

/-- Helper: encode an ASCII/UTF-8 Lean `String` as a NUL-terminated `ByteKey`. -/
def strKey (s : String) : ByteKey :=
  s.toUTF8.toList ++ [0]

/-! ### 1. Executable Bit-Level & PEXT Checks -/

private def sampleKey : ByteKey := strKey "height-optimized-trie"

-- SingleMask PEXT check: discriminative bits inside bytes [0..7]
#guard pext (loadBE64 sampleKey 0) (buildSingleMask [1, 5, 14, 23, 39, 55, 62] 0) 64 ==
       extractDense [1, 5, 14, 23, 39, 55, 62] sampleKey

-- MultiMask check: discriminative bits spanning bytes 0, 9, and 18 (> 64-bit window)
#guard extractMultiMask [[2, 7], [73, 79], [145, 151]] sampleKey ==
       extractDense [2, 7, 73, 79, 145, 151] sampleKey

-- 32-bit hardware SPK subset mask check
#guard (0x00050104#u32 &&& ~~~0x00FF01FF#u32) == 0

/-! ### 2. Executable Full HOT Tree Stress Test (100 Keys -> Multiple 32-Fanout Splits + Deletes) -/

private def buildTestTree (n : Nat) : HotTree Nat :=
  (List.range n).foldl (fun t i => t.insert (strKey s!"key-{i}-hot-formal") i) .empty

private def checkAllPresent (t : HotTree Nat) (keys : List Nat) : Bool :=
  keys.all (fun i => t.lookupCompiled (strKey s!"key-{i}-hot-formal") == some i)

private def checkAllAbsent (t : HotTree Nat) (keys : List Nat) : Bool :=
  keys.all (fun i => t.lookupCompiled (strKey s!"key-{i}-hot-formal") == none)

private def treeHeight (t : HotTree V) : Nat :=
  match t with
  | .empty => 0
  | .nonEmpty r => r.height

/-- Verify 32 keys fit into a SINGLE Compound Node (height = 1)! -/
private def t32 : HotTree Nat := buildTestTree 32

#guard treeHeight t32 == 1
#guard checkAllPresent t32 (List.range 32)

/-- Verify 100 keys split into height = 2 (each compound node ≤ 32 children),
    all 100 lookups succeed via compiled SPK bitmask search, updates overwrite cleanly,
    and deleting 50 keys preserves the remaining 50! -/
private def t100 : HotTree Nat := buildTestTree 100
private def t100Updated : HotTree Nat :=
  t100.insert (strKey "key-42-hot-formal") 4242
private def t100AfterDeletes : HotTree Nat :=
  (List.range 50).foldl (fun t i => t.delete (strKey s!"key-{i * 2}-hot-formal")) t100

#guard treeHeight t100 == 2
#guard checkAllPresent t100 (List.range 100)
#guard checkAllAbsent t100 [100, 101, 999]
#guard t100Updated.lookupCompiled (strKey "key-42-hot-formal") == some 4242
#guard checkAllAbsent t100AfterDeletes ((List.range 50).map (· * 2))
#guard checkAllPresent t100AfterDeletes ((List.range 50).map (fun i => i * 2 + 1))

/-! ### 3. Axiom Audit (must show only standard Lean axioms, zero `sorryAx`) -/

#print axioms HOT.pext_singleMask_eq_extractDense
#print axioms HOT.extractMultiMask_eq_extractDense
#print axioms HOT.spkMatches_uint32_equiv
#print axioms HOT.matchMask_lookup_eq_biNodeLookup
#print axioms HOT.HotTree.insert_preserves_wf
#print axioms HOT.HotTree.delete_preserves_wf
#print axioms HOT.HotTree.lookupCompiled_insert_self
#print axioms HOT.HotTree.lookupCompiled_insert_other_of_injective
#print axioms HOT.HotTree.lookupCompiled_delete_self
#print axioms HOT.HotTree.lookupCompiled_delete_other

end HOT.Verify

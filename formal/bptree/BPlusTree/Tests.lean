/-
  BPlusTree.Tests
  ---------------
  Executable sanity checks and axiom verification ensuring zero `sorryAx`
  and only standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

import BPlusTree.Key
import BPlusTree.Tree
import BPlusTree.Ops
import BPlusTree.PageAlloc

namespace BPlusTree

-- Verify executable order-preserving Int32 encoding
#guard lexLt (encodeInt32 (-2147483648)) (encodeInt32 (-1))
#guard lexLt (encodeInt32 (-1)) (encodeInt32 0)
#guard lexLt (encodeInt32 0) (encodeInt32 1)
#guard lexLt (encodeInt32 1) (encodeInt32 2147483647)

-- Verify lookup matches flatten on a concrete height-2 B+-Tree
private def sampleTree : Node Nat :=
  .internal
    (.leaf [([1], 10), ([2], 20)])
    [ ([5], .leaf [([5], 50), ([7], 70)]),
      ([9], .leaf [([9], 90), ([12], 120)]) ]

#guard lookup sampleTree [1] == some 10
#guard lookup sampleTree [4] == none
#guard lookup sampleTree [5] == some 50
#guard lookup sampleTree [12] == some 120
#guard lookup sampleTree [13] == none

-- Verify zero `sorry` / non-standard axioms across all main theorems
#print axioms encodeInt32_order_preserving
#print axioms lookup_eq_flatten
#print axioms flatten_sorted
#print axioms splitLeaf_preserves_wf
#print axioms splitInternal_preserves_wf
#print axioms mergeLeaves_preserves_wf
#print axioms borrowFromRightLeaf_preserves_wf
#print axioms mergeInternals_preserves_wf
#print axioms collapseRoot_preserves_wf
#print axioms PagePool.alloc_wf
#print axioms PagePool.freePage_wf
#print axioms PagePool.alloc_reuses_free

end BPlusTree

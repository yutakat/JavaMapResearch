/-
  HybridArt.Tests
  ---------------
  Executable checks and `#print axioms` audit for `HybridArt`.
-/

import HybridArt.PrefixLeaf
import HybridArt.AnchorRouting

namespace HybridArt

private def leaf0 : AnchoredLeaf Nat :=
  { anchor := [], leaf := { leafPrefix := [10, 20], suffixes := [([1], 1), ([3], 3)] } }

private def leaf1 : AnchoredLeaf Nat :=
  { anchor := [10, 20, 5], leaf := { leafPrefix := [10, 20], suffixes := [([5], 5), ([9], 9)] } }

private def sampleChain : List (AnchoredLeaf Nat) := [leaf0, leaf1]

#guard lookupByFloor sampleChain [10, 20, 1] == some 1
#guard lookupByFloor sampleChain [10, 20, 4] == none
#guard lookupByFloor sampleChain [10, 20, 5] == some 5
#guard lookupByFloor sampleChain [10, 20, 9] == some 9
#guard lookupByFloor sampleChain [10, 21] == none

#print axioms lexCmp_append_left
#print axioms PrefixLeaf.lookup_eq_decode
#print axioms PrefixLeaf.sorted_iff_decode_sorted
#print axioms PrefixLeaf.shrinkPrefix_preserves_decode
#print axioms PrefixLeaf.shrinkPrefix_preserves_sorted
#print axioms PrefixLeaf.lookupSuffixEncoded_eq_decode
#print axioms PrefixLeaf.encodeSuffixes_sorted_iff
#print axioms lookupByFloor_eq_flatten
#print axioms mergeLeaves_preserves_chain

end HybridArt

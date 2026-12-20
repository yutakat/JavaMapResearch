/-
  Roart.Tests
  -----------
  Executable checks and `#print axioms` verification ensuring zero `sorryAx`
  and only standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

import Roart.Swar
import Roart.Tree
import Roart.Split

namespace Roart

-- Verify SWAR fingerprint matching across 8 lanes
#guard laneHighBit (swarMatchByte 0x81_82_83_84_85_86_87_88 0x88) 0 == true
#guard laneHighBit (swarMatchByte 0x81_82_83_84_85_86_87_88 0x88) 1 == false
#guard laneHighBit (swarMatchByte 0x81_82_83_84_85_86_87_88 0x85) 3 == true
#guard laneHighBit (swarMatchByte 0x81_82_83_84_85_86_87_88 0x81) 7 == true
#guard swarMatchByte 0x81_82_83_84_85_86_87_88 0xFF == 0

-- Verify ROART lookup on a concrete tree with internal prefix, prefixLeaf, SingleLeaf & LeafArray
private def sampleRoart : Node Nat :=
  .internal [10, 20] (some 100)
    [ (1, .singleLeaf [10, 20, 1, 5] 101),
      (2, .leafArray [([10, 20, 2, 9], 209), ([10, 20, 2, 3], 203)]) ]

#guard lookup sampleRoart [10, 20] == some 100
#guard lookup sampleRoart [10, 20, 1, 5] == some 101
#guard lookup sampleRoart [10, 20, 1, 6] == none
#guard lookup sampleRoart [10, 20, 2, 3] == some 203
#guard lookup sampleRoart [10, 20, 2, 9] == some 209
#guard lookup sampleRoart [10, 21] == none

-- Axiom audit: standard axioms only
#print axioms swarHasZeroByte_lane0
#print axioms makeTag_ne_zero
#print axioms lookup_eq_flatten
#print axioms promoteSingle_preserves_lookup
#print axioms splitLeafArray_preserves_lookup
#print axioms prefixSplit_preserves_lookup
#print axioms prune_upper_bound_sound

end Roart

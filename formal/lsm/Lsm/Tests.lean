import Lsm.Levels
import Lsm.Bloom
import Lsm.Surf

namespace Lsm.Tests

private def k1 : ByteKey := [1, 2]
private def k2 : ByteKey := [1, 3]
private def k3 : ByteKey := [2, 0]

private def runNew : Run Nat :=
  [(k1, .tombstone), (k2, .val 20)]

private def runOld : Run Nat :=
  [(k1, .val 10), (k2, .val 2), (k3, .val 30)]

example : externalLookup [runNew, runOld] k1 = none := by decide
example : externalLookup [runNew, runOld] k2 = some 20 := by decide
example : externalLookup [runNew, runOld] k3 = some 30 := by decide
example : dropTombstones (mergeRuns runNew runOld) = [(k2, .val 20), (k3, .val 30)] := by
  simp [runNew, runOld, k1, k2, k3, mergeRuns, lexCmp, dropTombstones]

#print axioms Lsm.mergeRuns_sorted
#print axioms Lsm.lookupRun_mergeRuns
#print axioms Lsm.compactAdjacent_preserves_lookup
#print axioms Lsm.compactBottom_preserves_external
#print axioms Lsm.bloom_no_false_negatives
#print axioms Lsm.lookupRunWithBloom_eq
#print axioms Lsm.surf_point_no_false_negatives
#print axioms Lsm.lookupRunWithSurf_eq
#print axioms Lsm.surf_range_no_false_negatives

end Lsm.Tests

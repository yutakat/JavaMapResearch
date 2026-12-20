import ConcSwiss.GroupLock

/-!
# ConcSwiss.Migration

Formal model of cooperative multi-threaded table resizing (`oldTab -> newTab`):
- Disjoint chunked strides partition `[0, numGroups)` without overlap.
- `this.table` is published to `newTab` only when `remainingGroups = 0`,
  i.e., every group `g < numGroups` has been locked, copied, and marked `MOVED`.
- Combined with `moved_blocks_all_writes`, `oldTab` becomes a completely frozen
  immutable snapshot, so concurrent readers that loaded `oldTab` before publication
  remain wait-free without blocking on migration.
-/

namespace ConcSwiss

structure MigrationState (numGroups : Nat) where
  groupVer : Fin numGroups → Nat
  published : Bool

/-- All groups have been marked `MOVED`. -/
def allGroupsMoved {n : Nat} (st : MigrationState n) : Prop :=
  ∀ g : Fin n, isMoved (st.groupVer g) = true

/-- Invariant: `published = true` implies every group in `oldTab` is `MOVED`. -/
def migrationSafe {n : Nat} (st : MigrationState n) : Prop :=
  st.published = true → allGroupsMoved st

/-- Claiming chunk `k` of size `stride` covers `[k*stride, (k+1)*stride)`.
    Distinct chunks are pairwise disjoint. -/
theorem strides_disjoint (stride k1 k2 g : Nat)
    (h1 : k1 * stride ≤ g ∧ g < (k1 + 1) * stride)
    (h2 : k2 * stride ≤ g ∧ g < (k2 + 1) * stride) :
    k1 = k2 := by
  apply Decidable.byContradiction
  intro hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt'
  · have h1' : (k1 + 1) * stride ≤ k2 * stride := Nat.mul_le_mul_right stride hlt
    omega
  · have h2' : (k2 + 1) * stride ≤ k1 * stride := Nat.mul_le_mul_right stride hgt'
    omega

/-- Once `oldTab` is published (`allGroupsMoved`), NO group in `oldTab` can ever
    be write-locked again. -/
theorem published_oldTab_completely_frozen {n : Nat} (st : MigrationState n)
    (hsafe : migrationSafe st) (hpub : st.published = true) (g : Fin n) :
    lockGroup (st.groupVer g) = none := by
  exact moved_blocks_all_writes (st.groupVer g) (hsafe hpub g)

/-- A reader reading a `MOVED` group while `oldTab` is still migrating sees an
    unlocked, permanently frozen group (`isLocked = false`, `lockGroup = none`). -/
theorem moved_group_wait_free_readable (v vL : Nat) (h : lockGroup v = some vL) :
    let vm := unlockGroupMoved vL
    isLocked vm = false ∧ lockGroup vm = none := by
  have hm := unlockGroupMoved_sets_moved_and_strict v vL h
  exact ⟨hm.2.1, moved_blocks_all_writes (unlockGroupMoved vL) hm.1⟩

end ConcSwiss

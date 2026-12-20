/-!
# ConcSwiss.GroupLock

Formal model of the 64-bit per-group optimistic `verLock` stored alongside
each 8-slot SWAR control word in `ConcurrentSwissHashMap`:
  `meta[2*g]`     = 8-byte SWAR control word (`ctrl64`)
  `meta[2*g + 1]` = 64-bit `verLock`

Bit layout of `verLock : Nat`:
- Bit 0 (`v % 2 = 1`)       : `LOCKED` (exclusive writer holds group `g`)
- Bit 1 (`(v / 2) % 2 = 1`) : `MOVED`  (group `g` migrated to `nextTable`, frozen immutable)
- Bits 2..                  : monotonic version counter (`v / 4`)
-/

namespace ConcSwiss

def isLocked (v : Nat) : Bool := (v % 2) == 1
def isMoved  (v : Nat) : Bool := ((v / 2) % 2) == 1
def isClean  (v : Nat) : Bool := (v % 4) == 0

/-- Acquire exclusive write lock on a clean group: `4k -> 4k + 1`. -/
def lockGroup (v : Nat) : Option Nat :=
  if isClean v then some (v + 1) else none

/-- Release exclusive write lock normally: `(4k + 1) -> 4k + 4`. -/
def unlockGroup (vLocked : Nat) : Nat := vLocked + 3

/-- Release exclusive write lock after migration, marking group `MOVED`: `(4k + 1) -> 4k + 6`. -/
def unlockGroupMoved (vLocked : Nat) : Nat := vLocked + 5

theorem lockGroup_some_iff (v : Nat) :
    (lockGroup v).isSome = true ↔ isClean v = true := by
  unfold lockGroup
  cases h : isClean v <;> simp

theorem lockGroup_sets_locked (v v' : Nat) (h : lockGroup v = some v') :
    isLocked v' = true ∧ isMoved v' = false ∧ v' = v + 1 := by
  unfold lockGroup isClean isLocked isMoved at *
  split at h
  · rename_i hc
    injection h with heq
    subst heq
    have hmod : v % 4 = 0 := by simpa using hc
    refine ⟨?_, ?_, rfl⟩
    · simp; omega
    · simp; omega
  · cases h

theorem unlockGroup_clean_and_strict (v vLocked : Nat) (h : lockGroup v = some vLocked) :
    let vNext := unlockGroup vLocked
    isClean vNext = true ∧ isLocked vNext = false ∧ isMoved vNext = false ∧ v < vNext := by
  unfold lockGroup isClean isLocked isMoved unlockGroup at *
  split at h
  · rename_i hc
    injection h with heq
    subst heq
    have hmod : v % 4 = 0 := by simpa using hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp; omega
    · simp; omega
    · simp; omega
    · omega
  · cases h

theorem unlockGroupMoved_sets_moved_and_strict (v vLocked : Nat) (h : lockGroup v = some vLocked) :
    let vMoved := unlockGroupMoved vLocked
    isMoved vMoved = true ∧ isLocked vMoved = false ∧ isClean vMoved = false ∧ v < vMoved := by
  unfold lockGroup isClean isLocked isMoved unlockGroupMoved at *
  split at h
  · rename_i hc
    injection h with heq
    subst heq
    have hmod : v % 4 = 0 := by simpa using hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp; omega
    · simp; omega
    · simp; omega
    · omega
  · cases h

/-- Once a group is marked `MOVED`, no future writer can acquire its lock:
    the group's `ctrl64` and `kv` slots become permanently immutable. -/
theorem moved_blocks_all_writes (v : Nat) (hm : isMoved v = true) :
    lockGroup v = none := by
  unfold lockGroup isClean isMoved at *
  have hdiv : (v / 2) % 2 = 1 := by simpa using hm
  have hne : v % 4 ≠ 0 := by omega
  have hc : (v % 4 == 0) = false := by
    cases h : (v % 4 == 0)
    · rfl
    · exfalso; exact hne (by simpa using h)
  simp [hc]

/-- Validated optimistic read: any unlocked write transition strictly increases `verLock`,
    so if a reader observes `vBefore == vAfter`, no write completed in between. -/
inductive GroupStep : Nat → Nat → Prop where
  | refl  (v : Nat) : GroupStep v v
  | write (v vL : Nat) (h : lockGroup v = some vL) : GroupStep v (unlockGroup vL)
  | move  (v vL : Nat) (h : lockGroup v = some vL) : GroupStep v (unlockGroupMoved vL)
  | trans {a b c : Nat} : GroupStep a b → GroupStep b c → GroupStep a c

theorem groupStep_le {a b : Nat} (h : GroupStep a b) : a ≤ b := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | write v vL hl =>
    have := (unlockGroup_clean_and_strict v vL hl).2.2.2
    omega
  | move v vL hl =>
    have := (unlockGroupMoved_sets_moved_and_strict v vL hl).2.2.2
    omega
  | trans _ _ ih1 ih2 => exact Nat.le_trans ih1 ih2

theorem no_write_if_version_unchanged {v0 v1 v2 : Nat}
    (_h1 : GroupStep v0 v1) (hWrite : v0 < v1) (h2 : GroupStep v1 v2) :
    v0 ≠ v2 := by
  have hle := groupStep_le h2
  omega

end ConcSwiss

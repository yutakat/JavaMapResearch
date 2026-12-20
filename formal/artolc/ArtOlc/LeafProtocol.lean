import ArtOlc.VersionLock

/-!
# Lock-Free Leaf Value Update (`CAS`) vs. `TOMBSTONE` Removal Linearizability

Models the atomic state machine of `OlcArtNode.Leaf.value`:
- Live state: `LeafState.live v` (stores a user value `v : Val`)
- Retired state: `LeafState.tombstone` (set atomically by `remove` while holding `parent`'s lock)

Proves:
1. `tombstone` is an absorbing state: once `remove` swaps `leaf.value` to `tombstone`,
   no lock-free `putUpdate` CAS can ever resurrect or overwrite the leaf.
2. `putUpdate` and `remove` are mutually exclusive at the atomic slot: every concurrent
   race linearizes cleanly into either `(putUpdate -> remove)` or `(remove -> putUpdate retries)`.
3. An OLC `get` that reads `live v` and subsequently validates `parent` at `pv` is
   linearizable prior to any `remove` of that leaf.
-/

namespace ArtOlc

inductive LeafState (Val : Type) where
  | live (v : Val)
  | tombstone
  deriving DecidableEq, Repr

/-- Lock-free `putUpdateExisting(newVal)` attempts CAS from `live expected` to `live newVal`. -/
def tryPutUpdate {Val : Type} [DecidableEq Val]
    (cur : LeafState Val) (expected newVal : Val) : LeafState Val × Bool :=
  match cur with
  | .live v => if v == expected then (.live newVal, true) else (cur, false)
  | .tombstone => (.tombstone, false)

/-- `remove()` executes atomic `getAndSet(tombstone)` while holding `parent`'s write lock. -/
def atomicTombstone {Val : Type} (cur : LeafState Val) : LeafState Val × Option Val :=
  match cur with
  | .live v => (.tombstone, some v)
  | .tombstone => (.tombstone, none)

/-- Once tombstoned, no `putUpdate` CAS can ever succeed or alter the leaf state. -/
theorem tombstone_rejects_putUpdate {Val : Type} [DecidableEq Val]
    (expected newVal : Val) :
    tryPutUpdate (LeafState.tombstone : LeafState Val) expected newVal =
      (LeafState.tombstone, false) := rfl

/-- Once tombstoned, a second `remove` observes `none` (idempotent removal). -/
theorem tombstone_rejects_second_remove {Val : Type} :
    atomicTombstone (LeafState.tombstone : LeafState Val) = (.tombstone, none) := rfl

/-- **Interleaving 1 (`putUpdate` wins before `remove`)**:
    `putUpdate` succeeds with `newVal`, and subsequent `remove` atomically observes
    `some newVal` and transitions to `tombstone`. -/
theorem putUpdate_then_remove {Val : Type} [DecidableEq Val]
    (oldVal newVal : Val) :
    let (s1, ok) := tryPutUpdate (LeafState.live oldVal) oldVal newVal
    let (s2, removed) := atomicTombstone s1
    ok = true ∧ s2 = LeafState.tombstone ∧ removed = some newVal := by
  simp [tryPutUpdate, atomicTombstone]

/-- **Interleaving 2 (`remove` wins before `putUpdate`)**:
    `remove` returns `some oldVal` and transitions to `tombstone`, forcing `putUpdate`
    to fail (`false`) and restart from root as a fresh insert. -/
theorem remove_then_putUpdate {Val : Type} [DecidableEq Val]
    (oldVal newVal : Val) :
    let (s1, removed) := atomicTombstone (LeafState.live oldVal)
    let (s2, ok) := tryPutUpdate s1 oldVal newVal
    removed = some oldVal ∧ s2 = LeafState.tombstone ∧ ok = false := by
  simp [tryPutUpdate, atomicTombstone]

/-- **OLC `get` Linearizability Before `remove`**:
    Because `remove` acquires `parent`'s write lock (`vl > pv`) BEFORE calling
    `atomicTombstone`, any reader that observes `parent.vl == pv` (clean) AFTER
    reading `LeafState.live v` proves that `remove` had not yet acquired `parent`'s
    lock when `v` was read. -/
theorem get_valid_implies_not_yet_removed
    {parentVL : Nat → Nat}
    (hMono : ∀ t₁ t₂, t₁ ≤ t₂ → parentVL t₁ ≤ parentVL t₂)
    {t_p t_read t_val t_remLock : Nat}
    (hOrder : t_p ≤ t_read ∧ t_read ≤ t_val)
    (hValid : parentVL t_val = parentVL t_p)
    (hRemBumps : parentVL t_p < parentVL t_remLock) :
    t_read < t_remLock :=
  Decidable.byContradiction fun hge => by
    have hle : t_remLock ≤ t_val := by omega
    have hm := hMono t_remLock t_val hle
    omega

end ArtOlc

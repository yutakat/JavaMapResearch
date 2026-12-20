/-
  OpenAddr/Table.lean

  Shared open-addressing hash-table foundation for arXiv:2501.02305
  ("Optimal Bounds for Open Addressing Without Reordering", Farach-Colton, Krapivin, Kuszmaul 2025).

  Defines:
  - `Slot K V`: `empty | tombstone | occupied K V`
  - `Table K V`: flat slot array with `NoDuplicateKeys` and `tableLookup`
  - `PreservesLiveSlots`: the formal **No-Reordering Invariant** (once a key `k` is placed at slot `s`,
    inserting any other key `k' ≠ k` leaves `table[s] = occupied k v` completely untouched!)
  - `LevelLayout`: disjoint contiguous subarray partition `A_0, A_1, ..., A_{m-1}` of `[0, cap)`
-/

namespace OpenAddr

inductive Slot (K V : Type) where
  | empty : Slot K V
  | tombstone : Slot K V
  | occupied (k : K) (v : V) : Slot K V
  deriving Repr, DecidableEq

def Slot.hasKey [DecidableEq K] (k : K) : Slot K V → Bool
  | .occupied k' _ => k == k'
  | _ => false

def Slot.isOccupied : Slot K V → Bool
  | .occupied _ _ => true
  | _ => false

def Slot.isEmpty : Slot K V → Bool
  | .empty => true
  | _ => false

def Slot.isAvailable : Slot K V → Bool
  | .empty => true
  | .tombstone => true
  | .occupied _ _ => false

/-- Flat open-addressing table represented as a list of slots of fixed capacity. -/
abbrev Table (K V : Type) := List (Slot K V)

/-- Reference linear lookup over all slots (ground-truth map semantics). -/
def flatLookup [DecidableEq K] (t : Table K V) (k : K) : Option V :=
  match t with
  | [] => none
  | .occupied k' v :: rest => if k' == k then some v else flatLookup rest k
  | _ :: rest => flatLookup rest k

/-- Every live key appears in at most one slot across the entire table. -/
def NoDupKeys (t : Table K V) : Prop :=
  ∀ i j (hi : i < t.length) (hj : j < t.length) k v1 v2,
    t[i] = .occupied k v1 → t[j] = .occupied k v2 → i = j

/-- **No-Reordering Invariant**: inserting/updating key `target` NEVER moves or alters
    any occupied slot holding a different key `k ≠ target`. -/
def PreservesOtherLiveSlots (t t' : Table K V) (target : K) : Prop :=
  ∃ hlen : t'.length = t.length,
    ∀ idx (hi : idx < t.length) k v,
      t[idx] = .occupied k v → k ≠ target → t'[idx]'(by omega) = .occupied k v

/-- Helper: `flatLookup` finds `some v` at `idx` when `NoDupKeys` holds. -/
theorem flatLookup_eq_some_of_getElem [DecidableEq K] {t : Table K V}
    (hnd : NoDupKeys t) {idx : Nat} (hi : idx < t.length) {k : K} {v : V}
    (hslot : t[idx] = .occupied k v) :
    flatLookup t k = some v := by
  induction t generalizing idx with
  | nil => simp at hi
  | cons s rest ih =>
    have hnd_rest : NoDupKeys rest := by
      intro i j hi' hj' k' v1 v2 h1 h2
      have := hnd (i + 1) (j + 1) (Nat.succ_lt_succ hi') (Nat.succ_lt_succ hj') k' v1 v2 h1 h2
      omega
    cases idx with
    | zero =>
      simp only [List.getElem_cons_zero] at hslot
      subst hslot
      simp [flatLookup]
    | succ idx' =>
      simp only [List.getElem_cons_succ] at hslot
      cases hs : s with
      | empty => exact ih hnd_rest (Nat.lt_of_succ_lt_succ hi) hslot
      | tombstone => exact ih hnd_rest (Nat.lt_of_succ_lt_succ hi) hslot
      | occupied k0 v0 =>
        simp only [flatLookup]
        by_cases heq : k0 = k
        · exfalso
          subst heq
          have hzero := hnd 0 (idx' + 1) (Nat.zero_lt_succ _) hi k0 v0 v hs hslot
          omega
        · have hbe : (k0 == k) = false := beq_false_of_ne heq
          simp only [hbe, Bool.false_eq_true, ↓reduceIte]
          exact ih hnd_rest (Nat.lt_of_succ_lt_succ hi) hslot

/-- Helper: `flatLookup` returns `none` iff no slot holds `k`. -/
theorem flatLookup_eq_none_iff [DecidableEq K] {t : Table K V} {k : K} :
    flatLookup t k = none ↔ ∀ idx (hi : idx < t.length) v, t[idx] ≠ .occupied k v := by
  induction t with
  | nil => simp [flatLookup]
  | cons s rest ih =>
    cases s with
    | empty =>
      simp only [flatLookup, ih]
      constructor
      · intro h idx hi v
        cases idx with
        | zero => simp
        | succ idx' => exact h idx' (Nat.lt_of_succ_lt_succ hi) v
      · intro h idx hi v
        exact h (idx + 1) (Nat.succ_lt_succ hi) v
    | tombstone =>
      simp only [flatLookup, ih]
      constructor
      · intro h idx hi v
        cases idx with
        | zero => simp
        | succ idx' => exact h idx' (Nat.lt_of_succ_lt_succ hi) v
      · intro h idx hi v
        exact h (idx + 1) (Nat.succ_lt_succ hi) v
    | occupied k0 v0 =>
      simp only [flatLookup]
      by_cases heq : k0 = k
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
        intro h
        exact h 0 (Nat.zero_lt_succ _) v0 rfl
      · have hbe : (k0 == k) = false := beq_false_of_ne heq
        simp only [hbe, Bool.false_eq_true, ↓reduceIte, ih]
        constructor
        · intro h idx hi v
          cases idx with
          | zero => simp [heq]
          | succ idx' => exact h idx' (Nat.lt_of_succ_lt_succ hi) v
        · intro h idx hi v
          exact h (idx + 1) (Nat.succ_lt_succ hi) v

/-- Writing a fresh key `k` into slot `pos` (when `k` is not occupied anywhere else)
    preserves `NoDupKeys` AND satisfies `PreservesOtherLiveSlots`! -/
theorem set_occupied_preserves_noDup {t : Table K V} (hnd : NoDupKeys t)
    {pos : Nat} (hpos : pos < t.length) {k : K} {v : V}
    (hfree : ¬(t[pos].isOccupied = true))
    (hfresh : ∀ j (hj : j < t.length) v', t[j] ≠ .occupied k v') :
    NoDupKeys (t.set pos (.occupied k v)) ∧
    PreservesOtherLiveSlots t (t.set pos (.occupied k v)) k := by
  constructor
  · intro i j hi hj k' v1 v2 h1 h2
    simp only [List.length_set] at hi hj
    by_cases hip : i = pos <;> by_cases hjp : j = pos
    · omega
    · subst hip
      rw [List.getElem_set_self] at h1
      rw [List.getElem_set_ne (by omega)] at h2
      cases h1
      exact absurd h2 (hfresh j (by omega) v2)
    · subst hjp
      rw [List.getElem_set_ne (by omega)] at h1
      rw [List.getElem_set_self] at h2
      cases h2
      exact absurd h1 (hfresh i (by omega) v1)
    · rw [List.getElem_set_ne (by omega)] at h1
      rw [List.getElem_set_ne (by omega)] at h2
      exact hnd i j hi hj k' v1 v2 h1 h2
  · refine ⟨List.length_set, ?_⟩
    intro idx hi k' v' hslot hne
    by_cases hidx : idx = pos
    · subst hidx
      rw [hslot] at hfree; simp [Slot.isOccupied] at hfree
    · rw [List.getElem_set_ne (by omega)]; exact hslot

/-- Updating the value of an existing key `k` at slot `pos` preserves `NoDupKeys` and
    `PreservesOtherLiveSlots`. -/
theorem set_update_preserves_noDup {t : Table K V} (hnd : NoDupKeys t)
    {pos : Nat} (hpos : pos < t.length) {k : K} {vOld vNew : V}
    (hcur : t[pos] = .occupied k vOld) :
    NoDupKeys (t.set pos (.occupied k vNew)) ∧
    PreservesOtherLiveSlots t (t.set pos (.occupied k vNew)) k := by
  constructor
  · intro i j hi hj k' v1 v2 h1 h2
    simp only [List.length_set] at hi hj
    by_cases hip : i = pos <;> by_cases hjp : j = pos
    · omega
    · subst hip
      rw [List.getElem_set_self] at h1
      rw [List.getElem_set_ne (by omega)] at h2
      cases h1
      exact absurd (hnd i j (by omega) (by omega) k vOld v2 hcur h2) (by omega)
    · subst hjp
      rw [List.getElem_set_ne (by omega)] at h1
      rw [List.getElem_set_self] at h2
      cases h2
      exact absurd (hnd i j (by omega) (by omega) k v1 vOld h1 hcur) (by omega)
    · rw [List.getElem_set_ne (by omega)] at h1
      rw [List.getElem_set_ne (by omega)] at h2
      exact hnd i j hi hj k' v1 v2 h1 h2
  · refine ⟨List.length_set, ?_⟩
    intro idx hi k' v' hslot hne
    by_cases hidx : idx = pos
    · subst hidx
      rw [hcur] at hslot; cases hslot; exact absurd rfl hne
    · rw [List.getElem_set_ne (by omega)]; exact hslot

/-- Deleting key `k` at slot `pos` (writing `.tombstone`) preserves `NoDupKeys` and
    `PreservesOtherLiveSlots`. -/
theorem set_tombstone_preserves_noDup {t : Table K V} (hnd : NoDupKeys t)
    {pos : Nat} (hpos : pos < t.length) {k : K} {vOld : V}
    (hcur : t[pos] = .occupied k vOld) :
    NoDupKeys (t.set pos .tombstone) ∧
    PreservesOtherLiveSlots t (t.set pos .tombstone) k := by
  constructor
  · intro i j hi hj k' v1 v2 h1 h2
    simp only [List.length_set] at hi hj
    by_cases hip : i = pos
    · subst hip; rw [List.getElem_set_self] at h1; cases h1
    · by_cases hjp : j = pos
      · subst hjp; rw [List.getElem_set_self] at h2; cases h2
      · rw [List.getElem_set_ne (by omega)] at h1
        rw [List.getElem_set_ne (by omega)] at h2
        exact hnd i j hi hj k' v1 v2 h1 h2
  · refine ⟨List.length_set, ?_⟩
    intro idx hi k' v' hslot hne
    by_cases hidx : idx = pos
    · subst hidx
      rw [hcur] at hslot; cases hslot; exact absurd rfl hne
    · rw [List.getElem_set_ne (by omega)]; exact hslot

/-- Disjoint contiguous subarray partition of `[0, cap)` into `m` levels `A_0, ..., A_{m-1}`. -/
structure LevelLayout where
  sizes : List Nat
  deriving Repr

def LevelLayout.numLevels (L : LevelLayout) : Nat := L.sizes.length

def LevelLayout.totalCap (L : LevelLayout) : Nat := L.sizes.sum

def LevelLayout.offset (L : LevelLayout) (lvl : Nat) : Nat :=
  (L.sizes.take lvl).sum

theorem LevelLayout.offset_add_size_le_totalCap (L : LevelLayout) {lvl : Nat}
    (hl : lvl < L.sizes.length) :
    L.offset lvl + L.sizes[lvl] ≤ L.totalCap := by
  unfold LevelLayout.offset LevelLayout.totalCap
  have hsplit : L.sizes = L.sizes.take lvl ++ L.sizes[lvl] :: L.sizes.drop (lvl + 1) := by
    have h1 := List.take_append_drop lvl L.sizes
    have h2 : L.sizes.drop lvl = L.sizes[lvl] :: L.sizes.drop (lvl + 1) := List.drop_eq_getElem_cons hl
    rw [h2] at h1
    exact h1.symm
  have hsum := congrArg List.sum hsplit
  simp only [List.sum_append, List.sum_cons] at hsum
  omega

/-- Two distinct levels `l1 < l2` map to strictly disjoint slot ranges! -/
theorem LevelLayout.disjoint_levels (L : LevelLayout) {l1 l2 : Nat}
    (hl1 : l1 < L.sizes.length) (hl2 : l2 < L.sizes.length) (hlt : l1 < l2) :
    L.offset l1 + L.sizes[l1] ≤ L.offset l2 := by
  unfold LevelLayout.offset
  have htake : L.sizes.take l2 = L.sizes.take l1 ++ L.sizes[l1] :: (L.sizes.take l2).drop (l1 + 1) := by
    have h1 : (L.sizes.take l2).take l1 = L.sizes.take l1 := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have hlen : l1 < (L.sizes.take l2).length := by simp; omega
    have hget : (L.sizes.take l2)[l1]'hlen = L.sizes[l1] := List.getElem_take
    have hsp := List.take_append_drop l1 (L.sizes.take l2)
    have hdr := List.drop_eq_getElem_cons hlen
    rw [hdr, h1, hget] at hsp
    exact hsp.symm
  have hsum := congrArg List.sum htake
  simp only [List.sum_append, List.sum_cons] at hsum
  omega

/-- Slot index `L.offset lvl + localIdx` lies strictly within `[0, L.totalCap)` whenever
    `localIdx < L.sizes[lvl]`. -/
theorem LevelLayout.globalIdx_lt_totalCap (L : LevelLayout) {lvl localIdx : Nat}
    (hl : lvl < L.sizes.length) (hloc : localIdx < L.sizes[lvl]) :
    L.offset lvl + localIdx < L.totalCap := by
  have h := L.offset_add_size_le_totalCap hl
  omega

/-- Distinct `(lvl, localIdx)` pairs ALWAYS map to distinct global slot indices! -/
theorem LevelLayout.globalIdx_injective (L : LevelLayout)
    {l1 l2 o1 o2 : Nat}
    (hl1 : l1 < L.sizes.length) (hl2 : l2 < L.sizes.length)
    (ho1 : o1 < L.sizes[l1]) (ho2 : o2 < L.sizes[l2])
    (heq : L.offset l1 + o1 = L.offset l2 + o2) :
    l1 = l2 ∧ o1 = o2 := by
  rcases Nat.lt_trichotomy l1 l2 with hlt | rfl | hgt
  · have hd := L.disjoint_levels hl1 hl2 hlt; omega
  · exact ⟨rfl, by omega⟩
  · have hd := L.disjoint_levels hl2 hl1 hgt; omega

end OpenAddr

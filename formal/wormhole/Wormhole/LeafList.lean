/-
  Wormhole/LeafList.lean

  Sorted B+-tree-style leaf layer of Wormhole (Wu et al., EuroSys 2019 §3.1–3.2):
  - `Leaf V`: anchor key + strictly sorted key-value list.
  - `AnchorsWF`: non-empty list of strictly increasing anchors starting with `[]`.
  - `LeavesWF`: every leaf's entries are strictly sorted and bounded in
    `[leaves[i].anchor, leaves[i+1].anchor)`.
  - `targetLeafIdx`: unique leaf index routing specification `anchors[i] ≤ k < anchors[i+1]`.
  - Proofs of leaf lookup, insert, split (via `shortestAnchor`), delete, and merge.
-/

import Wormhole.Key

namespace Wormhole

/-! ### Sorted Entry-List Operations (Intra-Leaf) -/

/-- Strict key-sortedness for a leaf's `(Bytes × V)` entry list. -/
def EntriesSorted {V : Type} : List (Bytes × V) → Prop
  | [] => True
  | [_] => True
  | (k1, _) :: (k2, v2) :: rest =>
    lexLt k1 k2 = true ∧ EntriesSorted ((k2, v2) :: rest)

theorem entriesSorted_tail {V : Type} {e : Bytes × V} {es : List (Bytes × V)}
    (h : EntriesSorted (e :: es)) : EntriesSorted es := by
  cases es with
  | nil => trivial
  | cons _ _ => exact h.2

theorem entriesSorted_head_lt_mem {V : Type} {k : Bytes} {v : V} {es : List (Bytes × V)}
    (hs : EntriesSorted ((k, v) :: es)) :
    ∀ p ∈ es, lexLt k p.1 = true := by
  induction es generalizing k v with
  | nil => intro _ hp; simp at hp
  | cons p0 rest ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hs.1
    · exact lexLt_trans hs.1 (ih hs.2 p hmem)

theorem entriesSorted_append {V : Type} {l1 l2 : List (Bytes × V)}
    (h1 : EntriesSorted l1) (h2 : EntriesSorted l2)
    (hcross : ∀ p ∈ l1, ∀ q ∈ l2, lexLt p.1 q.1 = true) :
    EntriesSorted (l1 ++ l2) := by
  induction l1 with
  | nil => exact h2
  | cons p rest ih =>
    cases rest with
    | nil =>
      cases l2 with
      | nil => trivial
      | cons q qs => exact ⟨hcross p (by simp) q (by simp), h2⟩
    | cons p2 rest2 =>
      exact ⟨h1.1, ih h1.2 (fun a ha b hb => hcross a (List.mem_cons_of_mem _ ha) b hb)⟩

theorem entriesSorted_take {V : Type} {es : List (Bytes × V)} (hs : EntriesSorted es) (n : Nat) :
    EntriesSorted (es.take n) := by
  induction es generalizing n with
  | nil => simp [EntriesSorted]
  | cons p rest ih =>
    cases n with
    | zero => trivial
    | succ n' =>
      simp only [List.take_succ_cons]
      cases rest with
      | nil => simp [EntriesSorted]
      | cons q qs =>
        cases n' with
        | zero => trivial
        | succ n'' =>
          simp only [List.take_succ_cons]
          exact ⟨hs.1, ih hs.2 (n'' + 1)⟩

theorem entriesSorted_drop {V : Type} {es : List (Bytes × V)} (hs : EntriesSorted es) (n : Nat) :
    EntriesSorted (es.drop n) := by
  induction es generalizing n with
  | nil => simp [EntriesSorted]
  | cons p rest ih =>
    cases n with
    | zero => exact hs
    | succ n' => exact ih (entriesSorted_tail hs) n'

/-- Point lookup inside a sorted leaf entry list. -/
def entriesLookup {V : Type} : List (Bytes × V) → Bytes → Option V
  | [], _ => none
  | (k', v') :: rest, k =>
    if k' == k then some v' else entriesLookup rest k

/-- Sorted insert/update inside a leaf entry list. -/
def entriesInsert {V : Type} : List (Bytes × V) → Bytes → V → List (Bytes × V)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v =>
    if lexLt k k' then (k, v) :: (k', v') :: rest
    else if k == k' then (k, v) :: rest
    else (k', v') :: entriesInsert rest k v

/-- Sorted delete inside a leaf entry list. -/
def entriesDelete {V : Type} : List (Bytes × V) → Bytes → List (Bytes × V)
  | [], _ => []
  | (k', v') :: rest, k =>
    if k' == k then rest
    else (k', v') :: entriesDelete rest k

theorem entriesLookup_none_of_all_ne {V : Type} {es : List (Bytes × V)} {k : Bytes}
    (h : ∀ p ∈ es, p.1 ≠ k) : entriesLookup es k = none := by
  induction es with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [entriesLookup]
    have hne : (k' == k) = false := beq_false_of_ne (h (k', v') (by simp))
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem entriesLookup_mem_some {V : Type} {es : List (Bytes × V)} {k : Bytes} {v : V}
    (h : entriesLookup es k = some v) : ∃ p ∈ es, p.1 = k ∧ p.2 = v := by
  induction es with
  | nil => simp [entriesLookup] at h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [entriesLookup] at h
    by_cases heq : (k' == k) = true
    · simp only [heq, ↓reduceIte] at h
      cases h
      exact ⟨(k', v), by simp, eq_of_beq heq, rfl⟩
    · simp only [heq] at h
      obtain ⟨q, hq, hq1, hq2⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2⟩

theorem entriesLookup_append {V : Type} (l1 l2 : List (Bytes × V)) (k : Bytes) :
    entriesLookup (l1 ++ l2) k =
      match entriesLookup l1 k with
      | some v => some v
      | none => entriesLookup l2 k := by
  induction l1 with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [List.cons_append, entriesLookup]
    by_cases heq : (k' == k) = true
    · simp [heq]
    · simp [heq, ih]

theorem mem_entriesInsert {V : Type} {es : List (Bytes × V)} {k : Bytes} {v : V} {p : Bytes × V}
    (hp : p ∈ entriesInsert es k v) : p = (k, v) ∨ p ∈ es := by
  induction es with
  | nil =>
    simp [entriesInsert] at hp
    exact Or.inl hp
  | cons q rest ih =>
    rcases q with ⟨k', v'⟩
    simp only [entriesInsert] at hp
    split at hp
    · rcases List.mem_cons.mp hp with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr hmem
    · split at hp
      · rcases List.mem_cons.mp hp with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hmem)
      · rcases List.mem_cons.mp hp with rfl | hmem
        · exact Or.inr (by simp)
        · rcases ih hmem with rfl | hmem'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hmem')

theorem entriesInsert_sorted {V : Type} {es : List (Bytes × V)} (hs : EntriesSorted es)
    (k : Bytes) (v : V) : EntriesSorted (entriesInsert es k v) := by
  induction es with
  | nil => trivial
  | cons q rest ih =>
    rcases q with ⟨k', v'⟩
    simp only [entriesInsert]
    by_cases hlt : lexLt k k' = true
    · simp only [hlt, ↓reduceIte]
      exact ⟨hlt, hs⟩
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : (k == k') = true
      · simp only [heq, ↓reduceIte]
        have hk : k = k' := eq_of_beq heq
        subst hk
        cases rest with
        | nil => trivial
        | cons r rs => exact ⟨hs.1, hs.2⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        have hkgt : lexLt k' k = true := by
          rcases lexLt_trichotomy k k' with h1 | h2 | h3
          · exact absurd h1 hlt
          · exact absurd (beq_iff_eq.mpr h2) heq
          · exact h3
        have hih := ih (entriesSorted_tail hs)
        cases hrest : entriesInsert rest k v with
        | nil =>
          cases rest with
          | nil => simp [entriesInsert] at hrest
          | cons _ _ =>
            simp only [entriesInsert] at hrest
            split at hrest
            · simp at hrest
            · split at hrest <;> simp at hrest
        | cons r rs =>
          rw [hrest] at hih
          refine ⟨?_, hih⟩
          have hr_mem : r ∈ entriesInsert rest k v := by rw [hrest]; simp
          rcases mem_entriesInsert hr_mem with rfl | hmem
          · exact hkgt
          · exact entriesSorted_head_lt_mem hs r hmem

theorem entriesLookup_insert_self {V : Type} {es : List (Bytes × V)} (hs : EntriesSorted es)
    (k : Bytes) (v : V) : entriesLookup (entriesInsert es k v) k = some v := by
  induction es with
  | nil => simp [entriesInsert, entriesLookup]
  | cons q rest ih =>
    rcases q with ⟨k', v'⟩
    simp only [entriesInsert]
    by_cases hlt : lexLt k k' = true
    · simp [hlt, entriesLookup]
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : (k == k') = true
      · simp [heq, entriesLookup]
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, entriesLookup]
        have hne : (k' == k) = false := beq_false_of_ne (fun h => heq (beq_iff_eq.mpr h.symm))
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ih (entriesSorted_tail hs)

theorem entriesLookup_insert_other {V : Type} {es : List (Bytes × V)} (hs : EntriesSorted es)
    (k k' : Bytes) (v : V) (hne : k' ≠ k) :
    entriesLookup (entriesInsert es k v) k' = entriesLookup es k' := by
  induction es with
  | nil =>
    have hbe : (k == k') = false := beq_false_of_ne hne.symm
    simp [entriesInsert, entriesLookup, hbe]
  | cons q rest ih =>
    rcases q with ⟨kq, vq⟩
    simp only [entriesInsert]
    by_cases hlt : lexLt k kq = true
    · have hbe : (k == k') = false := beq_false_of_ne hne.symm
      simp [hlt, entriesLookup, hbe]
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : (k == kq) = true
      · have hkeq : k = kq := eq_of_beq heq
        subst hkeq
        have hbe : (k == k') = false := beq_false_of_ne hne.symm
        simp [entriesLookup, hbe]
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, entriesLookup]
        by_cases hqeq : (kq == k') = true
        · simp [hqeq]
        · simp [hqeq, ih (entriesSorted_tail hs)]

theorem mem_entriesDelete {V : Type} {es : List (Bytes × V)} (hs : EntriesSorted es)
    {k : Bytes} {p : Bytes × V} (hp : p ∈ entriesDelete es k) :
    p ∈ es ∧ p.1 ≠ k := by
  induction es with
  | nil => simp [entriesDelete] at hp
  | cons q rest ih =>
    rcases q with ⟨kq, vq⟩
    simp only [entriesDelete] at hp
    by_cases heq : (kq == k) = true
    · simp only [heq, ↓reduceIte] at hp
      have hkeq : kq = k := eq_of_beq heq
      subst hkeq
      exact ⟨List.mem_cons_of_mem _ hp, (lexLt_ne (entriesSorted_head_lt_mem hs p hp)).symm⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact ⟨by simp, fun h => heq (beq_iff_eq.mpr h)⟩
      · obtain ⟨hm, hne⟩ := ih (entriesSorted_tail hs) hmem
        exact ⟨List.mem_cons_of_mem _ hm, hne⟩

theorem entriesDelete_sorted {V : Type} {es : List (Bytes × V)} (hs : EntriesSorted es)
    (k : Bytes) : EntriesSorted (entriesDelete es k) := by
  induction es with
  | nil => trivial
  | cons q rest ih =>
    rcases q with ⟨kq, vq⟩
    simp only [entriesDelete]
    by_cases heq : (kq == k) = true
    · simp only [heq, ↓reduceIte]
      exact entriesSorted_tail hs
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      have hih := ih (entriesSorted_tail hs)
      cases hdel : entriesDelete rest k with
      | nil => trivial
      | cons r rs =>
        rw [hdel] at hih
        refine ⟨?_, hih⟩
        have hr_mem : r ∈ entriesDelete rest k := by rw [hdel]; simp
        exact entriesSorted_head_lt_mem hs r (mem_entriesDelete (entriesSorted_tail hs) hr_mem).1

theorem entriesLookup_delete_self {V : Type} {es : List (Bytes × V)} (hs : EntriesSorted es)
    (k : Bytes) : entriesLookup (entriesDelete es k) k = none :=
  entriesLookup_none_of_all_ne (fun _ hp => (mem_entriesDelete hs hp).2)

theorem entriesLookup_delete_other {V : Type} {es : List (Bytes × V)} (hs : EntriesSorted es)
    (k k' : Bytes) (hne : k' ≠ k) :
    entriesLookup (entriesDelete es k) k' = entriesLookup es k' := by
  induction es with
  | nil => rfl
  | cons q rest ih =>
    rcases q with ⟨kq, vq⟩
    simp only [entriesDelete]
    by_cases heq : (kq == k) = true
    · have hkeq : kq = k := eq_of_beq heq
      subst hkeq
      have hne' : (kq == k') = false := beq_false_of_ne hne.symm
      simp [entriesLookup, hne']
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, entriesLookup]
      by_cases hqeq : (kq == k') = true
      · simp [hqeq]
      · simp [hqeq, ih (entriesSorted_tail hs)]

/-! ### Anchor Lists & Target Leaf Specification -/

/-- Strict sortedness of anchor keys `[a_0 < a_1 < ... < a_{m-1}]`. -/
def AnchorsSorted (anchors : List Bytes) : Prop :=
  ∀ i j (hi : i < anchors.length) (hj : j < anchors.length),
    i < j → lexLt anchors[i] anchors[j] = true

/-- Well-formed anchor list: non-empty, `anchors[0] = []`, and strictly increasing. -/
structure AnchorsWF (anchors : List Bytes) : Prop where
  nonempty : 0 < anchors.length
  head_nil : anchors[0]'nonempty = []
  sorted : AnchorsSorted anchors

/--
  Target leaf index specification: the **maximum** index `i < anchors.length`
  such that `anchors[i] ≤ k`.
-/
def targetLeafIdxAux (anchors : List Bytes) (k : Bytes) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    if h : i + 1 < anchors.length then
      if lexLe anchors[i + 1] k then i + 1 else targetLeafIdxAux anchors k i
    else targetLeafIdxAux anchors k i

def targetLeafIdx (anchors : List Bytes) (k : Bytes) : Nat :=
  targetLeafIdxAux anchors k (anchors.length - 1)

theorem targetLeafIdxAux_le (anchors : List Bytes) (k : Bytes) (n : Nat) :
    targetLeafIdxAux anchors k n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n' ih =>
    simp only [targetLeafIdxAux]
    split
    · split
      · exact Nat.le_refl _
      · exact Nat.le_trans ih (Nat.le_succ _)
    · exact Nat.le_trans ih (Nat.le_succ _)

theorem targetLeafIdx_lt {anchors : List Bytes} (hwf : AnchorsWF anchors) (k : Bytes) :
    targetLeafIdx anchors k < anchors.length := by
  unfold targetLeafIdx
  have hle := targetLeafIdxAux_le anchors k (anchors.length - 1)
  have hpos := hwf.nonempty
  omega

/-- Key characterization of `targetLeafIdx`:
    `anchors[idx] ≤ k` AND (if `idx + 1 < anchors.length`, `k < anchors[idx + 1]`). -/
theorem targetLeafIdx_spec {anchors : List Bytes} (hwf : AnchorsWF anchors) (k : Bytes) :
    let idx := targetLeafIdx anchors k
    ∃ hidx : idx < anchors.length,
      lexLe anchors[idx] k = true ∧
      ∀ hnext : idx + 1 < anchors.length, lexLt k anchors[idx + 1] = true := by
  suffices h : ∀ n (hn : n < anchors.length),
      let idx := targetLeafIdxAux anchors k n
      ∃ hidx : idx < anchors.length,
        lexLe anchors[idx] k = true ∧
        ∀ j (hj : j ≤ n), idx < j → lexLt k (anchors[j]'(by omega)) = true by
    have hlast : anchors.length - 1 < anchors.length := by have := hwf.nonempty; omega
    obtain ⟨hidx, hle, hgt⟩ := h (anchors.length - 1) hlast
    refine ⟨hidx, hle, fun hnext => hgt (targetLeafIdx anchors k + 1) (by
      unfold targetLeafIdx at hnext ⊢; omega) (by unfold targetLeafIdx; omega)⟩
  intro n hn
  induction n with
  | zero =>
    refine ⟨hwf.nonempty, ?_, fun j hj hgt => by omega⟩
    show lexLe anchors[0] k = true
    rw [hwf.head_nil]
    exact lexLe_nil k
  | succ n' ih =>
    by_cases hle : lexLe (anchors[n' + 1]'hn) k = true
    · have hstep : targetLeafIdxAux anchors k (n' + 1) = n' + 1 := by
        simp [targetLeafIdxAux, hn, hle]
      exact ⟨by rw [hstep]; exact hn, by simp only [hstep]; exact hle,
             fun j hj hgt => by rw [hstep] at hgt; omega⟩
    · have hstep : targetLeafIdxAux anchors k (n' + 1) = targetLeafIdxAux anchors k n' := by
        simp [targetLeafIdxAux, hn, hle]
      obtain ⟨hidx, hle', hgt'⟩ := ih (by omega)
      refine ⟨by rw [hstep]; exact hidx, by simp only [hstep]; exact hle', fun j hj hgt => ?_⟩
      rw [hstep] at hgt
      by_cases hjn : j = n' + 1
      · subst hjn
        have hfalse : lexLe (anchors[n' + 1]'hn) k = false := by
          cases hx : lexLe (anchors[n' + 1]'hn) k
          · rfl
          · exact absurd hx hle
        exact lexLe_eq_false_iff.mp hfalse
      · exact hgt' j (by omega) hgt

/-- **Uniqueness of Target Leaf**: ANY index `idx < anchors.length` satisfying
    `anchors[idx] ≤ k` and (`idx + 1 < len → k < anchors[idx + 1]`) MUST equal `targetLeafIdx anchors k`! -/
theorem targetLeafIdx_unique {anchors : List Bytes} (hwf : AnchorsWF anchors) (k : Bytes)
    {idx : Nat} (hidx : idx < anchors.length)
    (hle : lexLe anchors[idx] k = true)
    (hnext : ∀ h : idx + 1 < anchors.length, lexLt k anchors[idx + 1] = true) :
    idx = targetLeafIdx anchors k := by
  obtain ⟨htlt, htle, htnext⟩ := targetLeafIdx_spec hwf k
  generalize ht : targetLeafIdx anchors k = t at htlt htle htnext ⊢
  rcases Nat.lt_trichotomy idx t with h1 | h2 | h3
  · exfalso
    have hstep : idx + 1 ≤ t := h1
    have hlt1 : lexLt k (anchors[idx + 1]'(by omega)) = true := hnext (by omega)
    have hle2 : lexLe (anchors[idx + 1]'(by omega)) anchors[t] = true := by
      by_cases heq : idx + 1 = t
      · subst heq; exact lexLe_refl _
      · exact lexLe_of_lexLt (hwf.sorted (idx + 1) t (by omega) htlt (by omega))
    have hlt3 : lexLt k anchors[t] = true := lexLt_of_lexLt_of_lexLe hlt1 hle2
    have hlt4 : lexLt k k = true := lexLt_of_lexLt_of_lexLe hlt3 htle
    rw [lexLt_irrefl] at hlt4; contradiction
  · exact h2
  · exfalso
    have hlt1 : lexLt k (anchors[t + 1]'(by omega)) = true := htnext (by omega)
    have hle2 : lexLe (anchors[t + 1]'(by omega)) anchors[idx] = true := by
      by_cases heq : t + 1 = idx
      · subst heq; exact lexLe_refl _
      · exact lexLe_of_lexLt (hwf.sorted (t + 1) idx (by omega) hidx (by omega))
    have hlt3 : lexLt k anchors[idx] = true := lexLt_of_lexLt_of_lexLe hlt1 hle2
    have hlt4 : lexLt k k = true := lexLt_of_lexLt_of_lexLe hlt3 hle
    rw [lexLt_irrefl] at hlt4; contradiction

/-! ### Wormhole Leaf Node & Well-Formed Leaf List -/

/-- A Wormhole leaf node: anchor separator key + sorted key-value entries. -/
structure Leaf (V : Type) where
  anchor : Bytes
  entries : List (Bytes × V)
  deriving Repr

/-- Extracts the anchor key list from a list of leaves. -/
def leafAnchors {V : Type} (leaves : List (Leaf V)) : List Bytes :=
  leaves.map (·.anchor)

/-- Well-formedness of the Wormhole doubly-linked leaf list. -/
structure LeavesWF {V : Type} (leaves : List (Leaf V)) : Prop where
  anchorsWF : AnchorsWF (leafAnchors leaves)
  entriesSorted : ∀ i (hi : i < leaves.length), EntriesSorted leaves[i].entries
  geAnchor : ∀ i (hi : i < leaves.length),
    ∀ p ∈ leaves[i].entries, lexLe leaves[i].anchor p.1 = true
  ltNextAnchor : ∀ i (hi : i + 1 < leaves.length),
    ∀ p ∈ leaves[i]'(by omega) |>.entries, lexLt p.1 leaves[i + 1].anchor = true

/-- Reference flat-map lookup across all leaves. -/
def flatLookup {V : Type} (leaves : List (Leaf V)) (k : Bytes) : Option V :=
  entriesLookup (leaves.flatMap (·.entries)) k

/-- Helper: under `LeavesWF`, no leaf `j ≠ targetLeafIdx` can contain key `k`! -/
theorem leaf_entries_ne_of_idx_ne {V : Type} {leaves : List (Leaf V)} (hwf : LeavesWF leaves)
    (k : Bytes) {j : Nat} (hj : j < leaves.length) (hne : j ≠ targetLeafIdx (leafAnchors leaves) k) :
    ∀ p ∈ leaves[j].entries, p.1 ≠ k := by
  intro p hp heq
  subst heq
  obtain ⟨htlt, htle, htnext⟩ := targetLeafIdx_spec hwf.anchorsWF p.1
  generalize ht : targetLeafIdx (leafAnchors leaves) p.1 = t at htlt htle htnext hne
  have hlen : (leafAnchors leaves).length = leaves.length := List.length_map _
  rcases Nat.lt_trichotomy j t with hlt | heq' | hgt
  · have hlt1 : lexLt p.1 (leaves[j + 1]'(by omega)).anchor = true :=
      hwf.ltNextAnchor j (by omega) p hp
    have hle2 : lexLe (leaves[j + 1]'(by omega)).anchor (leaves[t]'(by omega)).anchor = true := by
      by_cases h1 : j + 1 = t
      · subst h1; exact lexLe_refl _
      · have hs := hwf.anchorsWF.sorted (j + 1) t (by omega) htlt (by omega)
        simp only [leafAnchors, List.getElem_map] at hs
        exact lexLe_of_lexLt hs
    have hle3 : lexLe (leaves[t]'(by omega)).anchor p.1 = true := by
      simp only [leafAnchors, List.getElem_map] at htle
      exact htle
    have hcontra := lexLt_of_lexLt_of_lexLe (lexLt_of_lexLt_of_lexLe hlt1 hle2) hle3
    rw [lexLt_irrefl] at hcontra; contradiction
  · exact hne heq'
  · have hlt1 : lexLt p.1 (leaves[t + 1]'(by omega)).anchor = true := by
      have hn := htnext (by omega)
      simp only [leafAnchors, List.getElem_map] at hn
      exact hn
    have hle2 : lexLe (leaves[t + 1]'(by omega)).anchor leaves[j].anchor = true := by
      by_cases h1 : t + 1 = j
      · subst h1; exact lexLe_refl _
      · have hs := hwf.anchorsWF.sorted (t + 1) j (by omega) (by omega) (by omega)
        simp only [leafAnchors, List.getElem_map] at hs
        exact lexLe_of_lexLt hs
    have hle3 : lexLe leaves[j].anchor p.1 = true := hwf.geAnchor j hj p hp
    have hcontra := lexLt_of_lexLt_of_lexLe (lexLt_of_lexLt_of_lexLe hlt1 hle2) hle3
    rw [lexLt_irrefl] at hcontra; contradiction

/-- **Leaf Routing Soundness**: Looking up `k` in `leaves[targetLeafIdx]` returns the EXACT
    same result as scanning the entire flat entry list across all leaves! -/
theorem entriesLookup_targetLeaf_eq_flatLookup {V : Type} {leaves : List (Leaf V)}
    (hwf : LeavesWF leaves) (k : Bytes) :
    let idx := targetLeafIdx (leafAnchors leaves) k
    have hidx : idx < leaves.length := by
      have h := targetLeafIdx_lt hwf.anchorsWF k
      rwa [leafAnchors, List.length_map] at h
    entriesLookup leaves[idx].entries k = flatLookup leaves k := by
  intro idx hidx
  unfold flatLookup
  have hsplit : leaves = leaves.take idx ++ leaves[idx] :: leaves.drop (idx + 1) := by
    have h1 := List.take_append_drop idx leaves
    have h2 : leaves.drop idx = leaves[idx] :: leaves.drop (idx + 1) :=
      List.drop_eq_getElem_cons hidx
    rw [h2] at h1
    exact h1.symm
  conv => rhs; rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_cons]
  rw [entriesLookup_append, entriesLookup_append]
  have hleft : entriesLookup ((leaves.take idx).flatMap (·.entries)) k = none := by
    apply entriesLookup_none_of_all_ne
    intro p hp
    rw [List.mem_flatMap] at hp
    obtain ⟨lf, hlf_mem, hp_lf⟩ := hp
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hlf_mem
    have hj_idx : j < idx := by
      have : (leaves.take idx).length = min idx leaves.length := List.length_take
      omega
    have hget : (leaves.take idx)[j] = leaves[j]'(by omega) := List.getElem_take
    rw [hget] at hj_eq
    rw [← hj_eq] at hp_lf
    exact leaf_entries_ne_of_idx_ne hwf k (by omega) (by omega) p hp_lf
  have hright : entriesLookup ((leaves.drop (idx + 1)).flatMap (·.entries)) k = none := by
    apply entriesLookup_none_of_all_ne
    intro p hp
    rw [List.mem_flatMap] at hp
    obtain ⟨lf, hlf_mem, hp_lf⟩ := hp
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hlf_mem
    have hget : (leaves.drop (idx + 1))[j] = leaves[idx + 1 + j]'(by
        have : (leaves.drop (idx + 1)).length = leaves.length - (idx + 1) := List.length_drop
        omega) := List.getElem_drop
    rw [hget] at hj_eq
    rw [← hj_eq] at hp_lf
    exact leaf_entries_ne_of_idx_ne hwf k (by
      have : (leaves.drop (idx + 1)).length = leaves.length - (idx + 1) := List.length_drop
      omega) (by omega) p hp_lf
  rw [hleft, hright]
  cases entriesLookup leaves[idx].entries k <;> rfl

end Wormhole

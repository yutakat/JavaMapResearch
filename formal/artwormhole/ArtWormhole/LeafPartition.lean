/-
  ArtWormhole.LeafPartition
  -------------------------
  Sorted doubly-linked Wormhole leaf chain partitioned by strictly ascending
  anchor keys:
  1. `lookup_via_floor_eq_flat`: routing `q` via `floorInList` (= `floorAnchor`)
     to a single leaf and searching inside that leaf returns the exact same
     result as searching the flattened sorted map.
  2. `splitLeaf_preserves_partition`: splitting a full leaf at midpoint `mid`
     with new anchor `entries[mid].1` preserves strict anchor partitioning and
     exact flattened entries.
  3. `mergeLeaves_preserves_partition`: merging two adjacent leaves preserves
     strict anchor partitioning and exact flattened entries.
-/

import ArtWormhole.AnchorArt

namespace ArtWormhole

structure Leaf (V : Type) where
  anchor : ByteKey
  entries : List (ByteKey × V)

def KeysStrictlySorted {V : Type} : List (ByteKey × V) → Prop
  | [] => True
  | [_] => True
  | (k1, _) :: (k2, v2) :: rest => lexLt k1 k2 ∧ KeysStrictlySorted ((k2, v2) :: rest)

def lookupList {V : Type} (q : ByteKey) : List (ByteKey × V) → Option V
  | [] => none
  | (k, v) :: rest => if k = q then some v else lookupList q rest

theorem lookupList_append {V : Type} (q : ByteKey) (xs ys : List (ByteKey × V)) :
    lookupList q (xs ++ ys) =
      match lookupList q xs with
      | some v => some v
      | none => lookupList q ys := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.cons_append, lookupList]
    by_cases h : k = q
    · simp [h]
    · simp [h, ih]

theorem lookupList_none_of_not_mem {V : Type} {q : ByteKey} {xs : List (ByteKey × V)}
    (h : ∀ e ∈ xs, e.1 ≠ q) : lookupList q xs = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have hk : k ≠ q := h (k, v) (List.mem_cons_self ..)
    have htl : ∀ e ∈ tl, e.1 ≠ q := fun e he => h e (List.mem_cons_of_mem _ he)
    simp [lookupList, hk, ih htl]

/-- A leaf chain is well-partitioned if every leaf's entries are strictly sorted,
    every entry in leaf `L` satisfies `L.anchor ≤ k`, and for adjacent leaves
    `L1, L2`, `L1.anchor < L2.anchor` and every entry in `L1` satisfies `k < L2.anchor`. -/
def ChainWF {V : Type} : List (Leaf V) → Prop
  | [] => True
  | [L] =>
    KeysStrictlySorted L.entries ∧
    (∀ e ∈ L.entries, lexLe L.anchor e.1)
  | L1 :: L2 :: rest =>
    KeysStrictlySorted L1.entries ∧
    lexLt L1.anchor L2.anchor ∧
    (∀ e ∈ L1.entries, lexLe L1.anchor e.1 ∧ lexLt e.1 L2.anchor) ∧
    ChainWF (L2 :: rest)

def flattenChain {V : Type} : List (Leaf V) → List (ByteKey × V)
  | [] => []
  | L :: rest => L.entries ++ flattenChain rest

def chainAnchors {V : Type} (base : Nat) : List (Leaf V) → List (ByteKey × Nat)
  | [] => []
  | L :: rest => (L.anchor, base) :: chainAnchors (base + 1) rest

/-- Every entry in `flattenChain (L :: rest)` has key `≥ L.anchor`. -/
theorem flattenChain_ge_head_anchor {V : Type} {L : Leaf V} {rest : List (Leaf V)}
    (hwf : ChainWF (L :: rest)) {e : ByteKey × V} (he : e ∈ flattenChain (L :: rest)) :
    lexLe L.anchor e.1 := by
  induction rest generalizing L with
  | nil =>
    simp only [flattenChain, List.append_nil] at he
    exact hwf.2 e he
  | cons L2 tl ih =>
    rcases hwf with ⟨_, hlt, hbound, hrest⟩
    have he' : e ∈ L.entries ∨ e ∈ flattenChain (L2 :: tl) := by
      simpa [flattenChain, List.mem_append] using he
    rcases he' with h1 | h2
    · exact (hbound e h1).1
    · exact lexLe_trans (lexLe_of_lt hlt) (ih hrest h2)

/-- Lookup in a leaf chain by routing `q` via `floorInList` to the single target leaf index. -/
def lookupByFloor {V : Type} (chain : List (Leaf V)) (q : ByteKey) : Option V :=
  match floorInList q (chainAnchors 0 chain) with
  | none => none
  | some (_, idx) =>
    match chain[idx]? with
    | none => none
    | some L => lookupList q L.entries

theorem floorInList_chainAnchors_shift {V : Type} (q : ByteKey) (base : Nat) (chain : List (Leaf V)) :
    floorInList q (chainAnchors (base + 1) chain) =
      (floorInList q (chainAnchors base chain)).map (fun p => (p.1, p.2 + 1)) := by
  induction chain generalizing base with
  | nil => rfl
  | cons L rest ih =>
    simp only [chainAnchors, floorInList]
    by_cases h : lexLe L.anchor q
    · simp only [h, ↓reduceIte, ih (base + 1)]
      cases floorInList q (chainAnchors (base + 1) rest) <;> rfl
    · simp [h]

/-- **Main Lookup Equivalence Theorem**: Routing `q` through the Anchor ART (`floorInList` =
    `floorAnchor`) to a single leaf and searching only that leaf returns the exact same result as
    searching the full flattened sorted map. -/
theorem lookupByFloor_eq_flatten {V : Type} {chain : List (Leaf V)} (hwf : ChainWF chain) (q : ByteKey) :
    lookupByFloor chain q = lookupList q (flattenChain chain) := by
  induction chain with
  | nil =>
    simp [lookupByFloor, chainAnchors, floorInList, flattenChain, lookupList]
  | cons L rest ih =>
    cases rest with
    | nil =>
      simp only [lookupByFloor, chainAnchors, floorInList, flattenChain, List.append_nil]
      by_cases h : lexLe L.anchor q
      · simp [h]
      · simp only [h, ↓reduceIte]
        have hlt : lexLt q L.anchor := lexNot_le_iff_lt.mp h
        symm
        apply lookupList_none_of_not_mem
        intro e he heq
        subst heq
        exact lexLt_irrefl e.1 (lexLt_of_lt_of_le hlt (hwf.2 e he))
    | cons L2 tl =>
      rcases hwf with ⟨hsort1, hancLt, hbound1, hrest⟩
      change (match floorInList q ((L.anchor, 0) :: chainAnchors 1 (L2 :: tl)) with
        | none => none
        | some (_, idx) =>
          match (L :: L2 :: tl)[idx]? with
          | none => none
          | some L => lookupList q L.entries) =
        lookupList q (L.entries ++ flattenChain (L2 :: tl))
      rw [lookupList_append]
      simp only [floorInList]
      by_cases h1 : lexLe L.anchor q
      · simp only [h1, ↓reduceIte]
        rw [floorInList_chainAnchors_shift q 0 (L2 :: tl)]
        cases hfl : floorInList q (chainAnchors 0 (L2 :: tl)) with
        | none =>
          -- q < L2.anchor, so q cannot exist in `L2 :: tl`
          have hqLt2 : lexLt q L2.anchor := by
            simp only [chainAnchors, floorInList] at hfl
            by_cases h2 : lexLe L2.anchor q
            · simp only [h2, ↓reduceIte] at hfl
              cases hm : floorInList q (chainAnchors 1 tl) <;> simp [hm] at hfl
            · exact lexNot_le_iff_lt.mp h2
          have hright_none : lookupList q (flattenChain (L2 :: tl)) = none := by
            apply lookupList_none_of_not_mem
            intro e he heq
            subst heq
            exact lexLt_irrefl e.1 (lexLt_of_lt_of_le hqLt2 (flattenChain_ge_head_anchor hrest he))
          simp [hright_none]
          cases lookupList q L.entries <;> rfl
        | some r =>
          -- L2.anchor ≤ q, so q cannot exist in L (all entries of L are < L2.anchor)
          have h2le : lexLe L2.anchor q := by
            simp only [chainAnchors, floorInList] at hfl
            by_cases h2 : lexLe L2.anchor q
            · exact h2
            · simp [h2] at hfl
          have hleft_none : lookupList q L.entries = none := by
            apply lookupList_none_of_not_mem
            intro e he heq
            subst heq
            exact lexLt_irrefl e.1 (lexLt_of_lt_of_le (hbound1 e he).2 h2le)
          simp only [Option.map_some, List.getElem?_cons_succ, hleft_none]
          have ih' := ih hrest
          simp only [lookupByFloor, hfl] at ih'
          exact ih'
      · -- q < L.anchor, so q cannot exist anywhere in `L :: L2 :: tl`
        simp only [h1, ↓reduceIte]
        have hlt : lexLt q L.anchor := lexNot_le_iff_lt.mp h1
        have hall_none : lookupList q (L.entries ++ flattenChain (L2 :: tl)) = none := by
          apply lookupList_none_of_not_mem
          intro e he heq
          subst heq
          have hwf_full : ChainWF (L :: L2 :: tl) := ⟨hsort1, hancLt, hbound1, hrest⟩
          exact lexLt_irrefl e.1 (lexLt_of_lt_of_le hlt (flattenChain_ge_head_anchor hwf_full he))
        rw [← lookupList_append, hall_none]

/-! ### Split & Merge Invariant Preservation -/

theorem keysStrictlySorted_lt_of_append {V : Type} {left right : List (ByteKey × V)}
    {pivot : ByteKey × V} (hs : KeysStrictlySorted (left ++ pivot :: right)) :
    KeysStrictlySorted left ∧
    KeysStrictlySorted (pivot :: right) ∧
    (∀ e ∈ left, lexLt e.1 pivot.1) ∧
    (∀ e ∈ pivot :: right, lexLe pivot.1 e.1) := by
  have hRight : ∀ (xs : List (ByteKey × V)) (p : ByteKey × V),
      KeysStrictlySorted (p :: xs) → ∀ e ∈ p :: xs, lexLe p.1 e.1 := by
    intro xs
    induction xs with
    | nil =>
      intro p _ e he
      simp at he; subst he; exact lexLe_refl _
    | cons y ys ih =>
      intro p hs' e he
      rcases hs' with ⟨hpy, hys⟩
      cases he with
      | head => exact lexLe_refl _
      | tail _ hrest => exact lexLe_trans (lexLe_of_lt hpy) (ih y hys e hrest)
  induction left with
  | nil =>
    refine ⟨trivial, hs, by simp, hRight right pivot hs⟩
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hs
      rcases hs with ⟨hxp, hpr⟩
      refine ⟨trivial, hpr, ?_, hRight right pivot hpr⟩
      intro e he
      simp at he; subst he; exact hxp
    | cons x2 xs2 =>
      simp only [List.cons_append] at hs
      rcases hs with ⟨hxx2, hs2⟩
      rcases ih hs2 with ⟨hsort_xs, hsort_pr, hlt_xs, hle_pr⟩
      refine ⟨⟨hxx2, hsort_xs⟩, hsort_pr, ?_, hle_pr⟩
      intro e he
      cases he with
      | head => exact lexLt_trans hxx2 (hlt_xs x2 (List.mem_cons_self ..))
      | tail _ hmem => exact hlt_xs e hmem

/-- **Leaf Split Theorem**: Splitting the head leaf `L` at `L.entries = left ++ pivot :: right`
    into `L_left = ⟨L.anchor, left⟩` and `L_right = ⟨pivot.1, pivot :: right⟩` preserves `ChainWF`
    and leaves `flattenChain` completely unchanged! -/
theorem splitHead_preserves_chainWF {V : Type}
    {L : Leaf V} {rest : List (Leaf V)}
    {left right : List (ByteKey × V)} {pivot : ByteKey × V}
    (hwf : ChainWF (L :: rest))
    (hsplit : L.entries = left ++ pivot :: right)
    (hleft_ne : left ≠ []) :
    let L1 : Leaf V := ⟨L.anchor, left⟩
    let L2 : Leaf V := ⟨pivot.1, pivot :: right⟩
    ChainWF (L1 :: L2 :: rest) ∧ flattenChain (L1 :: L2 :: rest) = flattenChain (L :: rest) := by
  have hflat : flattenChain (⟨L.anchor, left⟩ :: ⟨pivot.1, pivot :: right⟩ :: rest) =
      flattenChain (L :: rest) := by
    simp [flattenChain, hsplit, List.append_assoc]
  cases rest with
  | nil =>
    rcases hwf with ⟨hsort, hge⟩
    rw [hsplit] at hsort
    rcases keysStrictlySorted_lt_of_append hsort with ⟨hsL, hsR, hltL, hleR⟩
    have hancLt : lexLt L.anchor pivot.1 := by
      cases left with
      | nil => exact absurd rfl hleft_ne
      | cons x xs =>
        have hxge : lexLe L.anchor x.1 := hge x (by rw [hsplit]; simp)
        exact lexLt_of_le_of_lt hxge (hltL x (List.mem_cons_self ..))
    refine ⟨⟨hsL, hancLt, ?_, ⟨hsR, hleR⟩⟩, hflat⟩
    intro e he
    exact ⟨hge e (by rw [hsplit]; exact List.mem_append_left _ he), hltL e he⟩
  | cons Lnext tl =>
    rcases hwf with ⟨hsort, hancNext, hbound, hrest⟩
    rw [hsplit] at hsort
    rcases keysStrictlySorted_lt_of_append hsort with ⟨hsL, hsR, hltL, hleR⟩
    have hancLt : lexLt L.anchor pivot.1 := by
      cases left with
      | nil => exact absurd rfl hleft_ne
      | cons x xs =>
        have hxge : lexLe L.anchor x.1 := (hbound x (by rw [hsplit]; simp)).1
        exact lexLt_of_le_of_lt hxge (hltL x (List.mem_cons_self ..))
    have hpivNext : lexLt pivot.1 Lnext.anchor :=
      (hbound pivot (by rw [hsplit]; simp)).2
    refine ⟨⟨hsL, hancLt, ?_, ⟨hsR, hpivNext, ?_, hrest⟩⟩, hflat⟩
    · intro e he
      exact ⟨(hbound e (by rw [hsplit]; exact List.mem_append_left _ he)).1, hltL e he⟩
    · intro e he
      exact ⟨hleR e he, (hbound e (by rw [hsplit]; exact List.mem_append_right _ he)).2⟩

theorem keysStrictlySorted_append_of_lt {V : Type} {xs ys : List (ByteKey × V)}
    (hxs : KeysStrictlySorted xs) (hys : KeysStrictlySorted ys)
    (hlt : ∀ a ∈ xs, ∀ b ∈ ys, lexLt a.1 b.1) :
    KeysStrictlySorted (xs ++ ys) := by
  induction xs with
  | nil => simpa using hys
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => trivial
      | cons y ys' =>
        exact ⟨hlt x (List.mem_cons_self ..) y (List.mem_cons_self ..), hys⟩
    | cons x2 rest2 =>
      rcases hxs with ⟨hxx2, hrest⟩
      have hlt' : ∀ a ∈ x2 :: rest2, ∀ b ∈ ys, lexLt a.1 b.1 :=
        fun a ha b hb => hlt a (List.mem_cons_of_mem _ ha) b hb
      exact ⟨hxx2, ih hrest hlt'⟩

/-- **Leaf Merge Theorem**: Merging two adjacent leaves `L1, L2` into
    `⟨L1.anchor, L1.entries ++ L2.entries⟩` preserves `ChainWF` and leaves `flattenChain`
    completely unchanged! -/
theorem mergeHead_preserves_chainWF {V : Type}
    {L1 L2 : Leaf V} {rest : List (Leaf V)}
    (hwf : ChainWF (L1 :: L2 :: rest)) :
    let Lm : Leaf V := ⟨L1.anchor, L1.entries ++ L2.entries⟩
    ChainWF (Lm :: rest) ∧ flattenChain (Lm :: rest) = flattenChain (L1 :: L2 :: rest) := by
  have hflat : flattenChain (⟨L1.anchor, L1.entries ++ L2.entries⟩ :: rest) =
      flattenChain (L1 :: L2 :: rest) := by
    simp [flattenChain, List.append_assoc]
  cases rest with
  | nil =>
    rcases hwf with ⟨hs1, hanc12, hb1, ⟨hs2, hge2⟩⟩
    have hsortM : KeysStrictlySorted (L1.entries ++ L2.entries) := by
      apply keysStrictlySorted_append_of_lt hs1 hs2
      intro a ha b hb
      exact lexLt_of_lt_of_le (hb1 a ha).2 (hge2 b hb)
    refine ⟨⟨hsortM, ?_⟩, hflat⟩
    intro e he
    simp only [List.mem_append] at he
    rcases he with h1 | h2
    · exact (hb1 e h1).1
    · exact lexLe_trans (lexLe_of_lt hanc12) (hge2 e h2)
  | cons L3 tl =>
    rcases hwf with ⟨hs1, hanc12, hb1, ⟨hs2, hanc23, hb2, hrest⟩⟩
    have hsortM : KeysStrictlySorted (L1.entries ++ L2.entries) := by
      apply keysStrictlySorted_append_of_lt hs1 hs2
      intro a ha b hb
      exact lexLt_of_lt_of_le (hb1 a ha).2 (hb2 b hb).1
    refine ⟨⟨hsortM, lexLt_trans hanc12 hanc23, ?_, hrest⟩, hflat⟩
    intro e he
    simp only [List.mem_append] at he
    rcases he with h1 | h2
    · exact ⟨(hb1 e h1).1, lexLt_trans (hb1 e h1).2 hanc23⟩
    · exact ⟨lexLe_trans (lexLe_of_lt hanc12) (hb2 e h2).1, (hb2 e h2).2⟩

end ArtWormhole

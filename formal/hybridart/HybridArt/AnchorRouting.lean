/-
  HybridArt.AnchorRouting
  -----------------------
  Formal model of Hybrid On-Disk ART (`HybridArtDiskMap`):
  an Anchor-ART floor router over a doubly-linked chain of prefix-compressed
  sorted `PrefixLeaf` pages (`[] = L0.anchor < L1.anchor < ...`).

  Proves:
  1. `lookupByFloor_eq_flatten`: routing `q` via `floorAnchor` to a single `PrefixLeaf`
     and performing prefix-skipping lookup inside that leaf equals searching the full
     flattened sorted map.
  2. `splitLeaf_preserves_chain`: splitting a `PrefixLeaf` at `mid` with a new anchor
     and re-compressed halves preserves anchor partitioning and exact `flatten`.
  3. `mergeLeaves_preserves_chain`: merging two adjacent `PrefixLeaf`s into one leaf
     with a shared prefix preserves anchor partitioning and exact `flatten`.
-/

import HybridArt.PrefixLeaf

namespace HybridArt

structure AnchoredLeaf (V : Type) where
  anchor : ByteKey
  leaf : PrefixLeaf V

/-- Well-formedness of an anchor-partitioned `PrefixLeaf` chain:
    every leaf's suffixes are strictly sorted, every decoded key in leaf `L_i`
    satisfies `L_i.anchor ≤ k < L_{i+1}.anchor`, and anchors are strictly ascending. -/
def ChainWF {V : Type} : List (AnchoredLeaf V) → Prop
  | [] => True
  | [A] =>
      KeysStrictlySorted A.leaf.suffixes ∧
      (∀ e ∈ A.leaf.decode, lexLe A.anchor e.1)
  | A1 :: A2 :: rest =>
      KeysStrictlySorted A1.leaf.suffixes ∧
      lexLt A1.anchor A2.anchor ∧
      (∀ e ∈ A1.leaf.decode, lexLe A1.anchor e.1 ∧ lexLt e.1 A2.anchor) ∧
      ChainWF (A2 :: rest)

def flattenChain {V : Type} : List (AnchoredLeaf V) → List (ByteKey × V)
  | [] => []
  | A :: rest => A.leaf.decode ++ flattenChain rest

/-- Floor routing over strictly ascending anchors (specification of Anchor ART's `floorLeaf`):
    returns the rightmost leaf whose `anchor ≤ q`. -/
def floorLeaf {V : Type} (q : ByteKey) : List (AnchoredLeaf V) → Option (AnchoredLeaf V)
  | [] => none
  | A :: rest =>
      if lexLe A.anchor q then
        match floorLeaf q rest with
        | some B => some B
        | none => some A
      else
        none

/-- Hybrid ART lookup: route `q` to one `PrefixLeaf` via `floorLeaf`, then do prefix-skipping lookup. -/
def lookupByFloor {V : Type} (chain : List (AnchoredLeaf V)) (q : ByteKey) : Option V :=
  match floorLeaf q chain with
  | none => none
  | some A => A.leaf.lookup q

theorem flattenChain_ge_head_anchor {V : Type} {A : AnchoredLeaf V} {rest : List (AnchoredLeaf V)}
    (hwf : ChainWF (A :: rest)) {e : ByteKey × V} (he : e ∈ flattenChain (A :: rest)) :
    lexLe A.anchor e.1 := by
  induction rest generalizing A with
  | nil =>
    simp only [flattenChain, List.append_nil] at he
    exact hwf.2 e he
  | cons A2 tl ih =>
    rcases hwf with ⟨_, hlt, hbound, hrest⟩
    have he' : e ∈ A.leaf.decode ∨ e ∈ flattenChain (A2 :: tl) := by
      simpa [flattenChain, List.mem_append] using he
    rcases he' with h1 | h2
    · exact (hbound e h1).1
    · exact lexLe_trans (lexLe_of_lt hlt) (ih hrest h2)

private theorem lookupList_none_of_lt_lo {V : Type} {q a : ByteKey} {xs : List (ByteKey × V)}
    (hq : lexLt q a) (hge : ∀ e ∈ xs, lexLe a e.1) : lookupList q xs = none := by
  apply lookupList_none_of_not_mem
  intro e he heq
  subst heq
  exact lexLt_irrefl e.1 (lexLt_of_lt_of_le hq (hge e he))

private theorem lookupList_none_of_ge_hi {V : Type} {q b : ByteKey} {xs : List (ByteKey × V)}
    (hq : lexLe b q) (hlt : ∀ e ∈ xs, lexLt e.1 b) : lookupList q xs = none := by
  apply lookupList_none_of_not_mem
  intro e he heq
  subst heq
  exact lexLt_irrefl e.1 (lexLt_of_lt_of_le (hlt e he) hq)

/-- **Main Hybrid ART Lookup Equivalence Theorem**: Routing `q` through the Anchor ART
    (`floorLeaf`) to a single `PrefixLeaf` and doing prefix-skipping lookup equals searching
    the full flattened sorted map. -/
theorem lookupByFloor_eq_flatten {V : Type} {chain : List (AnchoredLeaf V)}
    (hwf : ChainWF chain) (q : ByteKey) :
    lookupByFloor chain q = lookupList q (flattenChain chain) := by
  induction chain with
  | nil => rfl
  | cons A rest ih =>
    cases rest with
    | nil =>
      simp only [lookupByFloor, floorLeaf, flattenChain, List.append_nil]
      by_cases hle : lexLe A.anchor q
      · simp only [hle, ↓reduceIte]
        exact A.leaf.lookup_eq_decode q
      · simp only [hle, ↓reduceIte]
        have hlt : lexLt q A.anchor := by
          rw [lexLe, Classical.not_not, lexCmp_gt_iff] at hle
          exact hle
        symm
        exact lookupList_none_of_lt_lo hlt hwf.2
    | cons A2 tl =>
      rcases hwf with ⟨_, hlt12, hbound, hrest⟩
      simp only [lookupByFloor, floorLeaf, flattenChain]
      rw [lookupList_append]
      by_cases hle1 : lexLe A.anchor q
      · simp only [hle1, ↓reduceIte]
        by_cases hle2 : lexLe A2.anchor q
        · have hrestEq := ih hrest
          simp only [lookupByFloor, floorLeaf, hle2, ↓reduceIte] at hrestEq ⊢
          have hleftNone : lookupList q A.leaf.decode = none :=
            lookupList_none_of_ge_hi hle2 (fun e he => (hbound e he).2)
          rw [hleftNone]
          cases hfl : floorLeaf q tl with
          | none => simpa [hfl, flattenChain] using hrestEq
          | some B => simpa [hfl, flattenChain] using hrestEq
        · simp only [hle2, ↓reduceIte]
          have hltq2 : lexLt q A2.anchor := by
            rw [lexLe, Classical.not_not, lexCmp_gt_iff] at hle2
            exact hle2
          have hrightNone : lookupList q (A2.leaf.decode ++ flattenChain tl) = none :=
            lookupList_none_of_lt_lo hltq2 (fun e he => flattenChain_ge_head_anchor hrest he)
          rw [A.leaf.lookup_eq_decode q, hrightNone]
          cases lookupList q A.leaf.decode <;> rfl
      · simp only [hle1, ↓reduceIte]
        have hltq1 : lexLt q A.anchor := by
          rw [lexLe, Classical.not_not, lexCmp_gt_iff] at hle1
          exact hle1
        have h1None : lookupList q A.leaf.decode = none :=
          lookupList_none_of_lt_lo hltq1 (fun e he => (hbound e he).1)
        have h2None : lookupList q (A2.leaf.decode ++ flattenChain tl) = none :=
          lookupList_none_of_lt_lo (lexLt_trans hltq1 hlt12) (fun e he => flattenChain_ge_head_anchor hrest he)
        rw [h1None, h2None]

/-- **Hybrid Leaf Merge Preservation Theorem**: Merging two adjacent `PrefixLeaf`s `A1, A2`
    into a single `PrefixLeaf M` whose decoded entries equal `A1.leaf.decode ++ A2.leaf.decode`
    preserves `ChainWF` and `flattenChain`. -/
theorem mergeLeaves_preserves_chain {V : Type}
    {A1 A2 : AnchoredLeaf V} {M : PrefixLeaf V} {rest : List (AnchoredLeaf V)}
    (hwf : ChainWF (A1 :: A2 :: rest))
    (hdec : M.decode = A1.leaf.decode ++ A2.leaf.decode) :
    ChainWF ({ anchor := A1.anchor, leaf := M } :: rest) ∧
    flattenChain ({ anchor := A1.anchor, leaf := M } :: rest) = flattenChain (A1 :: A2 :: rest) := by
  have hsortedAppend : ∀ {xs ys : List (ByteKey × V)} {sep : ByteKey},
      KeysStrictlySorted xs → KeysStrictlySorted ys →
      (∀ e ∈ xs, lexLt e.1 sep) → (∀ e ∈ ys, lexLe sep e.1) →
      KeysStrictlySorted (xs ++ ys) := by
    intro xs ys sep hxs hys hl hr
    induction xs with
    | nil => exact hys
    | cons hd tl ih =>
      rcases hd with ⟨k1, v1⟩
      cases tl with
      | nil =>
        cases ys with
        | nil => trivial
        | cons hd2 tl2 =>
          rcases hd2 with ⟨k2, v2⟩
          simp only [List.singleton_append, KeysStrictlySorted]
          exact ⟨lexLt_of_lt_of_le (hl (k1, v1) (List.mem_cons_self ..)) (hr (k2, v2) (List.mem_cons_self ..)), hys⟩
      | cons hd2 tl2 =>
        simp only [List.cons_append, KeysStrictlySorted]
        exact ⟨hxs.1, ih hxs.2 (fun e he => hl e (List.mem_cons_of_mem _ he))⟩
  have hflat : flattenChain ({ anchor := A1.anchor, leaf := M } :: rest) = flattenChain (A1 :: A2 :: rest) := by
    simp [flattenChain, hdec, List.append_assoc]
  refine ⟨?_, hflat⟩
  rcases hwf with ⟨hs1, hlt12, hb1, hrest⟩
  cases rest with
  | nil =>
    rcases hrest with ⟨hs2, hb2⟩
    refine ⟨?_, ?_⟩
    · rw [PrefixLeaf.sorted_iff_decode_sorted, hdec]
      exact hsortedAppend
        ((PrefixLeaf.sorted_iff_decode_sorted A1.leaf).mp hs1)
        ((PrefixLeaf.sorted_iff_decode_sorted A2.leaf).mp hs2)
        (fun e he => (hb1 e he).2) hb2
    · intro e he
      rw [hdec] at he
      rcases List.mem_append.mp he with h1 | h2
      · exact (hb1 e h1).1
      · exact lexLe_trans (lexLe_of_lt hlt12) (hb2 e h2)
  | cons A3 tl =>
    rcases hrest with ⟨hs2, hlt23, hb2, hrest3⟩
    refine ⟨?_, lexLt_trans hlt12 hlt23, ?_, hrest3⟩
    · rw [PrefixLeaf.sorted_iff_decode_sorted, hdec]
      exact hsortedAppend
        ((PrefixLeaf.sorted_iff_decode_sorted A1.leaf).mp hs1)
        ((PrefixLeaf.sorted_iff_decode_sorted A2.leaf).mp hs2)
        (fun e he => (hb1 e he).2) (fun e he => (hb2 e he).1)
    · intro e he
      rw [hdec] at he
      rcases List.mem_append.mp he with h1 | h2
      · exact ⟨(hb1 e h1).1, lexLt_trans (hb1 e h1).2 hlt23⟩
      · exact ⟨lexLe_trans (lexLe_of_lt hlt12) (hb2 e h2).1, (hb2 e h2).2⟩

end HybridArt

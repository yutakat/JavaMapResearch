/-
  BPlusTree.Ops
  -------------
  Structural modification proofs for a standard B+-Tree:
  1. `splitLeaf_preserves_wf`: splitting a leaf at `mid ≥ 1` with promoted separator
     `entries[mid].1` preserves strict sorting, strict separator bounds, and `flatten`.
  2. `splitInternal_preserves_wf`: splitting an internal node around middle `(midKey, midChild)`
     preserves uniform height, strict separator bounds, and `flatten`.
  3. `mergeLeaves_preserves_wf`: merging two adjacent leaves `[lo, sep)` and `[sep, hi)`
     preserves strict sorting, `[lo, hi)` bounds, and `flatten`.
  4. `borrowFromRightLeaf_preserves_wf`: shifting the first entry of a right leaf to a left leaf
     and updating the parent separator to the right leaf's new first key preserves `WF` and `flatten`.
  5. `mergeInternals_preserves_wf`: pulling a parent separator down to merge two adjacent internal
     nodes preserves uniform height, `WF`, and `flatten`.
  6. `collapseRoot_preserves_wf`: collapsing an internal root with 0 separator keys (`p0` only)
     to `p0` preserves `WF` and `flatten` while decreasing height by 1.
-/

import BPlusTree.Tree

namespace BPlusTree

private theorem sorted_take {V : Type} {xs : List (ByteKey × V)} (h : KeysStrictlySorted xs) (n : Nat) :
    KeysStrictlySorted (xs.take n) := by
  induction xs generalizing n with
  | nil => simp [KeysStrictlySorted]
  | cons hd tl ih =>
    cases n with
    | zero => simp [KeysStrictlySorted]
    | succ m =>
      cases tl with
      | nil => simp [KeysStrictlySorted]
      | cons hd2 tl2 =>
        cases m with
        | zero => simp [KeysStrictlySorted]
        | succ m' =>
          simp only [List.take_succ_cons, KeysStrictlySorted] at *
          exact ⟨h.1, ih h.2 (m' + 1)⟩

private theorem sorted_drop {V : Type} {xs : List (ByteKey × V)} (h : KeysStrictlySorted xs) (n : Nat) :
    KeysStrictlySorted (xs.drop n) := by
  induction xs generalizing n with
  | nil => simp [KeysStrictlySorted]
  | cons hd tl ih =>
    cases n with
    | zero => exact h
    | succ m =>
      cases tl with
      | nil => simp [KeysStrictlySorted]
      | cons hd2 tl2 =>
        simp only [List.drop_succ_cons]
        exact ih h.2 m

private theorem sorted_head_lt_tail {V : Type} {k : ByteKey} {v : V} {rest : List (ByteKey × V)}
    (h : KeysStrictlySorted ((k, v) :: rest)) :
    ∀ e ∈ rest, lexLt k e.1 := by
  induction rest generalizing k v with
  | nil => intro e he; cases he
  | cons hd tl ih =>
    rcases hd with ⟨k2, v2⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · exact h.1
    · exact lexLt_trans h.1 (ih h.2 e hmem)

private theorem sorted_take_lt_drop_head {V : Type} {xs : List (ByteKey × V)} {mid : Nat}
    {sep : ByteKey} {v : V} {tail : List (ByteKey × V)}
    (h : KeysStrictlySorted xs)
    (hdrop : xs.drop mid = (sep, v) :: tail) :
    ∀ e ∈ xs.take mid, lexLt e.1 sep := by
  induction xs generalizing mid with
  | nil => simp at hdrop
  | cons hd tl ih =>
    cases mid with
    | zero => intro e he; simp at he
    | succ m =>
      simp only [List.drop_succ_cons] at hdrop
      simp only [List.take_succ_cons]
      intro e he
      rcases List.mem_cons.mp he with rfl | hmem
      · have hmemSep : (sep, v) ∈ tl := by
          have : (sep, v) ∈ tl.drop m := by rw [hdrop]; exact List.mem_cons_self ..
          exact List.mem_of_mem_drop this
        exact sorted_head_lt_tail h (sep, v) hmemSep
      · cases tl with
        | nil => simp at hdrop
        | cons _ _ => exact ih h.2 hdrop e hmem

/-- **Leaf Split Theorem**: Splitting a well-formed leaf at `mid` with non-empty left half
    (`xs.take mid ≠ []`, `xs.drop mid = (sep, v) :: tail`) yields a strictly-bounded separator
    `sep`, two well-formed leaves within `[lo, sep)` and `[sep, hi)`, and exact `flatten`. -/
theorem splitLeaf_preserves_wf {V : Type} {lo hi : Option ByteKey}
    {xs : List (ByteKey × V)} {mid : Nat} {sep : ByteKey} {v : V} {tail : List (ByteKey × V)}
    (hwf : WF 0 lo hi (.leaf xs))
    (hne : xs.take mid ≠ [])
    (hdrop : xs.drop mid = (sep, v) :: tail) :
    StrictBounds lo hi sep ∧
    WF 0 lo (some sep) (.leaf (xs.take mid)) ∧
    WF 0 (some sep) hi (.leaf (xs.drop mid)) ∧
    flatten (.leaf (xs.take mid)) ++ flatten (.leaf (xs.drop mid)) = flatten (.leaf xs) := by
  rcases hwf with ⟨hsorted, hbounds⟩
  have hsepMem : (sep, v) ∈ xs := by
    have : (sep, v) ∈ xs.drop mid := by rw [hdrop]; exact List.mem_cons_self ..
    exact List.mem_of_mem_drop this
  have hsepInBounds : InBounds lo hi sep := hbounds (sep, v) hsepMem
  have hsepStrict : StrictBounds lo hi sep := by
    refine ⟨?_, hsepInBounds.2⟩
    cases lo with
    | none => trivial
    | some a =>
      cases htake : xs.take mid with
      | nil => exact False.elim (hne htake)
      | cons hd _ =>
        have hhdMem : hd ∈ xs.take mid := by rw [htake]; exact List.mem_cons_self ..
        have hhdLo : lexLe a hd.1 := (hbounds hd (List.mem_of_mem_take hhdMem)).1
        have hhdLt : lexLt hd.1 sep := sorted_take_lt_drop_head hsorted hdrop hd hhdMem
        exact lexLt_of_le_of_lt hhdLo hhdLt
  have hleft : WF 0 lo (some sep) (.leaf (xs.take mid)) := by
    refine ⟨sorted_take hsorted mid, ?_⟩
    intro e he
    exact ⟨(hbounds e (List.mem_of_mem_take he)).1, sorted_take_lt_drop_head hsorted hdrop e he⟩
  have hright : WF 0 (some sep) hi (.leaf (xs.drop mid)) := by
    refine ⟨sorted_drop hsorted mid, ?_⟩
    intro e he
    refine ⟨?_, (hbounds e (List.mem_of_mem_drop he)).2⟩
    rw [hdrop] at he
    rcases List.mem_cons.mp he with rfl | hmem
    · exact lexLe_refl sep
    · have hdropSorted : KeysStrictlySorted ((sep, v) :: tail) := by
        rw [← hdrop]; exact sorted_drop hsorted mid
      exact lexLe_of_lt (sorted_head_lt_tail hdropSorted e hmem)
  exact ⟨hsepStrict, hleft, hright, List.take_append_drop mid xs⟩

/-- **Leaf Merge Theorem**: Merging two adjacent leaves `[lo, sep)` and `[sep, hi)`
    yields a well-formed leaf in `[lo, hi)` with identical flattened entries. -/
theorem mergeLeaves_preserves_wf {V : Type} {lo hi : Option ByteKey} {sep : ByteKey}
    {xs ys : List (ByteKey × V)}
    (hsep : StrictBounds lo hi sep)
    (hleft : WF 0 lo (some sep) (.leaf xs))
    (hright : WF 0 (some sep) hi (.leaf ys)) :
    WF 0 lo hi (.leaf (xs ++ ys)) ∧
    flatten (.leaf (xs ++ ys)) = flatten (.leaf xs) ++ flatten (.leaf ys) := by
  have hsepIn := strictBounds_imp_inBounds hsep
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · exact sorted_append hleft.1 hright.1 (fun e he => (hleft.2 e he).2) (fun e he => (hright.2 e he).1)
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact inBounds_widen_hi (hleft.2 e h1) (by cases hi with | none => trivial | some _ => exact lexLe_of_lt hsepIn.2)
    · exact inBounds_widen_lo (hright.2 e h2) (by cases lo with | none => trivial | some _ => exact hsepIn.1)

/-- **Leaf Borrow-From-Right Theorem**: Moving the first entry `(k1, v1)` from the right leaf
    to the end of the left leaf and updating the separator to `k2` (the new first key of the right
    leaf) preserves strict separator bounds, both leaves' well-formedness, and `flatten`. -/
theorem borrowFromRightLeaf_preserves_wf {V : Type} {lo hi : Option ByteKey} {sep : ByteKey}
    {xs : List (ByteKey × V)} {k1 k2 : ByteKey} {v1 v2 : V} {rest : List (ByteKey × V)}
    (hsep : StrictBounds lo hi sep)
    (hleft : WF 0 lo (some sep) (.leaf xs))
    (hright : WF 0 (some sep) hi (.leaf ((k1, v1) :: (k2, v2) :: rest))) :
    StrictBounds lo hi k2 ∧
    WF 0 lo (some k2) (.leaf (xs ++ [(k1, v1)])) ∧
    WF 0 (some k2) hi (.leaf ((k2, v2) :: rest)) ∧
    flatten (.leaf (xs ++ [(k1, v1)])) ++ flatten (.leaf ((k2, v2) :: rest)) =
      flatten (.leaf xs) ++ flatten (.leaf ((k1, v1) :: (k2, v2) :: rest)) := by
  have hsepIn := strictBounds_imp_inBounds hsep
  have hk1Bounds : InBounds (some sep) hi k1 := hright.2 (k1, v1) (List.mem_cons_self ..)
  have hk2Bounds : InBounds (some sep) hi k2 :=
    hright.2 (k2, v2) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hk1k2 : lexLt k1 k2 := hright.1.1
  have hk2Strict : StrictBounds lo hi k2 := by
    refine ⟨?_, hk2Bounds.2⟩
    cases lo with
    | none => trivial
    | some a => exact lexLt_trans hsep.1 (lexLt_of_le_of_lt hk1Bounds.1 hk1k2)
  have hnewLeft : WF 0 lo (some k2) (.leaf (xs ++ [(k1, v1)])) := by
    refine ⟨?_, ?_⟩
    · apply sorted_append hleft.1 (by trivial)
      · exact fun e he => (hleft.2 e he).2
      · intro e he
        rcases List.mem_singleton.mp he with rfl
        exact hk1Bounds.1
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact ⟨(hleft.2 e h1).1, lexLt_trans (hleft.2 e h1).2 (lexLt_of_le_of_lt hk1Bounds.1 hk1k2)⟩
      · rcases List.mem_singleton.mp h2 with rfl
        exact ⟨by cases lo with | none => trivial | some _ => exact lexLe_trans hsepIn.1 hk1Bounds.1, hk1k2⟩
  have hnewRight : WF 0 (some k2) hi (.leaf ((k2, v2) :: rest)) := by
    refine ⟨hright.1.2, ?_⟩
    intro e he
    have heBounds := hright.2 e (List.mem_cons_of_mem _ he)
    refine ⟨?_, heBounds.2⟩
    rcases List.mem_cons.mp he with rfl | hmem
    · exact lexLe_refl k2
    · exact lexLe_of_lt (sorted_head_lt_tail hright.1.2 e hmem)
  refine ⟨hk2Strict, hnewLeft, hnewRight, ?_⟩
  simp [flatten]

/-- Helper: appending two well-formed internal child chains across a strict separator `sep`. -/
theorem wfChain_append {V : Type} {h : Nat} {lo hi : Option ByteKey} {sep : ByteKey}
    {p0 q0 : Node V} {cs1 cs2 : List (ByteKey × Node V)}
    (hsep : StrictBounds lo hi sep)
    (h1 : WFChain h lo (some sep) p0 cs1)
    (h2 : WFChain h (some sep) hi q0 cs2) :
    WFChain h lo hi p0 (cs1 ++ (sep, q0) :: cs2) := by
  induction cs1 generalizing lo p0 with
  | nil =>
    simp only [List.nil_append, WFChain, WFChainOf]
    exact ⟨hsep, h1, h2⟩
  | cons hd tl ih =>
    rcases hd with ⟨k, next⟩
    rcases h1 with ⟨hk, hp0, hrest⟩
    have hk' : StrictBounds lo hi k :=
      strictBounds_widen_hi hk (by cases hi with | none => trivial | some _ => exact lexLe_of_lt hsep.2)
    have hsep' : StrictBounds (some k) hi sep := ⟨hk.2, hsep.2⟩
    exact ⟨hk', hp0, ih hsep' hrest⟩

private theorem flattenChildren_append {V : Type} (cs1 cs2 : List (ByteKey × Node V)) :
    flatten.flattenChildren (cs1 ++ cs2) =
      flatten.flattenChildren cs1 ++ flatten.flattenChildren cs2 := by
  induction cs1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨_, child⟩
    simp [flatten.flattenChildren, ih, List.append_assoc]

/-- **Internal Merge Theorem**: Merging two adjacent internal nodes of height `h + 1`
    by pulling down their parent separator `sep` preserves uniform height, `WF`, and `flatten`. -/
theorem mergeInternals_preserves_wf {V : Type} {h : Nat} {lo hi : Option ByteKey} {sep : ByteKey}
    {p0 q0 : Node V} {cs1 cs2 : List (ByteKey × Node V)}
    (hsep : StrictBounds lo hi sep)
    (hleft : WF (h + 1) lo (some sep) (.internal p0 cs1))
    (hright : WF (h + 1) (some sep) hi (.internal q0 cs2)) :
    WF (h + 1) lo hi (.internal p0 (cs1 ++ (sep, q0) :: cs2)) ∧
    flatten (.internal p0 (cs1 ++ (sep, q0) :: cs2)) =
      flatten (.internal p0 cs1) ++ flatten (.internal q0 cs2) := by
  refine ⟨wfChain_append hsep hleft hright, ?_⟩
  simp [flatten, flattenChildren_append, flatten.flattenChildren, List.append_assoc]

/-- **Internal Split Theorem**: Splitting an internal chain `cs1 ++ (midKey, midChild) :: cs2`
    around the middle entry `(midKey, midChild)` yields a strictly-bounded promoted separator
    `midKey`, two well-formed internal nodes within `[lo, midKey)` and `[midKey, hi)`, and exact `flatten`. -/
theorem splitInternal_preserves_wf {V : Type} {h : Nat} {lo hi : Option ByteKey}
    {p0 midChild : Node V} {midKey : ByteKey} {cs1 cs2 : List (ByteKey × Node V)}
    (hwf : WF (h + 1) lo hi (.internal p0 (cs1 ++ (midKey, midChild) :: cs2))) :
    StrictBounds lo hi midKey ∧
    WF (h + 1) lo (some midKey) (.internal p0 cs1) ∧
    WF (h + 1) (some midKey) hi (.internal midChild cs2) ∧
    flatten (.internal p0 cs1) ++ flatten (.internal midChild cs2) =
      flatten (.internal p0 (cs1 ++ (midKey, midChild) :: cs2)) := by
  have haux : ∀ {lo' : Option ByteKey} {cur : Node V} {pre : List (ByteKey × Node V)},
      WFChain h lo' hi cur (pre ++ (midKey, midChild) :: cs2) →
      StrictBounds lo' hi midKey ∧
      WFChain h lo' (some midKey) cur pre ∧
      WFChain h (some midKey) hi midChild cs2 := by
    intro lo' cur pre
    induction pre generalizing lo' cur with
    | nil =>
      intro hc
      rcases hc with ⟨hmid, hcur, hrest⟩
      exact ⟨hmid, hcur, hrest⟩
    | cons hd tl ih =>
      intro hc
      rcases hd with ⟨k, next⟩
      rcases hc with ⟨hk, hcur, hrest⟩
      rcases ih hrest with ⟨hmid', hpre', hright'⟩
      have hmidLo : StrictBounds lo' hi midKey :=
        strictBounds_widen_lo hmid' (by cases lo' with | none => trivial | some _ => exact lexLe_of_lt hk.1)
      have hkMid : StrictBounds lo' (some midKey) k := ⟨hk.1, hmid'.1⟩
      exact ⟨hmidLo, ⟨hkMid, hcur, hpre'⟩, hright'⟩
  rcases haux hwf with ⟨hmid, hleft, hright⟩
  refine ⟨hmid, hleft, hright, ?_⟩
  simp [flatten, flattenChildren_append, flatten.flattenChildren, List.append_assoc]

/-- **Root Collapse Theorem**: Collapsing an internal root with zero separator keys
    (`Node.internal p0 []`) to `p0` decreases height from `h + 1` to `h` and preserves
    both `WF` and `flatten`. -/
theorem collapseRoot_preserves_wf {V : Type} {h : Nat} {lo hi : Option ByteKey} {p0 : Node V}
    (hwf : WF (h + 1) lo hi (.internal p0 [])) :
    WF h lo hi p0 ∧ flatten p0 = flatten (.internal p0 []) := by
  exact ⟨hwf, by simp [flatten, flatten.flattenChildren]⟩

end BPlusTree

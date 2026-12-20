/-
  BPlusTree.Tree
  --------------
  Formal model of a standard B+-Tree with:
  - Leaf nodes storing sorted `(ByteKey × V)` entries.
  - Internal nodes storing a leftmost child `p0` plus sorted `(separatorKey, rightChild)` pairs,
    matching the on-disk slotted page layout (`extraInt = p0`, slots = `(rightChild, sepKey)`).
  - Exact upper-bound routing (`routeChild`), uniform leaf depth (`UniformHeight`),
    strictly-bounded well-formedness (`WF`), and the main **Lookup Equivalence Theorem**:
    `lookup t q = lookupList q (flatten t)`.
-/

import BPlusTree.Key

namespace BPlusTree

/-- Strict key sorting predicate for an association list. -/
def KeysStrictlySorted {V : Type} : List (ByteKey × V) → Prop
  | [] => True
  | [_] => True
  | (k1, _) :: (k2, v2) :: rest => lexLt k1 k2 ∧ KeysStrictlySorted ((k2, v2) :: rest)

/-- Linear specification lookup on an association list. -/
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

theorem sorted_append {V : Type} {xs ys : List (ByteKey × V)} {sep : ByteKey}
    (hxs : KeysStrictlySorted xs) (hys : KeysStrictlySorted ys)
    (hl : ∀ e ∈ xs, lexLt e.1 sep) (hr : ∀ e ∈ ys, lexLe sep e.1) :
    KeysStrictlySorted (xs ++ ys) := by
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
        have hk1 : lexLt k1 sep := hl (k1, v1) (List.mem_cons_self ..)
        have hk2 : lexLe sep k2 := hr (k2, v2) (List.mem_cons_self ..)
        exact ⟨lexLt_of_lt_of_le hk1 hk2, hys⟩
    | cons hd2 tl2 =>
      rcases hd2 with ⟨k2, v2⟩
      simp only [List.cons_append, KeysStrictlySorted]
      exact ⟨hxs.1, ih hxs.2 (fun e he => hl e (List.mem_cons_of_mem _ he))⟩

/-- Optional key bounds: `lo = some a` means `a ≤ k`, `hi = some b` means `k < b`. -/
def InBounds (lo hi : Option ByteKey) (k : ByteKey) : Prop :=
  (match lo with | none => True | some a => lexLe a k) ∧
  (match hi with | none => True | some b => lexLt k b)

/-- Strict open-interval bounds for internal separator keys: `lo < k < hi`. -/
def StrictBounds (lo hi : Option ByteKey) (k : ByteKey) : Prop :=
  (match lo with | none => True | some a => lexLt a k) ∧
  (match hi with | none => True | some b => lexLt k b)

theorem strictBounds_imp_inBounds {lo hi : Option ByteKey} {k : ByteKey}
    (h : StrictBounds lo hi k) : InBounds lo hi k := by
  refine ⟨?_, h.2⟩
  cases lo with
  | none => trivial
  | some _ => exact lexLe_of_lt h.1

theorem strictBounds_widen_lo {lo1 lo2 hi : Option ByteKey} {k : ByteKey}
    (h : StrictBounds lo2 hi k)
    (hlo : match lo1, lo2 with
           | none, _ => True
           | some a1, some a2 => lexLe a1 a2
           | some _, none => False) :
    StrictBounds lo1 hi k := by
  refine ⟨?_, h.2⟩
  cases lo1 with
  | none => trivial
  | some a1 =>
    cases lo2 with
    | none => exact False.elim hlo
    | some a2 => exact lexLt_of_le_of_lt hlo h.1

theorem strictBounds_widen_hi {lo hi1 hi2 : Option ByteKey} {k : ByteKey}
    (h : StrictBounds lo hi1 k)
    (hhi : match hi1, hi2 with
           | _, none => True
           | some b1, some b2 => lexLe b1 b2
           | none, some _ => False) :
    StrictBounds lo hi2 k := by
  refine ⟨h.1, ?_⟩
  cases hi2 with
  | none => trivial
  | some b2 =>
    cases hi1 with
    | none => exact False.elim hhi
    | some b1 => exact lexLt_of_lt_of_le h.2 hhi

theorem inBounds_widen_lo {lo1 lo2 hi : Option ByteKey} {k : ByteKey}
    (h : InBounds lo2 hi k)
    (hlo : match lo1, lo2 with
           | none, _ => True
           | some a1, some a2 => lexLe a1 a2
           | some _, none => False) :
    InBounds lo1 hi k := by
  refine ⟨?_, h.2⟩
  cases lo1 with
  | none => trivial
  | some a1 =>
    cases lo2 with
    | none => exact False.elim hlo
    | some a2 => exact lexLe_trans hlo h.1

theorem inBounds_widen_hi {lo hi1 hi2 : Option ByteKey} {k : ByteKey}
    (h : InBounds lo hi1 k)
    (hhi : match hi1, hi2 with
           | _, none => True
           | some b1, some b2 => lexLe b1 b2
           | none, some _ => False) :
    InBounds lo hi2 k := by
  refine ⟨h.1, ?_⟩
  cases hi2 with
  | none => trivial
  | some b2 =>
    cases hi1 with
    | none => exact False.elim hhi
    | some b1 => exact lexLt_of_lt_of_le h.2 hhi

/-- Standard B+-Tree node: either a leaf holding sorted `(key, value)` pairs,
    or an internal node holding a leftmost child `p0` and a list of `(separatorKey, rightChild)` pairs. -/
inductive Node (V : Type) where
  | leaf (entries : List (ByteKey × V))
  | internal (p0 : Node V) (children : List (ByteKey × Node V))

/-- Flatten a B+-Tree into its in-order leaf entry sequence (equivalent to walking the leaf chain). -/
def flatten {V : Type} : Node V → List (ByteKey × V)
  | .leaf entries => entries
  | .internal p0 children => flatten p0 ++ flattenChildren children
where
  flattenChildren : List (ByteKey × Node V) → List (ByteKey × V)
    | [] => []
    | (_, child) :: rest => flatten child ++ flattenChildren rest

/-- Upper-bound routing inside an internal node:
    selects `p0` if `q < k0`, or `p_i` for the largest `i` with `k_{i-1} ≤ q`. -/
def routeChild {V : Type} (q : ByteKey) (cur : Node V) : List (ByteKey × Node V) → Node V
  | [] => cur
  | (sep, next) :: rest =>
    if lexLt q sep then cur
    else routeChild q next rest

/-- B+-Tree point lookup: descends from root to a single leaf via `routeChild`,
    then searches that leaf. -/
def lookup {V : Type} (t : Node V) (q : ByteKey) : Option V :=
  match t with
  | .leaf entries => lookupList q entries
  | .internal p0 children => lookup (routeChild q p0 children) q
termination_by sizeOf t
decreasing_by
  have hlt : sizeOf (routeChild q p0 children) < sizeOf (Node.internal p0 children) := by
    have haux : ∀ (cur : Node V) (cs : List (ByteKey × Node V)),
        sizeOf (routeChild q cur cs) ≤ max (sizeOf cur) (sizeOf cs) := by
      intro cur cs
      induction cs generalizing cur with
      | nil => simp only [routeChild]; exact Nat.le_max_left _ _
      | cons hd tl ih =>
        rcases hd with ⟨sep, next⟩
        simp only [routeChild]
        split
        · exact Nat.le_max_left _ _
        · have h1 := ih next
          have h2 : sizeOf next < sizeOf ((sep, next) :: tl) := by simp; omega
          have h3 : sizeOf tl < sizeOf ((sep, next) :: tl) := by simp; omega
          omega
    have h1 := haux p0 children
    have h2 : sizeOf (Node.internal p0 children) = 1 + sizeOf p0 + sizeOf children := by simp
    omega
  exact hlt

/-- Helper defining well-formedness of an internal node's `(p0, children)` sequence
    parameterized by the child predicate `P`. -/
def WFChainOf {V : Type} (P : Option ByteKey → Option ByteKey → Node V → Prop) :
    Option ByteKey → Option ByteKey → Node V → List (ByteKey × Node V) → Prop
  | lo, hi, cur, [] => P lo hi cur
  | lo, hi, cur, (sep, next) :: rest =>
      StrictBounds lo hi sep ∧
      P lo (some sep) cur ∧
      WFChainOf P (some sep) hi next rest

/-- Well-formedness predicate for a B+-Tree of uniform height `h` within key bounds `[lo, hi)`:
    - Height 0: a leaf with strictly sorted entries, all within `[lo, hi)`.
    - Height `h + 1`: an internal node whose `p0` and every child have uniform height `h`,
      and whose separator keys partition `[lo, hi)` strictly into disjoint sub-intervals. -/
def WF {V : Type} : Nat → Option ByteKey → Option ByteKey → Node V → Prop
  | 0, lo, hi, .leaf entries =>
      KeysStrictlySorted entries ∧ ∀ e ∈ entries, InBounds lo hi e.1
  | 0, _, _, .internal _ _ => False
  | _ + 1, _, _, .leaf _ => False
  | h + 1, lo, hi, .internal p0 children =>
      WFChainOf (WF h) lo hi p0 children

abbrev WFChain {V : Type} (h : Nat) := WFChainOf (V := V) (WF h)

/-- Every entry in `flatten t` lies within `[lo, hi)` when `WF h lo hi t`. -/
theorem flatten_inBounds {V : Type} :
    ∀ {h : Nat} {lo hi : Option ByteKey} {t : Node V},
      WF h lo hi t → ∀ e ∈ flatten t, InBounds lo hi e.1
  | 0, _, _, .leaf _, hwf, e, he => hwf.2 e he
  | 0, _, _, .internal _ _, hwf, _, _ => False.elim hwf
  | _ + 1, _, _, .leaf _, hwf, _, _ => False.elim hwf
  | h + 1, lo, hi, .internal p0 children, hwf, e, he => by
    have hchain : ∀ {lo' : Option ByteKey} {cur : Node V} {cs : List (ByteKey × Node V)},
        WFChain h lo' hi cur cs →
        ∀ x ∈ flatten cur ++ flatten.flattenChildren cs, InBounds lo' hi x.1 := by
      intro lo' cur cs hc
      induction cs generalizing lo' cur with
      | nil =>
        intro x hx
        simp only [flatten.flattenChildren, List.append_nil] at hx
        exact flatten_inBounds hc x hx
      | cons hd tl ih =>
        rcases hd with ⟨sep, next⟩
        rcases hc with ⟨hsep, hcur, hrest⟩
        intro x hx
        simp only [flatten.flattenChildren, List.mem_append] at hx
        rcases hx with hx1 | hx2
        · have hb := flatten_inBounds hcur x hx1
          refine ⟨hb.1, ?_⟩
          cases hi with
          | none => trivial
          | some b => exact lexLt_trans hb.2 hsep.2
        · have hb := ih hrest x (by simpa [List.mem_append] using hx2)
          refine ⟨?_, hb.2⟩
          cases lo' with
          | none => trivial
          | some a => exact lexLe_trans (lexLe_of_lt hsep.1) hb.1
    exact hchain hwf e he

/-- **Sorted Leaf-Chain Theorem**: `flatten t` of any well-formed B+-Tree is strictly sorted. -/
theorem flatten_sorted {V : Type} :
    ∀ {h : Nat} {lo hi : Option ByteKey} {t : Node V},
      WF h lo hi t → KeysStrictlySorted (flatten t)
  | 0, _, _, .leaf _, hwf => hwf.1
  | 0, _, _, .internal _ _, hwf => False.elim hwf
  | _ + 1, _, _, .leaf _, hwf => False.elim hwf
  | h + 1, lo, hi, .internal p0 children, hwf => by
    have hchain : ∀ {lo' : Option ByteKey} {cur : Node V} {cs : List (ByteKey × Node V)},
        WFChain h lo' hi cur cs →
        KeysStrictlySorted (flatten cur ++ flatten.flattenChildren cs) := by
      intro lo' cur cs hc
      induction cs generalizing lo' cur with
      | nil =>
        simp only [flatten.flattenChildren, List.append_nil]
        exact flatten_sorted hc
      | cons hd tl ih =>
        rcases hd with ⟨sep, next⟩
        rcases hc with ⟨_, hcur, hrest⟩
        have hleftSorted := flatten_sorted hcur
        have hrightSorted := ih hrest
        have hleftLt : ∀ e ∈ flatten cur, lexLt e.1 sep :=
          fun e he => (flatten_inBounds hcur e he).2
        have hrightGe : ∀ e ∈ flatten next ++ flatten.flattenChildren tl, lexLe sep e.1 := by
          intro e he
          have hsub : WF (h + 1) (some sep) hi (.internal next tl) := hrest
          exact (flatten_inBounds hsub e he).1
        simpa [flatten.flattenChildren, List.append_assoc] using
          sorted_append hleftSorted hrightSorted hleftLt hrightGe
    exact hchain hwf

private theorem lookupList_none_of_lt_lo {V : Type} {q a : ByteKey} {xs : List (ByteKey × V)}
    (hq : lexLt q a) (hge : ∀ e ∈ xs, lexLe a e.1) : lookupList q xs = none := by
  apply lookupList_none_of_not_mem
  intro e he heq
  subst heq
  exact lexLt_asymm (lexLt_of_lt_of_le hq (hge e he)) (by
    -- Actually e.1 < a and a ≤ e.1 gives e.1 < e.1
    exact lexLt_of_lt_of_le hq (hge e he))

private theorem lookupList_none_of_ge_hi {V : Type} {q b : ByteKey} {xs : List (ByteKey × V)}
    (hq : lexLe b q) (hlt : ∀ e ∈ xs, lexLt e.1 b) : lookupList q xs = none := by
  apply lookupList_none_of_not_mem
  intro e he heq
  subst heq
  exact lexLt_irrefl e.1 (lexLt_of_lt_of_le (hlt e he) hq)

/-- **Main Lookup Equivalence Theorem**: Descending a well-formed B+-Tree via `routeChild`
    and searching the single target leaf returns the exact same result as searching `flatten t`. -/
theorem lookup_eq_flatten {V : Type} :
    ∀ {h : Nat} {lo hi : Option ByteKey} {t : Node V},
      WF h lo hi t → ∀ q : ByteKey, lookup t q = lookupList q (flatten t)
  | 0, _, _, .leaf _, _, q => by simp [lookup, flatten]
  | 0, _, _, .internal _ _, hwf, _ => False.elim hwf
  | _ + 1, _, _, .leaf _, hwf, _ => False.elim hwf
  | h + 1, lo, hi, .internal p0 children, hwf, q => by
    simp only [lookup, flatten]
    have hchain : ∀ {lo' : Option ByteKey} {cur : Node V} {cs : List (ByteKey × Node V)},
        WFChain h lo' hi cur cs →
        lookup (routeChild q cur cs) q = lookupList q (flatten cur ++ flatten.flattenChildren cs) := by
      intro lo' cur cs hc
      induction cs generalizing lo' cur with
      | nil =>
        simp only [routeChild, flatten.flattenChildren, List.append_nil]
        exact lookup_eq_flatten hc q
      | cons hd tl ih =>
        rcases hd with ⟨sep, next⟩
        rcases hc with ⟨_, hcur, hrest⟩
        simp only [routeChild, flatten.flattenChildren]
        rw [lookupList_append]
        by_cases hlt : lexLt q sep
        · simp only [hlt, ↓reduceIte]
          have hrightNone : lookupList q (flatten next ++ flatten.flattenChildren tl) = none := by
            apply lookupList_none_of_lt_lo hlt
            intro e he
            have hsub : WF (h + 1) (some sep) hi (.internal next tl) := hrest
            exact (flatten_inBounds hsub e he).1
          rw [lookup_eq_flatten hcur q, hrightNone]
          cases lookupList q (flatten cur) <;> rfl
        · simp only [hlt, ↓reduceIte]
          have hge : lexLe sep q := (lexNot_lt_iff_le q sep).mp hlt
          have hleftNone : lookupList q (flatten cur) = none := by
            apply lookupList_none_of_ge_hi hge
            intro e he
            exact (flatten_inBounds hcur e he).2
          rw [hleftNone]
          exact ih hrest
    exact hchain hwf

end BPlusTree

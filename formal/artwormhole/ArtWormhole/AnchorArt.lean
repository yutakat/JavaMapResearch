/-
  ArtWormhole.AnchorArt
  ---------------------
  Path-compressed Anchor ART over Wormhole leaf anchors, with zero-backtracking
  `floorAnchor` routing, `leftmost`/`rightmost` leaf helpers, and a complete
  proof that `floorAnchor` computes the exact floor entry in the sorted anchor
  sequence.
-/

import ArtWormhole.LexOrder

namespace ArtWormhole

/-- Path-compressed Anchor ART node.
    `leaf anchor idx` stores an anchor key and its leaf index;
    `inner pref endIdx children` stores a compressed prefix `pref`, an optional
    anchor terminating right after `pref`, and sorted `(edgeByte, child)` pairs. -/
inductive AnchorNode where
  | leaf (anchor : ByteKey) (idx : Nat)
  | inner (pref : ByteKey) (endIdx : Option Nat) (children : List (UInt8 × AnchorNode))

/-- Result of matching a query suffix `qRem` against an inner node's compressed prefix `pref`. -/
inductive PrefixMatch where
  | qLess
  | qGreater
  | matched (rest : ByteKey)

def matchPrefix : ByteKey → ByteKey → PrefixMatch
  | [], q => .matched q
  | _ :: _, [] => .qLess
  | p :: ps, q :: qs =>
    if q < p then .qLess
    else if p < q then .qGreater
    else matchPrefix ps qs

theorem matchPrefix_matched_eq {pref q rest : ByteKey}
    (h : matchPrefix pref q = .matched rest) : q = pref ++ rest := by
  induction pref generalizing q with
  | nil =>
    simp [matchPrefix] at h
    exact h
  | cons p ps ih =>
    cases q with
    | nil => simp [matchPrefix] at h
    | cons b bs =>
      simp only [matchPrefix] at h
      by_cases h1 : b < p
      · simp [h1] at h
      · by_cases h2 : p < b
        · simp [h1, h2] at h
        · have hbp : b = p := UInt8.le_antisymm (UInt8.not_lt.mp h2) (UInt8.not_lt.mp h1)
          simp [h1, h2] at h
          subst hbp
          simp [ih h]

theorem matchPrefix_qLess_lt {pref q suf : ByteKey}
    (h : matchPrefix pref q = .qLess) : lexLt q (pref ++ suf) := by
  induction pref generalizing q with
  | nil => simp [matchPrefix] at h
  | cons p ps ih =>
    cases q with
    | nil => simp [lexLt, lexCmp]
    | cons b bs =>
      simp only [matchPrefix] at h
      by_cases h1 : b < p
      · exact lexLt_cons_of_lt h1 bs (ps ++ suf)
      · by_cases h2 : p < b
        · simp [h1, h2] at h
        · have hbp : b = p := UInt8.le_antisymm (UInt8.not_lt.mp h2) (UInt8.not_lt.mp h1)
          simp [h1, h2] at h
          subst hbp
          simpa [lexLt, lexCmp, UInt8.lt_irrefl] using ih h

theorem matchPrefix_qGreater_gt {pref q suf : ByteKey}
    (h : matchPrefix pref q = .qGreater) : lexLt (pref ++ suf) q := by
  induction pref generalizing q with
  | nil => simp [matchPrefix] at h
  | cons p ps ih =>
    cases q with
    | nil => simp [matchPrefix] at h
    | cons b bs =>
      simp only [matchPrefix] at h
      by_cases h1 : b < p
      · simp [h1] at h
      · by_cases h2 : p < b
        · exact lexLt_cons_of_lt h2 (ps ++ suf) bs
        · have hbp : b = p := UInt8.le_antisymm (UInt8.not_lt.mp h2) (UInt8.not_lt.mp h1)
          simp [h1, h2] at h
          subst hbp
          simpa [lexLt, lexCmp, UInt8.lt_irrefl] using ih h

/-! ### In-order anchor flattening & reference floor specification -/

mutual
  def toAnchors (acc : ByteKey) : AnchorNode → List (ByteKey × Nat)
    | .leaf a i => [(a, i)]
    | .inner pref endIdx cs =>
      let full := acc ++ pref
      (match endIdx with | none => [] | some i => [(full, i)]) ++ childrenAnchors full cs

  def childrenAnchors (full : ByteKey) : List (UInt8 × AnchorNode) → List (ByteKey × Nat)
    | [] => []
    | (b, c) :: rest => toAnchors (full ++ [b]) c ++ childrenAnchors full rest
end

/-- Reference specification: last entry `(a, i)` in a sorted anchor list with `a ≤ q`. -/
def floorInList (q : ByteKey) : List (ByteKey × Nat) → Option (ByteKey × Nat)
  | [] => none
  | e :: rest =>
    if lexLe e.1 q then
      match floorInList q rest with
      | some r => some r
      | none => some e
    else
      none

/-- Strictly sorted byte edges in a child list. -/
def EdgesSorted : List (UInt8 × AnchorNode) → Prop
  | [] => True
  | [_] => True
  | (b1, _) :: (b2, c2) :: rest => b1 < b2 ∧ EdgesSorted ((b2, c2) :: rest)

-- Well-formedness of a path-compressed Anchor ART relative to accumulated prefix `acc`.
mutual
  def WF (acc : ByteKey) : AnchorNode → Prop
    | .leaf a _ => ∃ suf, a = acc ++ suf
    | .inner pref endIdx cs =>
      EdgesSorted cs ∧
      (endIdx.isSome ∨ cs ≠ []) ∧
      ChildrenWF (acc ++ pref) cs

  def ChildrenWF (full : ByteKey) : List (UInt8 × AnchorNode) → Prop
    | [] => True
    | (b, c) :: rest => WF (full ++ [b]) c ∧ ChildrenWF full rest
end

/-! ### Prefix invariant, sortedness, and leftmost/rightmost lemmas -/

mutual
  theorem toAnchors_has_prefix {acc : ByteKey} {t : AnchorNode} (hwf : WF acc t)
      {e : ByteKey × Nat} (he : e ∈ toAnchors acc t) : ∃ suf, e.1 = acc ++ suf := by
    cases t with
    | leaf a i =>
      simp [toAnchors] at he
      subst he
      exact hwf
    | inner pref endIdx cs =>
      rcases hwf with ⟨_, _, hcs⟩
      simp only [toAnchors, List.mem_append] at he
      rcases he with hEnd | hChild
      · cases endIdx with
        | none => simp at hEnd
        | some i =>
          simp at hEnd
          subst hEnd
          exact ⟨pref, rfl⟩
      · rcases childrenAnchors_has_prefix hcs hChild with ⟨suf, hsuf⟩
        exact ⟨pref ++ suf, by simpa [List.append_assoc] using hsuf⟩

  theorem childrenAnchors_has_prefix {full : ByteKey} {cs : List (UInt8 × AnchorNode)}
      (hwf : ChildrenWF full cs) {e : ByteKey × Nat} (he : e ∈ childrenAnchors full cs) :
      ∃ suf, e.1 = full ++ suf := by
    cases cs with
    | nil => simp [childrenAnchors] at he
    | cons hd tl =>
      rcases hd with ⟨b, c⟩
      rcases hwf with ⟨hc, htl⟩
      simp only [childrenAnchors, List.mem_append] at he
      rcases he with h1 | h2
      · rcases toAnchors_has_prefix hc h1 with ⟨suf, hsuf⟩
        exact ⟨b :: suf, by simpa [List.append_assoc] using hsuf⟩
      · exact childrenAnchors_has_prefix htl h2
end

theorem childrenAnchors_byte_gt {full : ByteKey} {b : UInt8} {cs : List (UInt8 × AnchorNode)}
    (hs : EdgesSorted ((b, AnchorNode.leaf [] 0) :: cs))
    (hwf : ChildrenWF full cs) {e : ByteKey × Nat} (he : e ∈ childrenAnchors full cs) :
    ∃ (b' : UInt8) (suf : ByteKey), b < b' ∧ e.1 = full ++ b' :: suf := by
  induction cs generalizing b with
  | nil => simp [childrenAnchors] at he
  | cons hd tl ih =>
    rcases hd with ⟨b2, c2⟩
    rcases hs with ⟨hbb2, hs2⟩
    rcases hwf with ⟨hc2, htl⟩
    simp only [childrenAnchors, List.mem_append] at he
    rcases he with h1 | h2
    · rcases toAnchors_has_prefix hc2 h1 with ⟨suf, hsuf⟩
      exact ⟨b2, suf, hbb2, by simpa [List.append_assoc] using hsuf⟩
    · have hs' : EdgesSorted ((b2, AnchorNode.leaf [] 0) :: tl) := by
        cases tl with
        | nil => trivial
        | cons x xs => exact hs2
      rcases ih hs' htl h2 with ⟨b', suf, hb2b', hsuf⟩
      exact ⟨b', suf, UInt8.lt_trans hbb2 hb2b', hsuf⟩

/-- `toAnchors acc t` is always non-empty for a well-formed node. -/
theorem toAnchors_ne_nil {acc : ByteKey} {t : AnchorNode} (hwf : WF acc t) :
    toAnchors acc t ≠ [] := by
  cases t with
  | leaf a i => simp [toAnchors]
  | inner pref endIdx cs =>
    rcases hwf with ⟨_, hne, hcs⟩
    rcases hne with hEnd | hCs
    · cases endIdx with
      | none => simp at hEnd
      | some i => simp [toAnchors]
    · cases cs with
      | nil => exact absurd rfl hCs
      | cons hd tl =>
        rcases hd with ⟨b, c⟩
        rcases hcs with ⟨hc, _⟩
        have hsub : toAnchors (acc ++ pref ++ [b]) c ≠ [] := toAnchors_ne_nil hc
        intro h
        simp [toAnchors, childrenAnchors, List.append_assoc] at h
        exact hsub (by simpa [List.append_assoc] using h.2.1)

-- Rightmost anchor entry in a well-formed node.
mutual
  def rightmost (acc : ByteKey) : AnchorNode → Option (ByteKey × Nat)
    | .leaf a i => some (a, i)
    | .inner pref endIdx cs =>
      match rightmostChildren (acc ++ pref) cs with
      | some r => some r
      | none => endIdx.map (fun i => (acc ++ pref, i))

  def rightmostChildren (full : ByteKey) : List (UInt8 × AnchorNode) → Option (ByteKey × Nat)
    | [] => none
    | [(b, c)] => rightmost (full ++ [b]) c
    | _ :: rest => rightmostChildren full rest
end

/-- Leftmost anchor entry in a well-formed node. -/
def leftmost (acc : ByteKey) : AnchorNode → Option (ByteKey × Nat)
  | .leaf a i => some (a, i)
  | .inner pref endIdx cs =>
    match endIdx with
    | some i => some (acc ++ pref, i)
    | none =>
      match cs with
      | [] => none
      | (b, c) :: _ => leftmost (acc ++ pref ++ [b]) c

private theorem getLast?_append_ne_nil {α : Type} (xs ys : List α) (hne : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => exact absurd rfl hne
      | cons y ys' => simp
    | cons x2 rest2 =>
      simpa using ih

mutual
  theorem rightmost_eq_getLast? {acc : ByteKey} {t : AnchorNode} (hwf : WF acc t) :
      rightmost acc t = (toAnchors acc t).getLast? := by
    cases t with
    | leaf a i => simp [rightmost, toAnchors]
    | inner pref endIdx cs =>
      rcases hwf with ⟨_, _, hcs⟩
      have hchildren := rightmostChildren_eq_getLast? hcs
      simp only [rightmost, toAnchors, hchildren]
      cases hca : childrenAnchors (acc ++ pref) cs with
      | nil =>
        cases endIdx <;> simp
      | cons x xs =>
        have hne : x :: xs ≠ [] := List.cons_ne_nil _ _
        rw [getLast?_append_ne_nil _ _ hne]
        cases hgl : (x :: xs).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
        | some r => rfl

  theorem rightmostChildren_eq_getLast? {full : ByteKey} {cs : List (UInt8 × AnchorNode)}
      (hcs : ChildrenWF full cs) :
      rightmostChildren full cs = (childrenAnchors full cs).getLast? := by
    cases cs with
    | nil => simp [rightmostChildren, childrenAnchors]
    | cons hd tl =>
      rcases hd with ⟨b, c⟩
      rcases hcs with ⟨hc, htl⟩
      cases tl with
      | nil =>
        simp only [rightmostChildren, childrenAnchors, List.append_nil]
        exact rightmost_eq_getLast? hc
      | cons hd2 tl2 =>
        have htl_ne : childrenAnchors full (hd2 :: tl2) ≠ [] := by
          rcases hd2 with ⟨b2, c2⟩
          rcases htl with ⟨hc2, _⟩
          intro h
          simp [childrenAnchors] at h
          exact toAnchors_ne_nil hc2 h.1
        change rightmostChildren full (hd2 :: tl2) =
          (toAnchors (full ++ [b]) c ++ childrenAnchors full (hd2 :: tl2)).getLast?
        rw [getLast?_append_ne_nil _ _ htl_ne]
        exact rightmostChildren_eq_getLast? htl
end

theorem leftmost_eq_head? {acc : ByteKey} {t : AnchorNode} (hwf : WF acc t) :
    leftmost acc t = (toAnchors acc t).head? := by
  cases t with
  | leaf a i => simp [leftmost, toAnchors]
  | inner pref endIdx cs =>
    rcases hwf with ⟨_, _, hcs⟩
    cases endIdx with
    | some i => simp [leftmost, toAnchors]
    | none =>
      cases cs with
      | nil => simp [leftmost, toAnchors, childrenAnchors]
      | cons hd tl =>
        rcases hd with ⟨b, c⟩
        rcases hcs with ⟨hc, _⟩
        simp only [leftmost, toAnchors, childrenAnchors, List.nil_append]
        have hne : toAnchors (acc ++ pref ++ [b]) c ≠ [] := toAnchors_ne_nil hc
        cases hta : toAnchors (acc ++ pref ++ [b]) c with
        | nil => exact absurd hta hne
        | cons x xs =>
          have ih := leftmost_eq_head? hc
          rw [hta] at ih
          simpa using ih

/-! ### Floor helper lemmas on lists -/

theorem floorInList_all_gt {q : ByteKey} {xs : List (ByteKey × Nat)}
    (h : ∀ e ∈ xs, lexLt q e.1) : floorInList q xs = none := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    have hx : lexLt q x.1 := h x (List.mem_cons_self ..)
    have hnotle : ¬ lexLe x.1 q := lexNot_le_iff_lt.mpr hx
    simp [floorInList, hnotle]

theorem floorInList_all_le {q : ByteKey} {xs : List (ByteKey × Nat)}
    (h : ∀ e ∈ xs, lexLe e.1 q) : floorInList q xs = xs.getLast? := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx : lexLe x.1 q := h x (List.mem_cons_self ..)
    have hrest : ∀ e ∈ rest, lexLe e.1 q := fun e he => h e (List.mem_cons_of_mem _ he)
    simp only [floorInList, hx, ↓reduceIte, ih hrest]
    cases rest with
    | nil => simp
    | cons y ys =>
      have hne : y :: ys ≠ [] := List.cons_ne_nil _ _
      cases hgl : (y :: ys).getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
      | some r => simp [hgl]

theorem floorInList_append_of_all_le_left {q : ByteKey} {xs ys : List (ByteKey × Nat)}
    (hleft : ∀ e ∈ xs, lexLe e.1 q) :
    floorInList q (xs ++ ys) =
      match floorInList q ys with
      | some r => some r
      | none => xs.getLast? := by
  induction xs with
  | nil =>
    simp only [List.nil_append, List.getLast?_nil]
    cases floorInList q ys <;> rfl
  | cons x rest ih =>
    have hx : lexLe x.1 q := hleft x (List.mem_cons_self ..)
    have hrest : ∀ e ∈ rest, lexLe e.1 q := fun e he => hleft e (List.mem_cons_of_mem _ he)
    simp only [List.cons_append, floorInList, hx, ↓reduceIte, ih hrest]
    cases floorInList q ys with
    | some r => rfl
    | none =>
      cases rest with
      | nil => simp
      | cons y ys' =>
        have hne : y :: ys' ≠ [] := List.cons_ne_nil _ _
        cases hgl : (y :: ys').getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
        | some r => simp [hgl]

theorem floorInList_append_of_all_gt_right {q : ByteKey} {xs ys : List (ByteKey × Nat)}
    (hright : ∀ e ∈ ys, lexLt q e.1) :
    floorInList q (xs ++ ys) = floorInList q xs := by
  induction xs with
  | nil =>
    simp [floorInList, floorInList_all_gt hright]
  | cons x rest ih =>
    simp only [List.cons_append, floorInList]
    by_cases hx : lexLe x.1 q
    · simp [hx, ih]
    · simp [hx]

/-! ### Zero-backtracking `floorAnchor` algorithm & main exactness theorem -/

mutual
  /-- Zero-backtracking Anchor ART floor lookup on suffix `qRem` (where full query is `acc ++ qRem`).
      Returns `none` iff `acc ++ qRem` is strictly smaller than every anchor in this subtree. -/
  def floorAnchor (acc : ByteKey) : AnchorNode → ByteKey → Option (ByteKey × Nat)
    | .leaf a i, qRem =>
      if lexLe a (acc ++ qRem) then some (a, i) else none
    | .inner pref endIdx cs, qRem =>
      let full := acc ++ pref
      match matchPrefix pref qRem with
      | .qLess => none
      | .qGreater => rightmost acc (.inner pref endIdx cs)
      | .matched rest =>
        match rest with
        | [] => endIdx.map (fun i => (full, i))
        | b :: rest' =>
          let initPrev := endIdx.map (fun i => (full, i))
          floorChildren full cs b rest' initPrev

  /-- Dispatches byte `b` across sorted child edges, tracking the greatest anchor strictly
      preceding the current edge in `prev` (which equals `leftmost(child).prev` in a doubly-linked
      Wormhole leaf chain!). -/
  def floorChildren (full : ByteKey) :
      List (UInt8 × AnchorNode) → UInt8 → ByteKey → Option (ByteKey × Nat) → Option (ByteKey × Nat)
    | [], _, _, prev => prev
    | (edgeB, child) :: tail, b, rest', prev =>
      if edgeB < b then
        floorChildren full tail b rest' (rightmost (full ++ [edgeB]) child)
      else if edgeB == b then
        match floorAnchor (full ++ [edgeB]) child rest' with
        | some r => some r
        | none => prev
      else
        prev
end

theorem floorChildren_spec {full : ByteKey} {cs : List (UInt8 × AnchorNode)}
    (hs : EdgesSorted cs) (hwf : ChildrenWF full cs)
    (b : UInt8) (rest' : ByteKey) (prev : Option (ByteKey × Nat))
    (ihChild : ∀ c ∈ cs, c.1 = b → WF (full ++ [b]) c.2 →
      floorAnchor (full ++ [b]) c.2 rest' =
        floorInList (full ++ b :: rest') (toAnchors (full ++ [b]) c.2)) :
    floorChildren full cs b rest' prev =
      match floorInList (full ++ b :: rest') (childrenAnchors full cs) with
      | some r => some r
      | none => prev := by
  induction cs generalizing prev with
  | nil =>
    simp [floorChildren, childrenAnchors, floorInList]
  | cons hd tl ih =>
    rcases hd with ⟨edgeB, child⟩
    rcases hwf with ⟨hchild, htl⟩
    have hs_tl : EdgesSorted tl := by
      cases tl with
      | nil => trivial
      | cons x xs => exact hs.2
    have ihChild_tl : ∀ c ∈ tl, c.1 = b → WF (full ++ [b]) c.2 →
        floorAnchor (full ++ [b]) c.2 rest' =
          floorInList (full ++ b :: rest') (toAnchors (full ++ [b]) c.2) :=
      fun c hc hcb hwf_c => ihChild c (List.mem_cons_of_mem _ hc) hcb hwf_c
    simp only [floorChildren, childrenAnchors]
    by_cases hlt : edgeB < b
    · -- All anchors in `child` start with `full ++ [edgeB]` < `full ++ [b]`, so all ≤ q
      have hleft_le : ∀ e ∈ toAnchors (full ++ [edgeB]) child, lexLe e.1 (full ++ b :: rest') := by
        intro e he
        rcases toAnchors_has_prefix hchild he with ⟨suf, hsuf⟩
        rw [hsuf]
        have : full ++ [edgeB] ++ suf = full ++ edgeB :: suf := by simp
        rw [this]
        exact lexLe_of_lt (lexLt_append_of_byte_lt full hlt suf rest')
      simp only [hlt, ↓reduceIte]
      rw [ih hs_tl htl (rightmost (full ++ [edgeB]) child) ihChild_tl]
      rw [floorInList_append_of_all_le_left hleft_le]
      rw [rightmost_eq_getLast? hchild]
      cases floorInList (full ++ b :: rest') (childrenAnchors full tl) with
      | some r => rfl
      | none =>
        have hne := toAnchors_ne_nil hchild
        cases hgl : (toAnchors (full ++ [edgeB]) child).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
        | some r => rfl
    · simp only [hlt, ↓reduceIte]
      by_cases heq : edgeB == b
      · have hbe : edgeB = b := eq_of_beq heq
        subst hbe
        -- All anchors in `tl` have edgeByte > edgeB, so all > q
        have htl_gt : ∀ e ∈ childrenAnchors full tl, lexLt (full ++ edgeB :: rest') e.1 := by
          intro e he
          have hs_dummy : EdgesSorted ((edgeB, AnchorNode.leaf [] 0) :: tl) := by
            cases tl with
            | nil => trivial
            | cons x xs => exact hs
          rcases childrenAnchors_byte_gt hs_dummy htl he with ⟨b', suf, hlt', hsuf⟩
          rw [hsuf]
          exact lexLt_append_of_byte_lt full hlt' rest' suf
        simp only [heq, ↓reduceIte]
        rw [floorInList_append_of_all_gt_right htl_gt]
        have hrec := ihChild (edgeB, child) (List.mem_cons_self ..) rfl hchild
        rw [hrec]
      · have hgt : b < edgeB :=
          UInt8.lt_of_le_of_ne (UInt8.not_lt.mp hlt) (fun h => heq (beq_iff_eq.mpr h.symm))
        -- All anchors in `child` and `tl` have edgeByte ≥ edgeB > b, so all > q
        have hall_gt : ∀ e ∈ toAnchors (full ++ [edgeB]) child ++ childrenAnchors full tl,
            lexLt (full ++ b :: rest') e.1 := by
          intro e he
          simp only [List.mem_append] at he
          rcases he with h1 | h2
          · rcases toAnchors_has_prefix hchild h1 with ⟨suf, hsuf⟩
            rw [hsuf]
            have : full ++ [edgeB] ++ suf = full ++ edgeB :: suf := by simp
            rw [this]
            exact lexLt_append_of_byte_lt full hgt rest' suf
          · have hs_dummy : EdgesSorted ((edgeB, AnchorNode.leaf [] 0) :: tl) := by
              cases tl with
              | nil => trivial
              | cons x xs => exact hs
            rcases childrenAnchors_byte_gt hs_dummy htl h2 with ⟨b', suf, hlt', hsuf⟩
            rw [hsuf]
            exact lexLt_append_of_byte_lt full (UInt8.lt_trans hgt hlt') rest' suf
        rw [floorInList_all_gt hall_gt]
        simp [heq]

/-- **Main Anchor ART Theorem**: For any well-formed path-compressed Anchor ART and any query
    `q = acc ++ qRem`, zero-backtracking `floorAnchor` computes the exact floor entry in the
    sorted anchor list `toAnchors acc t`. -/
theorem floorAnchor_eq_floorInList {acc : ByteKey} {t : AnchorNode}
    (hwf : WF acc t) (qRem : ByteKey) :
    floorAnchor acc t qRem = floorInList (acc ++ qRem) (toAnchors acc t) := by
  cases t with
  | leaf a i =>
    simp [floorAnchor, toAnchors, floorInList]
  | inner pref endIdx cs =>
    rcases hwf with ⟨hs, hne, hcs⟩
    have hwf_inner : WF acc (.inner pref endIdx cs) := ⟨hs, hne, hcs⟩
    simp only [floorAnchor]
    cases hmp : matchPrefix pref qRem with
    | qLess =>
      -- Every anchor in inner starts with acc ++ pref, and qRem < pref
      have hall_gt : ∀ e ∈ toAnchors acc (.inner pref endIdx cs), lexLt (acc ++ qRem) e.1 := by
        intro e he
        simp only [toAnchors, List.mem_append] at he
        rcases he with hEnd | hChild
        · cases endIdx with
          | none => simp at hEnd
          | some i =>
            simp at hEnd; subst hEnd
            rw [lexLt_append_left]
            simpa using matchPrefix_qLess_lt (suf := []) hmp
        · rcases childrenAnchors_has_prefix hcs hChild with ⟨suf, hsuf⟩
          rw [hsuf, List.append_assoc, lexLt_append_left]
          exact matchPrefix_qLess_lt hmp
      rw [floorInList_all_gt hall_gt]
    | qGreater =>
      -- Every anchor in inner starts with acc ++ pref, and pref < qRem
      have hall_le : ∀ e ∈ toAnchors acc (.inner pref endIdx cs), lexLe e.1 (acc ++ qRem) := by
        intro e he
        simp only [toAnchors, List.mem_append] at he
        rcases he with hEnd | hChild
        · cases endIdx with
          | none => simp at hEnd
          | some i =>
            simp at hEnd; subst hEnd
            exact lexLe_of_lt (lexLt_append_left.mpr (by simpa using matchPrefix_qGreater_gt (suf := []) hmp))
        · rcases childrenAnchors_has_prefix hcs hChild with ⟨suf, hsuf⟩
          rw [hsuf, List.append_assoc]
          exact lexLe_of_lt (lexLt_append_left.mpr (matchPrefix_qGreater_gt hmp))
      rw [rightmost_eq_getLast? hwf_inner, floorInList_all_le hall_le]
    | matched rest =>
      have hq : qRem = pref ++ rest := matchPrefix_matched_eq hmp
      subst hq
      have hq_assoc : acc ++ (pref ++ rest) = (acc ++ pref) ++ rest := (List.append_assoc acc pref rest).symm
      rw [hq_assoc]
      cases rest with
      | nil =>
        simp only [List.append_nil, toAnchors]
        -- All children start with `acc ++ pref ++ [b]`, strictly > `acc ++ pref`
        have hch_gt : ∀ e ∈ childrenAnchors (acc ++ pref) cs, lexLt (acc ++ pref) e.1 := by
          intro e he
          have aux : ∀ (l : List (UInt8 × AnchorNode)), ChildrenWF (acc ++ pref) l →
              e ∈ childrenAnchors (acc ++ pref) l →
              ∃ (b : UInt8) (suf : ByteKey), e.1 = (acc ++ pref) ++ b :: suf := by
            intro l hl he'
            induction l with
            | nil => simp [childrenAnchors] at he'
            | cons hd tl ih =>
              rcases hd with ⟨b, c⟩
              rcases hl with ⟨hc, htl⟩
              simp only [childrenAnchors, List.mem_append] at he'
              rcases he' with h1 | h2
              · rcases toAnchors_has_prefix hc h1 with ⟨suf, hsuf⟩
                exact ⟨b, suf, by simpa [List.append_assoc] using hsuf⟩
              · exact ih htl h2
          rcases aux cs hcs he with ⟨b, suf, hsuf⟩
          rw [hsuf]
          exact lexLt_prefix_cons (acc ++ pref) b suf
        rw [floorInList_append_of_all_gt_right hch_gt]
        cases endIdx <;> simp [floorInList, lexLe_refl]
      | cons b rest' =>
        simp only [toAnchors]
        have hih : ∀ c ∈ cs, c.1 = b → WF ((acc ++ pref) ++ [b]) c.2 →
            floorAnchor ((acc ++ pref) ++ [b]) c.2 rest' =
              floorInList ((acc ++ pref) ++ b :: rest') (toAnchors ((acc ++ pref) ++ [b]) c.2) := by
          intro c hc hcb hwf_c
          have hsz : sizeOf c.2 < sizeOf (AnchorNode.inner pref endIdx cs) := by
            have h1 : sizeOf c.2 < sizeOf c := by
              rcases c with ⟨cb, cn⟩
              simp; omega
            have h2 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem hc
            simp [AnchorNode.inner.sizeOf_spec]; omega
          have hrec := floorAnchor_eq_floorInList hwf_c rest'
          simpa [List.append_assoc] using hrec
        rw [floorChildren_spec hs hcs b rest' (endIdx.map (fun i => (acc ++ pref, i))) hih]
        cases endIdx with
        | none =>
          simp only [Option.map_none, List.nil_append]
          cases floorInList ((acc ++ pref) ++ b :: rest') (childrenAnchors (acc ++ pref) cs) <;> rfl
        | some i =>
          simp only [Option.map_some, List.cons_append, List.nil_append, floorInList]
          have hle : lexLe (acc ++ pref) ((acc ++ pref) ++ b :: rest') :=
            lexLe_of_lt (lexLt_prefix_cons (acc ++ pref) b rest')
          simp only [hle, ↓reduceIte]
termination_by sizeOf t

/-- Root-level specialization (`acc = []`): zero-backtracking `floorAnchor` computes the exact
    floor anchor in `toAnchors [] t`. -/
theorem floorAnchor_root_spec {t : AnchorNode} (hwf : WF [] t) (q : ByteKey) :
    floorAnchor [] t q = floorInList q (toAnchors [] t) := by
  simpa using floorAnchor_eq_floorInList hwf q

end ArtWormhole

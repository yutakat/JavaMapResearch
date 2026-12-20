/-
  Roart.Tree
  ----------
  Formal model of On-Disk ROART (Range-query Optimized Adaptive Radix Tree):
  - `empty`: empty subtree.
  - `singleLeaf k v`: compact single-entry leaf stored in a slab page.
  - `leafArray entries`: unsorted bucket of up to 64 entries stored in a 4 KiB page.
  - `internal prefixBytes prefixLeaf children`: path-compressed ART internal node
    (`Node4/16/48/256`) with full compressed `prefixBytes`, optional exact-prefix leaf
    `prefixLeaf`, and distinct branch-byte children.

  Proves the **Main Lookup Equivalence Theorem** (`lookup_eq_flatten`):
  radix prefix descent + unsorted `LeafArray` lookup returns the exact same result as
  searching the flattened key-value list.
-/

namespace Roart

abbrev ByteKey := List UInt8

/-- Unsigned lexicographic comparison on byte keys. -/
def lexCmp : ByteKey → ByteKey → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if a < b then .lt
    else if b < a then .gt
    else lexCmp as bs

def lexLt (a b : ByteKey) : Prop := lexCmp a b = .lt
def lexLe (a b : ByteKey) : Prop := lexCmp a b ≠ .gt

/-- Linear lookup on an association list. -/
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

/-- Inductive model of a ROART node. -/
inductive Node (V : Type) where
  | empty
  | singleLeaf (k : ByteKey) (v : V)
  | leafArray (entries : List (ByteKey × V))
  | internal (prefixBytes : ByteKey) (prefixLeaf : Option V) (children : List (UInt8 × Node V))

mutual
/-- Flatten a ROART subtree rooted at `path` into its full `(key, value)` list. -/
def flatten {V : Type} (path : ByteKey) : Node V → List (ByteKey × V)
  | .empty => []
  | .singleLeaf k v => [(k, v)]
  | .leafArray entries => entries
  | .internal pfx pLeaf children =>
      let fullPfx := path ++ pfx
      let head := match pLeaf with
                  | none => []
                  | some v => [(fullPfx, v)]
      head ++ flattenChildren fullPfx children

def flattenChildren {V : Type} (fullPfx : ByteKey) : List (UInt8 × Node V) → List (ByteKey × V)
  | [] => []
  | (b, child) :: rest => flatten (fullPfx ++ [b]) child ++ flattenChildren fullPfx rest
end

/-- Look up child branch byte `b` in an internal node's child list. -/
def findChild {V : Type} (b : UInt8) : List (UInt8 × Node V) → Option (Node V)
  | [] => none
  | (k, child) :: rest => if k = b then some child else findChild b rest

/-- Check if `pfx` is a prefix of `rem`, returning the remaining suffix after `pfx`. -/
def stripPrefix : ByteKey → ByteKey → Option ByteKey
  | [], rem => some rem
  | _ :: _, [] => none
  | p :: ps, r :: rs => if p = r then stripPrefix ps rs else none

theorem stripPrefix_append (p s : ByteKey) : stripPrefix p (p ++ s) = some s := by
  induction p with
  | nil => rfl
  | cons x xs ih => simp [stripPrefix, ih]

theorem stripPrefix_some_iff (p rem suf : ByteKey) :
    stripPrefix p rem = some suf ↔ rem = p ++ suf := by
  induction p generalizing rem with
  | nil => simp [stripPrefix]
  | cons x xs ih =>
    cases rem with
    | nil => simp [stripPrefix]
    | cons y ys =>
      simp only [stripPrefix, List.cons_append]
      by_cases hxy : x = y
      · subst hxy
        simp [ih ys]
      · simp [hxy, Ne.symm hxy]

mutual
/-- ROART point lookup given full query `q` and remaining suffix `rem` (invariant: `q = path ++ rem`). -/
def lookupAt {V : Type} (q : ByteKey) : ByteKey → Node V → Option V
  | _, .empty => none
  | _, .singleLeaf k v => if k = q then some v else none
  | _, .leafArray entries => lookupList q entries
  | rem, .internal pfx pLeaf children =>
      match stripPrefix pfx rem with
      | none => none
      | some [] => pLeaf
      | some (b :: rest) => lookupChild q b rest children

def lookupChild {V : Type} (q : ByteKey) (b : UInt8) (rest : ByteKey) : List (UInt8 × Node V) → Option V
  | [] => none
  | (k, ch) :: tl => if k = b then lookupAt q rest ch else lookupChild q b rest tl
end

theorem lookupChild_eq_findChild {V : Type} (q : ByteKey) (b : UInt8) (rest : ByteKey)
    (cs : List (UInt8 × Node V)) :
    lookupChild q b rest cs =
      match findChild b cs with
      | none => none
      | some child => lookupAt q rest child := by
  induction cs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, ch⟩
    simp only [lookupChild, findChild]
    by_cases h : k = b
    · simp [h]
    · simp [h, ih]

/-- Top-level ROART point lookup. -/
def lookup {V : Type} (t : Node V) (q : ByteKey) : Option V :=
  lookupAt q q t

mutual
/-- Well-formedness of a ROART subtree rooted at path prefix `path`:
    every stored key starts with `path`, and every internal node has distinct branch bytes. -/
def WF {V : Type} (path : ByteKey) : Node V → Prop
  | .empty => True
  | .singleLeaf k _ => ∃ suf, k = path ++ suf
  | .leafArray entries =>
      (entries.map Prod.fst).Nodup ∧ ∀ e ∈ entries, ∃ suf, e.1 = path ++ suf
  | .internal pfx _ children =>
      (children.map Prod.fst).Nodup ∧ WFChildren (path ++ pfx) children

def WFChildren {V : Type} (fullPfx : ByteKey) : List (UInt8 × Node V) → Prop
  | [] => True
  | (b, child) :: rest => WF (fullPfx ++ [b]) child ∧ WFChildren fullPfx rest
end

mutual
/-- Every key in `flatten path t` starts with `path`. -/
theorem flatten_has_prefix {V : Type} (path : ByteKey) (t : Node V) :
    WF path t → ∀ e ∈ flatten path t, ∃ suf, e.1 = path ++ suf := by
  cases t with
  | empty => intro _ _ he; cases he
  | singleLeaf k v =>
    intro hwf e he
    rcases List.mem_singleton.mp he with rfl
    exact hwf
  | leafArray entries =>
    intro hwf e he
    exact hwf.2 e he
  | internal pfx pLeaf children =>
    intro hwf e he
    rcases hwf with ⟨_, hcs⟩
    simp only [flatten, List.mem_append] at he
    rcases he with hhead | htail
    · cases pLeaf with
      | none => cases hhead
      | some v =>
        rcases List.mem_singleton.mp hhead with rfl
        exact ⟨pfx, rfl⟩
    · rcases flattenChildren_has_prefix (path ++ pfx) children hcs e htail with ⟨b, suf, hs⟩
      exact ⟨pfx ++ b :: suf, by simpa [List.append_assoc] using hs⟩

theorem flattenChildren_has_prefix {V : Type} (fullPfx : ByteKey) (cs : List (UInt8 × Node V)) :
    WFChildren fullPfx cs → ∀ e ∈ flattenChildren fullPfx cs, ∃ b suf, e.1 = fullPfx ++ b :: suf := by
  cases cs with
  | nil => intro _ _ he; cases he
  | cons hd tl =>
    rcases hd with ⟨b, child⟩
    intro hwf e he
    rcases hwf with ⟨hch, htl⟩
    simp only [flattenChildren, List.mem_append] at he
    rcases he with h1 | h2
    · rcases flatten_has_prefix (fullPfx ++ [b]) child hch e h1 with ⟨suf, hs⟩
      exact ⟨b, suf, by simpa [List.append_assoc] using hs⟩
    · exact flattenChildren_has_prefix fullPfx tl htl e h2
end

private theorem list_append_cancel_left_byte {p : ByteKey} {b1 b2 : UInt8} {s1 s2 : ByteKey}
    (h : p ++ b1 :: s1 = p ++ b2 :: s2) : b1 = b2 ∧ s1 = s2 := by
  have h1 := List.append_cancel_left h
  injection h1 with hhd htl
  exact ⟨hhd, htl⟩

private theorem findChild_none_mem {V : Type} {b : UInt8} {cs : List (UInt8 × Node V)}
    (h : findChild b cs = none) : ∀ p ∈ cs, p.1 ≠ b := by
  induction cs with
  | nil => intro _ hp; cases hp
  | cons hd tl ih =>
    rcases hd with ⟨k, ch⟩
    simp only [findChild] at h
    by_cases hk : k = b
    · simp [hk] at h
    · simp only [hk, ↓reduceIte] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact hk
      · exact ih h p hmem

private theorem lookupList_flattenChildren_of_no_byte {V : Type}
    {fullPfx q : ByteKey} {b : UInt8} {rest : ByteKey} {cs : List (UInt8 × Node V)}
    (hq : q = fullPfx ++ b :: rest)
    (hwf : WFChildren fullPfx cs)
    (hno : ∀ p ∈ cs, p.1 ≠ b) :
    lookupList q (flattenChildren fullPfx cs) = none := by
  induction cs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, ch⟩
    rcases hwf with ⟨hch, htl⟩
    have hkb : k ≠ b := hno (k, ch) (List.mem_cons_self ..)
    simp only [flattenChildren]
    rw [lookupList_append]
    have hleft : lookupList q (flatten (fullPfx ++ [k]) ch) = none := by
      apply lookupList_none_of_not_mem
      intro e he heq
      rcases flatten_has_prefix (fullPfx ++ [k]) ch hch e he with ⟨suf, hs⟩
      rw [heq, hq] at hs
      have h' : fullPfx ++ b :: rest = fullPfx ++ k :: suf := by
        simpa [List.append_assoc] using hs
      exact hkb (list_append_cancel_left_byte h').1.symm
    rw [hleft]
    exact ih htl (fun p hp => hno p (List.mem_cons_of_mem _ hp))

mutual
/-- **Main ROART Lookup Equivalence Theorem**: Descending any well-formed ROART subtree
    via prefix stripping and branch-byte routing equals searching `flatten path t`. -/
theorem lookupAt_eq_flatten {V : Type} (path rem : ByteKey) (t : Node V) :
    WF path t → lookupAt (path ++ rem) rem t = lookupList (path ++ rem) (flatten path t) := by
  cases t with
  | empty => intro _; simp [lookupAt, flatten, lookupList]
  | singleLeaf k v =>
    intro _
    simp [lookupAt, flatten, lookupList]
  | leafArray entries =>
    intro _
    simp [lookupAt, flatten]
  | internal pfx pLeaf children =>
    intro hwf
    rcases hwf with ⟨hnd, hcs⟩
    simp only [lookupAt, flatten]
    cases hstrip : stripPrefix pfx rem with
    | none =>
      rw [lookupList_append]
      have hhead : lookupList (path ++ rem)
          (match pLeaf with | none => [] | some v => [(path ++ pfx, v)]) = none := by
        cases pLeaf with
        | none => rfl
        | some v =>
          simp only [lookupList]
          have hne : path ++ pfx ≠ path ++ rem := by
            intro heq
            have hrem : pfx = rem := List.append_cancel_left heq
            rw [← hrem] at hstrip
            have hok := stripPrefix_append pfx []
            rw [List.append_nil] at hok
            rw [hok] at hstrip
            cases hstrip
          simp [hne]
      have htail : lookupList (path ++ rem) (flattenChildren (path ++ pfx) children) = none := by
        apply lookupList_none_of_not_mem
        intro e he heq
        rcases flattenChildren_has_prefix (path ++ pfx) children hcs e he with ⟨b, suf, hs⟩
        rw [heq] at hs
        have hrem : rem = pfx ++ b :: suf := by
          rw [List.append_assoc] at hs
          exact List.append_cancel_left hs
        rw [hrem, stripPrefix_append] at hstrip
        cases hstrip
      rw [hhead, htail]
    | some suf =>
      have hrem : rem = pfx ++ suf := (stripPrefix_some_iff pfx rem suf).mp hstrip
      cases suf with
      | nil =>
        rw [hrem, List.append_nil]
        rw [lookupList_append]
        have htail : lookupList (path ++ pfx) (flattenChildren (path ++ pfx) children) = none := by
          apply lookupList_none_of_not_mem
          intro e he heq
          rcases flattenChildren_has_prefix (path ++ pfx) children hcs e he with ⟨b, s, hs⟩
          rw [heq] at hs
          have hnil : [] = b :: s := by simp at hs
          cases hnil
        rw [htail]
        cases pLeaf with
        | none => rfl
        | some v => simp [lookupList]
      | cons b rest =>
        rw [lookupList_append]
        have hhead : lookupList (path ++ rem)
            (match pLeaf with | none => [] | some v => [(path ++ pfx, v)]) = none := by
          cases pLeaf with
          | none => rfl
          | some v =>
            simp only [lookupList]
            have hne : path ++ pfx ≠ path ++ rem := by
              intro heq
              have := List.append_cancel_left heq
              rw [hrem] at this
              have hnil : [] = b :: rest := by simp at this
              cases hnil
            simp [hne]
        rw [hhead]
        have hq : path ++ rem = (path ++ pfx) ++ b :: rest := by
          rw [hrem, List.append_assoc]
        exact lookupChildren_eq_flatten (path ++ pfx) b rest children hnd hcs hq

theorem lookupChildren_eq_flatten {V : Type}
    (fullPfx : ByteKey) (b : UInt8) (rest : ByteKey) (cs : List (UInt8 × Node V))
    (hnd : (cs.map Prod.fst).Nodup) (hwf : WFChildren fullPfx cs)
    {q : ByteKey} (hq : q = fullPfx ++ b :: rest) :
    lookupChild q b rest cs =
    lookupList q (flattenChildren fullPfx cs) := by
  cases cs with
  | nil => simp [lookupChild, flattenChildren, lookupList]
  | cons hd tl =>
    rcases hd with ⟨k, ch⟩
    rcases List.nodup_cons.mp hnd with ⟨hkNotTl, htlNd⟩
    rcases hwf with ⟨hch, htl⟩
    simp only [lookupChild, flattenChildren]
    rw [lookupList_append]
    by_cases hkb : k = b
    · subst hkb
      simp only [↓reduceIte]
      have hq' : q = (fullPfx ++ [k]) ++ rest := by simpa [List.append_assoc] using hq
      have hchEq := lookupAt_eq_flatten (fullPfx ++ [k]) rest ch hch
      rw [← hq'] at hchEq
      rw [hchEq]
      have htlNone : lookupList q (flattenChildren fullPfx tl) = none := by
        apply lookupList_flattenChildren_of_no_byte hq htl
        intro p hp heq
        exact hkNotTl (List.mem_map.mpr ⟨p, hp, heq⟩)
      rw [htlNone]
      cases lookupList q (flatten (fullPfx ++ [k]) ch) <;> rfl
    · simp only [hkb, ↓reduceIte]
      have hchNone : lookupList q (flatten (fullPfx ++ [k]) ch) = none := by
        apply lookupList_none_of_not_mem
        intro e he heq
        rcases flatten_has_prefix (fullPfx ++ [k]) ch hch e he with ⟨suf, hs⟩
        rw [heq, hq] at hs
        have h' : fullPfx ++ b :: rest = fullPfx ++ k :: suf := by
          simpa [List.append_assoc] using hs
        exact hkb (list_append_cancel_left_byte h').1.symm
      rw [hchNone]
      exact lookupChildren_eq_flatten fullPfx b rest tl htlNd htl hq
end

/-- Top-level lookup equivalence for a well-formed root ROART tree (`WF [] root`). -/
theorem lookup_eq_flatten {V : Type} {root : Node V} (hwf : WF [] root) (q : ByteKey) :
    lookup root q = lookupList q (flatten [] root) :=
  lookupAt_eq_flatten [] q root hwf

end Roart

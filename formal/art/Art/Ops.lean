/-
  Art/Ops.lean

  Core Adaptive Radix Tree (ART, Leis et al. ICDE 2013) operations and soundness proofs:
  - Hybrid / Optimistic Path Compression (`art_optimisticLookup_eq_exact`)
  - Subtree Prefix Agreement (`art_subtree_shares_prefix`)
  - Lazy Expansion + Prefix-Splitting Insert (`art_insert_preserves_wf`, `art_lookup_insert_self/other`)
  - Path-Collapsing Delete (`art_delete_preserves_wf`, `art_lookup_delete_self/other`)
  - Zero `sorry`s, standard Lean 4 axioms only.
-/

import Art.Key
import Art.Node

namespace Art

/-- Canonical ART node: either a `leaf (k, v)` or a path-compressed `inner` node
    holding `pfx` and a strictly-sorted list of `(edgeByte, child)` pairs (≥ 2 children). -/
inductive ArtTree (K V : Type) where
  | leaf (k : K) (v : V) : ArtTree K V
  | inner (pfx : KeyBytes) (children : List (Nat × ArtTree K V)) : ArtTree K V

private theorem sizeOf_lt_of_mem_children {K V : Type} (pfx : KeyBytes)
    {children : List (Nat × ArtTree K V)} {b : Nat} {c : ArtTree K V}
    (hmem : (b, c) ∈ children) :
    sizeOf c < 1 + sizeOf pfx + sizeOf children := by
  have h1 : sizeOf (b, c) < sizeOf children := List.sizeOf_lt_of_mem hmem
  have h2 : sizeOf c < sizeOf (b, c) := by simp; omega
  omega

/-- Returns some leaf `(k, v)` from a non-empty subtree (used by hybrid path compression when `pfx.length > 8`). -/
def anyLeaf : ArtTree K V → Option (K × V)
  | .leaf k v => some (k, v)
  | .inner _ [] => none
  | .inner _ ((_, c) :: _) => anyLeaf c

/-- Exact lookup: checks ALL `pfx.length` bytes at every inner node. -/
def artLookupExact [DecidableEq K] (enc : K → KeyBytes) (depth : Nat) :
    ArtTree K V → K → Option V
  | .leaf lk lv, k => if lk == k then some lv else none
  | .inner pfx children, k =>
    if prefixMatches (enc k) pfx depth then
      let nextDepth := depth + pfx.length
      match hcl : childLookup children (byteAt (enc k) nextDepth) with
      | some c =>
        have _ := sizeOf_lt_of_mem_children pfx (childLookup_mem hcl)
        artLookupExact enc (nextDepth + 1) c k
      | none => none
    else none
termination_by t => sizeOf t

@[simp] theorem artLookupExact_leaf [DecidableEq K] (enc : K → KeyBytes) (depth : Nat)
    (lk : K) (lv : V) (k : K) :
    artLookupExact enc depth (.leaf lk lv) k = if lk == k then some lv else none := by
  rw [artLookupExact.eq_1]

@[simp] theorem artLookupExact_inner [DecidableEq K] (enc : K → KeyBytes) (depth : Nat)
    (pfx : KeyBytes) (children : List (Nat × ArtTree K V)) (k : K) :
    artLookupExact enc depth (.inner pfx children) k =
      if prefixMatches (enc k) pfx depth then
        match childLookup children (byteAt (enc k) (depth + pfx.length)) with
        | some c => artLookupExact enc (depth + pfx.length + 1) c k
        | none => none
      else none := by
  rw [artLookupExact.eq_2]
  split
  · dsimp only
    split <;> (split <;> simp_all)
  · rfl

/-- **Hybrid / Optimistic Lookup (ICDE 2013 §III.C)**:
    Checks ONLY `prefix8` (`min 8 pfx.length` bytes), optimistically skips all `pfx.length`
    bytes, and verifies `lk == k` once at the leaf! -/
def artLookupOptimistic [DecidableEq K] (enc : K → KeyBytes) (depth : Nat) :
    ArtTree K V → K → Option V
  | .leaf lk lv, k => if lk == k then some lv else none
  | .inner pfx children, k =>
    if prefix8Matches (enc k) pfx depth then
      let nextDepth := depth + pfx.length
      match hcl : childLookup children (byteAt (enc k) nextDepth) with
      | some c =>
        have _ := sizeOf_lt_of_mem_children pfx (childLookup_mem hcl)
        artLookupOptimistic enc (nextDepth + 1) c k
      | none => none
    else none
termination_by t => sizeOf t

@[simp] theorem artLookupOptimistic_leaf [DecidableEq K] (enc : K → KeyBytes) (depth : Nat)
    (lk : K) (lv : V) (k : K) :
    artLookupOptimistic enc depth (.leaf lk lv) k = if lk == k then some lv else none := by
  rw [artLookupOptimistic.eq_1]

@[simp] theorem artLookupOptimistic_inner [DecidableEq K] (enc : K → KeyBytes) (depth : Nat)
    (pfx : KeyBytes) (children : List (Nat × ArtTree K V)) (k : K) :
    artLookupOptimistic enc depth (.inner pfx children) k =
      if prefix8Matches (enc k) pfx depth then
        match childLookup children (byteAt (enc k) (depth + pfx.length)) with
        | some c => artLookupOptimistic enc (depth + pfx.length + 1) c k
        | none => none
      else none := by
  rw [artLookupOptimistic.eq_2]
  split
  · dsimp only
    split <;> (split <;> simp_all)
  · rfl

/-- Well-formedness invariant for an `ArtTree` rooted at byte offset `depth` with
    all leaves sharing the ancestor path `anc` on `[0, depth)`. -/
def ArtWF (enc : K → KeyBytes) (depth : Nat) (anc : Nat → Nat) : ArtTree K V → Prop
  | .leaf lk _ =>
    ValidBytes (enc lk) ∧ (∀ i, i < depth → byteAt (enc lk) i = anc i)
  | .inner pfx children =>
    ValidBytes pfx ∧
    2 ≤ children.length ∧
    StrictlySortedBytes children ∧
    ∀ b c, (hmem : (b, c) ∈ children) →
      have _ := sizeOf_lt_of_mem_children pfx hmem
      ArtWF enc (depth + pfx.length + 1)
        (fun i =>
          if i < depth then anc i
          else if i < depth + pfx.length then (pfx[i - depth]?).getD 0
          else b)
        c
termination_by t => sizeOf t

@[simp] theorem ArtWF_leaf (enc : K → KeyBytes) (depth : Nat) (anc : Nat → Nat)
    (lk : K) (lv : V) :
    ArtWF enc depth anc (.leaf lk lv) ↔
      ValidBytes (enc lk) ∧ (∀ i, i < depth → byteAt (enc lk) i = anc i) := by
  rw [ArtWF.eq_1]

@[simp] theorem ArtWF_inner (enc : K → KeyBytes) (depth : Nat) (anc : Nat → Nat)
    (pfx : KeyBytes) (children : List (Nat × ArtTree K V)) :
    ArtWF enc depth anc (.inner pfx children) ↔
      ValidBytes pfx ∧
      2 ≤ children.length ∧
      StrictlySortedBytes children ∧
      ∀ b c, (b, c) ∈ children →
        ArtWF enc (depth + pfx.length + 1)
          (fun i =>
            if i < depth then anc i
            else if i < depth + pfx.length then (pfx[i - depth]?).getD 0
            else b)
          c := by
  rw [ArtWF.eq_2]

/-- Helper: `ArtWF` is invariant under replacing `anc` with any function agreeing on `[0, depth)`. -/
theorem artWF_anc_congr {enc : K → KeyBytes} {depth : Nat} {anc1 anc2 : Nat → Nat}
    {t : ArtTree K V} (hwf : ArtWF enc depth anc1 t)
    (heq : ∀ i, i < depth → anc1 i = anc2 i) :
    ArtWF enc depth anc2 t := by
  match t with
  | .leaf lk lv =>
    rw [ArtWF_leaf] at hwf ⊢
    rcases hwf with ⟨hv, hpre⟩
    refine ⟨hv, fun i hi => ?_⟩
    rw [hpre i hi, heq i hi]
  | .inner pfx children =>
    rw [ArtWF_inner] at hwf ⊢
    rcases hwf with ⟨hvp, hlen, hsort, hch⟩
    refine ⟨hvp, hlen, hsort, fun b c hmem => ?_⟩
    have _ := sizeOf_lt_of_mem_children pfx hmem
    refine artWF_anc_congr (hch b c hmem) ?_
    intro i hi
    by_cases h1 : i < depth
    · simp [h1, heq i h1]
    · simp [h1]
termination_by sizeOf t

/-- **Subtree Ancestor Agreement**: every leaf returned by `anyLeaf` agrees with `anc` on `[0, depth)`. -/
theorem anyLeaf_some_and_agrees {enc : K → KeyBytes} {depth : Nat} {anc : Nat → Nat}
    {t : ArtTree K V} (hwf : ArtWF enc depth anc t) :
    ∃ lk lv, anyLeaf t = some (lk, lv) ∧
      ValidBytes (enc lk) ∧ (∀ i, i < depth → byteAt (enc lk) i = anc i) := by
  match t with
  | .leaf lk lv =>
    rw [ArtWF_leaf] at hwf
    rcases hwf with ⟨hv, hpre⟩
    exact ⟨lk, lv, rfl, hv, hpre⟩
  | .inner pfx children =>
    rw [ArtWF_inner] at hwf
    rcases hwf with ⟨_, hlen, _, hch⟩
    cases children with
    | nil => simp at hlen
    | cons hd rest =>
      rcases hd with ⟨b0, c0⟩
      have hwf0 := hch b0 c0 (List.mem_cons_self ..)
      obtain ⟨lk, lv, hal, hvl, hpre⟩ := anyLeaf_some_and_agrees hwf0
      refine ⟨lk, lv, hal, hvl, fun i hi => ?_⟩
      have h1 := hpre i (by omega)
      simp only [hi, ↓reduceIte] at h1
      exact h1

/-- **Subtree Prefix Agreement Theorem (`art_subtree_shares_prefix`)**:
    For an `ArtWF` inner node `inner pfx children` at `depth`, ANY leaf returned by `anyLeaf`
    shares the EXACT full compressed prefix `pfx` on `[depth, depth + pfx.length)`! -/
theorem art_subtree_shares_prefix {enc : K → KeyBytes} {depth : Nat} {anc : Nat → Nat}
    {pfx : KeyBytes} {children : List (Nat × ArtTree K V)}
    (hwf : ArtWF enc depth anc (.inner pfx children)) :
    ∃ lk lv, anyLeaf (.inner pfx children) = some (lk, lv) ∧
      ∀ i (hi : i < pfx.length), byteAt (enc lk) (depth + i) = pfx[i] := by
  rw [ArtWF_inner] at hwf
  rcases hwf with ⟨_, hlen, _, hch⟩
  cases children with
  | nil => simp at hlen
  | cons hd rest =>
    rcases hd with ⟨b0, c0⟩
    have hwf0 := hch b0 c0 (List.mem_cons_self ..)
    obtain ⟨lk, lv, hal, _, hpre⟩ := anyLeaf_some_and_agrees hwf0
    refine ⟨lk, lv, hal, fun i hi => ?_⟩
    have h1 := hpre (depth + i) (by omega)
    have hnotlt : ¬(depth + i < depth) := by omega
    have hlt2 : depth + i < depth + pfx.length := by omega
    simp only [hnotlt, hlt2, ↓reduceIte, Nat.add_sub_cancel_left] at h1
    rw [List.getElem?_eq_getElem hi] at h1
    exact h1

/-- Helper: if `artLookupOptimistic` returns `some v`, then `k` agrees with `anc` on `[0, depth)`. -/
private theorem optimistic_some_agrees [DecidableEq K] {enc : K → KeyBytes}
    {depth : Nat} {anc : Nat → Nat} {t : ArtTree K V} (hwf : ArtWF enc depth anc t)
    {k : K} {v : V} (hopt : artLookupOptimistic enc depth t k = some v) :
    ∀ i, i < depth → byteAt (enc k) i = anc i := by
  match t with
  | .leaf lk lv =>
    rw [ArtWF_leaf] at hwf
    rw [artLookupOptimistic_leaf] at hopt
    by_cases heq : lk = k
    · subst heq
      exact hwf.2
    · have hbe : (lk == k) = false := beq_false_of_ne heq
      simp [hbe] at hopt
  | .inner pfx children =>
    rw [ArtWF_inner] at hwf
    rw [artLookupOptimistic_inner] at hopt
    rcases hwf with ⟨_, _, _, hch⟩
    split at hopt
    · cases hcl : childLookup children (byteAt (enc k) (depth + pfx.length)) with
      | none => rw [hcl] at hopt; cases hopt
      | some c =>
        rw [hcl] at hopt
        have hmem := childLookup_mem hcl
        have _ := sizeOf_lt_of_mem_children pfx hmem
        have hwfc := hch _ c hmem
        have hag := optimistic_some_agrees hwfc hopt
        intro i hi
        have h1 := hag i (by omega)
        simp only [hi, ↓reduceIte] at h1
        exact h1
    · cases hopt
termination_by sizeOf t

/-- **Hybrid / Optimistic Path Compression Soundness (`art_optimisticLookup_eq_exact`)**:
    Checking only the inline 8-byte `prefix8` at each inner node, skipping `pfx.length`,
    and comparing full keys once at the leaf produces the EXACT same result as checking
    every compressed prefix byte at every level! -/
theorem art_optimisticLookup_eq_exact [DecidableEq K] {enc : K → KeyBytes}
    {depth : Nat} {anc : Nat → Nat} {t : ArtTree K V} (hwf : ArtWF enc depth anc t) (k : K) :
    artLookupOptimistic enc depth t k = artLookupExact enc depth t k := by
  match t with
  | .leaf lk lv => simp
  | .inner pfx children =>
    rw [ArtWF_inner] at hwf
    rw [artLookupOptimistic_inner, artLookupExact_inner]
    rcases hwf with ⟨_, _, _, hch⟩
    by_cases hm : prefixMatches (enc k) pfx depth = true
    · have hm8 : prefix8Matches (enc k) pfx depth = true := prefix8Matches_of_prefixMatches hm
      simp only [hm, hm8, ↓reduceIte]
      cases hcl : childLookup children (byteAt (enc k) (depth + pfx.length)) with
      | none => rfl
      | some c =>
        have _ := sizeOf_lt_of_mem_children pfx (childLookup_mem hcl)
        exact art_optimisticLookup_eq_exact (hch _ c (childLookup_mem hcl)) k
    · have hmf : prefixMatches (enc k) pfx depth = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      by_cases hm8 : prefix8Matches (enc k) pfx depth = true
      · simp only [hm8, ↓reduceIte]
        cases hcl : childLookup children (byteAt (enc k) (depth + pfx.length)) with
        | none => rfl
        | some c =>
          -- Cannot return `some v`, because any `some v` implies `k` agrees with ALL `pfx` bytes!
          cases hopt : artLookupOptimistic enc (depth + pfx.length + 1) c k with
          | none => exact hopt
          | some v =>
            exfalso
            have hwfc := hch _ c (childLookup_mem hcl)
            have hag := optimistic_some_agrees hwfc hopt
            apply hm
            rw [prefixMatches_iff]
            intro i hi
            have h1 := hag (depth + i) (by omega)
            have hnotlt : ¬(depth + i < depth) := by omega
            have hlt2 : depth + i < depth + pfx.length := by omega
            simp only [hnotlt, hlt2, ↓reduceIte, Nat.add_sub_cancel_left] at h1
            rw [List.getElem?_eq_getElem hi] at h1
            exact h1
      · have hm8f : prefix8Matches (enc k) pfx depth = false := Bool.eq_false_iff.mpr hm8
        simp only [hm8f, Bool.false_eq_true, ↓reduceIte]
termination_by sizeOf t

/-! ### 2. Insert (Lazy Expansion + Prefix Splitting) & Soundness -/

/-- Finds the first mismatch offset `i < pfx.length` between `kb` at `depth + i` and `pfx[i]`. -/
def firstPrefixMismatchGo (kb pfx : KeyBytes) (depth i : Nat) : Option Nat :=
  if hi : i < pfx.length then
    if byteAt kb (depth + i) == pfx[i] then
      firstPrefixMismatchGo kb pfx depth (i + 1)
    else
      some i
  else none
termination_by pfx.length - i

def firstPrefixMismatch (kb pfx : KeyBytes) (depth : Nat) : Option Nat :=
  firstPrefixMismatchGo kb pfx depth 0

theorem firstPrefixMismatchGo_some_spec {kb pfx : KeyBytes} {depth i m : Nat}
    (hf : firstPrefixMismatchGo kb pfx depth i = some m) :
    i ≤ m ∧ ∃ hm : m < pfx.length,
      (∀ j (hj : j < pfx.length), i ≤ j → j < m → byteAt kb (depth + j) = pfx[j]) ∧
      byteAt kb (depth + m) ≠ pfx[m] := by
  unfold firstPrefixMismatchGo at hf
  split at hf
  · rename_i hi
    by_cases heq : byteAt kb (depth + i) = pfx[i]
    · have hbe : (byteAt kb (depth + i) == pfx[i]) = true := beq_iff_eq.mpr heq
      simp only [hbe, ↓reduceIte] at hf
      obtain ⟨hle, hm, hall, hne⟩ := firstPrefixMismatchGo_some_spec hf
      refine ⟨by omega, hm, ?_, hne⟩
      intro j hj h1 h2
      by_cases hji : j = i
      · subst hji; exact heq
      · exact hall j hj (by omega) h2
    · have hbe : (byteAt kb (depth + i) == pfx[i]) = false := beq_false_of_ne heq
      simp only [hbe, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hf
      subst hf
      exact ⟨Nat.le_refl _, hi, fun _ _ h1 h2 => absurd h1 (by omega), heq⟩
  · cases hf
termination_by pfx.length - i

theorem firstPrefixMismatchGo_none_spec {kb pfx : KeyBytes} {depth i : Nat}
    (hf : firstPrefixMismatchGo kb pfx depth i = none) :
    ∀ j (hj : j < pfx.length), i ≤ j → byteAt kb (depth + j) = pfx[j] := by
  intro j hj hle
  unfold firstPrefixMismatchGo at hf
  have hi : i < pfx.length := by omega
  simp only [hi, ↓reduceDIte] at hf
  by_cases heq : byteAt kb (depth + i) = pfx[i]
  · have hbe : (byteAt kb (depth + i) == pfx[i]) = true := beq_iff_eq.mpr heq
    simp only [hbe, ↓reduceIte] at hf
    by_cases hji : j = i
    · subst hji; exact heq
    · exact firstPrefixMismatchGo_none_spec hf j hj (by omega)
  · have hbe : (byteAt kb (depth + i) == pfx[i]) = false := beq_false_of_ne heq
    simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hf
    cases hf
termination_by pfx.length - i

/-- Builds a 2-child sorted `Node4` from two distinct edge bytes. -/
def makePair (b1 : Nat) (c1 : ArtTree K V) (b2 : Nat) (c2 : ArtTree K V) : List (Nat × ArtTree K V) :=
  if b1 < b2 then [(b1, c1), (b2, c2)] else [(b2, c2), (b1, c1)]

theorem makePair_sorted {b1 b2 : Nat} (hb1 : b1 < 256) (hb2 : b2 < 256) (hne : b1 ≠ b2)
    (c1 c2 : ArtTree K V) :
    StrictlySortedBytes (makePair b1 c1 b2 c2) := by
  unfold makePair
  by_cases hlt : b1 < b2
  · simp [hlt, StrictlySortedBytes, hb1, hb2]
  · have hgt : b2 < b1 := by omega
    simp [hlt, StrictlySortedBytes, hb1, hb2, hgt]

theorem makePair_length (b1 : Nat) (c1 : ArtTree K V) (b2 : Nat) (c2 : ArtTree K V) :
    (makePair b1 c1 b2 c2).length = 2 := by
  unfold makePair; split <;> rfl

theorem childLookup_makePair_left {b1 b2 : Nat} (hne : b1 ≠ b2) (c1 c2 : ArtTree K V) :
    childLookup (makePair b1 c1 b2 c2) b1 = some c1 := by
  unfold makePair
  by_cases hlt : b1 < b2
  · simp [hlt, childLookup]
  · have hbe : (b2 == b1) = false := beq_false_of_ne (Ne.symm hne)
    simp [hlt, childLookup, hbe]

theorem childLookup_makePair_right {b1 b2 : Nat} (hne : b1 ≠ b2) (c1 c2 : ArtTree K V) :
    childLookup (makePair b1 c1 b2 c2) b2 = some c2 := by
  unfold makePair
  by_cases hlt : b1 < b2
  · have hbe : (b1 == b2) = false := beq_false_of_ne hne
    simp [hlt, childLookup, hbe]
  · simp [hlt, childLookup]

theorem childLookup_makePair_other {b1 b2 b : Nat} (h1 : b ≠ b1) (h2 : b ≠ b2)
    (c1 c2 : ArtTree K V) :
    childLookup (makePair b1 c1 b2 c2) b = none := by
  unfold makePair
  have hbe1 : (b1 == b) = false := beq_false_of_ne (Ne.symm h1)
  have hbe2 : (b2 == b) = false := beq_false_of_ne (Ne.symm h2)
  split <;> simp [childLookup, hbe1, hbe2]

/-- ART insert into a non-empty subtree at byte offset `depth`. -/
def artInsert [DecidableEq K] (enc : K → KeyBytes) (depth : Nat) :
    ArtTree K V → K → V → ArtTree K V
  | .leaf lk lv, k, v =>
    if lk == k then .leaf k v
    else
      match firstDiffByte (enc lk) (enc k) depth with
      | some d =>
        let pfx := sliceBytes (enc lk) depth (d - depth)
        let bOld := byteAt (enc lk) d
        let bNew := byteAt (enc k) d
        .inner pfx (makePair bOld (.leaf lk lv) bNew (.leaf k v))
      | none => .leaf k v
  | .inner pfx children, k, v =>
    match firstPrefixMismatch (enc k) pfx depth with
    | some m =>
      -- Path-compression prefix split at offset `m < pfx.length`!
      let shared := pfx.take m
      let bOld := (pfx[m]?).getD 0
      let remOld := pfx.drop (m + 1)
      let bNew := byteAt (enc k) (depth + m)
      .inner shared (makePair bOld (.inner remOld children) bNew (.leaf k v))
    | none =>
      let nextDepth := depth + pfx.length
      let b := byteAt (enc k) nextDepth
      match hcl : childLookup children b with
      | some c =>
        have _ := sizeOf_lt_of_mem_children pfx (childLookup_mem hcl)
        let c' := artInsert enc (nextDepth + 1) c k v
        .inner pfx (childInsert children b c')
      | none =>
        .inner pfx (childInsert children b (.leaf k v))
termination_by t => sizeOf t

@[simp] theorem artInsert_leaf [DecidableEq K] (enc : K → KeyBytes) (depth : Nat)
    (lk : K) (lv : V) (k : K) (v : V) :
    artInsert enc depth (.leaf lk lv) k v =
      if lk == k then .leaf k v
      else
        match firstDiffByte (enc lk) (enc k) depth with
        | some d =>
          let pfx := sliceBytes (enc lk) depth (d - depth)
          let bOld := byteAt (enc lk) d
          let bNew := byteAt (enc k) d
          .inner pfx (makePair bOld (.leaf lk lv) bNew (.leaf k v))
        | none => .leaf k v := by
  rw [artInsert.eq_1]

@[simp] theorem artInsert_inner [DecidableEq K] (enc : K → KeyBytes) (depth : Nat)
    (pfx : KeyBytes) (children : List (Nat × ArtTree K V)) (k : K) (v : V) :
    artInsert enc depth (.inner pfx children) k v =
      match firstPrefixMismatch (enc k) pfx depth with
      | some m =>
        let shared := pfx.take m
        let bOld := (pfx[m]?).getD 0
        let remOld := pfx.drop (m + 1)
        let bNew := byteAt (enc k) (depth + m)
        .inner shared (makePair bOld (.inner remOld children) bNew (.leaf k v))
      | none =>
        let nextDepth := depth + pfx.length
        let b := byteAt (enc k) nextDepth
        match childLookup children b with
        | some c =>
          let c' := artInsert enc (nextDepth + 1) c k v
          .inner pfx (childInsert children b c')
        | none =>
          .inner pfx (childInsert children b (.leaf k v)) := by
  rw [artInsert.eq_2]
  split
  · rfl
  · dsimp only
    split <;> (split <;> simp_all)

/-- Helper: if `k` disagrees with `anc` at some `i < depth`, then `artLookupExact enc depth t k = none`. -/
private theorem lookupExact_none_of_anc_mismatch [DecidableEq K] {enc : K → KeyBytes}
    {depth : Nat} {anc : Nat → Nat} {t : ArtTree K V} (hwf : ArtWF enc depth anc t)
    {k : K} {i : Nat} (hi : i < depth) (hmis : byteAt (enc k) i ≠ anc i) :
    artLookupExact enc depth t k = none := by
  match t with
  | .leaf lk lv =>
    rw [ArtWF_leaf] at hwf
    rw [artLookupExact_leaf]
    have hne : lk ≠ k := by
      intro heq; subst heq
      exact hmis (hwf.2 i hi)
    have hbe : (lk == k) = false := beq_false_of_ne hne
    simp [hbe]
  | .inner pfx children =>
    rw [ArtWF_inner] at hwf
    rw [artLookupExact_inner]
    by_cases hm : prefixMatches (enc k) pfx depth = true
    · simp only [hm, ↓reduceIte]
      cases hcl : childLookup children (byteAt (enc k) (depth + pfx.length)) with
      | none => rfl
      | some c =>
        have _ := sizeOf_lt_of_mem_children pfx (childLookup_mem hcl)
        have hwfc := hwf.2.2.2 _ c (childLookup_mem hcl)
        apply lookupExact_none_of_anc_mismatch hwfc (i := i) (by omega)
        simp only [hi, ↓reduceIte]
        exact hmis
    · have hmf : prefixMatches (enc k) pfx depth = false := Bool.eq_false_iff.mpr hm
      simp [hmf]
termination_by sizeOf t

/-- Helper: `childInsert` never decreases list length. -/
private theorem childInsert_length_ge (children : List (Nat × α)) (b : Nat) (c : α) :
    children.length ≤ (childInsert children b c).length := by
  induction children with
  | nil => simp [childInsert]
  | cons hd rest ih =>
    rcases hd with ⟨b0, c0⟩
    unfold childInsert
    split
    · simp
    · split
      · simp
      · simp; exact ih

/-- Helper: `childInsert` preserves `2 ≤ length` when starting from `2 ≤ length`. -/
private theorem childInsert_length_ge_two {children : List (Nat × α)}
    (hlen : 2 ≤ children.length) (b : Nat) (c : α) :
    2 ≤ (childInsert children b c).length :=
  Nat.le_trans hlen (childInsert_length_ge children b c)

/-- Combined soundness theorem for `artInsert` (handles leaf update, lazy-expansion split,
    path-compression prefix split, and recursive child insert/update). -/
private theorem artInsert_sound [DecidableEq K] {enc : K → KeyBytes}
    (hinj : ByteInjective enc) {depth : Nat} {anc : Nat → Nat}
    {t : ArtTree K V} (hwf : ArtWF enc depth anc t)
    {k : K} (hvk : ValidBytes (enc k)) (hpreK : ∀ i, i < depth → byteAt (enc k) i = anc i)
    (v : V) :
    ArtWF enc depth anc (artInsert enc depth t k v) ∧
    artLookupExact enc depth (artInsert enc depth t k v) k = some v ∧
    ∀ k', k' ≠ k → artLookupExact enc depth (artInsert enc depth t k v) k' = artLookupExact enc depth t k' := by
  match t with
  | .leaf lk lv =>
    rw [ArtWF_leaf] at hwf
    rw [artInsert_leaf]
    by_cases heq : lk = k
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨ArtWF_leaf .. |>.mpr ⟨hvk, hpreK⟩, by simp, fun k' hne => ?_⟩
      have hbe : (lk == k') = false := beq_false_of_ne (Ne.symm hne)
      simp [hbe]
    · have hbe : (lk == k) = false := beq_false_of_ne heq
      simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨d, hfd, hle, hsame, hdiff⟩ :=
        firstDiffByte_some_of_ne hinj heq (fun i hi => by rw [hwf.2 i hi, hpreK i hi])
      rw [hfd]
      dsimp only
      let pfx := sliceBytes (enc lk) depth (d - depth)
      let bOld := byteAt (enc lk) d
      let bNew := byteAt (enc k) d
      have hpfxLen : pfx.length = d - depth := sliceBytes_length ..
      have hnextD : depth + pfx.length = d := by omega
      have hbOld : bOld < 256 := byteAt_lt_256 hwf.1 d
      have hbNew : bNew < 256 := byteAt_lt_256 hvk d
      have hwf' : ArtWF enc depth anc (.inner pfx (makePair bOld (.leaf lk lv) bNew (.leaf k v))) := by
        rw [ArtWF_inner]
        refine ⟨sliceBytes_valid hwf.1 depth (d - depth),
          by rw [makePair_length]; exact Nat.le_refl 2, makePair_sorted hbOld hbNew hdiff _ _, ?_⟩
        intro b c hmem
        have hpair : (b = bOld ∧ c = .leaf lk lv) ∨ (b = bNew ∧ c = .leaf k v) := by
          unfold makePair at hmem
          split at hmem <;> simp at hmem
          · exact hmem
          · exact hmem.symm
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [ArtWF_leaf]
          refine ⟨hwf.1, fun i hi => ?_⟩
          by_cases h1 : i < depth
          · simp [h1, hwf.2 i h1]
          · by_cases h2 : i < depth + pfx.length
            · have hi2 : i - depth < pfx.length := by omega
              simp only [h1, h2, ↓reduceIte]
              rw [List.getElem?_eq_getElem hi2]
              change byteAt (enc lk) i = (sliceBytes (enc lk) depth (d - depth))[i - depth]
              rw [sliceBytes_getElem]
              have hadd : depth + (i - depth) = i := by omega
              rw [hadd]
            · have hid : i = d := by omega
              subst hid
              simp [h1, h2, bOld]
        · rw [ArtWF_leaf]
          refine ⟨hvk, fun i hi => ?_⟩
          by_cases h1 : i < depth
          · simp [h1, hpreK i h1]
          · by_cases h2 : i < depth + pfx.length
            · have hi2 : i - depth < pfx.length := by omega
              simp only [h1, h2, ↓reduceIte]
              rw [List.getElem?_eq_getElem hi2]
              change byteAt (enc k) i = (sliceBytes (enc lk) depth (d - depth))[i - depth]
              rw [sliceBytes_getElem]
              have hadd : depth + (i - depth) = i := by omega
              rw [hadd]
              exact (hsame i (by omega) (by omega)).symm
            · have hid : i = d := by omega
              subst hid
              simp [h1, h2, bNew]
      have hpmK : prefixMatches (enc k) pfx depth = true := by
        rw [prefixMatches_iff]
        intro i hi
        change byteAt (enc k) (depth + i) = (sliceBytes (enc lk) depth (d - depth))[i]
        rw [sliceBytes_getElem]
        exact (hsame (depth + i) (by omega) (by omega)).symm
      have hpmLk : prefixMatches (enc lk) pfx depth = true := by
        rw [prefixMatches_iff]
        intro i hi
        change byteAt (enc lk) (depth + i) = (sliceBytes (enc lk) depth (d - depth))[i]
        rw [sliceBytes_getElem]
      refine ⟨hwf', ?_, ?_⟩
      · rw [artLookupExact_inner]
        dsimp only [pfx, bOld, bNew] at hpmK hnextD
        simp only [hpmK, ↓reduceIte, hnextD]
        change (match childLookup (makePair bOld (.leaf lk lv) bNew (.leaf k v)) bNew with
          | some c => artLookupExact enc (d + 1) c k
          | none => none) = some v
        rw [childLookup_makePair_right hdiff]
        simp
      · intro k' hneK
        dsimp only [pfx, bOld, bNew] at hpmLk hnextD
        by_cases hkl : lk = k'
        · subst hkl
          rw [artLookupExact_inner, artLookupExact_leaf]
          simp only [hpmLk, ↓reduceIte, hnextD]
          change (match childLookup (makePair bOld (.leaf lk lv) bNew (.leaf k v)) bOld with
            | some c => artLookupExact enc (d + 1) c lk
            | none => none) = if (lk == lk) = true then some lv else none
          rw [childLookup_makePair_left hdiff]
          simp
        · have hbeLk : (lk == k') = false := beq_false_of_ne hkl
          have hbeK : (k == k') = false := beq_false_of_ne (Ne.symm hneK)
          rw [artLookupExact_inner, artLookupExact_leaf]
          by_cases hm' : prefixMatches (enc k') (sliceBytes (enc lk) depth (d - depth)) depth = true
          · simp only [hm', ↓reduceIte, hnextD, hbeLk]
            by_cases hb1 : byteAt (enc k') d = bOld
            · rw [hb1, childLookup_makePair_left hdiff]; simp [hbeLk]
            · by_cases hb2 : byteAt (enc k') d = bNew
              · rw [hb2, childLookup_makePair_right hdiff]; simp [hbeK]
              · rw [childLookup_makePair_other hb1 hb2]; rfl
          · have hmf' : prefixMatches (enc k') (sliceBytes (enc lk) depth (d - depth)) depth = false :=
              Bool.eq_false_iff.mpr hm'
            simp [hmf', hbeLk]
  | .inner pfx children =>
    rw [ArtWF_inner] at hwf
    rw [artInsert_inner]
    rcases hwf with ⟨hvp, hlen, hsort, hch⟩
    cases hmis : firstPrefixMismatch (enc k) pfx depth with
    | some m =>
      dsimp only
      obtain ⟨_, hm, hsame, hdiff⟩ := firstPrefixMismatchGo_some_spec hmis
      let shared := pfx.take m
      let bOld := (pfx[m]?).getD 0
      let remOld := pfx.drop (m + 1)
      let bNew := byteAt (enc k) (depth + m)
      have hbOldEq : bOld = pfx[m] := by simp [bOld, List.getElem?_eq_getElem hm]
      have hshLen : shared.length = m := by simp [shared, Nat.min_eq_left (Nat.le_of_lt hm)]
      have hremLen : remOld.length = pfx.length - (m + 1) := List.length_drop
      have hbOldLt : bOld < 256 := by rw [hbOldEq]; exact hvp m hm
      have hbNewLt : bNew < 256 := byteAt_lt_256 hvk (depth + m)
      have hneB : bOld ≠ bNew := by rw [hbOldEq]; exact Ne.symm hdiff
      have hwfRem : ArtWF enc (depth + shared.length + 1)
          (fun i => if i < depth then anc i
                    else if i < depth + shared.length then (shared[i - depth]?).getD 0
                    else bOld)
          (.inner remOld children) := by
        rw [ArtWF_inner]
        refine ⟨?_, hlen, hsort, ?_⟩
        · intro i hi
          have h1 : m + 1 + i < pfx.length := by rw [hremLen] at hi; omega
          change (pfx.drop (m + 1))[i] < 256
          rw [List.getElem_drop]
          exact hvp (m + 1 + i) h1
        · intro b c hmem
          have hdepthEq : depth + shared.length + 1 + remOld.length + 1 = depth + pfx.length + 1 := by omega
          rw [hdepthEq]
          refine artWF_anc_congr (hch b c hmem) ?_
          intro i hi
          by_cases h1 : i < depth
          · have h1' : i < depth + shared.length + 1 := by omega
            simp [h1, h1']
          · by_cases h2 : i < depth + m
            · have h2a : i < depth + shared.length := by omega
              have h2b : i < depth + shared.length + 1 := by omega
              have h2c : i < depth + pfx.length := by omega
              have him : i - depth < m := by omega
              have hip : i - depth < pfx.length := by omega
              have his : i - depth < shared.length := by omega
              simp only [h1, h2a, h2b, h2c, ↓reduceIte]
              rw [List.getElem?_eq_getElem hip, List.getElem?_eq_getElem his]
              simp [shared]
            · by_cases h3 : i = depth + m
              · subst h3
                have h3a : ¬(depth + m < depth + shared.length) := by omega
                have h3b : depth + m < depth + shared.length + 1 := by omega
                have h3c : depth + m < depth + pfx.length := by omega
                simp only [h1, h3a, h3b, h3c, ↓reduceIte, Nat.add_sub_cancel_left]
                rw [List.getElem?_eq_getElem hm, hbOldEq]; rfl
              · by_cases h4 : i < depth + pfx.length
                · have h4a : ¬(i < depth + shared.length + 1) := by omega
                  have h4b : i < depth + shared.length + 1 + remOld.length := by omega
                  have hip : i - depth < pfx.length := by omega
                  have hir : i - (depth + shared.length + 1) < remOld.length := by omega
                  simp only [h1, h4, h4a, h4b, ↓reduceIte]
                  rw [List.getElem?_eq_getElem hip, List.getElem?_eq_getElem hir]
                  change pfx[i - depth] = (pfx.drop (m + 1))[i - (depth + shared.length + 1)]
                  rw [List.getElem_drop]
                  congr 1; omega
                · have h4a : ¬(i < depth + shared.length + 1) := by omega
                  have h4b : ¬(i < depth + shared.length + 1 + remOld.length) := by omega
                  simp [h1, h4, h4a, h4b]
      have hwf' : ArtWF enc depth anc
          (.inner shared (makePair bOld (.inner remOld children) bNew (.leaf k v))) := by
        rw [ArtWF_inner]
        refine ⟨fun i hi => by
            have hip : i < pfx.length := by rw [hshLen] at hi; omega
            change (pfx.take m)[i] < 256
            rw [List.getElem_take]
            exact hvp i hip,
          by rw [makePair_length]; exact Nat.le_refl 2, makePair_sorted hbOldLt hbNewLt hneB _ _, ?_⟩
        intro b c hmem
        have hpair : (b = bOld ∧ c = .inner remOld children) ∨ (b = bNew ∧ c = .leaf k v) := by
          unfold makePair at hmem
          split at hmem <;> simp at hmem
          · exact hmem
          · exact hmem.symm
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hwfRem
        · rw [ArtWF_leaf]
          refine ⟨hvk, fun i hi => ?_⟩
          by_cases h1 : i < depth
          · simp [h1, hpreK i h1]
          · by_cases h2 : i < depth + shared.length
            · have his : i - depth < shared.length := by omega
              have hip : i - depth < pfx.length := by omega
              simp only [h1, h2, ↓reduceIte]
              rw [List.getElem?_eq_getElem his]
              change byteAt (enc k) i = (pfx.take m)[i - depth]
              rw [List.getElem_take]
              have hadd : depth + (i - depth) = i := by omega
              have hEq := hsame (i - depth) hip (Nat.zero_le _) (by omega)
              rwa [hadd] at hEq
            · have hid : i = depth + m := by omega
              subst hid
              simp [h1, h2, bNew]
      have hpmSharedK : prefixMatches (enc k) shared depth = true := by
        rw [prefixMatches_iff]
        intro i hi
        change byteAt (enc k) (depth + i) = (pfx.take m)[i]
        rw [List.getElem_take]
        exact hsame i (by omega) (Nat.zero_le _) (by omega)
      refine ⟨hwf', ?_, ?_⟩
      · rw [artLookupExact_inner]
        dsimp only [shared, bOld, remOld, bNew] at hpmSharedK hshLen
        simp only [hpmSharedK, ↓reduceIte, hshLen]
        change (match childLookup (makePair bOld (.inner remOld children) bNew (.leaf k v)) bNew with
          | some c => artLookupExact enc (depth + m + 1) c k
          | none => none) = some v
        rw [childLookup_makePair_right hneB]
        simp
      · intro k' hneK
        dsimp only [shared, remOld] at hshLen hremLen
        have hbeK : (k == k') = false := beq_false_of_ne (Ne.symm hneK)
        rw [artLookupExact_inner, artLookupExact_inner]
        by_cases hmPfx : prefixMatches (enc k') pfx depth = true
        · have hmShared : prefixMatches (enc k') (pfx.take m) depth = true := by
            rw [prefixMatches_iff] at hmPfx ⊢
            intro i hi
            change byteAt (enc k') (depth + i) = (pfx.take m)[i]
            rw [List.getElem_take]
            exact hmPfx i (by omega)
          have hbAtM : byteAt (enc k') (depth + m) = bOld := by
            rw [hbOldEq]
            exact (prefixMatches_iff.mp hmPfx) m hm
          have hmRem : prefixMatches (enc k') (pfx.drop (m + 1)) (depth + m + 1) = true := by
            rw [prefixMatches_iff]
            intro i hi
            change byteAt (enc k') (depth + m + 1 + i) = (pfx.drop (m + 1))[i]
            rw [List.getElem_drop]
            have hadd : depth + m + 1 + i = depth + (m + 1 + i) := by omega
            rw [hadd]
            exact (prefixMatches_iff.mp hmPfx) (m + 1 + i) (by omega)
          simp only [hmPfx, hmShared, ↓reduceIte, hshLen, hbAtM]
          rw [childLookup_makePair_left hneB]
          dsimp only
          rw [artLookupExact_inner]
          simp only [hmRem, ↓reduceIte]
          have hdep : depth + m + 1 + (pfx.drop (m + 1)).length = depth + pfx.length := by omega
          rw [hdep]
        · have hmPfxF : prefixMatches (enc k') pfx depth = false := Bool.eq_false_iff.mpr hmPfx
          simp only [hmPfxF, Bool.false_eq_true, ↓reduceIte]
          by_cases hmShared : prefixMatches (enc k') (pfx.take m) depth = true
          · simp only [hmShared, ↓reduceIte, hshLen]
            by_cases hb1 : byteAt (enc k') (depth + m) = bOld
            · rw [hb1, childLookup_makePair_left hneB]
              dsimp only
              rw [artLookupExact_inner]
              -- Cannot match `remOld`, otherwise `k'` would have matched all of `pfx`!
              have hremFalse : prefixMatches (enc k') (pfx.drop (m + 1)) (depth + m + 1) = false := by
                apply Bool.eq_false_iff.mpr
                intro hrm
                apply hmPfx
                rw [prefixMatches_iff]
                intro i hi
                by_cases h1 : i < m
                · have := (prefixMatches_iff.mp hmShared) i (by omega)
                  simpa using this
                · by_cases h2 : i = m
                  · subst h2; rw [← hbOldEq]; exact hb1
                  · have := (prefixMatches_iff.mp hrm) (i - (m + 1)) (by omega)
                    have ha1 : depth + m + 1 + (i - (m + 1)) = depth + i := by omega
                    have ha2 : m + 1 + (i - (m + 1)) = i := by omega
                    rw [ha1] at this
                    simpa [ha2] using this
              simp [hremFalse]
            · by_cases hb2 : byteAt (enc k') (depth + m) = bNew
              · rw [hb2, childLookup_makePair_right hneB]; simp [hbeK]
              · rw [childLookup_makePair_other hb1 hb2]
          · have hmSharedF : prefixMatches (enc k') (pfx.take m) depth = false := Bool.eq_false_iff.mpr hmShared
            simp [hmSharedF]
    | none =>
      dsimp only
      have hpmK : prefixMatches (enc k) pfx depth = true := by
        rw [prefixMatches_iff]
        intro i hi
        exact firstPrefixMismatchGo_none_spec hmis i hi (Nat.zero_le _)
      let nextDepth := depth + pfx.length
      let b := byteAt (enc k) nextDepth
      have hbLt : b < 256 := byteAt_lt_256 hvk nextDepth
      have hpreChild : ∀ i, i < nextDepth + 1 →
          byteAt (enc k) i =
            (if i < depth then anc i
             else if i < depth + pfx.length then (pfx[i - depth]?).getD 0
             else b) := by
        intro i hi
        by_cases h1 : i < depth
        · simp [h1, hpreK i h1]
        · by_cases h2 : i < depth + pfx.length
          · have hip : i - depth < pfx.length := by omega
            simp only [h1, h2, ↓reduceIte]
            rw [List.getElem?_eq_getElem hip]
            have hadd : depth + (i - depth) = i := by omega
            have hEq := firstPrefixMismatchGo_none_spec hmis (i - depth) hip (Nat.zero_le _)
            rwa [hadd] at hEq
          · have hie : i = nextDepth := by omega
            subst hie
            simp [h1, h2, b]
      cases hcl : childLookup children b with
      | some c =>
        have _ := sizeOf_lt_of_mem_children pfx (childLookup_mem hcl)
        have hwfc := hch b c (childLookup_mem hcl)
        obtain ⟨hwfc', hselfC, hotherC⟩ := artInsert_sound hinj hwfc hvk hpreChild v
        have hwf' : ArtWF enc depth anc (.inner pfx (childInsert children b (artInsert enc (nextDepth + 1) c k v))) := by
          rw [ArtWF_inner]
          refine ⟨hvp, childInsert_length_ge_two hlen b _,
            childInsert_preserves_sorted hsort hbLt _, ?_⟩
          intro b' c' hmem
          rcases mem_childInsert_iff hmem with hnew | hold
          · cases hnew; exact hwfc'
          · exact hch b' c' hold
        refine ⟨hwf', ?_, ?_⟩
        · rw [artLookupExact_inner]
          simp only [hpmK, ↓reduceIte]
          change (match childLookup (childInsert children b (artInsert enc (nextDepth + 1) c k v)) b with
            | some c0 => artLookupExact enc (nextDepth + 1) c0 k
            | none => none) = some v
          rw [childLookup_insert_self]
          exact hselfC
        · intro k' hneK
          rw [artLookupExact_inner, artLookupExact_inner]
          by_cases hm' : prefixMatches (enc k') pfx depth = true
          · simp only [hm', ↓reduceIte]
            by_cases hb' : byteAt (enc k') nextDepth = b
            · change (match childLookup (childInsert children b (artInsert enc (nextDepth + 1) c k v)) (byteAt (enc k') nextDepth) with
                | some c0 => artLookupExact enc (nextDepth + 1) c0 k'
                | none => none) =
                match childLookup children (byteAt (enc k') nextDepth) with
                | some c0 => artLookupExact enc (nextDepth + 1) c0 k'
                | none => none
              rw [hb', childLookup_insert_self, hcl]
              exact hotherC k' hneK
            · change (match childLookup (childInsert children b (artInsert enc (nextDepth + 1) c k v)) (byteAt (enc k') nextDepth) with
                | some c0 => artLookupExact enc (nextDepth + 1) c0 k'
                | none => none) =
                match childLookup children (byteAt (enc k') nextDepth) with
                | some c0 => artLookupExact enc (nextDepth + 1) c0 k'
                | none => none
              rw [childLookup_insert_other children _ hb']
          · have hmf' : prefixMatches (enc k') pfx depth = false := Bool.eq_false_iff.mpr hm'
            simp [hmf']
      | none =>
        have hwf' : ArtWF enc depth anc (.inner pfx (childInsert children b (.leaf k v))) := by
          rw [ArtWF_inner]
          refine ⟨hvp, childInsert_length_ge_two hlen b _,
            childInsert_preserves_sorted hsort hbLt _, ?_⟩
          intro b' c' hmem
          rcases mem_childInsert_iff hmem with hnew | hold
          · cases hnew; exact (ArtWF_leaf ..).mpr ⟨hvk, hpreChild⟩
          · exact hch b' c' hold
        refine ⟨hwf', ?_, ?_⟩
        · rw [artLookupExact_inner]
          simp only [hpmK, ↓reduceIte]
          change (match childLookup (childInsert children b (.leaf k v)) b with
            | some c0 => artLookupExact enc (nextDepth + 1) c0 k
            | none => none) = some v
          rw [childLookup_insert_self]
          simp
        · intro k' hneK
          have hbeK : (k == k') = false := beq_false_of_ne (Ne.symm hneK)
          rw [artLookupExact_inner, artLookupExact_inner]
          by_cases hm' : prefixMatches (enc k') pfx depth = true
          · simp only [hm', ↓reduceIte]
            by_cases hb' : byteAt (enc k') nextDepth = b
            · change (match childLookup (childInsert children b (.leaf k v)) (byteAt (enc k') nextDepth) with
                | some c0 => artLookupExact enc (nextDepth + 1) c0 k'
                | none => none) =
                match childLookup children (byteAt (enc k') nextDepth) with
                | some c0 => artLookupExact enc (nextDepth + 1) c0 k'
                | none => none
              rw [hb', childLookup_insert_self, hcl]
              simp [hbeK]
            · change (match childLookup (childInsert children b (.leaf k v)) (byteAt (enc k') nextDepth) with
                | some c0 => artLookupExact enc (nextDepth + 1) c0 k'
                | none => none) =
                match childLookup children (byteAt (enc k') nextDepth) with
                | some c0 => artLookupExact enc (nextDepth + 1) c0 k'
                | none => none
              rw [childLookup_insert_other children _ hb']
          · have hmf' : prefixMatches (enc k') pfx depth = false := Bool.eq_false_iff.mpr hm'
            simp [hmf']
termination_by sizeOf t

/-! ### 3. Path-Collapsing Delete & Soundness -/

/-- Collapses a 1-child inner node by prepending `pfx ++ [soleByte]` to its child (restoring `≥ 2` children!). -/
def collapseNode (pfx : KeyBytes) : List (Nat × ArtTree K V) → Option (ArtTree K V)
  | [] => none
  | [(_soleByte, .leaf lk lv)] => some (.leaf lk lv)
  | [(soleByte, .inner childPfx grandChildren)] =>
    some (.inner (pfx ++ [soleByte] ++ childPfx) grandChildren)
  | c1 :: c2 :: rest => some (.inner pfx (c1 :: c2 :: rest))

/-- ART delete from a non-empty subtree, returning `none` if the entire subtree becomes empty. -/
def artDelete [DecidableEq K] (enc : K → KeyBytes) (depth : Nat) :
    ArtTree K V → K → Option (ArtTree K V)
  | .leaf lk lv, k => if lk == k then none else some (.leaf lk lv)
  | .inner pfx children, k =>
    if prefixMatches (enc k) pfx depth then
      let nextDepth := depth + pfx.length
      let b := byteAt (enc k) nextDepth
      match hcl : childLookup children b with
      | none => some (.inner pfx children)
      | some c =>
        have _ := sizeOf_lt_of_mem_children pfx (childLookup_mem hcl)
        match artDelete enc (nextDepth + 1) c k with
        | some c' => some (.inner pfx (childInsert children b c'))
        | none => collapseNode pfx (childDelete children b)
    else
      some (.inner pfx children)
termination_by t => sizeOf t

@[simp] theorem artDelete_leaf [DecidableEq K] (enc : K → KeyBytes) (depth : Nat)
    (lk : K) (lv : V) (k : K) :
    artDelete enc depth (.leaf lk lv) k = if lk == k then none else some (.leaf lk lv) := by
  rw [artDelete.eq_1]

@[simp] theorem artDelete_inner [DecidableEq K] (enc : K → KeyBytes) (depth : Nat)
    (pfx : KeyBytes) (children : List (Nat × ArtTree K V)) (k : K) :
    artDelete enc depth (.inner pfx children) k =
      if prefixMatches (enc k) pfx depth then
        let nextDepth := depth + pfx.length
        let b := byteAt (enc k) nextDepth
        match childLookup children b with
        | none => some (.inner pfx children)
        | some c =>
          match artDelete enc (nextDepth + 1) c k with
          | some c' => some (.inner pfx (childInsert children b c'))
          | none => collapseNode pfx (childDelete children b)
      else
        some (.inner pfx children) := by
  rw [artDelete.eq_2]
  split
  · dsimp only
    split <;> (split <;> simp_all)
  · rfl

private theorem artDelete_sound [DecidableEq K] {enc : K → KeyBytes}
    {depth : Nat} {anc : Nat → Nat} {t : ArtTree K V} (hwf : ArtWF enc depth anc t) (k : K) :
    match artDelete enc depth t k with
    | none =>
      ∀ k', k' ≠ k → artLookupExact enc depth t k' = none
    | some t' =>
      ArtWF enc depth anc t' ∧
      artLookupExact enc depth t' k = none ∧
      ∀ k', k' ≠ k → artLookupExact enc depth t' k' = artLookupExact enc depth t k' := by
  match t with
  | .leaf lk lv =>
    rw [artDelete_leaf]
    by_cases heq : lk = k
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      intro k' hne
      have hbe : (lk == k') = false := beq_false_of_ne (Ne.symm hne)
      simp [hbe]
    · have hbe : (lk == k) = false := beq_false_of_ne heq
      simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hwf, by simp [hbe], fun _ _ => trivial⟩
  | .inner pfx children =>
    have hwfOrig := hwf
    rw [ArtWF_inner] at hwf
    rw [artDelete_inner]
    rcases hwf with ⟨hvp, hlen, hsort, hch⟩
    by_cases hm : prefixMatches (enc k) pfx depth = true
    · simp only [hm, ↓reduceIte]
      let nextDepth := depth + pfx.length
      let b := byteAt (enc k) nextDepth
      cases hcl : childLookup children (byteAt (enc k) (depth + pfx.length)) with
      | none =>
        refine ⟨hwfOrig, ?_, fun _ _ => rfl⟩
        rw [artLookupExact_inner]
        simp [hm, hcl]
      | some c =>
        dsimp only
        have _ := sizeOf_lt_of_mem_children pfx (childLookup_mem hcl)
        have hwfc := hch b c (childLookup_mem hcl)
        have ih := artDelete_sound hwfc k
        cases hdel : artDelete enc (depth + pfx.length + 1) c k with
        | some c' =>
          rw [hdel] at ih
          dsimp only
          obtain ⟨hwfc', hselfC, hotherC⟩ := ih
          have hwf' : ArtWF enc depth anc (.inner pfx (childInsert children b c')) := by
            rw [ArtWF_inner]
            refine ⟨hvp, childInsert_length_ge_two hlen b c',
              childInsert_preserves_sorted hsort (by
                have := (childLookup_mem hcl)
                -- Extract b < 256 from StrictlySortedBytes
                have hlt256 : ∀ l : List (Nat × ArtTree K V), StrictlySortedBytes l →
                    ∀ p ∈ l, p.1 < 256 := by
                  intro l hsl p hp
                  induction l with
                  | nil => cases hp
                  | cons hd tl ihL =>
                    rcases hd with ⟨b0, c0⟩
                    rcases hsl with ⟨hb0, _, hst⟩
                    rcases List.mem_cons.mp hp with rfl | hm'
                    · exact hb0
                    · exact ihL hst hm'
                exact hlt256 children hsort (b, c) this) c', ?_⟩
            intro b' c'' hmem
            rcases mem_childInsert_iff hmem with hnew | hold
            · cases hnew; exact hwfc'
            · exact hch b' c'' hold
          refine ⟨hwf', ?_, ?_⟩
          · rw [artLookupExact_inner]
            simp only [hm, ↓reduceIte]
            change (match childLookup (childInsert children b c') b with
              | some c0 => artLookupExact enc (nextDepth + 1) c0 k
              | none => none) = none
            rw [childLookup_insert_self]
            exact hselfC
          · intro k' hneK
            rw [artLookupExact_inner, artLookupExact_inner]
            by_cases hm' : prefixMatches (enc k') pfx depth = true
            · simp only [hm', ↓reduceIte]
              by_cases hb' : byteAt (enc k') nextDepth = b
              · change (match childLookup (childInsert children b c') (byteAt (enc k') nextDepth) with
                  | some c0 => artLookupExact enc (nextDepth + 1) c0 k'
                  | none => none) =
                  match childLookup children (byteAt (enc k') nextDepth) with
                  | some c0 => artLookupExact enc (nextDepth + 1) c0 k'
                  | none => none
                rw [hb', childLookup_insert_self, hcl]
                exact hotherC k' hneK
              · change (match childLookup (childInsert children b c') (byteAt (enc k') nextDepth) with
                  | some c0 => artLookupExact enc (nextDepth + 1) c0 k'
                  | none => none) =
                  match childLookup children (byteAt (enc k') nextDepth) with
                  | some c0 => artLookupExact enc (nextDepth + 1) c0 k'
                  | none => none
                rw [childLookup_insert_other children c' hb']
            · have hmf' : prefixMatches (enc k') pfx depth = false := Bool.eq_false_iff.mpr hm'
              simp [hmf']
        | none =>
          rw [hdel] at ih
          dsimp only
          -- Deleted child `c` became empty; collapse `childDelete children b`!
          have hsortDel : StrictlySortedBytes (childDelete children b) :=
            childDelete_preserves_sorted hsort b
          cases hcd : childDelete children (byteAt (enc k) (depth + pfx.length)) with
          | nil =>
            -- Cannot happen since `2 ≤ children.length` and `StrictlySortedBytes` has unique keys,
            -- so deleting `b` leaves at least 1 child; still prove cleanly!
            simp only [collapseNode]
            intro k' hneK
            rw [artLookupExact_inner]
            by_cases hm' : prefixMatches (enc k') pfx depth = true
            · simp only [hm', ↓reduceIte]
              by_cases hb' : byteAt (enc k') nextDepth = b
              · rw [hb', hcl]; exact ih k' hneK
              · have hcl' := childLookup_delete_other children (b := b) (b' := byteAt (enc k') nextDepth) hb'
                rw [hcd] at hcl'
                change (match childLookup children (byteAt (enc k') nextDepth) with
                  | some c0 => artLookupExact enc (nextDepth + 1) c0 k'
                  | none => none) = none
                rw [← hcl']; rfl
            · have hmf' : prefixMatches (enc k') pfx depth = false := Bool.eq_false_iff.mpr hm'
              simp [hmf']
          | cons p1 rest =>
            cases rest with
            | nil =>
              rcases p1 with ⟨sb, sc⟩
              have hmemS : (sb, sc) ∈ children ∧ sb ≠ b :=
                mem_of_mem_childDelete (by rw [hcd]; exact List.mem_cons_self ..)
              have hwfS := hch sb sc hmemS.1
              have hsbLt : sb < 256 := by
                rw [hcd] at hsortDel; exact hsortDel.1
              cases sc with
              | leaf lk lv =>
                rw [ArtWF_leaf] at hwfS
                simp only [collapseNode]
                have hwfLeaf : ArtWF enc depth anc (.leaf lk lv) :=
                  (ArtWF_leaf ..).mpr ⟨hwfS.1, fun i hi => by have h1 := hwfS.2 i (by omega); simp only [hi, ↓reduceIte] at h1; exact h1⟩
                refine ⟨hwfLeaf, ?_, ?_⟩
                · rw [artLookupExact_leaf]
                  have hneLk : lk ≠ k := by
                    intro heq; subst heq
                    have h1 := hwfS.2 nextDepth (by omega)
                    have hnot1 : ¬(nextDepth < depth) := by omega
                    have hnot2 : ¬(nextDepth < depth + pfx.length) := by omega
                    simp only [hnot1, hnot2, ↓reduceIte] at h1
                    exact hmemS.2 h1.symm
                  simp [beq_false_of_ne hneLk]
                · intro k' hneK
                  rw [artLookupExact_leaf, artLookupExact_inner]
                  by_cases hlkeq : lk = k'
                  · subst hlkeq
                    have hpmLk : prefixMatches (enc lk) pfx depth = true := by
                      rw [prefixMatches_iff]
                      intro i hi
                      have h1 := hwfS.2 (depth + i) (by omega)
                      have hnot1 : ¬(depth + i < depth) := by omega
                      have hlt2 : depth + i < depth + pfx.length := by omega
                      simp only [hnot1, hlt2, ↓reduceIte, Nat.add_sub_cancel_left] at h1
                      rw [List.getElem?_eq_getElem hi] at h1
                      exact h1
                    have hbLk : byteAt (enc lk) nextDepth = sb := by
                      have h1 := hwfS.2 nextDepth (by omega)
                      have hnot1 : ¬(nextDepth < depth) := by omega
                      have hnot2 : ¬(nextDepth < depth + pfx.length) := by omega
                      simp only [hnot1, hnot2, ↓reduceIte] at h1
                      exact h1
                    simp only [beq_self_eq_true, ↓reduceIte, hpmLk]
                    change some lv = match childLookup children (byteAt (enc lk) nextDepth) with
                      | some c0 => artLookupExact enc (nextDepth + 1) c0 lk
                      | none => none
                    rw [hbLk, childLookup_of_mem_sorted hsort hmemS.1]
                    simp
                  · have hbeLk : (lk == k') = false := beq_false_of_ne hlkeq
                    simp only [hbeLk, Bool.false_eq_true, ↓reduceIte]
                    by_cases hm' : prefixMatches (enc k') pfx depth = true
                    · simp only [hm', ↓reduceIte]
                      by_cases hb' : byteAt (enc k') nextDepth = b
                      · rw [hb', hcl]; exact (ih k' hneK).symm
                      · have hcl' := childLookup_delete_other children (b := b) (b' := byteAt (enc k') nextDepth) hb'
                        rw [hcd] at hcl'
                        change none = match childLookup children (byteAt (enc k') nextDepth) with
                          | some c0 => artLookupExact enc (nextDepth + 1) c0 k'
                          | none => none
                        rw [← hcl']
                        unfold childLookup
                        by_cases hsb' : sb = byteAt (enc k') nextDepth
                        · subst hsb'; simp [hbeLk]
                        · simp [beq_false_of_ne hsb', childLookup]
                    · have hmf' : prefixMatches (enc k') pfx depth = false := Bool.eq_false_iff.mpr hm'
                      simp [hmf']
              | inner cpfx gch =>
                rw [ArtWF_inner] at hwfS
                simp only [collapseNode]
                rcases hwfS with ⟨hvcp, hlenG, hsortG, hchG⟩
                let newPfx := pfx ++ [sb] ++ cpfx
                have hnewLen : newPfx.length = pfx.length + 1 + cpfx.length := by
                  simp [newPfx]; omega
                have hnewLeft : ∀ j (hj : j < pfx.length), newPfx[j]'(by omega) = pfx[j] := by
                  intro j hj
                  change ((pfx ++ [sb]) ++ cpfx)[j]'(by simp; omega) = pfx[j]
                  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj]
                have hnewMid : newPfx[pfx.length]'(by omega) = sb := by
                  change ((pfx ++ [sb]) ++ cpfx)[pfx.length]'(by simp) = sb
                  rw [List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]
                  simp
                have hnewRight : ∀ j (hj : j < cpfx.length),
                    newPfx[pfx.length + 1 + j]'(by omega) = cpfx[j] := by
                  intro j hj
                  change ((pfx ++ [sb]) ++ cpfx)[pfx.length + 1 + j]'(by simp; omega) = cpfx[j]
                  rw [List.getElem_append_right (by simp)]
                  congr 1; simp
                have hnewValid : ValidBytes newPfx := by
                  intro i hi
                  by_cases h1 : i < pfx.length
                  · rw [hnewLeft i h1]; exact hvp i h1
                  · by_cases h2 : i = pfx.length
                    · subst h2; rw [hnewMid]; exact hsbLt
                    · have hi' : i - (pfx.length + 1) < cpfx.length := by omega
                      have heqI : i = pfx.length + 1 + (i - (pfx.length + 1)) := by omega
                      have hEq := hnewRight (i - (pfx.length + 1)) hi'
                      simp only [← heqI] at hEq
                      rw [hEq]
                      exact hvcp _ hi'
                have hwfCol : ArtWF enc depth anc (.inner newPfx gch) := by
                  rw [ArtWF_inner]
                  refine ⟨hnewValid, hlenG, hsortG, ?_⟩
                  intro gb gc hmemG
                  have hdep : depth + newPfx.length + 1 = depth + pfx.length + 1 + cpfx.length + 1 := by omega
                  rw [hdep]
                  refine artWF_anc_congr (hchG gb gc hmemG) ?_
                  intro i hi
                  by_cases h1 : i < depth
                  · have h1a : i < depth + pfx.length + 1 := by omega
                    simp [h1, h1a]
                  · by_cases h2 : i < depth + pfx.length
                    · have h2a : i < depth + pfx.length + 1 := by omega
                      have h2b : i < depth + newPfx.length := by omega
                      have hip : i - depth < pfx.length := by omega
                      have hin : i - depth < newPfx.length := by omega
                      simp only [h1, h2, h2a, h2b, ↓reduceIte]
                      rw [List.getElem?_eq_getElem hip, List.getElem?_eq_getElem hin]
                      exact (hnewLeft (i - depth) hip).symm
                    · by_cases h3 : i = depth + pfx.length
                      · subst h3
                        have h3a : depth + pfx.length < depth + pfx.length + 1 := by omega
                        have h3b : depth + pfx.length < depth + newPfx.length := by omega
                        have hin : pfx.length < newPfx.length := by omega
                        simp only [h1, h2, h3a, h3b, ↓reduceIte, Nat.add_sub_cancel_left]
                        rw [List.getElem?_eq_getElem hin]
                        exact hnewMid.symm
                      · by_cases h4 : i < depth + pfx.length + 1 + cpfx.length
                        · have h4a : ¬(i < depth + pfx.length + 1) := by omega
                          have h4b : i < depth + newPfx.length := by omega
                          have hic : i - (depth + pfx.length + 1) < cpfx.length := by omega
                          have hin : i - depth < newPfx.length := by omega
                          simp only [h1, h4, h4a, h4b, ↓reduceIte]
                          rw [List.getElem?_eq_getElem hic, List.getElem?_eq_getElem hin]
                          have heqI : i - depth = pfx.length + 1 + (i - (depth + pfx.length + 1)) := by omega
                          have hEq := hnewRight (i - (depth + pfx.length + 1)) hic
                          simp only [← heqI] at hEq
                          exact hEq.symm
                        · have h4a : ¬(i < depth + pfx.length + 1) := by omega
                          have h4b : ¬(i < depth + newPfx.length) := by omega
                          simp [h1, h4, h4a, h4b]
                have hpmNew_iff : ∀ k0, prefixMatches (enc k0) newPfx depth = true ↔
                    (prefixMatches (enc k0) pfx depth = true ∧
                     byteAt (enc k0) nextDepth = sb ∧
                     prefixMatches (enc k0) cpfx (nextDepth + 1) = true) := by
                  intro k0
                  rw [prefixMatches_iff, prefixMatches_iff, prefixMatches_iff]
                  constructor
                  · intro hall
                    refine ⟨fun i hi => ?_, ?_, fun i hi => ?_⟩
                    · have h1 := hall i (by omega)
                      rwa [hnewLeft i hi] at h1
                    · have h1 := hall pfx.length (by omega)
                      rwa [hnewMid] at h1
                    · have h1 := hall (pfx.length + 1 + i) (by omega)
                      rw [hnewRight i hi] at h1
                      have ha : depth + (pfx.length + 1 + i) = nextDepth + 1 + i := by omega
                      rwa [ha] at h1
                  · rintro ⟨hp, hsb, hcp⟩ i hi
                    by_cases h1 : i < pfx.length
                    · rw [hnewLeft i h1]; exact hp i h1
                    · by_cases h2 : i = pfx.length
                      · subst h2; rw [hnewMid]; exact hsb
                      · have hi' : i - (pfx.length + 1) < cpfx.length := by omega
                        have heqI : i = pfx.length + 1 + (i - (pfx.length + 1)) := by omega
                        have hEq := hnewRight (i - (pfx.length + 1)) hi'
                        simp only [← heqI] at hEq
                        rw [hEq]
                        have ha : depth + i = nextDepth + 1 + (i - (pfx.length + 1)) := by omega
                        rw [ha]; exact hcp _ hi'
                refine ⟨hwfCol, ?_, ?_⟩
                · rw [artLookupExact_inner]
                  have hnot : prefixMatches (enc k) newPfx depth = false := by
                    apply Bool.eq_false_iff.mpr
                    intro htrue
                    have hsb := ((hpmNew_iff k).mp htrue).2.1
                    exact hmemS.2 hsb.symm
                  dsimp only [newPfx] at hnot
                  simp only [hnot, Bool.false_eq_true, ↓reduceIte]
                · intro k' hneK
                  rw [artLookupExact_inner, artLookupExact_inner]
                  by_cases hmN : prefixMatches (enc k') newPfx depth = true
                  · obtain ⟨hp, hsb, hcp⟩ := (hpmNew_iff k').mp hmN
                    dsimp only [newPfx] at hmN
                    simp only [hmN, hp, ↓reduceIte]
                    change (match childLookup gch (byteAt (enc k') (depth + newPfx.length)) with
                      | some c0 => artLookupExact enc (depth + newPfx.length + 1) c0 k'
                      | none => none) =
                      match childLookup children (byteAt (enc k') nextDepth) with
                      | some c0 => artLookupExact enc (nextDepth + 1) c0 k'
                      | none => none
                    rw [hsb, childLookup_of_mem_sorted hsort hmemS.1]
                    dsimp only
                    rw [artLookupExact_inner]
                    simp only [hcp, ↓reduceIte]
                    have hdep : depth + newPfx.length = nextDepth + 1 + cpfx.length := by omega
                    rw [hdep]
                  · have hmNF : prefixMatches (enc k') newPfx depth = false := Bool.eq_false_iff.mpr hmN
                    dsimp only [newPfx] at hmNF
                    simp only [hmNF, Bool.false_eq_true, ↓reduceIte]
                    by_cases hp : prefixMatches (enc k') pfx depth = true
                    · simp only [hp, ↓reduceIte]
                      by_cases hb' : byteAt (enc k') nextDepth = b
                      · rw [hb', hcl]; exact (ih k' hneK).symm
                      · have hcl' := childLookup_delete_other children (b := b) (b' := byteAt (enc k') nextDepth) hb'
                        rw [hcd] at hcl'
                        change none = match childLookup children (byteAt (enc k') nextDepth) with
                          | some c0 => artLookupExact enc (nextDepth + 1) c0 k'
                          | none => none
                        rw [← hcl']
                        unfold childLookup
                        by_cases hsb' : sb = byteAt (enc k') nextDepth
                        · subst hsb'
                          simp only [beq_self_eq_true, ↓reduceIte]
                          rw [artLookupExact_inner]
                          have hcpF : prefixMatches (enc k') cpfx (nextDepth + 1) = false := by
                            apply Bool.eq_false_iff.mpr
                            intro hcp
                            exact hmN ((hpmNew_iff k').mpr ⟨hp, rfl, hcp⟩)
                          simp [hcpF]
                        · simp [beq_false_of_ne hsb', childLookup]
                    · have hpF : prefixMatches (enc k') pfx depth = false := Bool.eq_false_iff.mpr hp
                      simp [hpF]
            | cons p2 rest2 =>
              simp only [collapseNode]
              have hwf' : ArtWF enc depth anc (.inner pfx (p1 :: p2 :: rest2)) := by
                rw [ArtWF_inner]
                refine ⟨hvp, by simp, by rw [← hcd]; exact hsortDel, ?_⟩
                intro b' c' hmem
                have hmemOrig := (mem_of_mem_childDelete (by rw [hcd]; exact hmem)).1
                exact hch b' c' hmemOrig
              refine ⟨hwf', ?_, ?_⟩
              · rw [artLookupExact_inner]
                simp only [hm, ↓reduceIte]
                have hclDel := childLookup_delete_self children b
                rw [hcd] at hclDel
                change (match childLookup (p1 :: p2 :: rest2) b with
                  | some c0 => artLookupExact enc (nextDepth + 1) c0 k
                  | none => none) = none
                rw [hclDel]
              · intro k' hneK
                rw [artLookupExact_inner, artLookupExact_inner]
                by_cases hm' : prefixMatches (enc k') pfx depth = true
                · simp only [hm', ↓reduceIte]
                  by_cases hb' : byteAt (enc k') nextDepth = b
                  · have hclDel := childLookup_delete_self children b
                    rw [hcd] at hclDel
                    change (match childLookup (p1 :: p2 :: rest2) (byteAt (enc k') nextDepth) with
                      | some c0 => artLookupExact enc (nextDepth + 1) c0 k'
                      | none => none) =
                      match childLookup children (byteAt (enc k') nextDepth) with
                      | some c0 => artLookupExact enc (nextDepth + 1) c0 k'
                      | none => none
                    rw [hb', hclDel, hcl]
                    exact (ih k' hneK).symm
                  · have hclDel := childLookup_delete_other children (b := b) (b' := byteAt (enc k') nextDepth) hb'
                    rw [hcd] at hclDel
                    change (match childLookup (p1 :: p2 :: rest2) (byteAt (enc k') nextDepth) with
                      | some c0 => artLookupExact enc (nextDepth + 1) c0 k'
                      | none => none) =
                      match childLookup children (byteAt (enc k') nextDepth) with
                      | some c0 => artLookupExact enc (nextDepth + 1) c0 k'
                      | none => none
                    rw [hclDel]
                · have hmf' : prefixMatches (enc k') pfx depth = false := Bool.eq_false_iff.mpr hm'
                  simp [hmf']
    · have hmf : prefixMatches (enc k) pfx depth = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hwfOrig, by simp [hmf], fun _ _ => trivial⟩
termination_by sizeOf t

/-! ### 4. Top-Level `ArtMap` Wrapper & Public Soundness Theorems -/

abbrev ArtRoot (K V : Type) := Option (ArtTree K V)

def ArtRootWF (enc : K → KeyBytes) : ArtRoot K V → Prop
  | none => True
  | some t => ArtWF enc 0 (fun _ => 0) t

def artRootLookup [DecidableEq K] (enc : K → KeyBytes) : ArtRoot K V → K → Option V
  | none, _ => none
  | some t, k => artLookupOptimistic enc 0 t k

def artRootInsert [DecidableEq K] (enc : K → KeyBytes) : ArtRoot K V → K → V → ArtRoot K V
  | none, k, v => some (.leaf k v)
  | some t, k, v => some (artInsert enc 0 t k v)

def artRootDelete [DecidableEq K] (enc : K → KeyBytes) : ArtRoot K V → K → ArtRoot K V
  | none, _ => none
  | some t, k => artDelete enc 0 t k

theorem art_empty_wf (enc : K → KeyBytes) : ArtRootWF enc (none : ArtRoot K V) := trivial

theorem art_insert_preserves_wf [DecidableEq K] {enc : K → KeyBytes} (hinj : ByteInjective enc)
    {r : ArtRoot K V} (hwf : ArtRootWF enc r) {k : K} (hvk : ValidBytes (enc k)) (v : V) :
    ArtRootWF enc (artRootInsert enc r k v) := by
  cases r with
  | none => exact (ArtWF_leaf ..).mpr ⟨hvk, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | some t => exact (artInsert_sound hinj hwf hvk (fun _ hi => absurd hi (Nat.not_lt_zero _)) v).1

theorem art_lookup_insert_self [DecidableEq K] {enc : K → KeyBytes} (hinj : ByteInjective enc)
    {r : ArtRoot K V} (hwf : ArtRootWF enc r) {k : K} (hvk : ValidBytes (enc k)) (v : V) :
    artRootLookup enc (artRootInsert enc r k v) k = some v := by
  cases r with
  | none => simp [artRootInsert, artRootLookup]
  | some t =>
    have hs := artInsert_sound hinj hwf hvk (fun _ hi => absurd hi (Nat.not_lt_zero _)) v
    dsimp only [artRootLookup, artRootInsert]
    rw [art_optimisticLookup_eq_exact hs.1]
    exact hs.2.1

theorem art_lookup_insert_other [DecidableEq K] {enc : K → KeyBytes} (hinj : ByteInjective enc)
    {r : ArtRoot K V} (hwf : ArtRootWF enc r) {k k' : K} (hvk : ValidBytes (enc k))
    (v : V) (hne : k' ≠ k) :
    artRootLookup enc (artRootInsert enc r k v) k' = artRootLookup enc r k' := by
  cases r with
  | none =>
    simp [artRootInsert, artRootLookup, beq_false_of_ne (Ne.symm hne)]
  | some t =>
    have hs := artInsert_sound hinj hwf hvk (fun _ hi => absurd hi (Nat.not_lt_zero _)) v
    dsimp only [artRootLookup, artRootInsert]
    rw [art_optimisticLookup_eq_exact hs.1, art_optimisticLookup_eq_exact hwf]
    exact hs.2.2 k' hne

theorem art_delete_preserves_wf [DecidableEq K] {enc : K → KeyBytes}
    {r : ArtRoot K V} (hwf : ArtRootWF enc r) (k : K) :
    ArtRootWF enc (artRootDelete enc r k) := by
  cases r with
  | none => trivial
  | some t =>
    have hs := artDelete_sound hwf k
    dsimp only [artRootDelete]
    cases hdel : artDelete enc 0 t k with
    | none => trivial
    | some t' => rw [hdel] at hs; exact hs.1

theorem art_lookup_delete_self [DecidableEq K] {enc : K → KeyBytes}
    {r : ArtRoot K V} (hwf : ArtRootWF enc r) (k : K) :
    artRootLookup enc (artRootDelete enc r k) k = none := by
  cases r with
  | none => rfl
  | some t =>
    have hs := artDelete_sound hwf k
    dsimp only [artRootDelete]
    cases hdel : artDelete enc 0 t k with
    | none => rfl
    | some t' =>
      rw [hdel] at hs
      dsimp only [artRootLookup]
      rw [art_optimisticLookup_eq_exact hs.1]
      exact hs.2.1

theorem art_lookup_delete_other [DecidableEq K] {enc : K → KeyBytes}
    {r : ArtRoot K V} (hwf : ArtRootWF enc r) {k k' : K} (hne : k' ≠ k) :
    artRootLookup enc (artRootDelete enc r k) k' = artRootLookup enc r k' := by
  cases r with
  | none => rfl
  | some t =>
    have hs := artDelete_sound hwf k
    dsimp only [artRootDelete]
    cases hdel : artDelete enc 0 t k with
    | none =>
      rw [hdel] at hs
      dsimp only [artRootLookup]
      rw [art_optimisticLookup_eq_exact hwf]
      exact (hs k' hne).symm
    | some t' =>
      rw [hdel] at hs
      dsimp only [artRootLookup]
      rw [art_optimisticLookup_eq_exact hs.1, art_optimisticLookup_eq_exact hwf]
      exact hs.2.2 k' hne

/-! ### 5. Executable `#guard` Sanity Checks (Long >8B Prefixes, Splits, Collapses, Sorted Order) -/

private def strEnc (s : String) : KeyBytes :=
  (s.toList.map (fun c => c.toNat % 256)) ++ [0]

private def artToList : ArtTree K V → List (K × V)
  | .leaf k v => [(k, v)]
  | .inner pfx children =>
    children.attach.foldl
      (fun acc ⟨(_, c), hmem⟩ =>
        have _ := sizeOf_lt_of_mem_children pfx hmem
        acc ++ artToList c)
      []
termination_by t => sizeOf t

private def artRunTest : Bool :=
  let keys := [
    "https://api.example.com/v2/orgs/alpha/users/001",
    "https://api.example.com/v2/orgs/alpha/users/002",
    "https://api.example.com/v2/orgs/alpha/users/010",
    "https://api.example.com/v2/orgs/beta/users/001",
    "https://api.example.com/v2/orgs/beta",
    "https://api.example.com/v1/health",
    "a", "ab", "abc", ""
  ]
  let r1 := (keys.zip (List.range keys.length)).foldl
    (fun acc (k, v) => artRootInsert strEnc acc k v) (none : ArtRoot String Nat)
  let ok1 := (keys.zip (List.range keys.length)).all
    (fun (k, v) => artRootLookup strEnc r1 k == some v)
  let okMiss := ["https://api.example.com/v2/orgs/alpha/users/003", "https://api.example.com/v2/orgs/gamma", "abcd", "z"].all
    (fun k => artRootLookup strEnc r1 k == none)
  -- Delete keys to force 1-child path collapse on 40+ byte shared prefixes!
  let r2 := artRootDelete strEnc (artRootDelete strEnc (artRootDelete strEnc r1 "https://api.example.com/v2/orgs/alpha/users/002") "https://api.example.com/v2/orgs/alpha/users/010") "ab"
  let ok2 :=
    artRootLookup strEnc r2 "https://api.example.com/v2/orgs/alpha/users/001" == some 0 &&
    artRootLookup strEnc r2 "https://api.example.com/v2/orgs/alpha/users/002" == none &&
    artRootLookup strEnc r2 "https://api.example.com/v2/orgs/beta" == some 4 &&
    artRootLookup strEnc r2 "a" == some 6 &&
    artRootLookup strEnc r2 "ab" == none &&
    artRootLookup strEnc r2 "abc" == some 8 &&
    artRootLookup strEnc r2 "" == some 9
  -- Verify in-order traversal emits strictly sorted keys
  let sortedKeys := match r2 with | none => [] | some t => (artToList t).map Prod.fst
  let okSorted := sortedKeys == [
    "", "a", "abc",
    "https://api.example.com/v1/health",
    "https://api.example.com/v2/orgs/alpha/users/001",
    "https://api.example.com/v2/orgs/beta",
    "https://api.example.com/v2/orgs/beta/users/001"
  ]
  ok1 && okMiss && ok2 && okSorted

#guard artRunTest == true

end Art

/-
  Art/Node.lean

  Formal model of ART's four adaptive inner node representations
  (`Node4`, `Node16`, `Node48`, `Node256`), including inline 32-bit `Node4` byte packing,
  inline 2x64-bit `Node16` byte packing, 1-based `Node48` index table, and
  grow/shrink lookup preservation.
-/

namespace Art

/-! ### 1. Inline Packed Byte-Array Lemmas (`Node4` 32-bit int & `Node16` 2x64-bit long) -/

/-- Packs up to 4 unsigned bytes into a 32-bit little-endian word (`Node4.keys`). -/
def pack4 (b0 b1 b2 b3 : Nat) : Nat :=
  b0 + (b1 <<< 8) + (b2 <<< 16) + (b3 <<< 24)

/-- Extracts lane `lane < 4` from a packed 32-bit or 64-bit little-endian word. -/
def laneByte (w lane : Nat) : Nat :=
  (w >>> (8 * lane)) % 256

theorem pack4_laneByte {b0 b1 b2 b3 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    laneByte (pack4 b0 b1 b2 b3) 0 = b0 ∧
    laneByte (pack4 b0 b1 b2 b3) 1 = b1 ∧
    laneByte (pack4 b0 b1 b2 b3) 2 = b2 ∧
    laneByte (pack4 b0 b1 b2 b3) 3 = b3 := by
  unfold laneByte pack4
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- Packs 8 unsigned bytes into a 64-bit little-endian word (`Node16.keys0` / `keys1`). -/
def pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat :=
  b0 + (b1 <<< 8) + (b2 <<< 16) + (b3 <<< 24) +
  (b4 <<< 32) + (b5 <<< 40) + (b6 <<< 48) + (b7 <<< 56)

theorem pack8_laneByte {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    laneByte (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 0 = b0 ∧
    laneByte (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 1 = b1 ∧
    laneByte (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 2 = b2 ∧
    laneByte (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 3 = b3 ∧
    laneByte (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 4 = b4 ∧
    laneByte (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 5 = b5 ∧
    laneByte (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 6 = b6 ∧
    laneByte (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 7 = b7 := by
  unfold laneByte pack8
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-! ### 2. Sorted Child-Map Abstraction & Adaptive 4-Node Equivalence -/

/-- Canonical sorted association list of `(edgeByte, child)` pairs (shared semantic model of
    `Node4`, `Node16`, `Node48`, and `Node256`). -/
def childLookup (children : List (Nat × α)) (b : Nat) : Option α :=
  match children with
  | [] => none
  | (b0, c0) :: rest => if b0 == b then some c0 else childLookup rest b

/-- Inserts or replaces `(b, c)` in strict ascending `edgeByte` order. -/
def childInsert (children : List (Nat × α)) (b : Nat) (c : α) : List (Nat × α) :=
  match children with
  | [] => [(b, c)]
  | (b0, c0) :: rest =>
    if b < b0 then (b, c) :: (b0, c0) :: rest
    else if b == b0 then (b, c) :: rest
    else (b0, c0) :: childInsert rest b c

/-- Removes entry with edge byte `b`. -/
def childDelete (children : List (Nat × α)) (b : Nat) : List (Nat × α) :=
  match children with
  | [] => []
  | (b0, c0) :: rest =>
    if b0 == b then childDelete rest b
    else (b0, c0) :: childDelete rest b

/-- Strictly ascending edge bytes `< 256`. -/
def StrictlySortedBytes (children : List (Nat × α)) : Prop :=
  match children with
  | [] => True
  | (b0, _) :: rest =>
    b0 < 256 ∧ (∀ p ∈ rest, b0 < p.1) ∧ StrictlySortedBytes rest

theorem childLookup_mem {children : List (Nat × α)} {b : Nat} {c : α}
    (h : childLookup children b = some c) : (b, c) ∈ children := by
  induction children with
  | nil => simp [childLookup] at h
  | cons hd rest ih =>
    rcases hd with ⟨b0, c0⟩
    simp only [childLookup] at h
    by_cases heq : b0 = b
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    · have hbe : (b0 == b) = false := beq_false_of_ne heq
      simp only [hbe, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem childLookup_of_mem_sorted {children : List (Nat × α)}
    (hs : StrictlySortedBytes children) {b : Nat} {c : α} (hm : (b, c) ∈ children) :
    childLookup children b = some c := by
  induction children with
  | nil => cases hm
  | cons hd rest ih =>
    rcases hd with ⟨b0, c0⟩
    rcases hs with ⟨_, hgt, hs_rest⟩
    rcases List.mem_cons.mp hm with h1 | h2
    · cases h1; simp [childLookup]
    · have hlt : b0 < b := hgt (b, c) h2
      have hbe : (b0 == b) = false := beq_false_of_ne (by omega)
      simp only [childLookup, hbe, Bool.false_eq_true, ↓reduceIte]
      exact ih hs_rest h2

theorem childLookup_none_of_forall {children : List (Nat × α)} {b : Nat}
    (h : ∀ p ∈ children, p.1 ≠ b) : childLookup children b = none := by
  induction children with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨b0, c0⟩
    have hne : b0 ≠ b := h (b0, c0) (List.mem_cons_self ..)
    have hbe : (b0 == b) = false := beq_false_of_ne hne
    simp only [childLookup, hbe, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem childLookup_insert_self (children : List (Nat × α)) (b : Nat) (c : α) :
    childLookup (childInsert children b c) b = some c := by
  induction children with
  | nil => simp [childInsert, childLookup]
  | cons hd rest ih =>
    rcases hd with ⟨b0, c0⟩
    unfold childInsert
    by_cases hlt : b < b0
    · simp [hlt, childLookup]
    · by_cases heq : b = b0
      · subst heq; simp [childLookup]
      · have hbe1 : (b == b0) = false := beq_false_of_ne heq
        have hbe2 : (b0 == b) = false := beq_false_of_ne (Ne.symm heq)
        simp [hlt, hbe1, childLookup, hbe2, ih]

theorem childLookup_insert_other (children : List (Nat × α)) {b b' : Nat} (c : α) (hne : b' ≠ b) :
    childLookup (childInsert children b c) b' = childLookup children b' := by
  induction children with
  | nil =>
    have hbe : (b == b') = false := beq_false_of_ne (Ne.symm hne)
    simp [childInsert, childLookup, hbe]
  | cons hd rest ih =>
    rcases hd with ⟨b0, c0⟩
    unfold childInsert
    by_cases hlt : b < b0
    · have hbe : (b == b') = false := beq_false_of_ne (Ne.symm hne)
      simp [hlt, childLookup, hbe]
    · by_cases heq : b = b0
      · subst heq
        have hbe : (b == b') = false := beq_false_of_ne (Ne.symm hne)
        simp [hlt, childLookup, hbe]
      · have hbe1 : (b == b0) = false := beq_false_of_ne heq
        by_cases h0 : b0 = b'
        · subst h0; simp [hlt, hbe1, childLookup]
        · have hbe0 : (b0 == b') = false := beq_false_of_ne h0
          simp [hlt, hbe1, childLookup, hbe0, ih]

theorem mem_childInsert_iff {children : List (Nat × α)} {b : Nat} {c : α} {p : Nat × α} :
    p ∈ childInsert children b c → p = (b, c) ∨ p ∈ children := by
  induction children with
  | nil =>
    simp [childInsert]
  | cons hd rest ih =>
    rcases hd with ⟨b0, c0⟩
    unfold childInsert
    by_cases hlt : b < b0
    · simp only [hlt, ↓reduceIte, List.mem_cons]
      intro hp
      rcases hp with rfl | rfl | hm
      · left; rfl
      · right; exact Or.inl rfl
      · right; exact Or.inr hm
    · by_cases heq : b = b0
      · subst heq
        simp only [hlt, ↓reduceIte, beq_self_eq_true, List.mem_cons]
        intro hp
        rcases hp with rfl | hm
        · left; rfl
        · right; exact Or.inr hm
      · have hbe : (b == b0) = false := beq_false_of_ne heq
        simp only [hlt, hbe, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        intro hp
        rcases hp with rfl | hm
        · right; exact Or.inl rfl
        · rcases ih hm with rfl | hm2
          · left; rfl
          · right; exact Or.inr hm2

theorem childInsert_preserves_sorted {children : List (Nat × α)}
    (hs : StrictlySortedBytes children) {b : Nat} (hb : b < 256) (c : α) :
    StrictlySortedBytes (childInsert children b c) := by
  induction children with
  | nil =>
    simp [childInsert, StrictlySortedBytes, hb]
  | cons hd rest ih =>
    rcases hd with ⟨b0, c0⟩
    rcases hs with ⟨hb0, hgt, hs_rest⟩
    unfold childInsert
    by_cases hlt : b < b0
    · simp only [hlt, ↓reduceIte, StrictlySortedBytes]
      refine ⟨hb, ?_, hb0, hgt, hs_rest⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hm
      · exact hlt
      · exact Nat.lt_trans hlt (hgt p hm)
    · by_cases heq : b = b0
      · subst heq
        simp only [hlt, ↓reduceIte, beq_self_eq_true, StrictlySortedBytes]
        exact ⟨hb, hgt, hs_rest⟩
      · have hbe : (b == b0) = false := beq_false_of_ne heq
        simp only [hlt, hbe, Bool.false_eq_true, ↓reduceIte, StrictlySortedBytes]
        refine ⟨hb0, ?_, ih hs_rest⟩
        intro p hp
        rcases mem_childInsert_iff hp with rfl | hm
        · omega
        · exact hgt p hm

theorem childLookup_delete_self (children : List (Nat × α)) (b : Nat) :
    childLookup (childDelete children b) b = none := by
  induction children with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨b0, c0⟩
    by_cases h0 : b0 = b
    · subst h0; simp [childDelete, ih]
    · have hbe : (b0 == b) = false := beq_false_of_ne h0
      simp [childDelete, childLookup, hbe, ih]

theorem childLookup_delete_other (children : List (Nat × α)) {b b' : Nat} (hne : b' ≠ b) :
    childLookup (childDelete children b) b' = childLookup children b' := by
  induction children with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨b0, c0⟩
    by_cases h0 : b0 = b
    · subst h0
      have hbe' : (b0 == b') = false := beq_false_of_ne (Ne.symm hne)
      simp [childDelete, childLookup, hbe', ih]
    · have hbe0 : (b0 == b) = false := beq_false_of_ne h0
      by_cases h1 : b0 = b'
      · subst h1; simp [childDelete, childLookup, hbe0]
      · have hbe1 : (b0 == b') = false := beq_false_of_ne h1
        simp [childDelete, childLookup, hbe0, hbe1, ih]

theorem mem_of_mem_childDelete {children : List (Nat × α)} {b : Nat} {p : Nat × α}
    (hp : p ∈ childDelete children b) : p ∈ children ∧ p.1 ≠ b := by
  induction children with
  | nil => simp [childDelete] at hp
  | cons hd rest ih =>
    rcases hd with ⟨b0, c0⟩
    by_cases h0 : b0 = b
    · subst h0
      simp only [childDelete, beq_self_eq_true, ↓reduceIte] at hp
      obtain ⟨hm, hne⟩ := ih hp
      exact ⟨List.mem_cons_of_mem _ hm, hne⟩
    · have hbe0 : (b0 == b) = false := beq_false_of_ne h0
      simp only [childDelete, hbe0, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hm
      · exact ⟨List.mem_cons_self .., h0⟩
      · obtain ⟨hm', hne⟩ := ih hm
        exact ⟨List.mem_cons_of_mem _ hm', hne⟩

theorem childDelete_preserves_sorted {children : List (Nat × α)}
    (hs : StrictlySortedBytes children) (b : Nat) :
    StrictlySortedBytes (childDelete children b) := by
  induction children with
  | nil => simp [childDelete, StrictlySortedBytes]
  | cons hd rest ih =>
    rcases hd with ⟨b0, c0⟩
    rcases hs with ⟨hb0, hgt, hs_rest⟩
    by_cases h0 : b0 = b
    · subst h0
      simp only [childDelete, beq_self_eq_true, ↓reduceIte]
      exact ih hs_rest
    · have hbe0 : (b0 == b) = false := beq_false_of_ne h0
      simp only [childDelete, hbe0, Bool.false_eq_true, ↓reduceIte, StrictlySortedBytes]
      refine ⟨hb0, ?_, ih hs_rest⟩
      intro p hp
      exact hgt p (mem_of_mem_childDelete hp).1

/-! ### 3. `Node48` 1-Based Index Table & `Node256` Direct Array Equivalence -/

/-- `Node48` representation: 256-entry 1-based index function (`0 = absent`, `idx+1 = children[idx]`). -/
structure Node48Rep (α : Type) where
  childIndex : Nat → Nat
  children : List α

def Node48Rep.lookup (n : Node48Rep α) (b : Nat) : Option α :=
  let idx := n.childIndex b
  if idx == 0 then none else n.children[idx - 1]?

/-- Converts a canonical sorted `(byte, child)` list into a `Node48Rep` with 1-based indexing. -/
def toNode48 (pairs : List (Nat × α)) : Node48Rep α :=
  { childIndex := fun b =>
      match pairs.findIdx? (fun p => p.1 == b) with
      | some i => i + 1
      | none => 0
    children := pairs.map Prod.snd }

/-- `Node256` direct lookup table (`b ↦ Option α`). -/
def toNode256 (pairs : List (Nat × α)) : Nat → Option α :=
  fun b => childLookup pairs b

theorem toNode48_lookup_eq (pairs : List (Nat × α)) (b : Nat) :
    (toNode48 pairs).lookup b = childLookup pairs b := by
  induction pairs with
  | nil => simp [toNode48, Node48Rep.lookup, childLookup]
  | cons hd rest ih =>
    rcases hd with ⟨b0, c0⟩
    by_cases heq : b0 = b
    · subst heq
      simp [toNode48, Node48Rep.lookup, childLookup, List.findIdx?_cons]
    · have hbe : (b0 == b) = false := beq_false_of_ne heq
      have hcl : childLookup ((b0, c0) :: rest) b = childLookup rest b := by
        simp [childLookup, hbe]
      rw [hcl, ← ih]
      simp only [toNode48, Node48Rep.lookup, List.findIdx?_cons, hbe, Bool.false_eq_true, ↓reduceIte]
      rcases hfi : List.findIdx? (fun p => p.1 == b) rest with _ | idx
      · simp [hfi]
      · simp [hfi]

theorem toNode256_lookup_eq (pairs : List (Nat × α)) (b : Nat) :
    toNode256 pairs b = childLookup pairs b := rfl

end Art

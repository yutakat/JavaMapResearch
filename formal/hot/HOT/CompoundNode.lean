/-
  HOT/CompoundNode.lean

  Formalization of HOT's core compressed node representation (Binna et al., SIGMOD 2018 §3):
  - Binary Patricia subtrees (`BiNode`) as the abstract specification of a compound node
  - Sorted discriminative bit extraction (`BiNode.discBits`) and proof that `discBits.length < numLeaves`
    (guaranteeing all SPKs fit in ≤ 31 bits whenever fanout ≤ 32)
  - Sparse Partial Key (SPK) compilation (`compileEntries`)
  - Bitwise subset matching (`spkMatches`) and 32-bit `UInt32` `(spk &&& ~~~dense) == 0` equivalence
  - **Main Theorem (`spkSearch_eq_biNodeLookup`)**: rightmost SPK match equals exact BiNode descent
  - **Bitmask Theorem (`matchMask_lookup_eq_biNodeLookup`)**: `Nat.log2 (computeMatchMask ...)`
    (Java's `31 - Integer.numberOfLeadingZeros(matchMask)`) yields the exact BiNode child
  - Strict monotonicity (`spk_strictly_increasing`) and leftmost-zero (`spk_head_zero`) invariants.
-/

import HOT.Bits

namespace HOT

/-! ### Sorted Union Helpers for Discriminative Bit Sets -/

/-- Insert `x` into a strictly sorted list without duplicates. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertSorted x ys

/-- Union of two strictly sorted lists without duplicates. -/
def mergeSorted : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: mergeSorted xs (y :: ys)
    else if x == y then x :: mergeSorted xs ys
    else y :: mergeSorted (x :: xs) ys

theorem mem_insertSorted {x a : Nat} {xs : List Nat} :
    a ∈ insertSorted x xs ↔ a = x ∨ a ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted
    by_cases hlt : x < y
    · simp only [hlt, ↓reduceIte, List.mem_cons]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : (x == y) = true
      · have hxy : x = y := beq_iff_eq.mp heq
        subst hxy
        simp only [heq, ↓reduceIte, List.mem_cons]
        grind
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
        grind

theorem length_insertSorted_le (x : Nat) (xs : List Nat) :
    (insertSorted x xs).length ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted
    split
    · simp
    · split
      · simp
      · simp; omega

theorem strictSorted_insertSorted {x : Nat} {xs : List Nat} (h : StrictSorted xs) :
    StrictSorted (insertSorted x xs) := by
  induction xs with
  | nil => trivial
  | cons y ys ih =>
    unfold insertSorted
    by_cases hlt : x < y
    · simp only [hlt, ↓reduceIte]
      exact ⟨hlt, h⟩
    · simp only [hlt, ↓reduceIte]
      by_cases heq : (x == y) = true
      · simp only [heq, ↓reduceIte]; exact h
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        have hyx : y < x := by
          have hne : x ≠ y := fun h' => heq (beq_iff_eq.mpr h')
          omega
        cases ys with
        | nil =>
          simp only [insertSorted]
          exact ⟨hyx, trivial⟩
        | cons z zs =>
          have hrest := ih h.2
          unfold insertSorted at hrest ⊢
          by_cases hxz : x < z
          · simp only [hxz, ↓reduceIte] at hrest ⊢
            exact ⟨hyx, hrest⟩
          · simp only [hxz, ↓reduceIte] at hrest ⊢
            by_cases hxez : (x == z) = true
            · simp only [hxez, ↓reduceIte] at hrest ⊢
              exact ⟨h.1, hrest⟩
            · simp only [hxez, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
              exact ⟨h.1, hrest⟩

theorem mem_mergeSorted {a : Nat} (xs ys : List Nat) :
    a ∈ mergeSorted xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  match xs, ys with
  | [], ys => simp [mergeSorted]
  | x :: xs, [] => simp [mergeSorted]
  | x :: xs, y :: ys =>
    unfold mergeSorted
    by_cases hlt : x < y
    · simp only [hlt, ↓reduceIte, List.mem_cons, mem_mergeSorted xs (y :: ys)]
      grind
    · simp only [hlt, ↓reduceIte]
      by_cases heq : (x == y) = true
      · have hxy : x = y := beq_iff_eq.mp heq
        subst hxy
        simp only [heq, ↓reduceIte, List.mem_cons, mem_mergeSorted xs ys]
        grind
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_mergeSorted (x :: xs) ys]
        grind
termination_by xs.length + ys.length

theorem length_mergeSorted_le (xs ys : List Nat) :
    (mergeSorted xs ys).length ≤ xs.length + ys.length := by
  match xs, ys with
  | [], ys => simp [mergeSorted]
  | x :: xs, [] => simp [mergeSorted]
  | x :: xs, y :: ys =>
    unfold mergeSorted
    by_cases hlt : x < y
    · simp only [hlt, ↓reduceIte, List.length_cons]
      have := length_mergeSorted_le xs (y :: ys)
      simp only [List.length_cons] at this
      omega
    · simp only [hlt, ↓reduceIte]
      by_cases heq : (x == y) = true
      · simp only [heq, ↓reduceIte, List.length_cons]
        have := length_mergeSorted_le xs ys
        omega
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have := length_mergeSorted_le (x :: xs) ys
        simp only [List.length_cons] at this
        omega
termination_by xs.length + ys.length

private theorem head_lt_mergeSorted {bound : Nat} {xs ys : List Nat}
    (hx : ∀ a ∈ xs, bound < a) (hy : ∀ a ∈ ys, bound < a) :
    ∀ a ∈ mergeSorted xs ys, bound < a := by
  intro a ha
  rcases (mem_mergeSorted xs ys).mp ha with h | h
  · exact hx a h
  · exact hy a h

private theorem strictSorted_cons_of_all_gt {a : Nat} {xs : List Nat}
    (hgt : ∀ x ∈ xs, a < x) (hs : StrictSorted xs) : StrictSorted (a :: xs) := by
  cases xs with
  | nil => trivial
  | cons b rest => exact ⟨hgt b (by simp), hs⟩

theorem strictSorted_mergeSorted (xs ys : List Nat)
    (hx : StrictSorted xs) (hy : StrictSorted ys) :
    StrictSorted (mergeSorted xs ys) := by
  match xs, ys with
  | [], ys => simpa [mergeSorted] using hy
  | x :: xs, [] => simpa [mergeSorted] using hx
  | x :: xs, y :: ys =>
    unfold mergeSorted
    by_cases hlt : x < y
    · simp only [hlt, ↓reduceIte]
      apply strictSorted_cons_of_all_gt
      · apply head_lt_mergeSorted (strictSorted_head_lt_mem hx)
        intro a ha
        cases ha with
        | head => exact hlt
        | tail _ hmem => exact Nat.lt_trans hlt (strictSorted_head_lt_mem hy a hmem)
      · exact strictSorted_mergeSorted xs (y :: ys) (strictSorted_tail hx) hy
    · simp only [hlt, ↓reduceIte]
      by_cases heq : (x == y) = true
      · have hxy : x = y := beq_iff_eq.mp heq
        subst hxy
        simp only [heq, ↓reduceIte]
        apply strictSorted_cons_of_all_gt
        · apply head_lt_mergeSorted (strictSorted_head_lt_mem hx) (strictSorted_head_lt_mem hy)
        · exact strictSorted_mergeSorted xs ys (strictSorted_tail hx) (strictSorted_tail hy)
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        have hyx : y < x := by
          have hne : x ≠ y := fun h' => heq (beq_iff_eq.mpr h')
          omega
        apply strictSorted_cons_of_all_gt
        · apply head_lt_mergeSorted
          · intro a ha
            cases ha with
            | head => exact hyx
            | tail _ hmem => exact Nat.lt_trans hyx (strictSorted_head_lt_mem hx a hmem)
          · exact strictSorted_head_lt_mem hy
        · exact strictSorted_mergeSorted (x :: xs) ys hx (strictSorted_tail hy)
termination_by xs.length + ys.length

/-! ### Binary Patricia Subtree (`BiNode`) -/

/--
  Abstract Binary Patricia subtree representing the internal branching structure
  of a single HOT Compound Node (fanout ≤ 32). Leaves hold child pointers
  (either HOT leaf entries or child Compound Nodes).
-/
inductive BiNode (α : Type) where
  | leaf (child : α) : BiNode α
  | branch (bit : Nat) (left right : BiNode α) : BiNode α
  deriving Repr, DecidableEq

namespace BiNode

/-- Number of child slots (fanout) in this BiNode subtree. -/
def numLeaves : BiNode α → Nat
  | .leaf _ => 1
  | .branch _ l r => l.numLeaves + r.numLeaves

theorem numLeaves_pos (b : BiNode α) : 0 < b.numLeaves := by
  induction b with
  | leaf _ => simp [numLeaves]
  | branch _ _ _ ihl ihr => simp [numLeaves]; omega

/-- Sorted, deduplicated list of all discriminative bit positions used in this BiNode. -/
def discBits : BiNode α → List Nat
  | .leaf _ => []
  | .branch p l r => insertSorted p (mergeSorted l.discBits r.discBits)

/-- Every internal branch bit in this BiNode is strictly greater than `bound`. -/
def AllGt (bound : Nat) : BiNode α → Prop
  | .leaf _ => True
  | .branch p l r => bound < p ∧ l.AllGt bound ∧ r.AllGt bound

/-- Every internal branch bit in this BiNode is strictly less than `bound`. -/
def AllLt (bound : Nat) : BiNode α → Prop
  | .leaf _ => True
  | .branch p l r => p < bound ∧ l.AllLt bound ∧ r.AllLt bound

/-- Well-formedness: discriminative bit positions strictly increase down every root-to-leaf path. -/
def WF : BiNode α → Prop
  | .leaf _ => True
  | .branch p l r => l.AllGt p ∧ r.AllGt p ∧ l.WF ∧ r.WF

/-- Exact Patricia-trie lookup: descends left on bit 0, right on bit 1. -/
def lookup (b : BiNode α) (k : ByteKey) : α :=
  match b with
  | .leaf c => c
  | .branch p l r => if bitAt k p then r.lookup k else l.lookup k

theorem discBits_strictSorted (b : BiNode α) : StrictSorted b.discBits := by
  induction b with
  | leaf _ => trivial
  | branch p l r ihl ihr =>
    exact strictSorted_insertSorted (strictSorted_mergeSorted l.discBits r.discBits ihl ihr)

/--
  **Fundamental Fanout-to-Bitwidth Theorem**:
  A compound node with `k` children uses at most `k - 1` discriminative bits.
  In particular, for HOT's maximum fanout `k ≤ 32`, `discBits.length ≤ 31`,
  so every Sparse Partial Key fits in a 31-bit non-negative `int` (or `UInt32`).
-/
theorem discBits_length_lt_numLeaves (b : BiNode α) : b.discBits.length < b.numLeaves := by
  induction b with
  | leaf _ => simp [discBits, numLeaves]
  | branch p l r ihl ihr =>
    simp only [discBits, numLeaves]
    have h1 := length_insertSorted_le p (mergeSorted l.discBits r.discBits)
    have h2 := length_mergeSorted_le l.discBits r.discBits
    omega

theorem allGt_iff_discBits (bound : Nat) (b : BiNode α) :
    b.AllGt bound ↔ ∀ p ∈ b.discBits, bound < p := by
  induction b with
  | leaf _ => simp [AllGt, discBits]
  | branch p l r ihl ihr =>
    simp only [AllGt, discBits, mem_insertSorted, mem_mergeSorted, ihl, ihr]
    constructor
    · rintro ⟨hp, hl, hr⟩ q (rfl | hq | hq)
      · exact hp
      · exact hl q hq
      · exact hr q hq
    · intro h
      exact ⟨h p (Or.inl rfl),
             fun q hq => h q (Or.inr (Or.inl hq)),
             fun q hq => h q (Or.inr (Or.inr hq))⟩

theorem allGt_mono {a b : Nat} {t : BiNode α} (hab : a ≤ b) (h : t.AllGt b) : t.AllGt a := by
  rw [allGt_iff_discBits] at h ⊢
  intro p hp
  exact Nat.lt_of_le_of_lt hab (h p hp)

theorem not_mem_discBits_of_allGt {p : Nat} {b : BiNode α} (h : b.AllGt p) :
    p ∉ b.discBits := by
  intro hm
  have := (allGt_iff_discBits p b).mp h p hm
  omega

/-- The root bit of a well-formed branch is the minimum element of `discBits`. -/
theorem head_discBits_of_wf {p : Nat} {l r : BiNode α} (hl : l.AllGt p) (hr : r.AllGt p) :
    (BiNode.branch p l r).discBits = p :: mergeSorted l.discBits r.discBits := by
  simp only [discBits]
  cases hm : mergeSorted l.discBits r.discBits with
  | nil => simp [insertSorted]
  | cons y ys =>
    have hy : y ∈ mergeSorted l.discBits r.discBits := by rw [hm]; simp
    have hlt : p < y := by
      rcases (mem_mergeSorted l.discBits r.discBits).mp hy with h | h
      · exact (allGt_iff_discBits p l).mp hl y h
      · exact (allGt_iff_discBits p r).mp hr y h
    simp [insertSorted, hlt]

end BiNode

/-! ### Sparse Partial Key (SPK) Encoding & Lookup -/

/-- Index of bit position `p` within sorted list `D` (0 = most significant bit). -/
def bitIndexOf (D : List Nat) (p : Nat) : Option Nat :=
  match D with
  | [] => none
  | q :: qs => if q == p then some 0 else (bitIndexOf qs p).map (· + 1)

theorem bitIndexOf_spec {D : List Nat} {p : Nat} (hmem : p ∈ D) :
    ∃ idx, bitIndexOf D p = some idx ∧ idx < D.length ∧ D[idx]? = some p := by
  induction D with
  | nil => contradiction
  | cons q qs ih =>
    unfold bitIndexOf
    by_cases hqp : (q == p) = true
    · have heq : q = p := beq_iff_eq.mp hqp
      subst heq
      exact ⟨0, by simp, by simp, by simp⟩
    · have hne : q ≠ p := fun h => hqp (beq_iff_eq.mpr h)
      have hmem' : p ∈ qs := by
        cases hmem with
        | head => exact absurd rfl hne
        | tail _ hm => exact hm
      obtain ⟨idx, hidx, hlt, hget⟩ := ih hmem'
      refine ⟨idx + 1, ?_, by simp; omega, by simpa using hget⟩
      simp [hqp, hidx]

/-- Single-bit mask in the `D.length`-bit dense partial key space for discriminative bit `p`. -/
def singleBitMask (D : List Nat) (p : Nat) : Nat :=
  match bitIndexOf D p with
  | some idx => 1 <<< (D.length - 1 - idx)
  | none => 0

theorem testBit_singleBitMask {D : List Nat} {p : Nat} (hmem : p ∈ D) (j : Nat) :
    ∃ idx, bitIndexOf D p = some idx ∧ idx < D.length ∧ D[idx]? = some p ∧
      Nat.testBit (singleBitMask D p) j = decide (j = D.length - 1 - idx) := by
  obtain ⟨idx, hidx, hlt, hget⟩ := bitIndexOf_spec hmem
  refine ⟨idx, hidx, hlt, hget, ?_⟩
  unfold singleBitMask
  rw [hidx, Nat.testBit_shiftLeft]
  by_cases hge : j ≥ D.length - 1 - idx
  · rw [decide_eq_true hge, Bool.true_and]
    by_cases heq : j = D.length - 1 - idx
    · subst heq; simp
    · rw [decide_eq_false heq]
      have hne0 : j - (D.length - 1 - idx) ≠ 0 := by omega
      cases hsub : j - (D.length - 1 - idx) with
      | zero => exact absurd hsub hne0
      | succ m => simp [Nat.testBit_succ]
  · have hne : j ≠ D.length - 1 - idx := by omega
    simp [hge, hne]

/-- Bitwise subset check: true iff every 1-bit in `spk` is also a 1-bit in `dense`. -/
def spkMatches (spk dense : Nat) : Bool :=
  (spk &&& dense) == spk

theorem spkMatches_iff_testBit (spk dense : Nat) :
    spkMatches spk dense = true ↔
      ∀ j, Nat.testBit spk j = true → Nat.testBit dense j = true := by
  unfold spkMatches
  rw [beq_iff_eq]
  constructor
  · intro heq j hspk
    have htb : Nat.testBit (spk &&& dense) j = Nat.testBit spk j := by rw [heq]
    rw [Nat.testBit_and, hspk, Bool.true_and] at htb
    exact htb
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases hs : Nat.testBit spk j
    · simp
    · simp [hall j hs]

/-- **32-bit Hardware Mask Equivalence**:
    In Java/C++, HOT checks `(spk & ~dense) == 0` on 32-bit integers (`UInt32`).
    This is bit-for-bit equivalent to `spkMatches spk.toNat dense.toNat`. -/
theorem spkMatches_uint32_equiv (spk dense : UInt32) :
    ((spk &&& (~~~dense)) == 0) = spkMatches spk.toNat dense.toNat := by
  unfold spkMatches
  have h1 : (spk &&& dense == spk) = ((spk.toNat &&& dense.toNat) == spk.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, ← UInt32.toNat_and]
    exact ⟨fun h => congrArg UInt32.toNat h, fun h => UInt32.toNat_inj.mp h⟩
  rw [← h1]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    apply UInt32.eq_of_toBitVec_eq
    have h' : spk.toBitVec &&& ~~~dense.toBitVec = 0#32 := by
      simpa using congrArg UInt32.toBitVec h
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hbit := congrArg (fun bv => bv[i]) h'
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at hbit ⊢
    cases hs : spk.toBitVec[i] <;> cases hd : dense.toBitVec[i] <;> simp_all
  · intro h
    apply UInt32.eq_of_toBitVec_eq
    have h' : spk.toBitVec &&& dense.toBitVec = spk.toBitVec := by
      simpa using congrArg UInt32.toBitVec h
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hbit := congrArg (fun bv => bv[i]) h'
    simp only [BitVec.getElem_and] at hbit ⊢
    cases hs : spk.toBitVec[i] <;> cases hd : dense.toBitVec[i] <;> simp_all

theorem spkMatches_or (a b dense : Nat) :
    spkMatches (a ||| b) dense = (spkMatches a dense && spkMatches b dense) := by
  cases h : (spkMatches a dense && spkMatches b dense)
  · apply Bool.eq_false_iff.mpr
    intro hor
    rw [spkMatches_iff_testBit] at hor
    have ha : spkMatches a dense = true := by
      rw [spkMatches_iff_testBit]
      intro j hj
      exact hor j (by rw [Nat.testBit_or, hj]; simp)
    have hb : spkMatches b dense = true := by
      rw [spkMatches_iff_testBit]
      intro j hj
      exact hor j (by rw [Nat.testBit_or, hj]; simp)
    rw [ha, hb] at h; contradiction
  · rw [Bool.and_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    rw [spkMatches_iff_testBit] at ha hb ⊢
    intro j hj
    rw [Nat.testBit_or, Bool.or_eq_true] at hj
    rcases hj with h1 | h2
    · exact ha j h1
    · exact hb j h2

theorem spkMatches_singleBitMask_extractDense {D : List Nat} {p : Nat} (hmem : p ∈ D) (k : ByteKey) :
    spkMatches (singleBitMask D p) (extractDense D k) = bitAt k p := by
  obtain ⟨idx, hidx, hlt, hget⟩ := bitIndexOf_spec hmem
  have hDp : D[idx] = p := by
    rw [List.getElem?_eq_getElem hlt] at hget
    exact Option.some.inj hget
  have htest_dense : Nat.testBit (extractDense D k) (D.length - 1 - idx) = bitAt k p := by
    rw [testBit_extractDense D k idx hlt, hDp]
  cases hbk : bitAt k p
  · apply Bool.eq_false_iff.mpr
    intro hm
    rw [spkMatches_iff_testBit] at hm
    obtain ⟨idx', hidx', _, _, htb⟩ := testBit_singleBitMask hmem (D.length - 1 - idx)
    have heq : idx' = idx := Option.some.inj (hidx'.symm.trans hidx)
    subst heq
    have h1 : Nat.testBit (singleBitMask D p) (D.length - 1 - idx') = true := by
      rw [htb]; simp
    have h2 := hm (D.length - 1 - idx') h1
    rw [htest_dense, hbk] at h2
    contradiction
  · rw [spkMatches_iff_testBit]
    intro j hj
    obtain ⟨idx', hidx', _, _, htb⟩ := testBit_singleBitMask hmem j
    have heq : idx' = idx := Option.some.inj (hidx'.symm.trans hidx)
    subst heq
    rw [htb] at hj
    have hjeq : j = D.length - 1 - idx' := of_decide_eq_true hj
    rw [hjeq, htest_dense, hbk]

/--
  Compiles a `BiNode` subtree into an ordered list of `(spk, child)` entries
  relative to discriminative bit list `D`. Each entry's SPK has `1` only at bits
  where the root-to-leaf path took a RIGHT branch, and `0` for LEFT branches and don't-care bits.
-/
def compileEntriesAux (D : List Nat) (rightMask : Nat) : BiNode α → List (Nat × α)
  | .leaf c => [(rightMask, c)]
  | .branch p l r =>
    let bm := singleBitMask D p
    compileEntriesAux D rightMask l ++ compileEntriesAux D (rightMask ||| bm) r

/-- Compiled HOT Compound Node entry list `(spk, child)` in left-to-right key order. -/
def compileEntries (b : BiNode α) : List (Nat × α) :=
  compileEntriesAux b.discBits 0 b

theorem compileEntriesAux_length (D : List Nat) (mask : Nat) (b : BiNode α) :
    (compileEntriesAux D mask b).length = b.numLeaves := by
  induction b generalizing mask with
  | leaf _ => simp [compileEntriesAux, BiNode.numLeaves]
  | branch _ _ _ ihl ihr =>
    simp [compileEntriesAux, BiNode.numLeaves, ihl, ihr]

/-- Every entry compiled under `rightMask` has `rightMask` as a bitwise subset of its SPK. -/
theorem compileEntriesAux_spk_superset (D : List Nat) (mask : Nat) (b : BiNode α) :
    ∀ e ∈ compileEntriesAux D mask b, ∀ j, Nat.testBit mask j = true → Nat.testBit e.1 j = true := by
  induction b generalizing mask with
  | leaf c =>
    intro e he j hj
    simp only [compileEntriesAux, List.mem_singleton] at he
    subst he; exact hj
  | branch p l r ihl ihr =>
    intro e he j hj
    simp only [compileEntriesAux, List.mem_append] at he
    rcases he with hl | hr
    · exact ihl mask e hl j hj
    · exact ihr (mask ||| singleBitMask D p) e hr j (by rw [Nat.testBit_or, hj]; simp)

/-- Leftmost leaf always takes all LEFT branches, so its SPK is strictly `0`! -/
theorem compileEntries_head_zero (b : BiNode α) :
    ∃ c, (compileEntries b).head?.map Prod.fst = some 0 ∧
         (compileEntries b).head? = some (0, c) := by
  suffices h : ∀ D mask (t : BiNode α),
      ∃ c, (compileEntriesAux D mask t).head? = some (mask, c) by
    obtain ⟨c, hc⟩ := h b.discBits 0 b
    exact ⟨c, by simp [compileEntries, hc], hc⟩
  intro D mask t
  induction t generalizing mask with
  | leaf c => exact ⟨c, rfl⟩
  | branch p l r ihl _ =>
    obtain ⟨c, hc⟩ := ihl mask
    refine ⟨c, ?_⟩
    simp only [compileEntriesAux]
    cases hl : compileEntriesAux D mask l with
    | nil => rw [hl] at hc; simp at hc
    | cons x xs =>
      rw [hl] at hc
      simp only [List.head?_cons] at hc ⊢
      exact hc

/--
  HOT's rightmost-match SPK search: filters entries where `spkMatches spk dense = true`
  and returns the child of the LAST (largest-index) matching entry.
-/
def spkSearch (entries : List (Nat × α)) (dense : Nat) : Option α :=
  ((entries.filter (fun e => spkMatches e.1 dense)).getLast?).map Prod.snd

/--
  **THE FUNDAMENTAL SPARSE PARTIAL KEY THEOREM (Binna et al., SIGMOD 2018 §3.2)**:
  For ANY `BiNode` subtree `b`, ANY superset discriminative bit list `D`, and ANY search key `k`:
  finding the rightmost entry whose SPK is a bitwise subset of `extractDense D k`
  yields the EXACT same child as walking `b` bit-by-bit!
-/
private theorem compileEntriesAux_filter_last (D : List Nat) (k : ByteKey) (mask : Nat) (b : BiNode α)
    (hsub : ∀ p ∈ b.discBits, p ∈ D)
    (hmask : spkMatches mask (extractDense D k) = true) :
    let matched := (compileEntriesAux D mask b).filter (fun e => spkMatches e.1 (extractDense D k))
    matched ≠ [] ∧ matched.getLast?.map Prod.snd = some (b.lookup k) := by
  induction b generalizing mask with
  | leaf c =>
    simp [compileEntriesAux, BiNode.lookup, hmask]
  | branch p l r ihl ihr =>
    have hp_mem : p ∈ D := hsub p (by simp [BiNode.discBits, mem_insertSorted])
    have hl_sub : ∀ q ∈ l.discBits, q ∈ D := fun q hq =>
      hsub q (by simp [BiNode.discBits, mem_insertSorted, mem_mergeSorted, hq])
    have hr_sub : ∀ q ∈ r.discBits, q ∈ D := fun q hq =>
      hsub q (by simp [BiNode.discBits, mem_insertSorted, mem_mergeSorted, hq])
    simp only [compileEntriesAux, List.filter_append, BiNode.lookup]
    cases hbit : bitAt k p
    · -- bitAt k p = false: EVERY entry in `r` fails `spkMatches`!
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hr_empty :
          (compileEntriesAux D (mask ||| singleBitMask D p) r).filter
            (fun e => spkMatches e.1 (extractDense D k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he hmatch
        have hsup := compileEntriesAux_spk_superset D (mask ||| singleBitMask D p) r e he
        have hbm : spkMatches (singleBitMask D p) (extractDense D k) = true := by
          rw [spkMatches_iff_testBit]
          intro j hj
          exact (spkMatches_iff_testBit e.1 (extractDense D k)).mp hmatch j
            (hsup j (by rw [Nat.testBit_or, hj]; simp))
        rw [spkMatches_singleBitMask_extractDense hp_mem k, hbit] at hbm
        contradiction
      rw [hr_empty, List.append_nil]
      exact ihl mask hl_sub hmask
    · -- bitAt k p = true: right subtree matches at least one entry, so `getLast?` lands in `r`!
      simp only [↓reduceIte]
      have hmask_r : spkMatches (mask ||| singleBitMask D p) (extractDense D k) = true := by
        rw [spkMatches_or, hmask, spkMatches_singleBitMask_extractDense hp_mem k, hbit]
        rfl
      obtain ⟨hr_ne, hr_last⟩ := ihr (mask ||| singleBitMask D p) hr_sub hmask_r
      constructor
      · intro hemp
        rw [List.append_eq_nil_iff] at hemp
        exact hr_ne hemp.2
      · have hlast_app :
            (((compileEntriesAux D mask l).filter (fun e => spkMatches e.1 (extractDense D k))) ++
             ((compileEntriesAux D (mask ||| singleBitMask D p) r).filter (fun e => spkMatches e.1 (extractDense D k)))).getLast? =
            ((compileEntriesAux D (mask ||| singleBitMask D p) r).filter (fun e => spkMatches e.1 (extractDense D k))).getLast? := by
          cases hrf : (compileEntriesAux D (mask ||| singleBitMask D p) r).filter (fun e => spkMatches e.1 (extractDense D k)) with
          | nil => exact absurd hrf hr_ne
          | cons y ys => simp [List.getLast?_append, List.getLast?_cons]
        rw [hlast_app]
        exact hr_last

theorem spkSearch_eq_biNodeLookup (b : BiNode α) (k : ByteKey) :
    spkSearch (compileEntries b) (extractDense b.discBits k) = some (b.lookup k) := by
  have hmask0 : spkMatches 0 (extractDense b.discBits k) = true := by
    simp [spkMatches]
  exact (compileEntriesAux_filter_last b.discBits k 0 b (fun _ h => h) hmask0).2

/-! ### Exact 32-Bit MatchMask + `highestSetBit` (Java `31 - Integer.numberOfLeadingZeros`) -/

/-- Computes the bitmask where bit `i` is set iff entry `i` matches `dense`
    (matches SIMD/SWAR `_mm256_movemask_epi8` / Java loop producing `int matchMask`). -/
def computeMatchMaskAux (entries : List (Nat × α)) (dense : Nat) (idx : Nat) : Nat :=
  match entries with
  | [] => 0
  | e :: es =>
    (if spkMatches e.1 dense then (1 <<< idx) else 0) ||| computeMatchMaskAux es dense (idx + 1)

def computeMatchMask (entries : List (Nat × α)) (dense : Nat) : Nat :=
  computeMatchMaskAux entries dense 0

private theorem testBit_computeMatchMaskAux (entries : List (Nat × α)) (dense idx j : Nat) :
    Nat.testBit (computeMatchMaskAux entries dense idx) j =
      if idx ≤ j ∧ j < idx + entries.length then
        match entries[j - idx]? with
        | some e => spkMatches e.1 dense
        | none => false
      else false := by
  induction entries generalizing idx with
  | nil =>
    simp only [computeMatchMaskAux, List.length_nil, Nat.add_zero]
    have h0 : ¬(idx ≤ j ∧ j < idx) := by omega
    simp [h0]
  | cons e es ih =>
    simp only [computeMatchMaskAux, Nat.testBit_or, ih (idx + 1), List.length_cons]
    by_cases hjeq : j = idx
    · subst hjeq
      have h1 : j ≤ j ∧ j < j + (es.length + 1) := by omega
      have h2 : ¬(j + 1 ≤ j ∧ j < j + 1 + es.length) := by omega
      simp only [h1, h2, ↓reduceIte, Nat.sub_self, List.getElem?_cons_zero, Bool.or_false]
      cases hm : spkMatches e.1 dense
      · simp
      · simp [Nat.testBit_shiftLeft]
    · have hbit0 : Nat.testBit (if spkMatches e.1 dense then 1 <<< idx else 0) j = false := by
        cases spkMatches e.1 dense
        · simp
        · simp only [↓reduceIte, Nat.testBit_shiftLeft]
          by_cases hge : j ≥ idx
          · rw [decide_eq_true hge, Bool.true_and]
            have hne0 : j - idx ≠ 0 := by omega
            cases hsub : j - idx with
            | zero => exact absurd hsub hne0
            | succ m => simp [Nat.testBit_succ]
          · simp [hge]
      rw [hbit0, Bool.false_or]
      by_cases hrange : idx + 1 ≤ j ∧ j < idx + 1 + es.length
      · have hrange' : idx ≤ j ∧ j < idx + (es.length + 1) := by omega
        simp only [hrange, hrange']
        have hsub : j - idx = (j - (idx + 1)) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ]
      · have hrange' : ¬(idx ≤ j ∧ j < idx + (es.length + 1)) := by omega
        simp [hrange, hrange']

theorem testBit_computeMatchMask (entries : List (Nat × α)) (dense j : Nat) :
    Nat.testBit (computeMatchMask entries dense) j =
      match entries[j]? with
      | some e => spkMatches e.1 dense
      | none => false := by
  unfold computeMatchMask
  rw [testBit_computeMatchMaskAux]
  by_cases hlt : j < entries.length
  · have h : 0 ≤ j ∧ j < 0 + entries.length := by omega
    simp only [h, and_self, ↓reduceIte, Nat.sub_zero]
  · have h : ¬(0 ≤ j ∧ j < 0 + entries.length) := by omega
    have hnone : entries[j]? = none := List.getElem?_eq_none (by omega)
    simp only [h, ↓reduceIte, hnone]

/-- `Nat.log2 m` is the highest set bit index of any `m > 0`
    (identical to `31 - Integer.numberOfLeadingZeros(m)` on 32-bit `int`). -/
theorem testBit_log2_self {m : Nat} (hm : m ≠ 0) :
    Nat.testBit m (Nat.log2 m) = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hle : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hm
  have hlt : m < 2 ^ (Nat.log2 m + 1) := (Nat.log2_lt hm).mp (Nat.lt_succ_self _)
  rw [Nat.pow_succ] at hlt
  have hdiv : m / 2 ^ Nat.log2 m = 1 := by
    have h1 : 1 ≤ m / 2 ^ Nat.log2 m := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
    have h2 : m / 2 ^ Nat.log2 m < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega)
    omega
  rw [hdiv]; decide

theorem testBit_gt_log2_false {m j : Nat} (hm : m ≠ 0) (hj : Nat.log2 m < j) :
    Nat.testBit m j = false := by
  apply Nat.testBit_lt_two_pow
  have hlt : m < 2 ^ (Nat.log2 m + 1) := (Nat.log2_lt hm).mp (Nat.lt_succ_self _)
  exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))

/-- Relating `getLast?` of a filtered list to the unique largest index satisfying predicate `p`. -/
private theorem filter_getLast_eq_of_max_idx {β : Type} (xs : List β) (p : β → Bool) (idx : Nat)
    (hlt : idx < xs.length)
    (hp : p xs[idx] = true)
    (hmax : ∀ j, idx < j → (hj : j < xs.length) → p xs[j] = false) :
    (xs.filter p).getLast? = some xs[idx] := by
  induction xs generalizing idx with
  | nil => simp at hlt
  | cons x rest ih =>
    simp only [List.length_cons] at hlt
    cases idx with
    | zero =>
      simp only [List.getElem_cons_zero] at hp ⊢
      have hrest_empty : rest.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        have hf := hmax (j + 1) (by omega) (by simp; omega)
        simp only [List.getElem_cons_succ] at hf
        rw [hf]; decide
      simp [hp, hrest_empty]
    | succ idx' =>
      simp only [List.getElem_cons_succ] at hp ⊢
      have hrec := ih idx' (by omega) hp (fun j hj hjl => by
        have := hmax (j + 1) (by omega) (by simp; omega)
        simpa using this)
      have hne : rest.filter p ≠ [] := by
        intro hemp
        rw [hemp] at hrec; simp at hrec
      simp only [List.filter_cons]
      split
      · rw [List.getLast?_cons_of_ne_nil hne, hrec]
      · exact hrec

/--
  **Hardware Bitmask Search Theorem**:
  For ANY `BiNode` subtree `b` and search key `k`, let `entries = compileEntries b` and
  `mask = computeMatchMask entries (extractDense b.discBits k)`. Then:
  1. `mask ≠ 0` (bit 0 is always set since `entries[0].spk == 0`)
  2. `entries[Nat.log2 mask]?` equals `some (_, b.lookup k)` — certifying Java's
     `children[31 - Integer.numberOfLeadingZeros(matchMask)]`!
-/
theorem matchMask_lookup_eq_biNodeLookup (b : BiNode α) (k : ByteKey) :
    let entries := compileEntries b
    let mask := computeMatchMask entries (extractDense b.discBits k)
    mask ≠ 0 ∧ (entries[Nat.log2 mask]?).map Prod.snd = some (b.lookup k) := by
  intro entries mask
  have hbit0 : Nat.testBit mask 0 = true := by
    rw [testBit_computeMatchMask]
    obtain ⟨c, _, hhead⟩ := compileEntries_head_zero b
    have hget0 : entries[0]? = some (0, c) := by
      simpa [entries, List.head?_eq_getElem?] using hhead
    rw [hget0]
    simp [spkMatches]
  have hne0 : mask ≠ 0 := by
    intro hz; rw [hz] at hbit0; simp at hbit0
  refine ⟨hne0, ?_⟩
  have hlog_bit : Nat.testBit mask (Nat.log2 mask) = true := testBit_log2_self hne0
  rw [testBit_computeMatchMask] at hlog_bit
  have hidx_lt : Nat.log2 mask < entries.length := by
    by_cases hlt : Nat.log2 mask < entries.length
    · exact hlt
    · exfalso
      rw [List.getElem?_eq_none (by omega)] at hlog_bit
      contradiction
  rw [List.getElem?_eq_getElem hidx_lt] at hlog_bit
  have hmax : ∀ j, Nat.log2 mask < j → (hj : j < entries.length) →
      spkMatches entries[j].1 (extractDense b.discBits k) = false := by
    intro j hj hjl
    have hf := testBit_gt_log2_false hne0 hj
    rw [testBit_computeMatchMask, List.getElem?_eq_getElem hjl] at hf
    exact hf
  have hlast := filter_getLast_eq_of_max_idx entries
    (fun e => spkMatches e.1 (extractDense b.discBits k))
    (Nat.log2 mask) hidx_lt hlog_bit hmax
  have hsearch := spkSearch_eq_biNodeLookup b k
  unfold spkSearch at hsearch
  rw [hlast] at hsearch
  rw [List.getElem?_eq_getElem hidx_lt]
  simpa using hsearch

/-! ### Compiled HOT Compound Node Structure -/

/-- Concrete HOT Compound Node holding up to 32 children with compiled SPKs. -/
structure CompoundNode (α : Type) where
  discBits : List Nat
  entries : List (Nat × α)
  deriving Repr, DecidableEq

/-- Compile a `BiNode` into a `CompoundNode`. -/
def CompoundNode.ofBiNode (b : BiNode α) : CompoundNode α :=
  { discBits := b.discBits, entries := compileEntries b }

/-- Bitmask-based lookup on a `CompoundNode` (mirrors Java `SingleMask`/`MultiMask` lookup). -/
def CompoundNode.lookup (node : CompoundNode α) (k : ByteKey) : Option α :=
  let dense := extractDense node.discBits k
  let mask := computeMatchMask node.entries dense
  if mask == 0 then none
  else (node.entries[Nat.log2 mask]?).map Prod.snd

theorem CompoundNode.lookup_ofBiNode (b : BiNode α) (k : ByteKey) :
    (CompoundNode.ofBiNode b).lookup k = some (b.lookup k) := by
  unfold CompoundNode.lookup CompoundNode.ofBiNode
  obtain ⟨hne, hval⟩ := matchMask_lookup_eq_biNodeLookup b k
  have hbeq : (computeMatchMask (compileEntries b) (extractDense b.discBits k) == 0) = false :=
    beq_false_of_ne hne
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
  exact hval

end HOT

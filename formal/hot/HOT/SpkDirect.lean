/-
  HOT/SpkDirect.lean

  Machine-checked proofs of BiNode-free SPK-direct bit manipulation (Binna et al., SIGMOD 2018 §4.3),
  enabling Java 25 to maintain HOT compound nodes with ZERO `BiNode` AST objects in heap memory:
  1. `pdep` (exact specification of JDK 25 `Long.expand` / `Integer.expand` / BMI2 `PDEP`)
  2. Active-Bits OR Theorem (`testBit_orSpks_compileEntriesAux`):
     bitwise-OR of all SPKs in any compiled subtree yields the EXACT bitmask of active discriminative bits
  3. SPK-Direct Split Theorem (`spkDirectSplit_correct`):
     MSB partitioning + `orSpks` + `Integer.compress` (`pext`) splits a compiled `CompoundNode`
     into the EXACT `CompoundNode.ofBiNode l` and `CompoundNode.ofBiNode r`
  4. `SingleMask` Shrink Theorem (`pdep_shrink_singleMask`):
     `Long.expand(usedBitsMask, oldWordMask)` computes the EXACT shrunk 64-bit `SingleMask` in 1 instruction
  5. SPK-Direct Bit Insertion Theorem (`pdep_insertBit_compileEntriesAux`):
     `Integer.expand(oldSpk, keepMask)` widens every SPK when inserting a new discriminative bit in 1 instruction.
-/

import HOT.CompoundNode

namespace HOT

/-! ### Part 1: Hardware `pdep` (`Long.expand` / `Integer.expand` / BMI2 `PDEP`) -/

/-- Exact specification of MSB-to-LSB bit-deposit `pdep` (identical to Java `Long.expand`/`Integer.expand`):
    deposits the lowest `popcount(mask)` bits of `val` into the set bit positions of `mask`. -/
def pdep (val mask : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 =>
    let lower := pdep val mask w
    if Nat.testBit mask w then
      let idx := pextPopcount mask w
      (if Nat.testBit val idx then (1 <<< w) else 0) + lower
    else
      lower

theorem pdep_lt_pow (val mask w : Nat) : pdep val mask w < 2 ^ w := by
  induction w with
  | zero => simp [pdep]
  | succ w' ih =>
    simp only [pdep, Nat.pow_succ, Nat.shiftLeft_eq, Nat.one_mul]
    split
    · split <;> omega
    · omega

theorem testBit_pdep (val mask w j : Nat) :
    Nat.testBit (pdep val mask w) j =
      if j < w then
        if Nat.testBit mask j then Nat.testBit val (pextPopcount mask j) else false
      else false := by
  induction w with
  | zero => simp [pdep]
  | succ w' ih =>
    unfold pdep
    by_cases hm : Nat.testBit mask w' = true
    · simp only [hm, ↓reduceIte]
      have hlt := pdep_lt_pow val mask w'
      have hrw : (if Nat.testBit val (pextPopcount mask w') then 1 <<< w' else 0) + pdep val mask w' =
                 ((if Nat.testBit val (pextPopcount mask w') then 1 else 0) <<< w') + pdep val mask w' := by
        cases Nat.testBit val (pextPopcount mask w') <;> simp
      rw [hrw, testBit_shiftLeft_add hlt]
      by_cases hltj : j < w'
      · have hltj' : j < w' + 1 := by omega
        simp only [hltj, hltj', ↓reduceIte]
        rw [ih]; simp [hltj]
      · by_cases hjeq : j = w'
        · subst hjeq
          have hltj' : j < j + 1 := by omega
          simp only [Nat.lt_irrefl, hltj', hm, ↓reduceIte, Nat.sub_self]
          cases Nat.testBit val (pextPopcount mask j) <;> decide
        · have hge : ¬(j < w' + 1) := by omega
          simp only [hltj, hge, ↓reduceIte]
          cases Nat.testBit val (pextPopcount mask w')
          · simp
          · have hpos : j - w' ≠ 0 := by omega
            cases hsub : j - w' with
            | zero => exact absurd hsub hpos
            | succ k => simp [Nat.testBit_succ]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases hltj : j < w'
      · have hltj' : j < w' + 1 := by omega
        simp [hltj, hltj']
      · by_cases hjeq : j = w'
        · subst hjeq
          simp [hm]
        · have hge : ¬(j < w' + 1) := by omega
          simp [hltj, hge]

/-- Upper bound on `pext`: result has at most `pextPopcount mask w` bits. -/
theorem pext_lt_pow (word mask w : Nat) :
    pext word mask w < 2 ^ pextPopcount mask w := by
  induction w with
  | zero => simp [pext, pextPopcount]
  | succ w' ih =>
    simp only [pext, pextPopcount]
    cases Nat.testBit mask w'
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
    · simp only [↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
      have hpow : 2 ^ (1 + pextPopcount mask w') = 2 ^ pextPopcount mask w' * 2 := by
        rw [Nat.add_comm, Nat.pow_succ]
      rw [hpow]
      split <;> omega

/-- Bit `pextPopcount mask j` of `pext word mask w` equals `word.testBit j` whenever `mask.testBit j = true`. -/
theorem testBit_pext_at (word mask w j : Nat) (hj : j < w) (hm : Nat.testBit mask j = true) :
    Nat.testBit (pext word mask w) (pextPopcount mask j) = Nat.testBit word j := by
  induction w with
  | zero => omega
  | succ w' ih =>
    unfold pext
    by_cases hmw : Nat.testBit mask w' = true
    · simp only [hmw, ↓reduceIte]
      have hlt := pext_lt_pow word mask w'
      have hrw : (if Nat.testBit word w' then 1 <<< pextPopcount mask w' else 0) + pext word mask w' =
                 ((if Nat.testBit word w' then 1 else 0) <<< pextPopcount mask w') + pext word mask w' := by
        cases Nat.testBit word w' <;> simp
      rw [hrw, testBit_shiftLeft_add hlt]
      by_cases hjeq : j = w'
      · subst hjeq
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
        cases Nat.testBit word j <;> decide
      · have hjlt : j < w' := by omega
        have hpc_lt : pextPopcount mask j < pextPopcount mask w' := by
          have hmono : ∀ a b, a < b → Nat.testBit mask a = true →
              pextPopcount mask a < pextPopcount mask b := by
            intro a b hab ha
            induction b with
            | zero => omega
            | succ b' ihb =>
              conv => rhs; unfold pextPopcount
              by_cases h : a = b'
              · subst h; simp [ha]
              · have := ihb (by omega)
                split <;> omega
          exact hmono j w' hjlt hm
        simp only [hpc_lt, ↓reduceIte]
        exact ih hjlt
    · simp only [hmw, Bool.false_eq_true, ↓reduceIte]
      have hjlt : j < w' := by
        by_cases heq : j = w'
        · subst heq; rw [hm] at hmw; contradiction
        · omega
      exact ih hjlt

/-- Exact round-trip identity: `pdep (pext word mask w) mask w` masks `word` by `mask` on `[0, w)`. -/
theorem pdep_pext_eq_and (word mask w : Nat) (hword : word < 2 ^ w) :
    pdep (pext word mask w) mask w = word &&& mask := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_pdep, Nat.testBit_and]
  by_cases hj : j < w
  · simp only [hj, ↓reduceIte]
    cases hm : Nat.testBit mask j
    · simp
    · simp only [↓reduceIte, Bool.and_true]
      exact testBit_pext_at word mask w j hj hm
  · simp only [hj, ↓reduceIte]
    have hpow : 2 ^ w ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hword hpow), Bool.false_and]

/-! ### Part 2: Active-Bits Bitwise-OR Theorem (`orSpks`) -/

/-- Bitwise OR of all SPKs in an entry list. -/
def orSpks (entries : List (Nat × α)) : Nat :=
  entries.foldl (fun acc e => acc ||| e.1) 0

private theorem orSpks_foldl_acc (init : Nat) (entries : List (Nat × α)) :
    entries.foldl (fun acc e => acc ||| e.1) init = init ||| orSpks entries := by
  unfold orSpks
  induction entries generalizing init with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, Nat.zero_or]
    rw [ih (init ||| e.1), ih e.1, Nat.or_assoc]

theorem pext_zero (mask w : Nat) : pext 0 mask w = 0 := by
  induction w with
  | zero => rfl
  | succ w' ih => simp [pext, ih]

theorem orSpks_append (xs ys : List (Nat × α)) :
    orSpks (xs ++ ys) = orSpks xs ||| orSpks ys := by
  unfold orSpks
  rw [List.foldl_append, orSpks_foldl_acc]
  rfl

theorem testBit_orSpks_iff (entries : List (Nat × α)) (j : Nat) :
    Nat.testBit (orSpks entries) j = true ↔ ∃ e ∈ entries, Nat.testBit e.1 j = true := by
  induction entries with
  | nil => simp [orSpks]
  | cons e es ih =>
    have h : orSpks (e :: es) = e.1 ||| orSpks es := by
      unfold orSpks
      simp only [List.foldl_cons, Nat.zero_or]
      exact orSpks_foldl_acc e.1 es
    rw [h, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (h1 | ⟨x, hx, h2⟩)
      · exact ⟨e, by simp, h1⟩
      · exact ⟨x, List.mem_cons_of_mem e hx, h2⟩
    · rintro ⟨x, hx, h2⟩
      cases hx with
      | head => exact Or.inl h2
      | tail _ hmem => exact Or.inr ⟨x, hmem, h2⟩

/-- Helper: every bit set in an entry of `compileEntriesAux D mask b` comes from either `mask` or `b.discBits`. -/
private theorem testBit_compileEntriesAux_implies {D : List Nat} {mask : Nat} {b : BiNode α}
    (hsub : ∀ p ∈ b.discBits, p ∈ D)
    {e : Nat × α} (he : e ∈ compileEntriesAux D mask b) (j : Nat) (hj : Nat.testBit e.1 j = true) :
    Nat.testBit mask j = true ∨ ∃ p ∈ b.discBits, Nat.testBit (singleBitMask D p) j = true := by
  induction b generalizing mask with
  | leaf c =>
    simp only [compileEntriesAux, List.mem_singleton] at he
    subst he; exact Or.inl hj
  | branch p l r ihl ihr =>
    have hl_sub : ∀ q ∈ l.discBits, q ∈ D := fun q hq =>
      hsub q (by simp [BiNode.discBits, mem_insertSorted, mem_mergeSorted, hq])
    have hr_sub : ∀ q ∈ r.discBits, q ∈ D := fun q hq =>
      hsub q (by simp [BiNode.discBits, mem_insertSorted, mem_mergeSorted, hq])
    simp only [compileEntriesAux, List.mem_append] at he
    rcases he with hl | hr
    · rcases ihl hl_sub hl with hm | ⟨q, hq, htb⟩
      · exact Or.inl hm
      · exact Or.inr ⟨q, by simp [BiNode.discBits, mem_insertSorted, mem_mergeSorted, hq], htb⟩
    · rcases ihr hr_sub hr with hm | ⟨q, hq, htb⟩
      · rw [Nat.testBit_or, Bool.or_eq_true] at hm
        rcases hm with hm1 | hm2
        · exact Or.inl hm1
        · exact Or.inr ⟨p, by simp [BiNode.discBits, mem_insertSorted], hm2⟩
      · exact Or.inr ⟨q, by simp [BiNode.discBits, mem_insertSorted, mem_mergeSorted, hq], htb⟩

/-- Helper: every discriminative bit `p ∈ b.discBits` is set in at least one entry of `compileEntriesAux D mask b`. -/
private theorem exists_entry_with_discBit {D : List Nat} (mask : Nat) (b : BiNode α)
    (hsub : ∀ p ∈ b.discBits, p ∈ D) (p : Nat) (hp : p ∈ b.discBits) :
    ∃ e ∈ compileEntriesAux D mask b, ∀ j, Nat.testBit (singleBitMask D p) j = true → Nat.testBit e.1 j = true := by
  induction b generalizing mask with
  | leaf _ => simp [BiNode.discBits] at hp
  | branch q l r ihl ihr =>
    simp only [BiNode.discBits, mem_insertSorted, mem_mergeSorted] at hp
    have hl_sub : ∀ x ∈ l.discBits, x ∈ D := fun x hx =>
      hsub x (by simp [BiNode.discBits, mem_insertSorted, mem_mergeSorted, hx])
    have hr_sub : ∀ x ∈ r.discBits, x ∈ D := fun x hx =>
      hsub x (by simp [BiNode.discBits, mem_insertSorted, mem_mergeSorted, hx])
    rcases hp with rfl | hpl | hpr
    · -- `p = q`: pick ANY entry in `r` (non-empty since `compileEntriesAux` has `r.numLeaves > 0` entries)
      have hne : compileEntriesAux D (mask ||| singleBitMask D p) r ≠ [] := by
        intro hemp
        have hlen := compileEntriesAux_length D (mask ||| singleBitMask D p) r
        rw [hemp] at hlen
        have hpos := r.numLeaves_pos
        simp at hlen; omega
      cases hr : compileEntriesAux D (mask ||| singleBitMask D p) r with
      | nil => exact absurd hr hne
      | cons e es =>
        have he_mem : e ∈ compileEntriesAux D (mask ||| singleBitMask D p) r := by rw [hr]; simp
        refine ⟨e, by simp [compileEntriesAux, he_mem], ?_⟩
        intro j hj
        have hsup := compileEntriesAux_spk_superset D (mask ||| singleBitMask D p) r e he_mem
        exact hsup j (by rw [Nat.testBit_or, hj]; simp)
    · obtain ⟨e, he, hbits⟩ := ihl mask hl_sub hpl
      exact ⟨e, by simp [compileEntriesAux, he], hbits⟩
    · obtain ⟨e, he, hbits⟩ := ihr (mask ||| singleBitMask D q) hr_sub hpr
      exact ⟨e, by simp [compileEntriesAux, he], hbits⟩

/-- Helper: in a strictly sorted list `D`, `bitIndexOf D D[idx] = some idx`. -/
private theorem bitIndexOf_getElem {D : List Nat} (hsort : StrictSorted D) (idx : Nat) (hi : idx < D.length) :
    bitIndexOf D D[idx] = some idx := by
  induction D generalizing idx with
  | nil => simp at hi
  | cons q qs ih =>
    cases idx with
    | zero => simp [bitIndexOf]
    | succ idx' =>
      have hi' : idx' < qs.length := by simp at hi; omega
      simp only [List.getElem_cons_succ, bitIndexOf]
      have hgt : q < qs[idx'] := strictSorted_head_lt_mem hsort qs[idx'] (List.getElem_mem hi')
      have hne : (q == qs[idx']) = false := beq_false_of_ne (by omega)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih (strictSorted_tail hsort) idx' hi']
      rfl

/--
  **Active-Bits Bitwise-OR Theorem**:
  Bitwise-ORing all SPKs of `compileEntriesAux D 0 b` sets bit `D.length - 1 - idx`
  **IFF** `D[idx] ∈ b.discBits`! (And clears all bits `≥ D.length`.)
-/
theorem testBit_orSpks_compileEntriesAux {D : List Nat} (hsortD : StrictSorted D)
    (b : BiNode α) (hsub : ∀ p ∈ b.discBits, p ∈ D) (j : Nat) :
    Nat.testBit (orSpks (compileEntriesAux D 0 b)) j =
      if h : j < D.length then decide (D[D.length - 1 - j]'(by omega) ∈ b.discBits) else false := by
  by_cases hj : j < D.length
  · simp only [hj, ↓reduceDIte]
    let idx := D.length - 1 - j
    have hidx : idx < D.length := by omega
    have hj_eq : D.length - 1 - idx = j := by omega
    by_cases hmem : D[idx] ∈ b.discBits
    · rw [decide_eq_true hmem, testBit_orSpks_iff]
      obtain ⟨e, he, hbits⟩ := exists_entry_with_discBit 0 b hsub D[idx] hmem
      refine ⟨e, he, hbits j ?_⟩
      obtain ⟨idx', hidx', _, _, htb⟩ := testBit_singleBitMask (hsub D[idx] hmem) j
      have heq : idx' = idx := Option.some.inj (hidx'.symm.trans (bitIndexOf_getElem hsortD idx hidx))
      subst heq
      rw [htb]; exact decide_eq_true hj_eq.symm
    · rw [decide_eq_false hmem]
      apply Bool.eq_false_iff.mpr
      intro htrue
      rw [testBit_orSpks_iff] at htrue
      obtain ⟨e, he, htb⟩ := htrue
      rcases testBit_compileEntriesAux_implies hsub he j htb with h0 | ⟨p, hp, hsm⟩
      · simp at h0
      · obtain ⟨idx', _, hidx'_lt, hidx'_get, htb_p⟩ := testBit_singleBitMask (hsub p hp) j
        rw [htb_p] at hsm
        have hjeq' : j = D.length - 1 - idx' := of_decide_eq_true hsm
        have hidx_eq : idx' = idx := by omega
        subst hidx_eq
        rw [List.getElem?_eq_getElem hidx'_lt] at hidx'_get
        have hp_eq : D[idx] = p := Option.some.inj hidx'_get
        rw [← hp_eq] at hp
        exact hmem hp
  · simp only [hj, ↓reduceDIte]
    apply Bool.eq_false_iff.mpr
    intro htrue
    rw [testBit_orSpks_iff] at htrue
    obtain ⟨e, he, htb⟩ := htrue
    rcases testBit_compileEntriesAux_implies hsub he j htb with h0 | ⟨p, hp, hsm⟩
    · simp at h0
    · obtain ⟨idx', _, hidx'_lt, _, htb_p⟩ := testBit_singleBitMask (hsub p hp) j
      rw [htb_p] at hsm
      have hjeq' : j = D.length - 1 - idx' := of_decide_eq_true hsm
      omega

/-! ### Part 3: SPK-Direct Split Theorem (`Integer.compress` / `pext`) -/

/-- Filters discriminative bit list `D` keeping only bits whose corresponding bit in `usedMask` is set. -/
def filterDiscBits (D : List Nat) (usedMask : Nat) : List Nat :=
  match D with
  | [] => []
  | p :: ps =>
    if Nat.testBit usedMask ps.length then
      p :: filterDiscBits ps usedMask
    else
      filterDiscBits ps usedMask

theorem filterDiscBits_eq_of_mem_iff (D : List Nat) (usedMask : Nat) (P : Nat → Prop) [DecidablePred P]
    (h : ∀ j (hj : j < D.length), Nat.testBit usedMask j = decide (P (D[D.length - 1 - j]'(by omega)))) :
    filterDiscBits D usedMask = D.filter (fun p => decide (P p)) := by
  induction D with
  | nil => simp [filterDiscBits]
  | cons p ps ih =>
    simp only [filterDiscBits, List.filter_cons]
    have htop := h ps.length (by simp)
    have hsub : (p :: ps).length - 1 - ps.length = 0 := by simp
    simp only [hsub, List.getElem_cons_zero] at htop
    rw [htop]
    have ih' := ih (fun j hj => by
      have h' := h j (by simp; omega)
      have hsub' : (p :: ps).length - 1 - j = (ps.length - 1 - j) + 1 := by simp; omega
      simp only [hsub', List.getElem_cons_succ] at h'
      exact h')
    split <;> simp [ih']

/-- Helper: two `StrictSorted` lists with the same membership are EQUAL! -/
theorem strictSorted_eq_of_mem_iff {xs ys : List Nat}
    (hx : StrictSorted xs) (hy : StrictSorted ys) (hmem : ∀ a, a ∈ xs ↔ a ∈ ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ => exact absurd ((hmem y).mpr (by simp)) (by simp)
  | cons x rest ih =>
    cases ys with
    | nil => exact absurd ((hmem x).mp (by simp)) (by simp)
    | cons y rest' =>
      have hxy : x = y := by
        have hx_in : x ∈ y :: rest' := (hmem x).mp (by simp)
        have hy_in : y ∈ x :: rest := (hmem y).mpr (by simp)
        rcases List.mem_cons.mp hx_in with rfl | hx_tail
        · rfl
        · rcases List.mem_cons.mp hy_in with rfl | hy_tail
          · rfl
          · have h1 := strictSorted_head_lt_mem hy x hx_tail
            have h2 := strictSorted_head_lt_mem hx y hy_tail
            omega
      subst hxy
      congr 1
      apply ih (strictSorted_tail hx) (strictSorted_tail hy)
      intro a
      have ha := hmem a
      simp only [List.mem_cons] at ha
      constructor
      · intro h1
        have hgt : x < a := strictSorted_head_lt_mem hx a h1
        rcases ha.mp (Or.inr h1) with rfl | h2
        · omega
        · exact h2
      · intro h2
        have hgt : x < a := strictSorted_head_lt_mem hy a h2
        rcases ha.mpr (Or.inr h2) with rfl | h1
        · omega
        · exact h1

/-- Filtering `D` by `orSpks (compileEntriesAux D 0 b)` yields the EXACT `b.discBits`! -/
theorem filterDiscBits_orSpks_eq_discBits {D : List Nat} (hsortD : StrictSorted D)
    (b : BiNode α) (hsub : ∀ p ∈ b.discBits, p ∈ D) :
    filterDiscBits D (orSpks (compileEntriesAux D 0 b)) = b.discBits := by
  rw [filterDiscBits_eq_of_mem_iff D (orSpks (compileEntriesAux D 0 b)) (fun p => p ∈ b.discBits)]
  · apply strictSorted_eq_of_mem_iff _ b.discBits_strictSorted
    · intro a
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hsub a h, h⟩⟩
    · -- Filtering a strictly sorted list preserves `StrictSorted`
      have hfilt : ∀ (L : List Nat) (f : Nat → Bool), StrictSorted L → StrictSorted (L.filter f) := by
        intro L f hL
        induction L with
        | nil => trivial
        | cons x xs ihxs =>
          simp only [List.filter_cons]
          split
          · cases hfx : xs.filter f with
            | nil => trivial
            | cons z zs =>
              have hz_mem : z ∈ xs := (List.mem_filter.mp (by rw [hfx]; simp)).1
              exact ⟨strictSorted_head_lt_mem hL z hz_mem, by rw [← hfx]; exact ihxs (strictSorted_tail hL)⟩
          · exact ihxs (strictSorted_tail hL)
      exact hfilt D _ hsortD
  · intro j hj
    rw [testBit_orSpks_compileEntriesAux hsortD b hsub j]
    simp [hj]

/-- Helper: `pext` over `w` bits commutes with bitwise OR when both inputs fit in `mask`! -/
theorem pext_or_mask (a b mask w : Nat) :
    pext (a ||| b) mask w = pext a mask w ||| pext b mask w := by
  induction w with
  | zero => simp [pext]
  | succ w' ih =>
    unfold pext
    cases hm : Nat.testBit mask w'
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    · simp only [↓reduceIte, ih, Nat.testBit_or]
      -- Both `pext a mask w'` and `pext b mask w'` are `< 2 ^ (pextPopcount mask w')`, so `+` = `|||`!
      have ha_lt := pext_lt_pow a mask w'
      have hb_lt := pext_lt_pow b mask w'
      have hor_lt : (pext a mask w' ||| pext b mask w') < 2 ^ pextPopcount mask w' := by
        apply Nat.lt_of_lt_of_le (Nat.or_lt_two_pow ha_lt hb_lt) (Nat.le_refl _)
      apply Nat.eq_of_testBit_eq
      intro j
      have hadd_or : ∀ (x : Bool) (r : Nat), r < 2 ^ pextPopcount mask w' →
          Nat.testBit ((if x then 1 <<< pextPopcount mask w' else 0) + r) j =
          ((if x then Nat.testBit (1 <<< pextPopcount mask w') j else false) || Nat.testBit r j) := by
        intro x r hr
        have hrw : (if x then 1 <<< pextPopcount mask w' else 0) + r =
                   ((if x then 1 else 0) <<< pextPopcount mask w') + r := by cases x <;> simp
        rw [hrw, testBit_shiftLeft_add hr]
        by_cases hj : j < pextPopcount mask w'
        · simp only [hj, ↓reduceIte]
          cases x
          · simp
          · rw [Nat.testBit_shiftLeft]
            have hge : ¬(j ≥ pextPopcount mask w') := by omega
            simp [hge]
        · simp only [hj, ↓reduceIte]
          have hr0 : Nat.testBit r j = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega)))
          rw [hr0, Bool.or_false]
          cases x
          · simp
          · rw [Nat.testBit_shiftLeft]
            have hge : j ≥ pextPopcount mask w' := by omega
            simp [hge]
      rw [hadd_or _ _ hor_lt, Nat.testBit_or, Nat.testBit_or, hadd_or _ _ ha_lt, hadd_or _ _ hb_lt]
      cases Nat.testBit a w' <;> cases Nat.testBit b w' <;> simp [Bool.or_assoc, Bool.or_left_comm]

/-- Helper: `pextPopcount usedMask` at position `D.length - 1 - idx` equals the index of `D[idx]`
    from the LSB end in `filterDiscBits D usedMask`! -/
private theorem pext_singleBitMask_eq {D : List Nat} (hsortD : StrictSorted D)
    (usedMask : Nat) (p : Nat) (hpD : p ∈ D)
    (hused : ∀ j (hj : j < D.length), Nat.testBit usedMask j = true →
      ∃ q ∈ filterDiscBits D usedMask, q = D[D.length - 1 - j]'(by omega))
    (hpF : p ∈ filterDiscBits D usedMask) :
    pext (singleBitMask D p) usedMask D.length = singleBitMask (filterDiscBits D usedMask) p := by
  induction D with
  | nil => contradiction
  | cons q qs ih =>
    simp only [List.length_cons, pext, filterDiscBits]
    have hsortQs := strictSorted_tail hsortD
    have hq_lt : ∀ x ∈ qs, q < x := strictSorted_head_lt_mem hsortD
    have hpc_len : pextPopcount usedMask qs.length = (filterDiscBits qs usedMask).length := by
      clear ih hpD hused hpF hq_lt hsortQs hsortD
      induction qs with
      | nil => simp [pextPopcount, filterDiscBits]
      | cons a as ihas =>
        simp only [List.length_cons, pextPopcount, filterDiscBits]
        cases Nat.testBit usedMask as.length <;> simp [ihas] <;> omega
    by_cases hpq : p = q
    · subst hpq
      have hmask_top : Nat.testBit usedMask qs.length = true := by
        cases h : Nat.testBit usedMask qs.length
        · simp only [filterDiscBits, h, Bool.false_eq_true, ↓reduceIte] at hpF
          have hmem_qs : p ∈ qs := by
            have hsub : ∀ L m x, x ∈ filterDiscBits L m → x ∈ L := by
              intro L m x hx
              induction L with
              | nil => simp [filterDiscBits] at hx
              | cons y ys ihy =>
                simp only [filterDiscBits] at hx
                split at hx
                · cases hx with
                  | head => exact List.mem_cons_self
                  | tail _ hm => exact List.mem_cons_of_mem y (ihy hm)
                · exact List.mem_cons_of_mem y (ihy hx)
            exact hsub qs usedMask p hpF
          have := hq_lt p hmem_qs; omega
        · rfl
      have hsm_val : singleBitMask (p :: qs) p = 1 <<< qs.length := by
        simp [singleBitMask, bitIndexOf]
      have hsm_top : Nat.testBit (singleBitMask (p :: qs) p) qs.length = true := by
        rw [hsm_val]; simp [Nat.testBit_shiftLeft]
      have hpext_low : pext (singleBitMask (p :: qs) p) usedMask qs.length = 0 := by
        rw [hsm_val]
        have hzero : ∀ n ≤ qs.length, pext (1 <<< qs.length) usedMask n = 0 := by
          intro n hn
          induction n with
          | zero => simp [pext]
          | succ n' ihn =>
            unfold pext
            have hbit0 : Nat.testBit (1 <<< qs.length) n' = false := by
              rw [Nat.testBit_shiftLeft]
              have hge : ¬(n' ≥ qs.length) := by omega
              simp [hge]
            rw [ihn (by omega), hbit0]
            split <;> simp
        exact hzero qs.length (Nat.le_refl _)
      rw [hmask_top, hsm_top, hpext_low, hpc_len]
      simp [singleBitMask, bitIndexOf]
    · have hp_qs : p ∈ qs := by
        cases hpD with
        | head => exact absurd rfl hpq
        | tail _ hm => exact hm
      have hsm_eq : singleBitMask (q :: qs) p = singleBitMask qs p := by
        obtain ⟨idx, hidx, hlt, _⟩ := bitIndexOf_spec hp_qs
        have hne : (q == p) = false := beq_false_of_ne (Ne.symm hpq)
        simp only [singleBitMask, bitIndexOf, hne, Bool.false_eq_true, ↓reduceIte, hidx,
                   Option.map_some, List.length_cons]
        congr 1; omega
      have hsm_top : Nat.testBit (singleBitMask (q :: qs) p) qs.length = false := by
        rw [hsm_eq]
        obtain ⟨idx, hidx, hlt, _⟩ := bitIndexOf_spec hp_qs
        simp only [singleBitMask, hidx, Nat.testBit_shiftLeft]
        have hge : qs.length ≥ qs.length - 1 - idx := by omega
        rw [decide_eq_true hge, Bool.true_and]
        have hpos : qs.length - (qs.length - 1 - idx) ≠ 0 := by omega
        cases hsub : qs.length - (qs.length - 1 - idx) with
        | zero => exact absurd hsub hpos
        | succ m => simp [Nat.testBit_succ]
      rw [hsm_top]
      have hused_qs : ∀ j (hj : j < qs.length), Nat.testBit usedMask j = true →
          ∃ r ∈ filterDiscBits qs usedMask, r = qs[qs.length - 1 - j]'(by omega) := by
        intro j hj htb
        obtain ⟨r, hr, hreq⟩ := hused j (by simp; omega) htb
        have hsub : (q :: qs).length - 1 - j = (qs.length - 1 - j) + 1 := by simp; omega
        simp only [hsub, List.getElem_cons_succ] at hreq
        have hr_ne : r ≠ q := by
          rw [hreq]; exact Nat.ne_of_gt (hq_lt _ (List.getElem_mem (by omega)))
        simp only [filterDiscBits] at hr
        split at hr
        · cases hr with
          | head => exact absurd rfl hr_ne
          | tail _ hm => exact ⟨r, hm, hreq⟩
        · exact ⟨r, hr, hreq⟩
      simp only [filterDiscBits] at hpF
      cases hmt : Nat.testBit usedMask qs.length
      · simp only [hmt, Bool.false_eq_true, ↓reduceIte] at hpF ⊢
        rw [hsm_eq]
        exact ih hsortQs hp_qs hused_qs hpF
      · simp only [hmt, ↓reduceIte, Bool.false_eq_true, Nat.zero_add] at hpF ⊢
        have hpF' : p ∈ filterDiscBits qs usedMask := by
          cases hpF with
          | head => exact absurd rfl hpq
          | tail _ hm => exact hm
        rw [hsm_eq, ih hsortQs hp_qs hused_qs hpF']
        obtain ⟨idx, hidx, hlt, _⟩ := bitIndexOf_spec hpF'
        have hne : (q == p) = false := beq_false_of_ne (Ne.symm hpq)
        simp only [singleBitMask, bitIndexOf, hne, Bool.false_eq_true, ↓reduceIte, hidx,
                   Option.map_some, List.length_cons]
        have hexp : (filterDiscBits qs usedMask).length + 1 - 1 - (idx + 1) =
                    (filterDiscBits qs usedMask).length - 1 - idx := by omega
        rw [hexp]

/-- Compressing every SPK of `compileEntriesAux D 0 b` via `pext spk usedMask D.length`
    (`Integer.compress`) produces the EXACT `compileEntries b`! -/
theorem compress_compileEntriesAux_eq_compileEntries {D : List Nat} (hsortD : StrictSorted D)
    (b : BiNode α) (hsub : ∀ p ∈ b.discBits, p ∈ D) :
    let usedMask := orSpks (compileEntriesAux D 0 b)
    (compileEntriesAux D 0 b).map (fun e => (pext e.1 usedMask D.length, e.2)) =
      compileEntries b := by
  intro usedMask
  have hfilt := filterDiscBits_orSpks_eq_discBits hsortD b hsub
  have hused : ∀ j (hj : j < D.length), Nat.testBit usedMask j = true →
      ∃ q ∈ filterDiscBits D usedMask, q = D[D.length - 1 - j]'(by omega) := by
    intro j hj htb
    rw [testBit_orSpks_compileEntriesAux hsortD b hsub j] at htb
    simp only [hj, ↓reduceDIte, decide_eq_true_eq] at htb
    rw [hfilt]
    exact ⟨D[D.length - 1 - j], htb, rfl⟩
  suffices h : ∀ (t : BiNode α) (mask : Nat),
      (∀ p ∈ t.discBits, p ∈ b.discBits) →
      (compileEntriesAux D mask t).map (fun e => (pext e.1 usedMask D.length, e.2)) =
        compileEntriesAux b.discBits (pext mask usedMask D.length) t by
    have := h b 0 (fun _ hm => hm)
    rw [pext_zero] at this
    exact this
  intro t
  induction t with
  | leaf c =>
    intro mask _
    simp [compileEntriesAux]
  | branch p l r ihl ihr =>
    intro mask htsub
    have hp_b : p ∈ b.discBits := htsub p (by simp [BiNode.discBits, mem_insertSorted])
    have hl_b : ∀ q ∈ l.discBits, q ∈ b.discBits := fun q hq =>
      htsub q (by simp [BiNode.discBits, mem_insertSorted, mem_mergeSorted, hq])
    have hr_b : ∀ q ∈ r.discBits, q ∈ b.discBits := fun q hq =>
      htsub q (by simp [BiNode.discBits, mem_insertSorted, mem_mergeSorted, hq])
    have hsm := pext_singleBitMask_eq hsortD usedMask p (hsub p hp_b) hused (by rw [hfilt]; exact hp_b)
    rw [hfilt] at hsm
    simp only [compileEntriesAux, List.map_append]
    rw [ihl mask hl_b, ihr (mask ||| singleBitMask D p) hr_b, pext_or_mask, hsm]

/-- Partitioning a compiled `CompoundNode` by its MSB recovers the EXACT left and right subtrees! -/
theorem partitionByMsb_eq {p : Nat} {l r : BiNode α} (hl : l.AllGt p) (hr : r.AllGt p) :
    let D := (BiNode.branch p l r).discBits
    let entries := compileEntries (BiNode.branch p l r)
    let msb := 1 <<< (D.length - 1)
    entries.filter (fun e => (e.1 &&& msb) == 0) = compileEntriesAux D 0 l ∧
    (entries.filter (fun e => (e.1 &&& msb) != 0)).map (fun e => (e.1 &&& (msb - 1), e.2)) =
      compileEntriesAux D 0 r := by
  intro D entries msb
  have hD : D = p :: mergeSorted l.discBits r.discBits := BiNode.head_discBits_of_wf hl hr
  have hsortD : StrictSorted D := (BiNode.branch p l r).discBits_strictSorted
  have hsm_p : singleBitMask D p = msb := by
    show singleBitMask D p = 1 <<< (D.length - 1)
    rw [hD]; simp [singleBitMask, bitIndexOf]
  have hpos : 0 < D.length := by rw [hD]; simp
  have hl_no_msb : ∀ e ∈ compileEntriesAux D 0 l, (e.1 &&& msb) = 0 := by
    intro e he
    have hl_sub : ∀ q ∈ l.discBits, q ∈ D := fun q hq => by
      rw [hD]; simp [mem_mergeSorted, hq]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hmsb_j : Nat.testBit msb j
    · simp
    · simp only [Bool.and_true]
      have hjeq : j = D.length - 1 := by
        have hmsb_j' : Nat.testBit (1 <<< (D.length - 1)) j = true := hmsb_j
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hmsb_j'
        have hge : j ≥ D.length - 1 := of_decide_eq_true hmsb_j'.1
        have hsub0 : j - (D.length - 1) = 0 := by
          cases hsub : j - (D.length - 1) with
          | zero => rfl
          | succ m => rw [hsub, Nat.testBit_succ] at hmsb_j'; simp at hmsb_j'
        omega
      subst hjeq
      apply Bool.eq_false_iff.mpr
      intro htrue
      rcases testBit_compileEntriesAux_implies hl_sub he (D.length - 1) htrue with h0 | ⟨q, hq, htbq⟩
      · simp at h0
      · obtain ⟨idx, _, hlt, hget, htb⟩ := testBit_singleBitMask (hl_sub q hq) (D.length - 1)
        rw [htb] at htbq
        have hidx0 : idx = 0 := by
          have := of_decide_eq_true htbq; omega
        subst hidx0
        rw [hD] at hget; simp at hget
        have hlt_p := (BiNode.allGt_iff_discBits p l).mp hl q hq
        omega
  have hr_has_msb : ∀ e ∈ compileEntriesAux D msb r, (e.1 &&& msb) ≠ 0 := by
    intro e he hz
    have hsup := compileEntriesAux_spk_superset D msb r e he (D.length - 1)
      (by show Nat.testBit (1 <<< (D.length - 1)) (D.length - 1) = true; simp [Nat.testBit_shiftLeft])
    have h0 : Nat.testBit (e.1 &&& msb) (D.length - 1) = false := by rw [hz]; simp
    rw [Nat.testBit_and, hsup] at h0
    have hmsb1 : Nat.testBit msb (D.length - 1) = true := by
      show Nat.testBit (1 <<< (D.length - 1)) (D.length - 1) = true; simp [Nat.testBit_shiftLeft]
    rw [hmsb1] at h0; contradiction
  have hent : entries = compileEntriesAux D 0 l ++ compileEntriesAux D msb r := by
    show compileEntriesAux D 0 (BiNode.branch p l r) = _
    simp [compileEntriesAux, hsm_p]
  constructor
  · rw [hent, List.filter_append]
    have h1 : (compileEntriesAux D 0 l).filter (fun e => (e.1 &&& msb) == 0) = compileEntriesAux D 0 l :=
      List.filter_eq_self.mpr (fun e he => beq_iff_eq.mpr (hl_no_msb e he))
    have h2 : (compileEntriesAux D msb r).filter (fun e => (e.1 &&& msb) == 0) = [] :=
      List.filter_eq_nil_iff.mpr (fun e he h => hr_has_msb e he (beq_iff_eq.mp h))
    rw [h1, h2, List.append_nil]
  · rw [hent, List.filter_append]
    have h1 : (compileEntriesAux D 0 l).filter (fun e => (e.1 &&& msb) != 0) = [] :=
      List.filter_eq_nil_iff.mpr (fun e he h => by simp [hl_no_msb e he] at h)
    have h2 : (compileEntriesAux D msb r).filter (fun e => (e.1 &&& msb) != 0) = compileEntriesAux D msb r :=
      List.filter_eq_self.mpr (fun e he => bne_iff_ne.mpr (hr_has_msb e he))
    rw [h1, h2, List.nil_append]
    -- Stripping `msb` from `compileEntriesAux D msb r` equals `compileEntriesAux D 0 r`!
    have hr_sub : ∀ q ∈ r.discBits, q ∈ D := fun q hq => by rw [hD]; simp [mem_mergeSorted, hq]
    suffices hstrip : ∀ (t : BiNode α) (m : Nat),
        t.AllGt p → (∀ q ∈ t.discBits, q ∈ D) → (m &&& msb) = 0 → m < msb →
        (compileEntriesAux D (msb ||| m) t).map (fun e => (e.1 &&& (msb - 1), e.2)) =
          compileEntriesAux D m t by
      simpa using hstrip r 0 hr hr_sub (by simp) (by
        show 0 < 1 <<< (D.length - 1); rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _)
    intro t
    induction t with
    | leaf c =>
      intro m _ _ _ hm_lt
      simp only [compileEntriesAux, List.map_cons, List.map_nil]
      congr 2
      have hmsb_pow : msb = 2 ^ (D.length - 1) := by
        show 1 <<< (D.length - 1) = _; simp [Nat.shiftLeft_eq]
      rw [hmsb_pow, Nat.and_two_pow_sub_one_eq_mod]
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_mod_two_pow, Nat.testBit_or]
      by_cases hj : j < D.length - 1
      · simp only [hj, decide_true, Bool.true_and]
        have h0 : Nat.testBit (2 ^ (D.length - 1)) j = false := by
          rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
        rw [h0, Bool.false_or]
      · simp only [hj, decide_false, Bool.false_and]
        symm
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by rwa [hmsb_pow] at hm_lt)
          (Nat.pow_le_pow_right (by omega) (by omega)))
    | branch q tl tr ihl' ihr' =>
      intro m htgt htsub hm0 hmlt
      have hqp : p < q := htgt.1
      have hq_in : q ∈ D := htsub q (by simp [BiNode.discBits, mem_insertSorted])
      have hsm_lt : singleBitMask D q < msb := by
        obtain ⟨idx, hidx, hlt, hget⟩ := bitIndexOf_spec hq_in
        have hidx_ne0 : idx ≠ 0 := by
          intro h0; subst h0; rw [hD] at hget; simp at hget; omega
        show singleBitMask D q < 1 <<< (D.length - 1)
        simp only [singleBitMask, hidx, Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by omega) (by omega)
      have hsm_and : (singleBitMask D q &&& msb) = 0 := by
        have hmsb_pow : msb = 2 ^ (D.length - 1) := by show 1 <<< (D.length - 1) = _; simp [Nat.shiftLeft_eq]
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_and, Nat.zero_testBit, hmsb_pow, Nat.testBit_two_pow]
        by_cases hjeq : D.length - 1 = j
        · subst hjeq
          simp only [decide_true, Bool.and_true]
          exact Nat.testBit_lt_two_pow (by rwa [hmsb_pow] at hsm_lt)
        · simp [hjeq]
      have hor_lt : (m ||| singleBitMask D q) < msb := by
        have hmsb_pow : msb = 2 ^ (D.length - 1) := by show 1 <<< (D.length - 1) = _; simp [Nat.shiftLeft_eq]
        rw [hmsb_pow] at hmlt hsm_lt ⊢
        exact Nat.or_lt_two_pow hmlt hsm_lt
      have hor_and : ((m ||| singleBitMask D q) &&& msb) = 0 := by
        apply Nat.eq_of_testBit_eq; intro j
        have h1 : Nat.testBit (m &&& msb) j = false := by rw [hm0]; simp
        have h2 : Nat.testBit (singleBitMask D q &&& msb) j = false := by rw [hsm_and]; simp
        rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
        rw [Nat.testBit_and] at h1 h2
        cases hmb : Nat.testBit msb j <;> simp_all
      simp only [compileEntriesAux, List.map_append]
      rw [ihl' m htgt.2.1 (fun x hx => htsub x (by simp [BiNode.discBits, mem_insertSorted, mem_mergeSorted, hx])) hm0 hmlt]
      rw [Nat.or_assoc]
      rw [ihr' (m ||| singleBitMask D q) htgt.2.2
            (fun x hx => htsub x (by simp [BiNode.discBits, mem_insertSorted, mem_mergeSorted, hx]))
            hor_and hor_lt]

/--
  **SPK-Direct Split Function (No `BiNode` AST required!)**:
  Splits a compiled `CompoundNode` purely by MSB partition + `orSpks` + `pext` (`Integer.compress`).
-/
def spkDirectSplit (node : CompoundNode α) : CompoundNode α × CompoundNode α :=
  let m := node.discBits.length
  let msb := 1 <<< (m - 1)
  let leftRaw := node.entries.filter (fun e => (e.1 &&& msb) == 0)
  let rightRaw := (node.entries.filter (fun e => (e.1 &&& msb) != 0)).map
    (fun e => (e.1 &&& (msb - 1), e.2))
  let leftUsed := orSpks leftRaw
  let rightUsed := orSpks rightRaw
  let leftNode : CompoundNode α := {
    discBits := filterDiscBits node.discBits leftUsed
    entries := leftRaw.map (fun e => (pext e.1 leftUsed m, e.2))
  }
  let rightNode : CompoundNode α := {
    discBits := filterDiscBits node.discBits rightUsed
    entries := rightRaw.map (fun e => (pext e.1 rightUsed m, e.2))
  }
  (leftNode, rightNode)

/--
  **MAIN BI-NODE-FREE SPLIT THEOREM**:
  `spkDirectSplit (CompoundNode.ofBiNode (branch p l r))` equals
  `(CompoundNode.ofBiNode l, CompoundNode.ofBiNode r)` identically!
-/
theorem spkDirectSplit_correct {p : Nat} {l r : BiNode α} (hl : l.AllGt p) (hr : r.AllGt p) :
    spkDirectSplit (CompoundNode.ofBiNode (BiNode.branch p l r)) =
      (CompoundNode.ofBiNode l, CompoundNode.ofBiNode r) := by
  unfold spkDirectSplit CompoundNode.ofBiNode
  obtain ⟨hpartL, hpartR⟩ := partitionByMsb_eq hl hr
  have hsortD := (BiNode.branch p l r).discBits_strictSorted
  have hD := BiNode.head_discBits_of_wf hl hr
  have hl_sub : ∀ q ∈ l.discBits, q ∈ (BiNode.branch p l r).discBits := fun q hq => by
    rw [hD]; simp [mem_mergeSorted, hq]
  have hr_sub : ∀ q ∈ r.discBits, q ∈ (BiNode.branch p l r).discBits := fun q hq => by
    rw [hD]; simp [mem_mergeSorted, hq]
  dsimp only
  rw [hpartL, hpartR]
  congr 1
  · congr 1
    · exact filterDiscBits_orSpks_eq_discBits hsortD l hl_sub
    · exact compress_compileEntriesAux_eq_compileEntries hsortD l hl_sub
  · congr 1
    · exact filterDiscBits_orSpks_eq_discBits hsortD r hr_sub
    · exact compress_compileEntriesAux_eq_compileEntries hsortD r hr_sub

/-! ### Part 4: `SingleMask` Shrink (`Long.expand`) & Bit Insertion (`Integer.expand`) Theorems -/

/--
  **SingleMask 1-Instruction Shrink Theorem (`Long.expand`)**:
  Given a `SingleMask` 64-bit word mask `oldMask = buildSingleMask D baseByte` and a `usedMask`
  selecting a subset of bits in `D`, `pdep usedMask oldMask 64` (`Long.expand(usedMask, oldMask)`)
  computes `buildSingleMask (filterDiscBits D usedMask) baseByte` in ONE hardware instruction!
-/
theorem pdep_shrink_singleMask (D : List Nat) (baseByte usedMask : Nat)
    (hsort : StrictSorted D)
    (hin : ∀ p ∈ D, 8 * baseByte ≤ p ∧ p < 8 * baseByte + 64) :
    pdep usedMask (buildSingleMask D baseByte) 64 =
      buildSingleMask (filterDiscBits D usedMask) baseByte := by
  -- Prove by checking every bit `j`!
  have hsub_in : ∀ p ∈ filterDiscBits D usedMask, 8 * baseByte ≤ p ∧ p < 8 * baseByte + 64 := by
    intro p hp
    have hmem : p ∈ D := by
      clear hin hsort
      induction D with
      | nil => simp [filterDiscBits] at hp
      | cons x xs ih =>
        simp only [filterDiscBits] at hp
        split at hp
        · cases hp with
          | head => exact List.mem_cons_self
          | tail _ hm => exact List.mem_cons_of_mem x (ih hm)
        · exact List.mem_cons_of_mem x (ih hp)
    exact hin p hmem
  -- Relate `pextPopcount (buildSingleMask D baseByte) j` to the suffix length of `D` below bit `j`
  have hpc_at : ∀ idx (hi : idx < D.length),
      pextPopcount (buildSingleMask D baseByte) (63 - (D[idx] - 8 * baseByte)) = D.length - 1 - idx := by
    intro idx hi
    have hwindow : ∀ (w : Nat) (hw : w ≤ 64) (Ds : List Nat),
        StrictSorted Ds →
        (∀ p ∈ Ds, 8 * baseByte + (64 - w) ≤ p ∧ p < 8 * baseByte + 64) →
        pextPopcount (buildSingleMask Ds baseByte) w = Ds.length := by
      intro w
      induction w with
      | zero =>
        intro _ Ds _ hin'
        cases Ds with
        | nil => rfl
        | cons p _ => have := hin' p (by simp); omega
      | succ w' ihw =>
        intro hw Ds hs hin'
        have hin64 : ∀ p ∈ Ds, 8 * baseByte ≤ p ∧ p < 8 * baseByte + 64 := fun p hp => by
          have := hin' p hp; omega
        cases Ds with
        | nil =>
          have h0 : Nat.testBit (buildSingleMask [] baseByte) w' = false := by simp [buildSingleMask]
          simp only [pextPopcount, h0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact ihw (by omega) [] trivial (fun _ h => by contradiction)
        | cons p ps =>
          have hgt := strictSorted_head_lt_mem hs
          have hm := testBit_buildSingleMask (p :: ps) baseByte w' (by omega) hin64
          by_cases hhit : p = 8 * baseByte + (63 - w')
          · have hbt : Nat.testBit (buildSingleMask (p :: ps) baseByte) w' = true := by
              rw [hm]; exact decide_eq_true (by simp [hhit])
            have hps_in : ∀ q ∈ ps, 8 * baseByte + (64 - w') ≤ q ∧ q < 8 * baseByte + 64 := by
              intro q hq; have := hgt q hq; have := hin' q (List.mem_cons_of_mem p hq); omega
            have hcg : ∀ n ≤ w',
                pextPopcount (buildSingleMask (p :: ps) baseByte) n =
                pextPopcount (buildSingleMask ps baseByte) n := by
              intro n hn
              induction n with
              | zero => rfl
              | succ n' ihn =>
                unfold pextPopcount
                rw [testBit_buildSingleMask (p :: ps) baseByte n' (by omega) hin64,
                    testBit_buildSingleMask ps baseByte n' (by omega) (fun q hq => by have := hps_in q hq; omega)]
                have hne : 8 * baseByte + (63 - n') ≠ p := by omega
                simp [hne, ihn (by omega)]
            simp only [pextPopcount, hbt, ↓reduceIte, hcg w' (Nat.le_refl _),
                       ihw (by omega) ps (strictSorted_tail hs) hps_in, List.length_cons]
            omega
          · have hbf : Nat.testBit (buildSingleMask (p :: ps) baseByte) w' = false := by
              rw [hm]; apply decide_eq_false; intro hmem
              cases hmem with
              | head => exact hhit rfl
              | tail _ hq =>
                have hgt_q := hgt _ hq
                have hp_in := hin' p (by simp)
                have h64 : 64 - (w' + 1) = 63 - w' := by omega
                omega
            have hin'' : ∀ q ∈ (p :: ps), 8 * baseByte + (64 - w') ≤ q ∧ q < 8 * baseByte + 64 := by
              intro q hq
              have h64 : 64 - (w' + 1) = 63 - w' := by omega
              cases hq with
              | head => have := hin' p (by simp); omega
              | tail _ hq' => have := hin' p (by simp); have := hgt q hq'; have := hin' q (List.mem_cons_of_mem p hq'); omega
            simp only [pextPopcount, hbf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            exact ihw (by omega) (p :: ps) hs hin''
    -- Split `D` into `D.take (idx + 1)` and `D.drop (idx + 1)`
    let w := 63 - (D[idx] - 8 * baseByte)
    let suf := D.drop (idx + 1)
    have hD_idx := hin D[idx] (List.getElem_mem hi)
    have hsort_suf : StrictSorted suf := by
      have hdrop : ∀ (L : List Nat) (k : Nat), StrictSorted L → StrictSorted (L.drop k) := by
        intro L k hL
        induction k generalizing L with
        | zero => simpa using hL
        | succ k' ihk =>
          cases L with
          | nil => trivial
          | cons x xs => exact ihk xs (strictSorted_tail hL)
      exact hdrop D (idx + 1) hsort
    have hsuf_gt : ∀ q ∈ suf, D[idx] < q := by
      intro q hq
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
      have hget : suf[k] = D[idx + 1 + k]'(by simp [suf] at hk; omega) := by
        simp [suf]
      rw [hget]
      -- Strictly increasing indexing
      have hmono : ∀ (L : List Nat), StrictSorted L → ∀ a b (ha : a < L.length) (hb : b < L.length),
          a < b → L[a] < L[b] := by
        intro L hL
        induction L with
        | nil => intro a _ ha; simp at ha
        | cons x xs ihxs =>
          intro a b ha hb hab
          cases a with
          | zero =>
            cases b with
            | zero => omega
            | succ b' =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              have hb' : b' < xs.length := by simp at hb; omega
              exact strictSorted_head_lt_mem hL xs[b'] (List.getElem_mem hb')
          | succ a' =>
            cases b with
            | zero => omega
            | succ b' =>
              simp only [List.getElem_cons_succ]
              exact ihxs (strictSorted_tail hL) a' b' (by simp at ha; omega) (by simp at hb; omega) (by omega)
      exact hmono D hsort idx (idx + 1 + k) hi (by simp [suf] at hk; omega) (by omega)
    have hsuf_in : ∀ q ∈ suf, 8 * baseByte + (64 - w) ≤ q ∧ q < 8 * baseByte + 64 := by
      intro q hq
      have h1 := hsuf_gt q hq
      have h2 := hin q (List.mem_of_mem_drop hq)
      omega
    have hmask_eq : ∀ j < w,
        Nat.testBit (buildSingleMask D baseByte) j = Nat.testBit (buildSingleMask suf baseByte) j := by
      intro j hj
      rw [testBit_buildSingleMask D baseByte j (by omega) hin,
          testBit_buildSingleMask suf baseByte j (by omega) (fun q hq => by have := hsuf_in q hq; omega)]
      have hkey_gt : D[idx] < 8 * baseByte + (63 - j) := by omega
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro hmem
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
        have hk_gt : idx < k := by
          by_cases hle : k ≤ idx
          · exfalso
            have hle_val : D[k] ≤ D[idx] := by
              by_cases heq : k = idx
              · subst heq; exact Nat.le_refl _
              · have hmono : ∀ (L : List Nat), StrictSorted L → ∀ a b (ha : a < L.length) (hb : b < L.length),
                    a < b → L[a] < L[b] := by
                  intro L hL
                  induction L with
                  | nil => intro a _ ha; simp at ha
                  | cons x xs ihxs =>
                    intro a b ha hb hab
                    cases a with
                    | zero =>
                      cases b with
                      | zero => omega
                      | succ b' =>
                        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                        have hb' : b' < xs.length := by simp at hb; omega
                        exact strictSorted_head_lt_mem hL xs[b'] (List.getElem_mem hb')
                    | succ a' =>
                      cases b with
                      | zero => omega
                      | succ b' =>
                        simp only [List.getElem_cons_succ]
                        exact ihxs (strictSorted_tail hL) a' b' (by simp at ha; omega) (by simp at hb; omega) (by omega)
                exact Nat.le_of_lt (hmono D hsort k idx hk hi (by omega))
            omega
          · omega
        have hdrop_mem : D[k] ∈ suf := by
          have hk' : k - (idx + 1) < suf.length := by simp [suf]; omega
          have heq : suf[k - (idx + 1)] = D[k] := by
            simp only [suf, List.getElem_drop]
            congr 1; omega
          rw [← heq]; exact List.getElem_mem hk'
        rwa [← hget]
      · exact List.mem_of_mem_drop
    have hpc_eq : ∀ n ≤ w,
        pextPopcount (buildSingleMask D baseByte) n = pextPopcount (buildSingleMask suf baseByte) n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n' ihn => simp only [pextPopcount, hmask_eq n' (by omega), ihn (by omega)]
    rw [hpc_eq w (Nat.le_refl w), hwindow w (by omega) suf hsort_suf hsuf_in]
    simp only [suf, List.length_drop]
    omega
  -- Now compare every bit `j` of LHS and RHS!
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_pdep]
  by_cases hj : j < 64
  · simp only [hj, ↓reduceIte]
    rw [testBit_buildSingleMask D baseByte j hj hin,
        testBit_buildSingleMask (filterDiscBits D usedMask) baseByte j hj hsub_in]
    by_cases hmem : (8 * baseByte + (63 - j)) ∈ D
    · simp only [decide_eq_true hmem, ↓reduceIte]
      obtain ⟨idx, hi, hget⟩ := List.getElem_of_mem hmem
      have hj_eq : j = 63 - (D[idx] - 8 * baseByte) := by
        have := hin D[idx] (List.getElem_mem hi); omega
      rw [hj_eq, hpc_at idx hi]
      have hmem_filt : ∀ (L : List Nat) (i : Nat) (hli : i < L.length),
          StrictSorted L →
          decide (L[i] ∈ filterDiscBits L usedMask) = Nat.testBit usedMask (L.length - 1 - i) := by
        intro L
        induction L with
        | nil => intro i hli; simp at hli
        | cons x xs ihL =>
          intro i hli hsL
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero, filterDiscBits, List.length_cons, Nat.add_sub_cancel, Nat.sub_zero]
            by_cases htb : Nat.testBit usedMask xs.length = true
            · simp [htb]
            · have htb_f : Nat.testBit usedMask xs.length = false := Bool.eq_false_iff.mpr htb
              simp only [htb_f, Bool.false_eq_true, ↓reduceIte]
              apply decide_eq_false
              intro hm
              have hsub_xs : ∀ M u a, a ∈ filterDiscBits M u → a ∈ M := by
                intro M u a ha
                induction M with
                | nil => simp [filterDiscBits] at ha
                | cons y ys ihy =>
                  simp only [filterDiscBits] at ha
                  split at ha
                  · cases ha with
                    | head => exact List.mem_cons_self
                    | tail _ hm' => exact List.mem_cons_of_mem y (ihy hm')
                  · exact List.mem_cons_of_mem y (ihy ha)
              have hlt := strictSorted_head_lt_mem hsL x (hsub_xs xs usedMask x hm)
              omega
          | succ i' =>
            simp only [List.getElem_cons_succ, filterDiscBits, List.length_cons]
            have hsub' : xs.length + 1 - 1 - (i' + 1) = xs.length - 1 - i' := by omega
            rw [hsub']
            have hne : xs[i']'(by simp at hli; omega) ≠ x :=
              Nat.ne_of_gt (strictSorted_head_lt_mem hsL _ (List.getElem_mem (by simp at hli; omega)))
            split
            · simp only [List.mem_cons, hne, false_or]
              exact ihL i' (by simp at hli; omega) (strictSorted_tail hsL)
            · exact ihL i' (by simp at hli; omega) (strictSorted_tail hsL)
      have hget' : 8 * baseByte + (63 - (63 - (D[idx] - 8 * baseByte))) = D[idx] := by
        have := hin D[idx] (List.getElem_mem hi); omega
      rw [hget', hmem_filt D idx hi hsort]
    · simp only [decide_eq_false hmem, Bool.false_eq_true, ↓reduceIte]
      symm; apply decide_eq_false
      intro hmemF
      have hsub_D : ∀ M u a, a ∈ filterDiscBits M u → a ∈ M := by
        intro M u a ha
        induction M with
        | nil => simp [filterDiscBits] at ha
        | cons y ys ihy =>
          simp only [filterDiscBits] at ha
          split at ha
          · cases ha with
            | head => exact List.mem_cons_self
            | tail _ hm' => exact List.mem_cons_of_mem y (ihy hm')
          · exact List.mem_cons_of_mem y (ihy ha)
      exact hmem (hsub_D D usedMask _ hmemF)
  · simp only [hj, ↓reduceIte]
    symm
    have hlt64 : ∀ L : List Nat, (∀ p ∈ L, 8 * baseByte ≤ p ∧ p < 8 * baseByte + 64) →
        buildSingleMask L baseByte < 2 ^ 64 := by
      intro L hL
      induction L with
      | nil => simp [buildSingleMask]
      | cons p ps ih =>
        have hp := hL p (by simp)
        have h1 : (1 <<< (63 - (p - 8 * baseByte))) < 2 ^ 64 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by omega) (by omega)
        have h2 := ih (fun q hq => hL q (List.mem_cons_of_mem p hq))
        exact Nat.or_lt_two_pow h1 h2
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hlt64 _ hsub_in) (Nat.pow_le_pow_right (by omega) (by omega)))

/--
  **SPK-Direct Bit Insertion Theorem (`Integer.expand`)**:
  When inserting a new discriminative bit at bit position `bitPos` (`0 ≤ bitPos ≤ m`) in an `m`-bit SPK,
  let `keepMask := (2 ^ (m + 1) - 1) ^^^ (1 <<< bitPos)`.
  Then `pdep oldSpk keepMask (m + 1)` (`Integer.expand(oldSpk, keepMask)`):
  - keeps bits `< bitPos` unchanged
  - inserts `0` at bit `bitPos`
  - shifts bits `≥ bitPos` left by 1!
-/
theorem testBit_pdep_insertZeroBit (oldSpk m bitPos j : Nat) (hbp : bitPos ≤ m) :
    let keepMask := (2 ^ (m + 1) - 1) ^^^ (1 <<< bitPos)
    Nat.testBit (pdep oldSpk keepMask (m + 1)) j =
      if j < bitPos then Nat.testBit oldSpk j
      else if j = bitPos then false
      else if j < m + 1 then Nat.testBit oldSpk (j - 1)
      else false := by
  intro keepMask
  have hkm : ∀ i < m + 1, Nat.testBit keepMask i = decide (i ≠ bitPos) := by
    intro i hi
    show Nat.testBit ((2 ^ (m + 1) - 1) ^^^ (1 <<< bitPos)) i = _
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
    have hshift : Nat.testBit (1 <<< bitPos) i = decide (i = bitPos) := by
      rw [Nat.testBit_shiftLeft]
      by_cases hge : i ≥ bitPos
      · rw [decide_eq_true hge, Bool.true_and]
        by_cases heq : i = bitPos
        · subst heq; simp
        · rw [decide_eq_false heq]
          have hne0 : i - bitPos ≠ 0 := by omega
          cases hsub : i - bitPos with
          | zero => exact absurd hsub hne0
          | succ k => simp [Nat.testBit_succ]
      · have hne : i ≠ bitPos := by omega
        simp [hge, hne]
    rw [hshift]
    by_cases heq : i = bitPos <;> simp [heq]
  have hpc_lt : ∀ i ≤ bitPos, pextPopcount keepMask i = i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i' ihi =>
      unfold pextPopcount
      rw [hkm i' (by omega), decide_eq_true (by omega), ihi (by omega)]
      simp; omega
  have hpc_gt : ∀ i, bitPos < i → i ≤ m + 1 → pextPopcount keepMask i = i - 1 := by
    intro i hgt hle
    induction i with
    | zero => omega
    | succ i' ihi =>
      unfold pextPopcount
      by_cases heq : i' = bitPos
      · subst heq
        rw [hkm i' (by omega), decide_eq_false (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hpc_lt i' (Nat.le_refl _)]
        omega
      · rw [hkm i' (by omega), decide_eq_true heq, ihi (by omega) (by omega)]
        simp; omega
  rw [testBit_pdep]
  by_cases hlt1 : j < bitPos
  · have hltm : j < m + 1 := by omega
    simp only [hltm, ↓reduceIte, hkm j hltm, decide_eq_true (by omega : j ≠ bitPos),
               hpc_lt j (by omega), hlt1]
  · by_cases heq : j = bitPos
    · subst heq
      have hltm : j < m + 1 := by omega
      simp only [hltm, ↓reduceIte, hkm j hltm, decide_eq_false (by omega : ¬(j ≠ j)),
                 Bool.false_eq_true, Nat.lt_irrefl]
    · by_cases hltm : j < m + 1
      · simp only [hltm, ↓reduceIte, hkm j hltm, decide_eq_true heq,
                   hpc_gt j (by omega) (by omega), hlt1, heq]
      · simp [hlt1, heq, hltm]

/-! ### Part 6: Direct-Shift `SingleMaskNode` Equivalence (Zero `Long.compress` on Span ≤ 31) -/

private theorem exists_bit_of_lt_pextPopcount (mask w i : Nat) (hi : i < pextPopcount mask w) :
    ∃ j < w, Nat.testBit mask j = true ∧ pextPopcount mask j = i := by
  induction w with
  | zero => simp [pextPopcount] at hi
  | succ w' ih =>
    unfold pextPopcount at hi
    by_cases hm : Nat.testBit mask w' = true
    · simp only [hm, ↓reduceIte] at hi
      by_cases heq : i = pextPopcount mask w'
      · exact ⟨w', Nat.lt_succ_self w', hm, heq.symm⟩
      · obtain ⟨j, hj, hmj, hpc⟩ := ih (by omega)
        exact ⟨j, Nat.lt_trans hj (Nat.lt_succ_self w'), hmj, hpc⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hi
      obtain ⟨j, hj, hmj, hpc⟩ := ih hi
      exact ⟨j, Nat.lt_trans hj (Nat.lt_succ_self w'), hmj, hpc⟩

/-- Exact inverse round-trip for `SingleMaskNode.unpackAllSpks`:
    `Integer.compress(Integer.expand(spk, directMask), directMask) = spk`. -/
theorem pext_pdep_eq (spk mask w : Nat) (hspk : spk < 2 ^ pextPopcount mask w) :
    pext (pdep spk mask w) mask w = spk := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < pextPopcount mask w
  · obtain ⟨j, hj, hmj, hpc⟩ := exists_bit_of_lt_pextPopcount mask w i hi
    rw [← hpc, testBit_pext_at (pdep spk mask w) mask w j hj hmj, testBit_pdep]
    simp [hj, hmj]
  · have hpow : 2 ^ pextPopcount mask w ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pext_lt_pow _ mask w) hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hspk hpow)]

/--
  **Direct-Shift `SingleMaskNode` Equivalence Theorem**:
  For any dense SPK `spk < 2 ^ pextPopcount directMask w` and shifted key word `shifted`,
  matching the `pdep`-expanded SPK against `shifted &&& directMask` is **IDENTICAL** to
  matching `spk` against `pext shifted directMask w`!
  Certifies avoiding `Long.compress` on all `SingleMaskNode`s whose discriminative-bit span is `≤ 31`.
-/
theorem directShift_spkMatches_equiv (spk shifted directMask w : Nat)
    (hspk : spk < 2 ^ pextPopcount directMask w) :
    spkMatches (pdep spk directMask w) (shifted &&& directMask) =
      spkMatches spk (pext shifted directMask w) := by
  apply Bool.eq_iff_iff.mpr
  rw [spkMatches_iff_testBit, spkMatches_iff_testBit]
  constructor
  · intro h i hsi
    have hi : i < pextPopcount directMask w := by
      by_cases hlt : i < pextPopcount directMask w
      · exact hlt
      · exfalso
        have hpow : 2 ^ pextPopcount directMask w ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hspk hpow)
        rw [this] at hsi; contradiction
    obtain ⟨j, hj, hmj, hpc⟩ := exists_bit_of_lt_pextPopcount directMask w i hi
    have hpdep : Nat.testBit (pdep spk directMask w) j = true := by
      rw [testBit_pdep]; simp [hj, hmj, hpc, hsi]
    have hand := h j hpdep
    rw [Nat.testBit_and] at hand
    have hsh : Nat.testBit shifted j = true := (Bool.and_eq_true _ _).mp hand |>.1
    rw [← hpc, testBit_pext_at shifted directMask w j hj hmj, hsh]
  · intro h j hpdep
    rw [testBit_pdep] at hpdep
    by_cases hj : j < w
    · simp only [hj, ↓reduceIte] at hpdep
      by_cases hmj : Nat.testBit directMask j = true
      · simp only [hmj, ↓reduceIte] at hpdep
        have hpe := h (pextPopcount directMask j) hpdep
        rw [testBit_pext_at shifted directMask w j hj hmj] at hpe
        rw [Nat.testBit_and, hpe, hmj]; rfl
      · simp only [hmj, Bool.false_eq_true, ↓reduceIte] at hpdep
    · simp only [hj, ↓reduceIte] at hpdep
      contradiction

end HOT

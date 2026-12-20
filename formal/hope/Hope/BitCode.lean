namespace Hope

/-- A bitstring stored MSB-first (`false < true`). -/
abbrev Bits := List Bool

/-- Strict lexicographic ordering on bitstrings (`false < true`, shorter prefix < longer). -/
def bitsLt : Bits → Bits → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | a :: as, b :: bs => (a = false ∧ b = true) ∨ (a = b ∧ bitsLt as bs)

/-- Strict prefix predicate on bitstrings. -/
def isPrefix : Bits → Bits → Prop
  | [], _ => True
  | _ :: _, [] => False
  | a :: as, b :: bs => a = b ∧ isPrefix as bs

theorem isPrefix_refl (xs : Bits) : isPrefix xs xs := by
  induction xs with
  | nil => trivial
  | cons a as ih => exact ⟨rfl, ih⟩

theorem isPrefix_append (xs ys : Bits) : isPrefix xs (xs ++ ys) := by
  induction xs with
  | nil => trivial
  | cons a as ih => exact ⟨rfl, ih⟩

theorem isPrefix_eq_of_append {p q r s : Bits} (h : p ++ r = q ++ s) :
    isPrefix p q ∨ isPrefix q p := by
  induction p generalizing q with
  | nil => exact Or.inl trivial
  | cons a as ih =>
    cases q with
    | nil => exact Or.inr trivial
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨hab, htail⟩
      subst hab
      rcases ih htail with h1 | h2
      · exact Or.inl ⟨rfl, h1⟩
      · exact Or.inr ⟨rfl, h2⟩

/-- Core prefix-free concatenation lemma: if `p < q` and `p` is NOT a prefix of `q`,
    then `p ++ r < q ++ s` for ALL suffixes `r, s`! -/
theorem bitsLt_append_of_not_prefix {p q : Bits} (hlt : bitsLt p q) (hnp : ¬ isPrefix p q)
    (r s : Bits) : bitsLt (p ++ r) (q ++ s) := by
  induction p generalizing q with
  | nil => exact absurd trivial hnp
  | cons a as ih =>
    cases q with
    | nil => exact False.elim hlt
    | cons b bs =>
      simp only [List.cons_append, bitsLt]
      rcases hlt with ⟨ha, hb⟩ | ⟨hab, htail⟩
      · exact Or.inl ⟨ha, hb⟩
      · subst hab
        have hnp' : ¬ isPrefix as bs := fun hp => hnp ⟨rfl, hp⟩
        exact Or.inr ⟨rfl, ih htail hnp'⟩

theorem bitsLt_append_left (p : Bits) {r s : Bits} (h : bitsLt r s) :
    bitsLt (p ++ r) (p ++ s) := by
  induction p with
  | nil => exact h
  | cons a as ih => exact Or.inr ⟨rfl, ih⟩

theorem bitsLt_irrefl (xs : Bits) : ¬ bitsLt xs xs := by
  induction xs with
  | nil => exact id
  | cons a as ih =>
    intro h
    rcases h with ⟨ha, hb⟩ | ⟨_, htail⟩
    · rw [ha] at hb; cases hb
    · exact ih htail

theorem bitsLt_asym {xs ys : Bits} (h1 : bitsLt xs ys) (h2 : bitsLt ys xs) : False := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => exact h1 | cons _ _ => exact h2
  | cons a as ih =>
    cases ys with
    | nil => exact h1
    | cons b bs =>
      rcases h1 with ⟨ha1, hb1⟩ | ⟨hab, ht1⟩
      · rcases h2 with ⟨hb2, ha2⟩ | ⟨hba, _⟩
        · rw [ha1] at ha2; cases ha2
        · rw [ha1, hb1] at hba; cases hba
      · subst hab
        rcases h2 with ⟨ha2, hb2⟩ | ⟨_, ht2⟩
        · rw [ha2] at hb2; cases hb2
        · exact ih ht1 ht2

/-- Strict lexicographic ordering on `Nat` token streams (`xs < ys`). -/
def natListLt : List Nat → List Nat → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | x :: xs, y :: ys => x < y ∨ (x = y ∧ natListLt xs ys)

/-- An Order-Preserving Prefix-Free Codebook (`OPCodebook n`) maps ranks `0..n-1` to
    non-empty, prefix-free, strictly ascending bitstrings. -/
structure OPCodebook (n : Nat) where
  code : Fin n → Bits
  nonempty : ∀ i, code i ≠ []
  strictMono : ∀ i j : Fin n, i.val < j.val → bitsLt (code i) (code j)
  prefixFree : ∀ i j : Fin n, i ≠ j → ¬ isPrefix (code i) (code j)

/-- Encode a list of valid ranks using `cb`. -/
def encodeRanks {n : Nat} (cb : OPCodebook n) : List (Fin n) → Bits
  | [] => []
  | i :: rest => cb.code i ++ encodeRanks cb rest

/-- Helper: strict lexicographic order on `List (Fin n)`. -/
def finListLt {n : Nat} : List (Fin n) → List (Fin n) → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | x :: xs, y :: ys => x.val < y.val ∨ (x = y ∧ finListLt xs ys)

/-- Fundamental HOPE Codebook Theorem: encoding a list of symbols via an `OPCodebook`
    strictly preserves lexicographic order! -/
theorem encodeRanks_lt_iff {n : Nat} (cb : OPCodebook n) (xs ys : List (Fin n)) :
    finListLt xs ys ↔ bitsLt (encodeRanks cb xs) (encodeRanks cb ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [finListLt, encodeRanks, bitsLt]
    | cons y ys =>
      simp only [finListLt, encodeRanks, true_iff]
      cases hcy : cb.code y with
      | nil => exact absurd hcy (cb.nonempty y)
      | cons b bs => simp [bitsLt]
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [finListLt, encodeRanks, false_iff]
      cases hcx : cb.code x with
      | nil => exact absurd hcx (cb.nonempty x)
      | cons a as => simp [bitsLt]
    | cons y ys =>
      simp only [finListLt, encodeRanks]
      by_cases hxy : x = y
      · subst hxy
        have hnotlt : ¬ (x.val < x.val) := Nat.lt_irrefl _
        constructor
        · intro h
          rcases h with hlt | ⟨_, htail⟩
          · exact absurd hlt hnotlt
          · exact bitsLt_append_left (cb.code x) ((ih ys).mp htail)
        · intro h
          have htail : bitsLt (encodeRanks cb xs) (encodeRanks cb ys) := by
            have aux : ∀ p r s, bitsLt (p ++ r) (p ++ s) → bitsLt r s := by
              intro p r s hp
              induction p with
              | nil => exact hp
              | cons a as ihp =>
                rcases hp with ⟨ha, hb⟩ | ⟨_, hrest⟩
                · rw [ha] at hb; cases hb
                · exact ihp hrest
            exact aux (cb.code x) _ _ h
          exact Or.inr ⟨rfl, (ih ys).mpr htail⟩
      · constructor
        · intro h
          rcases h with hlt | ⟨heq, _⟩
          · exact bitsLt_append_of_not_prefix (cb.strictMono x y hlt) (cb.prefixFree x y hxy) _ _
          · exact absurd heq hxy
        · intro h
          rcases Nat.lt_or_gt_of_ne (fun hval => hxy (Fin.ext hval)) with hlt | hgt
          · exact Or.inl hlt
          · have hrev := bitsLt_append_of_not_prefix (cb.strictMono y x hgt)
              (cb.prefixFree y x (Ne.symm hxy)) (encodeRanks cb ys) (encodeRanks cb xs)
            exact False.elim (bitsLt_asym h hrev)

/-- Injectivity of `encodeRanks` (immediate corollary of `OPCodebook` prefix-freeness). -/
theorem encodeRanks_injective {n : Nat} (cb : OPCodebook n) {xs ys : List (Fin n)}
    (h : encodeRanks cb xs = encodeRanks cb ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [encodeRanks] at h
      cases hcy : cb.code y with
      | nil => exact absurd hcy (cb.nonempty y)
      | cons b bs => rw [hcy] at h; simp at h
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [encodeRanks] at h
      cases hcx : cb.code x with
      | nil => exact absurd hcx (cb.nonempty x)
      | cons a as => rw [hcx] at h; simp at h
    | cons y ys =>
      simp only [encodeRanks] at h
      by_cases hxy : x = y
      · subst hxy
        have htail := List.append_cancel_left h
        exact congrArg (List.cons x) (ih htail)
      · rcases isPrefix_eq_of_append h with hp | hp
        · exact absurd hp (cb.prefixFree x y hxy)
        · exact absurd hp (cb.prefixFree y x (Ne.symm hxy))

/-! ### Canonical Binary Integer Encoding (Gilbert-Moore / Hu-Tucker Construction) -/

/-- Convert `val < 2^len` into an MSB-first `Bits` list of exact length `len`. -/
def natToBits (len val : Nat) : Bits :=
  match len with
  | 0 => []
  | k + 1 => natToBits k (val / 2) ++ [val % 2 == 1]

theorem natToBits_length (len val : Nat) : (natToBits len val).length = len := by
  induction len generalizing val with
  | zero => rfl
  | succ k ih => simp [natToBits, ih]

/-- MSB-first bit conversion preserves `<` on fixed-width `len`-bit unsigned integers! -/
theorem natToBits_lt_of_lt (len a b : Nat) (ha : a < 2 ^ len) (hb : b < 2 ^ len) (hlt : a < b) :
    bitsLt (natToBits len a) (natToBits len b) := by
  induction len generalizing a b with
  | zero => omega
  | succ k ih =>
    simp only [natToBits]
    have ha' : a / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      omega
    have hb' : b / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      omega
    by_cases hdiv : a / 2 < b / 2
    · have hlt' := ih (a / 2) (b / 2) ha' hb' hdiv
      have hnp : ¬ isPrefix (natToBits k (a / 2)) (natToBits k (b / 2)) := by
        intro hp
        have heq : ∀ p q : Bits, p.length = q.length → isPrefix p q → p = q := by
          intro p q
          induction p generalizing q with
          | nil => intro hl _; cases q with | nil => rfl | cons _ _ => simp at hl
          | cons x xs ihp =>
            intro hl hpx
            cases q with
            | nil => simp at hl
            | cons y ys =>
              simp only [List.length_cons, Nat.succ.injEq] at hl
              rw [hpx.1, ihp ys hl hpx.2]
        have hlenEq : (natToBits k (a / 2)).length = (natToBits k (b / 2)).length := by
          rw [natToBits_length, natToBits_length]
        have hbitEq := heq _ _ hlenEq hp
        rw [hbitEq] at hlt'
        exact bitsLt_irrefl _ hlt'
      exact bitsLt_append_of_not_prefix hlt' hnp _ _
    · have hdivEq : a / 2 = b / 2 := by omega
      have ham : a % 2 = 0 := by omega
      have hbm : b % 2 = 1 := by omega
      rw [hdivEq]
      exact bitsLt_append_left (natToBits k (b / 2)) (by simp [ham, hbm, bitsLt])

/-- Prefix-freeness of shifted Kraft-interval codes: if `v1 + 1 ≤ v2 / 2^d` (for `l1 ≤ l2`),
    then `natToBits l1 v1` is strictly less than and NOT a prefix of `natToBits l2 v2`. -/
theorem natToBits_prefix_of_div (k d v : Nat) :
    natToBits (k + d) v = natToBits k (v / 2 ^ d) ++ natToBits d (v % 2 ^ d) := by
  induction d generalizing v with
  | zero => simp [natToBits]
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
    have hdiv : v / 2 / 2 ^ d = v / 2 ^ (d + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← hpow]
    have hmod1 : (v / 2) % 2 ^ d = (v % 2 ^ (d + 1)) / 2 := by
      rw [hpow, Nat.mod_mul_left_div_self]
    have hmod2 : v % 2 = (v % 2 ^ (d + 1)) % 2 := by
      rw [hpow]
      have : 2 ∣ 2 ^ d * 2 := Nat.dvd_mul_left 2 (2 ^ d)
      exact (Nat.mod_mod_of_dvd v this).symm
    have hkd : k + (d + 1) = (k + d) + 1 := by omega
    rw [hkd, natToBits, ih (v / 2), hdiv, hmod1, List.append_assoc]
    congr 1
    simp only [natToBits, hmod2]

/-! ### MSB-First Bit-to-Byte Packing (Zero-Padded to Byte Boundary) -/

/-- Pack an 8-bit MSB-first chunk into a `UInt8` (padding trailing missing bits with `false`). -/
def bitsToByte : Bits → Nat
  | bs =>
    let b (i : Nat) : Nat := if bs.getD i false then 1 else 0
    b 0 * 128 + b 1 * 64 + b 2 * 32 + b 3 * 16 + b 4 * 8 + b 5 * 4 + b 6 * 2 + b 7

/-- Pad `bs` with trailing `false` bits to the next multiple of 8 (zero-pad if already aligned). -/
def padToByte (bs : Bits) : Bits :=
  let rem := bs.length % 8
  if rem == 0 then bs else bs ++ List.replicate (8 - rem) false

/-- If `bs1 < bs2` and `bs1` is NOT a prefix of `bs2`, then zero-padding both bitstrings
    to byte boundaries preserves `bitsLt` unconditionally! -/
theorem padToByte_lt_of_not_prefix {bs1 bs2 : Bits}
    (hlt : bitsLt bs1 bs2) (hnp : ¬ isPrefix bs1 bs2) :
    bitsLt (padToByte bs1) (padToByte bs2) := by
  dsimp only [padToByte]
  split <;> split
  · exact hlt
  · simpa [List.append_nil] using bitsLt_append_of_not_prefix hlt hnp [] _
  · simpa [List.append_nil] using bitsLt_append_of_not_prefix hlt hnp _ []
  · exact bitsLt_append_of_not_prefix hlt hnp _ _

end Hope

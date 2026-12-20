/-
  Wormhole/Key.lean

  Byte-string key model for Wormhole (Wu et al., EuroSys 2019):
  - Explicit-length byte strings `Bytes := List UInt8` (no NUL-escaping required!).
  - Strict lexicographic total order (`lexLt`, `lexLe`, `lexCmp`).
  - Prefix properties including `prefix_convexity` (every MetaTrie prefix covers a
    contiguous interval of leaves) and byte-divergence ordering lemmas.
  - `shortestAnchor` (EuroSys '19 §3.1): shortest distinguishing separator between
    consecutive leaves, proven to satisfy `prevMax < shortestAnchor ≤ nextMin`.
-/

namespace Wormhole

/-- Variable-length binary key (explicit length; empty key `[]` is the global minimum). -/
abbrev Bytes := List UInt8

/-- Strict lexicographic comparison on byte strings (`[] < b :: bs`). -/
def lexLt : Bytes → Bytes → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a < b then true
    else if a == b then lexLt as bs
    else false

/-- Non-strict lexicographic order on byte strings. -/
def lexLe (a b : Bytes) : Bool :=
  lexLt a b || a == b

/-- Three-way lexicographic comparison. -/
def lexCmp : Bytes → Bytes → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if a < b then .lt
    else if a == b then lexCmp as bs
    else .gt

/-! ### Basic Order Properties of `lexLt` and `lexLe` -/

theorem lexLt_irrefl (a : Bytes) : lexLt a a = false := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [lexLt]
    have hlt : ¬(x < x) := Nat.lt_irrefl x.toNat
    simp [hlt, ih]

theorem lexLt_asymm {a b : Bytes} (h : lexLt a b = true) : lexLt b a = false := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [lexLt] at h
    | cons _ _ => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLt] at h
    | cons y ys =>
      simp only [lexLt] at h ⊢
      by_cases hxy : x < y
      · have hyx : ¬(y < x) := fun h1 => Nat.lt_asymm hxy h1
        have hne : (y == x) = false := by
          apply beq_false_of_ne
          intro heq; subst heq; exact Nat.lt_irrefl _ hxy
        simp [hyx, hne]
      · simp only [hxy, ↓reduceIte] at h
        by_cases heq : (x == y) = true
        · have hxy_eq : x = y := eq_of_beq heq
          subst hxy_eq
          simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
          have hnn : ¬(x < x) := Nat.lt_irrefl x.toNat
          simp [hnn, ih h]
        · simp [heq] at h

theorem lexLt_trans {a b c : Bytes} (hab : lexLt a b = true) (hbc : lexLt b c = true) :
    lexLt a c = true := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => simp [lexLt] at hab
    | cons _ _ =>
      cases c with
      | nil => simp [lexLt] at hbc
      | cons _ _ => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLt] at hab
    | cons y ys =>
      cases c with
      | nil => simp [lexLt] at hbc
      | cons z zs =>
        simp only [lexLt] at hab hbc ⊢
        by_cases hxy : x < y
        · by_cases hyz : y < z
          · have hxz : x < z := Nat.lt_trans hxy hyz
            simp [hxz]
          · simp only [hyz, ↓reduceIte] at hbc
            by_cases hyz_eq : (y == z) = true
            · have := eq_of_beq hyz_eq; subst this; simp [hxy]
            · simp [hyz_eq] at hbc
        · simp only [hxy, ↓reduceIte] at hab
          by_cases hxy_eq : (x == y) = true
          · have := eq_of_beq hxy_eq; subst this
            simp only [beq_self_eq_true, ↓reduceIte] at hab
            by_cases hyz : x < z
            · simp [hyz]
            · simp only [hyz, ↓reduceIte] at hbc ⊢
              by_cases hxz_eq : (x == z) = true
              · simp only [hxz_eq, ↓reduceIte] at hbc ⊢
                exact ih hab hbc
              · simp [hxz_eq] at hbc
          · simp [hxy_eq] at hab

theorem lexLt_trichotomy (a b : Bytes) :
    lexLt a b = true ∨ a = b ∨ lexLt b a = true := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl rfl
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inr (Or.inr rfl)
    | cons y ys =>
      rcases Nat.lt_trichotomy x.toNat y.toNat with h1 | h2 | h3
      · left; simp [lexLt, UInt8.lt_iff_toNat_lt, h1]
      · have heq : x = y := UInt8.toNat_inj.mp h2
        subst heq
        rcases ih ys with hlt | heq' | hgt
        · left
          have hnn : ¬(x < x) := Nat.lt_irrefl x.toNat
          simp [lexLt, hnn, hlt]
        · right; left; subst heq'; rfl
        · right; right
          have hnn : ¬(x < x) := Nat.lt_irrefl x.toNat
          simp [lexLt, hnn, hgt]
      · right; right; simp [lexLt, UInt8.lt_iff_toNat_lt, h3]

theorem lexLt_ne {a b : Bytes} (h : lexLt a b = true) : a ≠ b := by
  intro heq; subst heq; rw [lexLt_irrefl] at h; contradiction

theorem lexLe_refl (a : Bytes) : lexLe a a = true := by
  simp [lexLe]

theorem lexLe_nil (a : Bytes) : lexLe [] a = true := by
  cases a <;> simp [lexLe, lexLt]

theorem lexLe_of_lexLt {a b : Bytes} (h : lexLt a b = true) : lexLe a b = true := by
  simp [lexLe, h]

theorem lexLe_iff {a b : Bytes} : lexLe a b = true ↔ lexLt a b = true ∨ a = b := by
  simp [lexLe]

theorem lexLe_eq_false_iff {a b : Bytes} : lexLe a b = false ↔ lexLt b a = true := by
  constructor
  · intro h
    rcases lexLt_trichotomy a b with h1 | h2 | h3
    · rw [lexLe_of_lexLt h1] at h; contradiction
    · subst h2; rw [lexLe_refl] at h; contradiction
    · exact h3
  · intro h
    cases hl : lexLe a b
    · rfl
    · rcases lexLe_iff.mp hl with h1 | h2
      · rw [lexLt_asymm h1] at h; contradiction
      · subst h2; rw [lexLt_irrefl] at h; contradiction

theorem lexLe_trans {a b c : Bytes} (hab : lexLe a b = true) (hbc : lexLe b c = true) :
    lexLe a c = true := by
  rcases lexLe_iff.mp hab with h1 | rfl
  · rcases lexLe_iff.mp hbc with h2 | rfl
    · exact lexLe_of_lexLt (lexLt_trans h1 h2)
    · exact lexLe_of_lexLt h1
  · exact hbc

theorem lexLt_of_lexLe_of_lexLt {a b c : Bytes} (hab : lexLe a b = true) (hbc : lexLt b c = true) :
    lexLt a c = true := by
  rcases lexLe_iff.mp hab with h1 | rfl
  · exact lexLt_trans h1 hbc
  · exact hbc

theorem lexLt_of_lexLt_of_lexLe {a b c : Bytes} (hab : lexLt a b = true) (hbc : lexLe b c = true) :
    lexLt a c = true := by
  rcases lexLe_iff.mp hbc with h2 | rfl
  · exact lexLt_trans hab h2
  · exact hab

theorem lexLe_antisymm {a b : Bytes} (hab : lexLe a b = true) (hba : lexLe b a = true) : a = b := by
  rcases lexLe_iff.mp hab with h1 | h2
  · rcases lexLe_iff.mp hba with h3 | h4
    · rw [lexLt_asymm h1] at h3; contradiction
    · exact h4.symm
  · exact h2

theorem lexLt_append_left (p a b : Bytes) : lexLt (p ++ a) (p ++ b) = lexLt a b := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, lexLt]
    have hnn : ¬(x < x) := Nat.lt_irrefl x.toNat
    simp [hnn, ih]

theorem lexLe_append_left (p a b : Bytes) : lexLe (p ++ a) (p ++ b) = lexLe a b := by
  simp only [lexLe, lexLt_append_left]
  congr 1
  by_cases h : a = b
  · subst h; simp
  · have h1 : (a == b) = false := beq_false_of_ne h
    have h2 : (p ++ a == p ++ b) = false := beq_false_of_ne (fun heq => h (List.append_cancel_left heq))
    rw [h1, h2]

theorem lexLt_cons_of_lt {x y : UInt8} (h : x < y) (xs ys : Bytes) :
    lexLt (x :: xs) (y :: ys) = true := by
  simp [lexLt, h]

/-! ### Prefixes & Convexity Theorems -/

/-- `IsPrefix p k` holds iff `p` is a prefix of `k`. -/
def IsPrefix (p k : Bytes) : Prop :=
  ∃ s, p ++ s = k

theorem isPrefix_refl (p : Bytes) : IsPrefix p p := ⟨[], by simp⟩

theorem isPrefix_nil (k : Bytes) : IsPrefix [] k := ⟨k, rfl⟩

theorem isPrefix_trans {a b c : Bytes} (h1 : IsPrefix a b) (h2 : IsPrefix b c) : IsPrefix a c := by
  obtain ⟨s1, rfl⟩ := h1
  obtain ⟨s2, rfl⟩ := h2
  exact ⟨s1 ++ s2, by simp [List.append_assoc]⟩

theorem isPrefix_length_le {p k : Bytes} (h : IsPrefix p k) : p.length ≤ k.length := by
  obtain ⟨s, rfl⟩ := h
  simp

theorem isPrefix_iff_take {p k : Bytes} :
    IsPrefix p k ↔ p.length ≤ k.length ∧ k.take p.length = p := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨by simp, by simp⟩
  · rintro ⟨hle, htake⟩
    refine ⟨k.drop p.length, ?_⟩
    have h := List.take_append_drop p.length k
    rwa [htake] at h

theorem isPrefix_take (k : Bytes) (n : Nat) : IsPrefix (k.take n) k :=
  ⟨k.drop n, List.take_append_drop n k⟩

theorem isPrefix_le {p k : Bytes} (h : IsPrefix p k) : lexLe p k = true := by
  obtain ⟨s, rfl⟩ := h
  have h1 := lexLe_append_left p [] s
  simp only [List.append_nil] at h1
  rw [h1]
  exact lexLe_nil s

theorem isPrefix_lt_of_ne {p k : Bytes} (h : IsPrefix p k) (hne : p ≠ k) : lexLt p k = true := by
  rcases lexLe_iff.mp (isPrefix_le h) with hlt | heq
  · exact hlt
  · exact absurd heq hne

/-- Two keys extending `p` by bytes `c1 < c2` are strictly ordered: `p ++ c1 :: _ < p ++ c2 :: _`. -/
theorem lexLt_of_prefix_byte_lt {p a b : Bytes} {c1 c2 : UInt8}
    (ha : IsPrefix (p ++ [c1]) a) (hb : IsPrefix (p ++ [c2]) b) (hc : c1 < c2) :
    lexLt a b = true := by
  obtain ⟨sa, rfl⟩ := ha
  obtain ⟨sb, rfl⟩ := hb
  simp only [List.append_assoc, List.singleton_append]
  rw [lexLt_append_left]
  exact lexLt_cons_of_lt hc sa sb

/-- **Prefix Convexity**: If `a ≤ b ≤ c` and both `a` and `c` have prefix `p`, then `b` has prefix `p`!
    This guarantees every `MetaTrie` node covers a contiguous interval `[leftmost, rightmost]` of leaves. -/
theorem prefix_convexity {p a b c : Bytes}
    (hab : lexLe a b = true) (hbc : lexLe b c = true)
    (hpa : IsPrefix p a) (hpc : IsPrefix p c) :
    IsPrefix p b := by
  obtain ⟨sa, rfl⟩ := hpa
  obtain ⟨sc, rfl⟩ := hpc
  induction p generalizing b with
  | nil => exact isPrefix_nil b
  | cons x xs ih =>
    cases b with
    | nil =>
      -- `x :: _ ≤ []` is impossible
      rcases lexLe_iff.mp hab with h1 | h2
      · simp [lexLt] at h1
      · simp at h2
    | cons y ys =>
      simp only [List.cons_append] at hab hbc
      have hxy : x.toNat ≤ y.toNat := by
        rcases lexLe_iff.mp hab with hlt | heq
        · simp only [lexLt] at hlt
          by_cases h1 : x < y
          · exact Nat.le_of_lt h1
          · simp only [h1, ↓reduceIte] at hlt
            by_cases h2 : (x == y) = true
            · have := eq_of_beq h2; subst this; exact Nat.le_refl _
            · simp [h2] at hlt
        · cases heq; exact Nat.le_refl _
      have hyx : y.toNat ≤ x.toNat := by
        rcases lexLe_iff.mp hbc with hlt | heq
        · simp only [lexLt] at hlt
          by_cases h1 : y < x
          · exact Nat.le_of_lt h1
          · simp only [h1, ↓reduceIte] at hlt
            by_cases h2 : (y == x) = true
            · have := eq_of_beq h2; subst this; exact Nat.le_refl _
            · simp [h2] at hlt
        · cases heq; exact Nat.le_refl _
      have hxy_eq : x = y := UInt8.toNat_inj.mp (Nat.le_antisymm hxy hyx)
      subst hxy_eq
      have hab' : lexLe (xs ++ sa) ys = true := by
        have h1 := lexLe_append_left [x] (xs ++ sa) ys
        simpa using h1.symm.trans hab
      have hbc' : lexLe ys (xs ++ sc) = true := by
        have h1 := lexLe_append_left [x] ys (xs ++ sc)
        simpa using h1.symm.trans hbc
      obtain ⟨sb, rfl⟩ := ih hab' hbc'
      exact ⟨sb, rfl⟩

/-- If `a < c`, `IsPrefix p c`, and `¬IsPrefix p a`, then `a < b` for EVERY `b` with `IsPrefix p b`!
    Crucial for proving that `u.leftmost - 1` has anchor `< k` whenever `k` extends `p`. -/
theorem lexLt_of_lt_prefix_not_prefix {p a b c : Bytes}
    (hac : lexLt a c = true) (hpc : IsPrefix p c) (hpb : IsPrefix p b) (hnpa : ¬IsPrefix p a) :
    lexLt a b = true := by
  rcases lexLt_trichotomy a b with hlt | rfl | hgt
  · exact hlt
  · exact absurd hpb hnpa
  · exfalso
    -- We have `b < a < c`, with `IsPrefix p b` and `IsPrefix p c` -> by convexity `IsPrefix p a`!
    exact hnpa (prefix_convexity (lexLe_of_lexLt hgt) (lexLe_of_lexLt hac) hpb hpc)

/-- Dual: if `a < c`, `IsPrefix p a`, and `¬IsPrefix p c`, then `b < c` for EVERY `b` with `IsPrefix p b`!
    Crucial for proving `k < anchors[v.rightmost + 1]` in the sibling-jump theorem. -/
theorem lexLt_of_prefix_lt_not_prefix {p a b c : Bytes}
    (hac : lexLt a c = true) (hpa : IsPrefix p a) (hpb : IsPrefix p b) (hnpc : ¬IsPrefix p c) :
    lexLt b c = true := by
  rcases lexLt_trichotomy b c with hlt | rfl | hgt
  · exact hlt
  · exact absurd hpb hnpc
  · exfalso
    exact hnpc (prefix_convexity (lexLe_of_lexLt hac) (lexLe_of_lexLt hgt) hpa hpb)

/-! ### Shortest Distinguishing Anchor Key (EuroSys '19 §3.1) -/

/--
  Given `prevMax < nextMin`, computes the shortest distinguishing anchor key `a`
  such that `prevMax < a ≤ nextMin` (truncating `nextMin` right after the first differing byte).
-/
def shortestAnchor : Bytes → Bytes → Bytes
  | [], [] => []
  | [], b :: _ => [b]
  | _ :: _, [] => []
  | a :: as, b :: bs =>
    if a == b then a :: shortestAnchor as bs
    else [b]

theorem lexLt_shortestAnchor {a b : Bytes} (h : lexLt a b = true) :
    lexLt a (shortestAnchor a b) = true := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [lexLt] at h
    | cons y ys => simp [shortestAnchor, lexLt]
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLt] at h
    | cons y ys =>
      simp only [shortestAnchor]
      simp only [lexLt] at h
      by_cases hlt : x < y
      · have hne : (x == y) = false := beq_false_of_ne (fun heq => by subst heq; exact Nat.lt_irrefl _ hlt)
        simp [hne, lexLt, hlt]
      · simp only [hlt, ↓reduceIte] at h
        by_cases heq : (x == y) = true
        · have hxy : x = y := eq_of_beq heq
          subst hxy
          simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
          have hnn : ¬(x < x) := Nat.lt_irrefl x.toNat
          simp [lexLt, hnn, ih h]
        · simp [heq] at h

theorem shortestAnchor_isPrefix {a b : Bytes} (h : lexLt a b = true) :
    IsPrefix (shortestAnchor a b) b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [lexLt] at h
    | cons y ys => exact ⟨ys, rfl⟩
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLt] at h
    | cons y ys =>
      simp only [shortestAnchor]
      simp only [lexLt] at h
      by_cases hlt : x < y
      · have hne : (x == y) = false := beq_false_of_ne (fun heq => by subst heq; exact Nat.lt_irrefl _ hlt)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ys, rfl⟩
      · simp only [hlt, ↓reduceIte] at h
        by_cases heq : (x == y) = true
        · have hxy : x = y := eq_of_beq heq
          subst hxy
          simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
          obtain ⟨s, hs⟩ := ih h
          exact ⟨s, by simp [hs]⟩
        · simp [heq] at h

theorem shortestAnchor_lexLe {a b : Bytes} (h : lexLt a b = true) :
    lexLe (shortestAnchor a b) b = true :=
  isPrefix_le (shortestAnchor_isPrefix h)

theorem shortestAnchor_length_le {a b : Bytes} (h : lexLt a b = true) :
    (shortestAnchor a b).length ≤ b.length :=
  isPrefix_length_le (shortestAnchor_isPrefix h)

end Wormhole

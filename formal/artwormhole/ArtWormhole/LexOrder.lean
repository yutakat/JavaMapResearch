/-
  ArtWormhole.LexOrder
  --------------------
  Lexicographic byte-list ordering and per-leaf LCP prefix-skipping theorems
  for ART-backed Wormhole (`ArtWormholeMap`).
-/

namespace ArtWormhole

abbrev ByteKey := List UInt8

/-- Three-way lexicographic comparison on unsigned byte lists. -/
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

instance : DecidableRel lexLt := fun a b => inferInstanceAs (Decidable (lexCmp a b = .lt))
instance : DecidableRel lexLe := fun a b => inferInstanceAs (Decidable (lexCmp a b ≠ .gt))

theorem lexCmp_refl (a : ByteKey) : lexCmp a a = .eq := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp [lexCmp, UInt8.lt_irrefl, ih]

theorem lexCmp_eq_iff (a b : ByteKey) : lexCmp a b = .eq ↔ a = b := by
  induction a generalizing b with
  | nil =>
    cases b <;> simp [lexCmp]
  | cons x xs ih =>
    cases b with
    | nil => simp [lexCmp]
    | cons y ys =>
      simp only [lexCmp]
      by_cases h1 : x < y
      · simp [h1]
        intro h; subst h; exact absurd h1 (UInt8.lt_irrefl _)
      · by_cases h2 : y < x
        · simp [h1, h2]
          intro h; subst h; exact absurd h2 (UInt8.lt_irrefl _)
        · have hxy : x = y := UInt8.le_antisymm (UInt8.not_lt.mp h2) (UInt8.not_lt.mp h1)
          simp [hxy, UInt8.lt_irrefl, ih ys]

theorem lexCmp_swap (a b : ByteKey) : lexCmp a b = (lexCmp b a).swap := by
  induction a generalizing b with
  | nil =>
    cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp only [lexCmp]
      by_cases h1 : x < y
      · have h2 : ¬ y < x := UInt8.not_lt.mpr (UInt8.le_of_lt h1)
        simp [h1, h2, Ordering.swap]
      · by_cases h2 : y < x
        · simp [h1, h2, Ordering.swap]
        · simp [h1, h2, ih ys]

theorem lexCmp_gt_iff (a b : ByteKey) : lexCmp a b = .gt ↔ lexLt b a := by
  rw [lexLt, lexCmp_swap b a]
  cases lexCmp a b <;> simp [Ordering.swap]

theorem lexLt_irrefl (a : ByteKey) : ¬ lexLt a a := by
  simp [lexLt, lexCmp_refl]

theorem lexLe_refl (a : ByteKey) : lexLe a a := by
  simp [lexLe, lexCmp_refl]

theorem lexLe_iff_lt_or_eq (a b : ByteKey) : lexLe a b ↔ lexLt a b ∨ a = b := by
  rw [lexLe, lexLt, ← lexCmp_eq_iff]
  cases lexCmp a b <;> simp

theorem lexLt_trans {a b c : ByteKey} (hab : lexLt a b) (hbc : lexLt b c) : lexLt a c := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => simp [lexLt, lexCmp] at hab
    | cons y ys =>
      cases c with
      | nil => simp [lexLt, lexCmp] at hbc
      | cons z zs => simp [lexLt, lexCmp]
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLt, lexCmp] at hab
    | cons y ys =>
      cases c with
      | nil => simp [lexLt, lexCmp] at hbc
      | cons z zs =>
        simp only [lexLt, lexCmp] at hab hbc ⊢
        by_cases hxy : x < y
        · by_cases hyz : y < z
          · have hxz : x < z := UInt8.lt_trans hxy hyz
            simp [hxz]
          · simp [hyz] at hbc
            by_cases hzy : z < y
            · simp [hzy] at hbc
            · have hyz_eq : y = z := UInt8.le_antisymm (UInt8.not_lt.mp hzy) (UInt8.not_lt.mp hyz)
              subst hyz_eq; simp [hxy]
        · simp [hxy] at hab
          by_cases hyx : y < x
          · simp [hyx] at hab
          · have hxy_eq : x = y := UInt8.le_antisymm (UInt8.not_lt.mp hyx) (UInt8.not_lt.mp hxy)
            subst hxy_eq
            simp [UInt8.lt_irrefl] at hab
            by_cases hxz : x < z
            · simp [hxz]
            · simp [hxz] at hbc ⊢
              by_cases hzx : z < x
              · simp [hzx] at hbc
              · simp [hzx] at hbc ⊢
                exact ih hab hbc

theorem lexLe_trans {a b c : ByteKey} (hab : lexLe a b) (hbc : lexLe b c) : lexLe a c := by
  rw [lexLe_iff_lt_or_eq] at hab hbc ⊢
  rcases hab with h1 | rfl
  · rcases hbc with h2 | rfl
    · exact Or.inl (lexLt_trans h1 h2)
    · exact Or.inl h1
  · exact hbc

theorem lexLt_of_lt_of_le {a b c : ByteKey} (hab : lexLt a b) (hbc : lexLe b c) : lexLt a c := by
  rw [lexLe_iff_lt_or_eq] at hbc
  rcases hbc with h | rfl
  · exact lexLt_trans hab h
  · exact hab

theorem lexLt_of_le_of_lt {a b c : ByteKey} (hab : lexLe a b) (hbc : lexLt b c) : lexLt a c := by
  rw [lexLe_iff_lt_or_eq] at hab
  rcases hab with h | rfl
  · exact lexLt_trans h hbc
  · exact hbc

theorem lexLe_of_lt {a b : ByteKey} (h : lexLt a b) : lexLe a b :=
  (lexLe_iff_lt_or_eq a b).mpr (Or.inl h)

theorem lexLe_total (a b : ByteKey) : lexLe a b ∨ lexLt b a := by
  rw [lexLe, ← lexCmp_gt_iff]
  cases lexCmp a b <;> simp

theorem lexNot_lt_iff_le {a b : ByteKey} : ¬ lexLt a b ↔ lexLe b a := by
  rw [lexLt, lexLe, lexCmp_swap a b]
  cases lexCmp b a <;> simp [Ordering.swap]

theorem lexNot_le_iff_lt {a b : ByteKey} : ¬ lexLe a b ↔ lexLt b a := by
  rw [lexLe, ← lexCmp_gt_iff]
  simp

theorem lexCmp_append_left (p a b : ByteKey) : lexCmp (p ++ a) (p ++ b) = lexCmp a b := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    simp [lexCmp, UInt8.lt_irrefl, ih]

theorem lexLt_append_left {p a b : ByteKey} : lexLt (p ++ a) (p ++ b) ↔ lexLt a b := by
  simp [lexLt, lexCmp_append_left]

theorem lexLe_append_left {p a b : ByteKey} : lexLe (p ++ a) (p ++ b) ↔ lexLe a b := by
  simp [lexLe, lexCmp_append_left]

theorem lexLt_prefix_cons (p : ByteKey) (b : UInt8) (rest : ByteKey) :
    lexLt p (p ++ b :: rest) := by
  have h : p = p ++ [] := by simp
  conv => lhs; rw [h]
  rw [lexLt_append_left]
  simp [lexLt, lexCmp]

theorem lexLt_cons_of_lt {x y : UInt8} (h : x < y) (xs ys : ByteKey) :
    lexLt (x :: xs) (y :: ys) := by
  simp [lexLt, lexCmp, h]

theorem lexLt_append_of_byte_lt (p : ByteKey) {x y : UInt8} (h : x < y) (xs ys : ByteKey) :
    lexLt (p ++ x :: xs) (p ++ y :: ys) := by
  rw [lexLt_append_left]
  exact lexLt_cons_of_lt h xs ys

/-! ### Per-leaf LCP Prefix-Skipping Theorems -/

/-- If `a ≤ k ≤ b` and both endpoints `a`, `b` share prefix `p` of length `n`,
    then every key `k` between them also starts with `p`. -/
theorem take_eq_of_le_le {n : Nat} {a k b : ByteKey}
    (hak : lexLe a k) (hkb : lexLe k b)
    (heq : a.take n = b.take n) : k.take n = a.take n := by
  induction n generalizing a k b with
  | zero => simp
  | succ m ih =>
    cases a with
    | nil =>
      cases b with
      | nil =>
        cases k with
        | nil => rfl
        | cons _ _ =>
          exfalso
          simp [lexLe, lexCmp] at hkb
      | cons _ _ => simp at heq
    | cons x xs =>
      cases b with
      | nil => simp at heq
      | cons z zs =>
        simp only [List.take_succ_cons, List.cons.injEq] at heq
        rcases heq with ⟨rfl, htail⟩
        cases k with
        | nil =>
          exfalso
          simp [lexLe, lexCmp] at hak
        | cons y ys =>
          have hxy : ¬ y < x := by
            intro hlt
            have : lexCmp (x :: xs) (y :: ys) = .gt := by
              have hnx : ¬ x < y := UInt8.not_lt.mpr (UInt8.le_of_lt hlt)
              simp [lexCmp, hnx, hlt]
            exact hak this
          have hyx : ¬ x < y := by
            intro hlt
            have : lexCmp (y :: ys) (x :: zs) = .gt := by
              have hny : ¬ y < x := UInt8.not_lt.mpr (UInt8.le_of_lt hlt)
              simp [lexCmp, hny, hlt]
            exact hkb this
          have hxy_eq : x = y := UInt8.le_antisymm (UInt8.not_lt.mp hxy) (UInt8.not_lt.mp hyx)
          subst hxy_eq
          have hak' : lexLe xs ys := by simpa [lexLe, lexCmp, UInt8.lt_irrefl] using hak
          have hkb' : lexLe ys zs := by simpa [lexLe, lexCmp, UInt8.lt_irrefl] using hkb
          simp only [List.take_succ_cons, List.cons.injEq, true_and]
          exact ih hak' hkb' htail

/-- Once a query `q` matches a leaf's common prefix of length `n`,
    comparing `q` with any leaf key `k` reduces to comparing `q.drop n` with `k.drop n`. -/
theorem lexCmp_drop_of_take_eq {n : Nat} {q k : ByteKey}
    (h : q.take n = k.take n) : lexCmp q k = lexCmp (q.drop n) (k.drop n) := by
  have hq : q = q.take n ++ q.drop n := (List.take_append_drop n q).symm
  have hk : k = k.take n ++ k.drop n := (List.take_append_drop n k).symm
  conv => lhs; rw [hq, hk, h]
  exact lexCmp_append_left (k.take n) (q.drop n) (k.drop n)

/-- Early-reject theorem (<): if `q.take n < p` and `k.take n = p` (with `p.length = n`),
    then `q < k` unconditionally without inspecting any suffix bytes. -/
theorem lexLt_of_take_lt {n : Nat} {q k : ByteKey}
    (h : lexLt (q.take n) (k.take n)) : lexLt q k := by
  induction n generalizing q k with
  | zero => simp [lexLt, lexCmp] at h
  | succ m ih =>
    cases q with
    | nil =>
      cases k with
      | nil => simp [lexLt, lexCmp] at h
      | cons _ _ => simp [lexLt, lexCmp]
    | cons x xs =>
      cases k with
      | nil => simp [lexLt, lexCmp] at h
      | cons y ys =>
        simp only [List.take_succ_cons, lexLt, lexCmp] at h ⊢
        by_cases hxy : x < y
        · simp [hxy]
        · by_cases hyx : y < x
          · simp [hxy, hyx] at h
          · simp [hxy, hyx] at h ⊢
            exact ih h

/-- Early-reject theorem (>): symmetric to `lexLt_of_take_lt`. -/
theorem lexGt_of_take_gt {n : Nat} {q k : ByteKey}
    (h : lexLt (k.take n) (q.take n)) : lexLt k q :=
  lexLt_of_take_lt h

end ArtWormhole

/-
  OpenAddr/Phi.lean

  Machine-checked formalization of Section 2's 2D-to-1D injection `φ : ℕ⁺ × ℕ⁺ ↪ ℕ⁺`
  from Farach-Colton, Krapivin, and Kuszmaul (arXiv:2501.02305, "Optimal Bounds for
  Open Addressing Without Reordering"):

    Given binary representations `i = a₁ a₂ ... a_p` (`a₁ = 1`) and `j = b₁ b₂ ... b_q` (`b₁ = 1`),
    `φ(i, j)` has binary representation:
      `1, b₁, 1, b₂, ..., 1, b_q, 0, a₁, a₂, ..., a_p`

  Proved theorems:
  1. `decodePhi_encodePhi`: exact left-inverse (`decodePhi (encodePhi i j) = some (i, j)`)
  2. `encodePhi_injective`: `φ` is a mathematical injection on `ℕ⁺ × ℕ⁺`
  3. `encodePhi_pos`: `0 < encodePhi i j`
  4. `encodePhi_bound`: `encodePhi i j < 16 * i * j * j` (exact `O(i · j²)` bound!)
-/

namespace OpenAddr

/-- MSB-first binary representation of a positive natural number `n > 0` (head bit is always `true`). -/
def toBitsMSB (n : Nat) : List Bool :=
  if n = 0 then []
  else if n = 1 then [true]
  else toBitsMSB (n / 2) ++ [n % 2 == 1]
termination_by n

/-- Evaluates an MSB-first bit list back to a natural number. -/
def fromBitsMSB (bs : List Bool) : Nat :=
  bs.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

private theorem fromBitsMSB_append (xs ys : List Bool) :
    fromBitsMSB (xs ++ ys) = fromBitsMSB xs * 2 ^ ys.length + fromBitsMSB ys := by
  unfold fromBitsMSB
  induction ys generalizing xs with
  | nil => simp
  | cons y rest ih =>
    have h1 : xs ++ y :: rest = (xs ++ [y]) ++ rest := by simp
    rw [h1, ih (xs ++ [y])]
    have hstep : List.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 (xs ++ [y]) =
        2 * List.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 xs + if y then 1 else 0 := by
      simp [List.foldl_append]
    have hrhs : List.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 (y :: rest) =
        (if y then 1 else 0) * 2 ^ rest.length +
          List.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 rest := by
      have hy : y :: rest = [y] ++ rest := rfl
      rw [hy]
      have := ih [y]
      simpa [List.foldl] using this
    rw [hstep, hrhs]
    simp only [List.length_cons, Nat.pow_succ]
    have hmul : (2 * List.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 xs + if y then 1 else 0) * 2 ^ rest.length =
        List.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 xs * (2 ^ rest.length * 2) +
        (if y then 1 else 0) * 2 ^ rest.length := by
      rw [Nat.add_mul]
      congr 1
      rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ rest.length)]
    omega

theorem fromBitsMSB_lt_pow (bs : List Bool) :
    fromBitsMSB bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [fromBitsMSB]
  | cons b rest ih =>
    have hcons : b :: rest = [b] ++ rest := rfl
    rw [hcons, fromBitsMSB_append [b] rest]
    have hb : fromBitsMSB [b] ≤ 1 := by cases b <;> decide
    simp only [List.length_append, List.length_singleton, Nat.pow_add, Nat.pow_one]
    have hmul : fromBitsMSB [b] * 2 ^ rest.length ≤ 2 ^ rest.length := by
      cases b <;> simp [fromBitsMSB]
    omega

theorem fromBitsMSB_toBitsMSB (n : Nat) :
    fromBitsMSB (toBitsMSB n) = n := by
  unfold toBitsMSB
  split
  · rename_i h0; subst h0; rfl
  · split
    · rename_i h1; subst h1; rfl
    · rename_i h0 h1
      rw [fromBitsMSB_append, fromBitsMSB_toBitsMSB (n / 2)]
      simp only [List.length_singleton, Nat.pow_one, fromBitsMSB, List.foldl, Nat.mul_zero, Nat.zero_add]
      by_cases hodd : n % 2 = 1
      · simp [hodd]; omega
      · have hev : n % 2 = 0 := by omega
        simp [hev]; omega
termination_by n

theorem toBitsMSB_head_true {n : Nat} (hn : 0 < n) :
    ∃ rest, toBitsMSB n = true :: rest := by
  unfold toBitsMSB
  have hne0 : n ≠ 0 := by omega
  simp only [hne0, ↓reduceIte]
  by_cases h1 : n = 1
  · simp only [h1, ↓reduceIte]; exact ⟨[], rfl⟩
  · simp only [h1, ↓reduceIte]
    have hdiv : 0 < n / 2 := by omega
    obtain ⟨r, hr⟩ := toBitsMSB_head_true hdiv
    rw [hr]
    exact ⟨r ++ [n % 2 == 1], rfl⟩
termination_by n

theorem toBitsMSB_fromBitsMSB_of_head_true {bs : List Bool} (hhead : ∃ rest, bs = true :: rest) :
    toBitsMSB (fromBitsMSB bs) = bs := by
  -- Induction on length of `bs`
  suffices h : ∀ k (xs : List Bool), xs.length = k → (∃ r, xs = true :: r) →
      toBitsMSB (fromBitsMSB xs) = xs from h bs.length bs rfl hhead
  intro k
  induction k with
  | zero =>
    intro xs hlen ⟨r, hr⟩; subst hr; simp at hlen
  | succ k ih =>
    intro xs hlen ⟨r, hr⟩
    cases r with
    | nil =>
      subst hr
      have hf : fromBitsMSB [true] = 1 := rfl
      rw [hf, toBitsMSB]; simp
    | cons b2 r2 =>
      -- `xs` has length ≥ 2, so write `xs = init ++ [last]` where `init` starts with `true`!
      have hsplit : ∀ (ys : List Bool), ys ≠ [] → ∃ init last, ys = init ++ [last] := by
        intro ys
        induction ys with
        | nil => intro h; exact absurd rfl h
        | cons y yr ihy =>
          intro _
          cases yr with
          | nil => exact ⟨[], y, rfl⟩
          | cons y2 yr2 =>
            obtain ⟨i', l', hl'⟩ := ihy (List.cons_ne_nil _ _)
            exact ⟨y :: i', l', by rw [hl']; rfl⟩
      obtain ⟨init, last, hsp⟩ := hsplit (b2 :: r2) (List.cons_ne_nil _ _)
      have hxs : xs = (true :: init) ++ [last] := by rw [hr, hsp]; rfl
      have hlen_init : (true :: init).length = k := by
        have := congrArg List.length hxs
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hval : fromBitsMSB xs = fromBitsMSB (true :: init) * 2 + if last then 1 else 0 := by
        rw [hxs, fromBitsMSB_append]
        simp [fromBitsMSB]
      have hinit_pos : 0 < fromBitsMSB (true :: init) := by
        have h1 : true :: init = [true] ++ init := rfl
        rw [h1, fromBitsMSB_append]
        have hpow : 0 < 2 ^ init.length := Nat.two_pow_pos _
        have hf1 : fromBitsMSB [true] = 1 := rfl
        rw [hf1, Nat.one_mul]; omega
      have hge2 : 2 ≤ fromBitsMSB xs := by
        rw [hval]; cases last <;> omega
      have hdiv : fromBitsMSB xs / 2 = fromBitsMSB (true :: init) := by
        rw [hval]; cases last <;> simp <;> omega
      have hmod : (fromBitsMSB xs % 2 == 1) = last := by
        rw [hval]; cases last <;> simp
      rw [toBitsMSB]
      have hne0 : fromBitsMSB xs ≠ 0 := by omega
      have hne1 : fromBitsMSB xs ≠ 1 := by omega
      simp only [hne0, hne1, ↓reduceIte, hdiv, hmod]
      rw [ih (true :: init) hlen_init ⟨init, rfl⟩, ← hxs]

/-- Bound on bit-length of `n > 0`: `2 ^ (toBitsMSB n).length ≤ 2 * n`. -/
theorem pow_length_toBitsMSB_le {n : Nat} (hn : 0 < n) :
    2 ^ (toBitsMSB n).length ≤ 2 * n := by
  obtain ⟨r, hr⟩ := toBitsMSB_head_true hn
  have hval := fromBitsMSB_toBitsMSB n
  rw [hr] at hval ⊢
  have h1 : true :: r = [true] ++ r := rfl
  rw [h1, fromBitsMSB_append] at hval
  have hf1 : fromBitsMSB [true] = 1 := rfl
  rw [hf1, Nat.one_mul] at hval
  simp only [List.length_cons, Nat.pow_succ]
  omega

/-- Interleaves `true` before every bit of `bs`: `[b₁, b₂, ...] ↦ [true, b₁, true, b₂, ...]`. -/
def tagOnes : List Bool → List Bool
  | [] => []
  | b :: rest => true :: b :: tagOnes rest

theorem tagOnes_length (bs : List Bool) :
    (tagOnes bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b rest ih => simp [tagOnes, ih]; omega

/-- **Farach-Colton–Krapivin–Kuszmaul 2D-to-1D Injection `φ(i, j)`**:
    `1, b₁, 1, b₂, ..., 1, b_q, 0, a₁, ..., a_p` where `i = a₁..a_p`, `j = b₁..b_q`. -/
def encodePhiBits (i j : Nat) : List Bool :=
  tagOnes (toBitsMSB j) ++ [false] ++ toBitsMSB i

def encodePhi (i j : Nat) : Nat :=
  fromBitsMSB (encodePhiBits i j)

/-- Parses the `(true, b)` pairs until the `false` delimiter, returning `(jBits, iBits)`. -/
def splitPhiBits : List Bool → Option (List Bool × List Bool)
  | true :: b :: rest =>
    match splitPhiBits rest with
    | some (jb, ib) => some (b :: jb, ib)
    | none => none
  | false :: ib => some ([], ib)
  | _ => none

/-- Exact inverse `φ⁻¹` decoding `(i, j)` from `encodePhi i j`. -/
def decodePhi (n : Nat) : Option (Nat × Nat) :=
  match splitPhiBits (toBitsMSB n) with
  | some (jb, ib) => some (fromBitsMSB ib, fromBitsMSB jb)
  | none => none

private theorem splitPhiBits_tagOnes (jb ib : List Bool) :
    splitPhiBits (tagOnes jb ++ [false] ++ ib) = some (jb, ib) := by
  induction jb with
  | nil => simp [tagOnes, splitPhiBits]
  | cons b rest ih =>
    simp only [tagOnes, List.cons_append, splitPhiBits]
    rw [ih]

theorem encodePhiBits_head_true {i j : Nat} (hj : 0 < j) :
    ∃ rest, encodePhiBits i j = true :: rest := by
  obtain ⟨r, hr⟩ := toBitsMSB_head_true hj
  unfold encodePhiBits
  rw [hr]
  exact ⟨true :: tagOnes r ++ [false] ++ toBitsMSB i, by simp [tagOnes]⟩

/-- **Exact Left-Inverse Theorem**: `decodePhi (encodePhi i j) = some (i, j)` for all `i, j > 0`. -/
theorem decodePhi_encodePhi {i j : Nat} (_hi : 0 < i) (hj : 0 < j) :
    decodePhi (encodePhi i j) = some (i, j) := by
  unfold decodePhi encodePhi
  rw [toBitsMSB_fromBitsMSB_of_head_true (encodePhiBits_head_true hj)]
  unfold encodePhiBits
  rw [splitPhiBits_tagOnes]
  dsimp only
  rw [fromBitsMSB_toBitsMSB i, fromBitsMSB_toBitsMSB j]

/-- **Injectivity Theorem**: `φ : ℕ⁺ × ℕ⁺ ↪ ℕ⁺` is strictly one-to-one! -/
theorem encodePhi_injective {i₁ j₁ i₂ j₂ : Nat}
    (hi₁ : 0 < i₁) (hj₁ : 0 < j₁) (hi₂ : 0 < i₂) (hj₂ : 0 < j₂)
    (heq : encodePhi i₁ j₁ = encodePhi i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have h1 := decodePhi_encodePhi hi₁ hj₁
  have h2 := decodePhi_encodePhi hi₂ hj₂
  rw [heq] at h1
  rw [h1] at h2
  injection h2 with hpair
  exact Prod.mk.inj hpair

/-- Positivity: `encodePhi i j > 0` for all `i, j > 0`. -/
theorem encodePhi_pos {i j : Nat} (hj : 0 < j) :
    0 < encodePhi i j := by
  obtain ⟨r, hr⟩ := encodePhiBits_head_true (i := i) hj
  unfold encodePhi
  rw [hr]
  have h1 : true :: r = [true] ++ r := rfl
  rw [h1, fromBitsMSB_append]
  have hf1 : fromBitsMSB [true] = 1 := rfl
  have hpow : 0 < 2 ^ r.length := Nat.two_pow_pos _
  rw [hf1, Nat.one_mul]; omega

/-- **Exact Asymptotic Growth Bound Theorem**:
    `encodePhi i j < 16 * i * j * j` for all `i, j > 0` (proving `φ(i, j) ≤ O(i · j²)`!). -/
theorem encodePhi_bound {i j : Nat} (hi : 0 < i) (hj : 0 < j) :
    encodePhi i j < 16 * i * j * j := by
  unfold encodePhi
  have hlt := fromBitsMSB_lt_pow (encodePhiBits i j)
  have hlen : (encodePhiBits i j).length = 2 * (toBitsMSB j).length + 1 + (toBitsMSB i).length := by
    unfold encodePhiBits
    simp only [List.length_append, List.length_singleton, tagOnes_length]
  rw [hlen] at hlt
  have hpow_eq : 2 ^ (2 * (toBitsMSB j).length + 1 + (toBitsMSB i).length) =
      2 * (2 ^ (toBitsMSB i).length) * (2 ^ (toBitsMSB j).length) * (2 ^ (toBitsMSB j).length) := by
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.two_mul, Nat.pow_add]
    calc 2 ^ (toBitsMSB j).length * 2 ^ (toBitsMSB j).length * 2 * 2 ^ (toBitsMSB i).length
        = (2 ^ (toBitsMSB j).length * 2 ^ (toBitsMSB j).length) * (2 * 2 ^ (toBitsMSB i).length) := by
          rw [Nat.mul_assoc]
      _ = (2 * 2 ^ (toBitsMSB i).length) * (2 ^ (toBitsMSB j).length * 2 ^ (toBitsMSB j).length) := by
          rw [Nat.mul_comm]
      _ = 2 * 2 ^ (toBitsMSB i).length * 2 ^ (toBitsMSB j).length * 2 ^ (toBitsMSB j).length := by
          rw [← Nat.mul_assoc]
  rw [hpow_eq] at hlt
  have hbi := pow_length_toBitsMSB_le hi
  have hbj := pow_length_toBitsMSB_le hj
  have hstep1 : 2 * 2 ^ (toBitsMSB i).length ≤ 2 * (2 * i) := Nat.mul_le_mul_left 2 hbi
  have hstep2 : 2 * 2 ^ (toBitsMSB i).length * 2 ^ (toBitsMSB j).length ≤ (2 * (2 * i)) * (2 * j) :=
    Nat.mul_le_mul hstep1 hbj
  have hstep3 : 2 * 2 ^ (toBitsMSB i).length * 2 ^ (toBitsMSB j).length * 2 ^ (toBitsMSB j).length ≤
      ((2 * (2 * i)) * (2 * j)) * (2 * j) :=
    Nat.mul_le_mul hstep2 hbj
  have h16 : ((2 * (2 * i)) * (2 * j)) * (2 * j) = 16 * i * j * j := by
    calc ((2 * (2 * i)) * (2 * j)) * (2 * j)
        = (4 * i) * (2 * j) * (2 * j) := by congr 2; omega
      _ = (8 * i * j) * (2 * j) := by
          congr 1
          calc (4 * i) * (2 * j) = 4 * i * 2 * j := by rw [← Nat.mul_assoc]
            _ = (4 * i * 2) * j := rfl
            _ = (8 * i) * j := by congr 1; omega
      _ = 16 * i * j * j := by
          calc (8 * i * j) * (2 * j) = 8 * i * j * 2 * j := by rw [← Nat.mul_assoc]
            _ = (8 * i * 2) * j * j := by
                congr 1
                calc 8 * i * j * 2 = 8 * i * (j * 2) := by rw [Nat.mul_assoc]
                  _ = 8 * i * (2 * j) := by rw [Nat.mul_comm j 2]
                  _ = 8 * i * 2 * j := by rw [← Nat.mul_assoc]
            _ = 16 * i * j * j := by congr 2; omega
  omega

end OpenAddr

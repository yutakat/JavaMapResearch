/-
  HOT/Bits.lean

  Formal bit-level foundation for Height Optimized Trie (HOT, Binna et al., SIGMOD 2018):
  - Variable-length order-preserving byte keys (`ByteKey`)
  - MSB-first bit addressing (`bitAt`) matching big-endian lexicographic order
  - First mismatching bit (`firstDiffBit`) and its minimality/symmetry properties
  - Order-preserving dense partial key extraction (`extractDense`)
  - Hardware `pext` (`Long.compress` / BMI2 `PEXT`) specification
  - Machine-checked equivalence of `SingleMask` (64-bit window `pext`) and
    `MultiMask` (arbitrary-span byte-gather `pext`) with `extractDense`.
-/

namespace HOT

/-- Variable-length order-preserving binary key (big-endian unsigned bytes). -/
abbrev ByteKey := List UInt8

/-- Zero-padded byte read at index `idx`. -/
def byteAt (k : ByteKey) (idx : Nat) : UInt8 :=
  k[idx]?.getD 0

/-- MSB-first bit access: bit `0` is bit 7 (MSB) of byte 0; bit `7` is bit 0 (LSB) of byte 0. -/
def bitAt (k : ByteKey) (pos : Nat) : Bool :=
  Nat.testBit (byteAt k (pos / 8)).toNat (7 - pos % 8)

/-- Two keys have identical infinite zero-padded bit sequences. -/
def BitEq (k1 k2 : ByteKey) : Prop :=
  ∀ p : Nat, bitAt k1 p = bitAt k2 p

/-- A key set is prefix-free (in the zero-padded bit model) if distinct keys have distinct bit strings. -/
def BitInjective (S : ByteKey → Prop) : Prop :=
  ∀ k1 k2, S k1 → S k2 → BitEq k1 k2 → k1 = k2

/-- Keys beyond `8 * k.length` are all `false` (zero-padded). -/
theorem bitAt_ge_len (k : ByteKey) (p : Nat) (hp : 8 * k.length ≤ p) :
    bitAt k p = false := by
  unfold bitAt byteAt
  have hdiv : k.length ≤ p / 8 := by omega
  have hnone : k[p / 8]? = none := List.getElem?_eq_none hdiv
  simp [hnone]

theorem byteAt_eq_of_bits_eq (k1 k2 : ByteKey) (idx : Nat)
    (h : ∀ b < 8, bitAt k1 (8 * idx + b) = bitAt k2 (8 * idx + b)) :
    byteAt k1 idx = byteAt k2 idx := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · have hb : 7 - i < 8 := by omega
    have hbit := h (7 - i) hb
    unfold bitAt at hbit
    have hdiv : (8 * idx + (7 - i)) / 8 = idx := by omega
    have hmod : (8 * idx + (7 - i)) % 8 = 7 - i := by omega
    have hsub : 7 - (7 - i) = i := by omega
    rw [hdiv, hmod, hsub] at hbit
    exact hbit
  · have h1 : (byteAt k1 idx).toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le (UInt8.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : (byteAt k2 idx).toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le (UInt8.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- If two keys have the same length and identical bits everywhere, they are equal. -/
theorem eq_of_bitEq_same_length {k1 k2 : ByteKey} (hlen : k1.length = k2.length)
    (h : BitEq k1 k2) : k1 = k2 := by
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have hb := byteAt_eq_of_bits_eq k1 k2 i (fun b _ => h (8 * i + b))
  unfold byteAt at hb
  rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hb
  simpa using hb

/-- Fixed-length key sets (e.g., 4-byte `Int32`, 8-byte `Int64`) are bit-injective. -/
theorem bitInjective_fixedLen (n : Nat) : BitInjective (fun k => k.length = n) := by
  intro k1 k2 h1 h2 hbit
  exact eq_of_bitEq_same_length (h1.trans h2.symm) hbit

/-- A NUL-terminated key: ends with `0x00` and contains no earlier `0x00` byte.
    (Standard C-string / UTF-8 encoding for HOT variable-length String keys.) -/
def IsNullTerminated (k : ByteKey) : Prop :=
  0 < k.length ∧
  (∀ i (hi : i + 1 < k.length), k[i] ≠ 0) ∧
  (∀ (hi : k.length - 1 < k.length), k[k.length - 1] = 0)

/-- NUL-terminated keys are bit-injective (no key can be a zero-padded prefix of another). -/
theorem bitInjective_nullTerminated : BitInjective IsNullTerminated := by
  intro k1 k2 ⟨hpos1, hnz1, hz1⟩ ⟨hpos2, hnz2, hz2⟩ hbit
  have hlen : k1.length = k2.length := by
    rcases Nat.lt_trichotomy k1.length k2.length with hlt | heq | hgt
    · exfalso
      have hbyte := byteAt_eq_of_bits_eq k1 k2 (k1.length - 1) (fun b _ => hbit _)
      unfold byteAt at hbyte
      have h1 : k1.length - 1 < k1.length := by omega
      have h2 : k1.length - 1 < k2.length := by omega
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hbyte
      simp only [Option.getD_some] at hbyte
      exact hnz2 (k1.length - 1) (by omega) (hbyte.symm.trans (hz1 h1))
    · exact heq
    · exfalso
      have hbyte := byteAt_eq_of_bits_eq k1 k2 (k2.length - 1) (fun b _ => hbit _)
      unfold byteAt at hbyte
      have h1 : k2.length - 1 < k1.length := by omega
      have h2 : k2.length - 1 < k2.length := by omega
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hbyte
      simp only [Option.getD_some] at hbyte
      exact hnz1 (k2.length - 1) (by omega) (hbyte.trans (hz2 h2))
  exact eq_of_bitEq_same_length hlen hbit

/-! ### Order-Preserving Encoders (matching Java `KeyEncoder`) -/

/-- Big-endian 4-byte encoding of an unsigned 32-bit integer. -/
def encodeUInt32 (x : UInt32) : ByteKey :=
  [ (x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8 ]

/-- Order-preserving 4-byte encoding of a signed 32-bit integer (sign bit flipped). -/
def encodeInt32 (x : Int32) : ByteKey :=
  encodeUInt32 (x.toUInt32 ^^^ 0x80000000)

/-- Big-endian 8-byte encoding of an unsigned 64-bit integer. -/
def encodeUInt64 (x : UInt64) : ByteKey :=
  [ (x >>> 56).toUInt8, (x >>> 48).toUInt8, (x >>> 40).toUInt8, (x >>> 32).toUInt8,
    (x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8 ]

/-! ### First Mismatching Bit (`firstDiffBit`) -/

/-- Auxiliary bounded scan from bit `start` for `fuel` steps. -/
def firstDiffBitAux (k1 k2 : ByteKey) (start : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    if bitAt k1 start != bitAt k2 start then
      some start
    else
      firstDiffBitAux k1 k2 (start + 1) fuel

/-- Returns the smallest bit position `p` where `bitAt k1 p ≠ bitAt k2 p`, or `none` if `BitEq k1 k2`. -/
def firstDiffBit (k1 k2 : ByteKey) : Option Nat :=
  firstDiffBitAux k1 k2 0 (8 * max k1.length k2.length)

private theorem firstDiffBitAux_some_props {k1 k2 : ByteKey} {start fuel p : Nat}
    (h : firstDiffBitAux k1 k2 start fuel = some p) :
    start ≤ p ∧ p < start + fuel ∧
    bitAt k1 p ≠ bitAt k2 p ∧
    (∀ q, start ≤ q → q < p → bitAt k1 q = bitAt k2 q) := by
  induction fuel generalizing start with
  | zero => simp [firstDiffBitAux] at h
  | succ f ih =>
    unfold firstDiffBitAux at h
    by_cases hne : (bitAt k1 start != bitAt k2 start) = true
    · simp only [hne, ↓reduceIte] at h
      injection h with hp
      subst hp
      refine ⟨Nat.le_refl _, by omega, ?_, fun q h1 h2 => by omega⟩
      simpa [bne_iff_ne] using hne
    · simp only [hne] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have heq : bitAt k1 start = bitAt k2 start := by simpa [bne_iff_ne] using hne
      obtain ⟨hge, hlt, hdiff, hall⟩ := ih h
      refine ⟨by omega, by omega, hdiff, ?_⟩
      intro q hq1 hq2
      by_cases hqs : q = start
      · subst hqs; exact heq
      · exact hall q (by omega) hq2

private theorem firstDiffBitAux_none_eq {k1 k2 : ByteKey} {start fuel : Nat}
    (h : firstDiffBitAux k1 k2 start fuel = none) :
    ∀ q, start ≤ q → q < start + fuel → bitAt k1 q = bitAt k2 q := by
  induction fuel generalizing start with
  | zero => intro q h1 h2; omega
  | succ f ih =>
    unfold firstDiffBitAux at h
    by_cases hne : (bitAt k1 start != bitAt k2 start) = true
    · simp only [hne, ↓reduceIte] at h; contradiction
    · simp only [hne] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have heq : bitAt k1 start = bitAt k2 start := by simpa [bne_iff_ne] using hne
      intro q hq1 hq2
      by_cases hqs : q = start
      · subst hqs; exact heq
      · exact ih h q (by omega) (by omega)

theorem firstDiffBit_neq {k1 k2 : ByteKey} {p : Nat}
    (h : firstDiffBit k1 k2 = some p) : bitAt k1 p ≠ bitAt k2 p :=
  (firstDiffBitAux_some_props h).2.2.1

theorem firstDiffBit_lt_eq {k1 k2 : ByteKey} {p : Nat}
    (h : firstDiffBit k1 k2 = some p) : ∀ q < p, bitAt k1 q = bitAt k2 q :=
  fun q hq => (firstDiffBitAux_some_props h).2.2.2 q (Nat.zero_le q) hq

theorem firstDiffBit_none_iff (k1 k2 : ByteKey) :
    firstDiffBit k1 k2 = none ↔ BitEq k1 k2 := by
  constructor
  · intro h p
    by_cases hp : p < 8 * max k1.length k2.length
    · exact firstDiffBitAux_none_eq h p (Nat.zero_le p) (by simpa using hp)
    · have h1 : 8 * k1.length ≤ p := by omega
      have h2 : 8 * k2.length ≤ p := by omega
      rw [bitAt_ge_len k1 p h1, bitAt_ge_len k2 p h2]
  · intro h
    cases hres : firstDiffBit k1 k2 with
    | none => rfl
    | some p => exact absurd (h p) (firstDiffBit_neq hres)

theorem firstDiffBit_symm (k1 k2 : ByteKey) :
    firstDiffBit k1 k2 = firstDiffBit k2 k1 := by
  cases h1 : firstDiffBit k1 k2 with
  | none =>
    have hbit : BitEq k1 k2 := (firstDiffBit_none_iff k1 k2).mp h1
    have hbit' : BitEq k2 k1 := fun p => (hbit p).symm
    exact ((firstDiffBit_none_iff k2 k1).mpr hbit').symm
  | some p =>
    cases h2 : firstDiffBit k2 k1 with
    | none =>
      have hbit : BitEq k2 k1 := (firstDiffBit_none_iff k2 k1).mp h2
      exact absurd (hbit p).symm (firstDiffBit_neq h1)
    | some q =>
      congr 1
      rcases Nat.lt_trichotomy p q with hlt | heq | hgt
      · exact absurd (firstDiffBit_lt_eq h2 p hlt).symm (firstDiffBit_neq h1)
      · exact heq
      · exact absurd (firstDiffBit_lt_eq h1 q hgt).symm (firstDiffBit_neq h2)

/-- Uniqueness of `firstDiffBit`: any bit where `k1, k2` differ and agree on all smaller bits IS `firstDiffBit`. -/
theorem firstDiffBit_eq_some_of {k1 k2 : ByteKey} {p : Nat}
    (hne : bitAt k1 p ≠ bitAt k2 p)
    (hlt : ∀ q < p, bitAt k1 q = bitAt k2 q) :
    firstDiffBit k1 k2 = some p := by
  cases h : firstDiffBit k1 k2 with
  | none =>
    exact absurd ((firstDiffBit_none_iff k1 k2).mp h p) hne
  | some r =>
    congr 1
    rcases Nat.lt_trichotomy r p with hlt' | heq | hgt'
    · exact absurd (hlt r hlt') (firstDiffBit_neq h)
    · exact heq
    · exact absurd (firstDiffBit_lt_eq h p hgt') hne

/-! ### Bit-Concatenation Helper -/

/-- General bit-concatenation lemma: for `lo < 2^n`, bit `j` of `(hi <<< n) + lo` is
    `lo.testBit j` when `j < n`, else `hi.testBit (j - n)`. -/
theorem testBit_shiftLeft_add {hi lo n : Nat} (hlo : lo < 2 ^ n) (j : Nat) :
    Nat.testBit ((hi <<< n) + lo) j = if j < n then Nat.testBit lo j else Nat.testBit hi (j - n) := by
  rw [Nat.shiftLeft_eq]
  by_cases hj : j < n
  · simp only [hj, ↓reduceIte]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hp : 2 ^ n = 2 ^ j * 2 ^ (n - j) := by rw [← Nat.pow_add]; congr 1; omega
    have hmul : hi * 2 ^ n + lo = lo + 2 ^ j * (hi * 2 ^ (n - j)) := by
      rw [hp, Nat.add_comm, ← Nat.mul_assoc, Nat.mul_comm hi (2 ^ j), Nat.mul_assoc]
    rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
    have heven : 2 ∣ 2 ^ (n - j) := by
      have : n - j = (n - j - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    obtain ⟨q, hq⟩ := heven
    rw [Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two, hq, ← Nat.mul_assoc, Nat.mul_comm hi 2,
        Nat.mul_assoc, Nat.add_mul_mod_self_left]
  · simp only [hj, ↓reduceIte]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hp : 2 ^ j = 2 ^ n * 2 ^ (j - n) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hp, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.mul_comm hi (2 ^ n),
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlo, Nat.zero_add]

/-! ### Strictly Sorted Bit Position Lists & Dense Partial Key Extraction -/

/-- A list of bit positions is strictly increasing (sorted, no duplicates). -/
def StrictSorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictSorted (b :: rest)

theorem strictSorted_tail {a : Nat} {xs : List Nat} (h : StrictSorted (a :: xs)) :
    StrictSorted xs := by
  cases xs with
  | nil => trivial
  | cons b rest => exact h.2

theorem strictSorted_head_lt_mem {a : Nat} {xs : List Nat} (h : StrictSorted (a :: xs)) :
    ∀ x ∈ xs, a < x := by
  induction xs generalizing a with
  | nil => intro x hx; contradiction
  | cons b rest ih =>
    intro x hx
    cases hx with
    | head => exact h.1
    | tail _ hmem => exact Nat.lt_trans h.1 (ih h.2 x hmem)

/--
  Extracts discriminative bits `D = [p_0 < p_1 < ... < p_{m-1}]` from `k` into an `m`-bit integer
  in MSB-first order: `bitAt k p_0` becomes bit `m - 1`, and `bitAt k p_{m-1}` becomes bit `0`.
  This preserves key lexicographical ordering and matches x86 `PEXT` / Java `Long.compress`.
-/
def extractDense (D : List Nat) (k : ByteKey) : Nat :=
  match D with
  | [] => 0
  | p :: ps =>
    (if bitAt k p then (1 <<< ps.length) else 0) + extractDense ps k

theorem extractDense_lt_pow (D : List Nat) (k : ByteKey) :
    extractDense D k < 2 ^ D.length := by
  induction D with
  | nil => simp [extractDense]
  | cons p ps ih =>
    simp only [extractDense, List.length_cons, Nat.pow_succ, Nat.shiftLeft_eq, Nat.one_mul]
    split <;> omega

theorem testBit_extractDense_ge (D : List Nat) (k : ByteKey) (j : Nat) (hj : D.length ≤ j) :
    Nat.testBit (extractDense D k) j = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (extractDense_lt_pow D k) (Nat.pow_le_pow_right (by omega) hj)

/-- Bit `(D.length - 1 - i)` of `extractDense D k` is `bitAt k D[i]`. -/
theorem testBit_extractDense (D : List Nat) (k : ByteKey) (i : Nat) (hi : i < D.length) :
    Nat.testBit (extractDense D k) (D.length - 1 - i) = bitAt k D[i] := by
  induction D generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    simp only [List.length_cons] at hi
    simp only [extractDense, List.length_cons]
    have hlt := extractDense_lt_pow ps k
    have hrewrite : (if bitAt k p then 1 <<< ps.length else 0) + extractDense ps k =
                    ((if bitAt k p then 1 else 0) <<< ps.length) + extractDense ps k := by
      cases bitAt k p <;> simp
    rw [hrewrite, testBit_shiftLeft_add hlt]
    cases i with
    | zero =>
      have hge : ¬(ps.length + 1 - 1 - 0 < ps.length) := by omega
      have hsub : ps.length + 1 - 1 - 0 - ps.length = 0 := by omega
      simp only [hge, ↓reduceIte, hsub, List.getElem_cons_zero]
      cases bitAt k p <;> decide
    | succ i' =>
      have hsub : ps.length + 1 - 1 - (i' + 1) = ps.length - 1 - i' := by omega
      have hlt' : ps.length - 1 - i' < ps.length := by omega
      rw [hsub]
      simp only [hlt', ↓reduceIte]
      exact ih i' (by omega)

/-! ### Hardware `pext` (`Long.compress` / BMI2 `PEXT`) & Equivalence Proofs -/

/-- Population count of the lowest `w` bits of `m`. -/
def pextPopcount (m : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => (if Nat.testBit m w then 1 else 0) + pextPopcount m w

/-- Exact specification of MSB-to-LSB bit-gather `pext` (identical to Java `Long.compress` on 64-bit words). -/
def pext (word mask : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 =>
    let lower := pext word mask w
    if Nat.testBit mask w then
      let lowerCount := pextPopcount mask w
      (if Nat.testBit word w then (1 <<< lowerCount) else 0) + lower
    else
      lower

/-- Big-endian `n`-byte load starting at `baseByte` (zero-padded past end of key). -/
def loadBE (k : ByteKey) (baseByte : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (loadBE k baseByte n <<< 8) + (byteAt k (baseByte + n)).toNat

/-- Big-endian 8-byte word load starting at byte offset `baseByte`.
    Matches Java `ByteArray` / `VarHandle` big-endian `long` load. -/
def loadBE64 (k : ByteKey) (baseByte : Nat) : Nat :=
  loadBE k baseByte 8

theorem loadBE_lt_pow (k : ByteKey) (baseByte n : Nat) :
    loadBE k baseByte n < 2 ^ (8 * n) := by
  induction n with
  | zero => simp [loadBE]
  | succ n' ih =>
    simp only [loadBE, Nat.shiftLeft_eq]
    have hb : (byteAt k (baseByte + n')).toNat < 2 ^ 8 := UInt8.toNat_lt _
    have hpow : 2 ^ (8 * (n' + 1)) = 2 ^ (8 * n') * 2 ^ 8 := by
      rw [← Nat.pow_add, Nat.mul_add]
    rw [hpow]
    have hle : loadBE k baseByte n' + 1 ≤ 2 ^ (8 * n') := ih
    have hmul : (loadBE k baseByte n' + 1) * 2 ^ 8 ≤ 2 ^ (8 * n') * 2 ^ 8 :=
      Nat.mul_le_mul_right _ hle
    omega

/-- Bit `b` (`0 ≤ b < 8 * n`) of `loadBE k baseByte n` is `bitAt k (8 * baseByte + (8 * n - 1 - b))`. -/
theorem testBit_loadBE (k : ByteKey) (baseByte n b : Nat) (hb : b < 8 * n) :
    Nat.testBit (loadBE k baseByte n) b = bitAt k (8 * baseByte + (8 * n - 1 - b)) := by
  induction n generalizing b with
  | zero => omega
  | succ n' ih =>
    unfold loadBE
    have hbyte_lt : (byteAt k (baseByte + n')).toNat < 2 ^ 8 := UInt8.toNat_lt _
    rw [testBit_shiftLeft_add hbyte_lt]
    by_cases hlt : b < 8
    · simp only [hlt, ↓reduceIte]
      unfold bitAt
      have hdiv : (8 * baseByte + (8 * (n' + 1) - 1 - b)) / 8 = baseByte + n' := by omega
      have hmod : 7 - (8 * baseByte + (8 * (n' + 1) - 1 - b)) % 8 = b := by omega
      rw [hdiv, hmod]
    · simp only [hlt, ↓reduceIte]
      have hb' : b - 8 < 8 * n' := by omega
      rw [ih (b - 8) hb']
      congr 1
      omega

/-- Bit `b` (`0 ≤ b < 64`) of `loadBE64 k baseByte` is `bitAt k (8 * baseByte + (63 - b))`. -/
theorem testBit_loadBE64 (k : ByteKey) (baseByte b : Nat) (hb : b < 64) :
    Nat.testBit (loadBE64 k baseByte) b = bitAt k (8 * baseByte + (63 - b)) :=
  testBit_loadBE k baseByte 8 b hb

/-- Builds the 64-bit mask for a `SingleMask` compound node whose discriminative bits
    all lie in `[8 * baseByte, 8 * baseByte + 64)`. -/
def buildSingleMask (D : List Nat) (baseByte : Nat) : Nat :=
  match D with
  | [] => 0
  | p :: ps => (1 <<< (63 - (p - 8 * baseByte))) ||| buildSingleMask ps baseByte

/-- Bit `b` of `buildSingleMask D baseByte` is true iff `(8 * baseByte + (63 - b)) ∈ D`. -/
theorem testBit_buildSingleMask (D : List Nat) (baseByte b : Nat) (hb : b < 64)
    (hin : ∀ p ∈ D, 8 * baseByte ≤ p ∧ p < 8 * baseByte + 64) :
    Nat.testBit (buildSingleMask D baseByte) b = decide ((8 * baseByte + (63 - b)) ∈ D) := by
  induction D with
  | nil => simp [buildSingleMask]
  | cons p ps ih =>
    simp only [buildSingleMask, Nat.testBit_or, List.mem_cons]
    have hp := hin p (by simp)
    have hps : ∀ q ∈ ps, 8 * baseByte ≤ q ∧ q < 8 * baseByte + 64 :=
      fun q hq => hin q (List.mem_cons_of_mem p hq)
    rw [ih hps]
    have hshift : Nat.testBit (1 <<< (63 - (p - 8 * baseByte))) b =
                  decide (b = 63 - (p - 8 * baseByte)) := by
      rw [Nat.testBit_shiftLeft]
      by_cases hge : b ≥ 63 - (p - 8 * baseByte)
      · rw [decide_eq_true hge, Bool.true_and]
        by_cases heq : b = 63 - (p - 8 * baseByte)
        · subst heq; simp
        · have hne0 : b - (63 - (p - 8 * baseByte)) ≠ 0 := by omega
          rw [decide_eq_false heq]
          cases hsub : b - (63 - (p - 8 * baseByte)) with
          | zero => exact absurd hsub hne0
          | succ m => simp [Nat.testBit_succ]
      · have hne : b ≠ 63 - (p - 8 * baseByte) := by omega
        simp [hge, hne]
    rw [hshift]
    have hequiv : (b = 63 - (p - 8 * baseByte)) ↔ (8 * baseByte + (63 - b) = p) := by omega
    by_cases heq : b = 63 - (p - 8 * baseByte)
    · have heq' : 8 * baseByte + (63 - b) = p := hequiv.mp heq
      rw [decide_eq_true heq, Bool.true_or, heq']
      simp
    · have hne' : 8 * baseByte + (63 - b) ≠ p := fun h => heq (hequiv.mpr h)
      rw [decide_eq_false heq, Bool.false_or]
      simp [hne']

/-- Helper: congruence of `pext` and `pextPopcount` when two masks agree on `[0, n)`. -/
private theorem pext_congr_mask (word m1 m2 : Nat) (n : Nat)
    (h : ∀ j < n, Nat.testBit m1 j = Nat.testBit m2 j) :
    pext word m1 n = pext word m2 n ∧ pextPopcount m1 n = pextPopcount m2 n := by
  induction n with
  | zero => simp [pext, pextPopcount]
  | succ n' ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => h j (by omega))
    have htop := h n' (by omega)
    constructor
    · simp only [pext, htop, h1, h2]
    · simp only [pextPopcount, htop, h2]

/-- Helper relating `pext` and `pextPopcount` over `[0, w)` to `extractDense` over the suffix of `D`. -/
private theorem pext_window_eq (k : ByteKey) (baseByte : Nat) (w : Nat) (hw : w ≤ 64)
    (D : List Nat) (hsort : StrictSorted D)
    (hin : ∀ p ∈ D, 8 * baseByte + (64 - w) ≤ p ∧ p < 8 * baseByte + 64) :
    pext (loadBE64 k baseByte) (buildSingleMask D baseByte) w = extractDense D k ∧
    pextPopcount (buildSingleMask D baseByte) w = D.length := by
  induction w generalizing D with
  | zero =>
    cases D with
    | nil => simp [pext, pextPopcount, extractDense]
    | cons p ps =>
      have hp := hin p (by simp)
      omega
  | succ w' ih =>
    have hw' : w' < 64 := by omega
    have hw'_le : w' ≤ 64 := by omega
    have hin64 : ∀ p ∈ D, 8 * baseByte ≤ p ∧ p < 8 * baseByte + 64 := fun p hp => by
      have := hin p hp; omega
    have hmask := testBit_buildSingleMask D baseByte w' hw' hin64
    cases D with
    | nil =>
      have h0 : Nat.testBit (buildSingleMask [] baseByte) w' = false := by
        simp [buildSingleMask]
      simp only [pext, pextPopcount, h0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih hw'_le [] trivial (fun _ h => by contradiction)
    | cons p ps =>
      have hp := hin p (by simp)
      have htail_gt : ∀ q ∈ ps, p < q := strictSorted_head_lt_mem hsort
      by_cases hhit : p = 8 * baseByte + (63 - w')
      · have hmem : (8 * baseByte + (63 - w')) ∈ (p :: ps) := by simp [hhit]
        have hbitTrue : Nat.testBit (buildSingleMask (p :: ps) baseByte) w' = true := by
          rw [hmask]; exact decide_eq_true hmem
        have hps_in : ∀ q ∈ ps, 8 * baseByte + (64 - w') ≤ q ∧ q < 8 * baseByte + 64 := by
          intro q hq
          have hqgt := htail_gt q hq
          have hqin := hin q (List.mem_cons_of_mem p hq)
          omega
        have hmask_eq_lower : ∀ j < w',
            Nat.testBit (buildSingleMask (p :: ps) baseByte) j =
            Nat.testBit (buildSingleMask ps baseByte) j := by
          intro j hj
          rw [testBit_buildSingleMask (p :: ps) baseByte j (by omega) hin64]
          rw [testBit_buildSingleMask ps baseByte j (by omega) (fun q hq => by have := hps_in q hq; omega)]
          have hne : 8 * baseByte + (63 - j) ≠ p := by omega
          simp [hne]
        obtain ⟨hcg_val, hcg_cnt⟩ := pext_congr_mask (loadBE64 k baseByte)
          (buildSingleMask (p :: ps) baseByte) (buildSingleMask ps baseByte) w' hmask_eq_lower
        obtain ⟨hrec_val, hrec_cnt⟩ := ih hw'_le ps (strictSorted_tail hsort) hps_in
        simp only [pext, pextPopcount, hbitTrue, ↓reduceIte, extractDense, List.length_cons]
        rw [hcg_val, hcg_cnt, hrec_val, hrec_cnt, testBit_loadBE64 k baseByte w' hw', ← hhit]
        exact ⟨rfl, by omega⟩
      · have hnotmem : ¬((8 * baseByte + (63 - w')) ∈ (p :: ps)) := by
          intro hm
          cases hm with
          | head => exact hhit rfl
          | tail _ hq =>
            have := htail_gt _ hq
            omega
        have hbitFalse : Nat.testBit (buildSingleMask (p :: ps) baseByte) w' = false := by
          rw [hmask]; exact decide_eq_false hnotmem
        have hin' : ∀ q ∈ (p :: ps), 8 * baseByte + (64 - w') ≤ q ∧ q < 8 * baseByte + 64 := by
          intro q hq
          cases hq with
          | head => omega
          | tail _ hq' =>
            have := htail_gt q hq'
            have := hin q (List.mem_cons_of_mem p hq')
            omega
        obtain ⟨hrec_val, hrec_cnt⟩ := ih hw'_le (p :: ps) hsort hin'
        simp only [pext, pextPopcount, hbitFalse, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ⟨hrec_val, hrec_cnt⟩

/--
  **SingleMask Hardware PEXT Equivalence Theorem**:
  When all discriminative bits `D` fit inside an 8-byte window `[8*baseByte, 8*baseByte + 64)`,
  Java's `Long.compress(loadBE64(k, baseByte), buildSingleMask(D, baseByte))` computes the
  EXACT dense partial key `extractDense D k`.
-/
theorem pext_singleMask_eq_extractDense (k : ByteKey) (baseByte : Nat) (D : List Nat)
    (hsort : StrictSorted D)
    (hin : ∀ p ∈ D, 8 * baseByte ≤ p ∧ p < 8 * baseByte + 64) :
    pext (loadBE64 k baseByte) (buildSingleMask D baseByte) 64 = extractDense D k :=
  (pext_window_eq k baseByte 64 (Nat.le_refl 64) D hsort (by simpa using hin)).1

/-! ### MultiMask Extraction (Arbitrary Variable-Length Byte Keys) -/

/-- MultiMask extraction across arbitrarily many distant byte offsets (no 8-byte window limit). -/
def extractMultiMask (chunks : List (List Nat)) (k : ByteKey) : Nat :=
  match chunks with
  | [] => 0
  | c :: cs =>
    let rest := extractMultiMask cs k
    let restBits := (cs.map List.length).sum
    (extractDense c k <<< restBits) + rest

/-- Concatenation theorem: `extractDense (D1 ++ D2) k = (extractDense D1 k <<< D2.length) + extractDense D2 k`. -/
theorem extractDense_append (D1 D2 : List Nat) (k : ByteKey) :
    extractDense (D1 ++ D2) k = (extractDense D1 k <<< D2.length) + extractDense D2 k := by
  induction D1 with
  | nil => simp [extractDense]
  | cons p ps ih =>
    simp only [List.cons_append, extractDense, List.length_append, ih, Nat.shiftLeft_eq]
    cases bitAt k p
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    · simp only [↓reduceIte, Nat.one_mul, Nat.add_mul, ← Nat.pow_add, Nat.add_assoc]

/--
  **MultiMask Equivalence Theorem**:
  Extracting discriminative bits chunk-by-chunk (e.g., per 8-byte window or per byte via `pext`)
  and shifting/combining them produces the EXACT same dense partial key as `extractDense (chunks.flatten) k`.
-/
theorem extractMultiMask_eq_extractDense (chunks : List (List Nat)) (k : ByteKey) :
    extractMultiMask chunks k = extractDense chunks.flatten k := by
  induction chunks with
  | nil => simp [extractMultiMask, extractDense]
  | cons c cs ih =>
    simp only [extractMultiMask, List.flatten_cons, ih, extractDense_append, List.length_flatten]

end HOT

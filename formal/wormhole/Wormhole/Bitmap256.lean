/-
  Wormhole/Bitmap256.lean

  Machine-checked bit-manipulation proofs for Wormhole (Wu et al., EuroSys 2019):
  1. `Bitmap256`: 4×64-bit (`long[4]`) child-byte bitmap representing next bytes `0..255`.
     - `testBit`, `setBit`, `clearBit`
     - `highestBit64` (exact spec of `63 - Long.numberOfLeadingZeros(w)`)
     - `prevSetBit` (exact spec of Wormhole's O(1) largest child byte `< b` scan)
     - Complete correctness theorems: `prevSetBit_some` and `prevSetBit_none`.
  2. `swarEqByte8`: zero-false-positive 8-way 1-byte SWAR hash-tag filter (for O(1)
     intra-leaf point lookup in Wormhole leaves), proving exact lane-by-lane equality
     without the notorious borrow-propagation bug of `(xor - 0x0101...) & ~xor & 0x8080...`.
-/

namespace Wormhole

/-! ### Part 1: 64-Bit Highest-Set-Bit (`63 - Long.numberOfLeadingZeros`) -/

/-- Finds the highest set bit index in `[0, n)` of `x`, or `none` if all bits `< n` are 0. -/
def highestBitAux (x : Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 => if Nat.testBit x n then some n else highestBitAux x n

theorem highestBitAux_some {x n r : Nat} (h : highestBitAux x n = some r) :
    r < n ∧ Nat.testBit x r = true ∧ ∀ d, r < d → d < n → Nat.testBit x d = false := by
  induction n with
  | zero => simp [highestBitAux] at h
  | succ n' ih =>
    simp only [highestBitAux] at h
    by_cases ht : Nat.testBit x n' = true
    · simp only [ht, ↓reduceIte] at h
      cases h
      exact ⟨Nat.lt_succ_self _, ht, fun d hd1 hd2 => by omega⟩
    · simp only [ht] at h
      obtain ⟨h1, h2, h3⟩ := ih h
      refine ⟨Nat.lt_trans h1 (Nat.lt_succ_self _), h2, fun d hd1 hd2 => ?_⟩
      by_cases hdn : d = n'
      · subst hdn
        cases hx : Nat.testBit x d
        · rfl
        · exact absurd hx ht
      · exact h3 d hd1 (by omega)

theorem highestBitAux_none {x n : Nat} (h : highestBitAux x n = none) :
    ∀ d < n, Nat.testBit x d = false := by
  induction n with
  | zero => intro d hd; omega
  | succ n' ih =>
    simp only [highestBitAux] at h
    by_cases ht : Nat.testBit x n' = true
    · simp [ht] at h
    · simp only [ht] at h
      intro d hd
      by_cases hdn : d = n'
      · subst hdn
        cases hx : Nat.testBit x d
        · rfl
        · exact absurd hx ht
      · exact ih h d (by omega)

/-- Exact model of Java `w == 0L ? none : some (63 - Long.numberOfLeadingZeros(w))`. -/
def highestBit64 (w : UInt64) : Option Nat :=
  highestBitAux w.toNat 64

/-! ### Part 2: 256-Bit Child-Byte Bitmap (`long[4]` in Java 25) -/

/-- Exact 4×64-bit child-byte bitmap for Wormhole `MetaNode` (next bytes `0..255`). -/
structure Bitmap256 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving Repr, DecidableEq

def Bitmap256.empty : Bitmap256 := ⟨0, 0, 0, 0⟩

def Bitmap256.wordAt (bm : Bitmap256) : Nat → UInt64
  | 0 => bm.w0
  | 1 => bm.w1
  | 2 => bm.w2
  | _ => bm.w3

def Bitmap256.testBit (bm : Bitmap256) (b : UInt8) : Bool :=
  Nat.testBit (bm.wordAt (b.toNat / 64)).toNat (b.toNat % 64)

def Bitmap256.setBit (bm : Bitmap256) (b : UInt8) : Bitmap256 :=
  let n := b.toNat
  let mask : UInt64 := (1 : UInt64) <<< (UInt64.ofNat (n % 64))
  match n / 64 with
  | 0 => { bm with w0 := bm.w0 ||| mask }
  | 1 => { bm with w1 := bm.w1 ||| mask }
  | 2 => { bm with w2 := bm.w2 ||| mask }
  | _ => { bm with w3 := bm.w3 ||| mask }

def Bitmap256.clearBit (bm : Bitmap256) (b : UInt8) : Bitmap256 :=
  let n := b.toNat
  let mask : UInt64 := ~~~((1 : UInt64) <<< (UInt64.ofNat (n % 64)))
  match n / 64 with
  | 0 => { bm with w0 := bm.w0 &&& mask }
  | 1 => { bm with w1 := bm.w1 &&& mask }
  | 2 => { bm with w2 := bm.w2 &&& mask }
  | _ => { bm with w3 := bm.w3 &&& mask }

private theorem one_shiftLeft64_toNat (k : Nat) (hk : k < 64) :
    ((1 : UInt64) <<< (UInt64.ofNat k)).toNat = 2 ^ k := by
  have hk64 : (UInt64.ofNat k).toNat = k := by
    change k % 2 ^ 64 = k
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_shiftLeft, hk64, Nat.mod_eq_of_lt hk]
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [h1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)]

private theorem testBit_one_shiftLeft64 (k j : Nat) (hk : k < 64) :
    Nat.testBit ((1 : UInt64) <<< (UInt64.ofNat k)).toNat j = decide (j = k) := by
  rw [one_shiftLeft64_toNat k hk, Nat.testBit_two_pow]
  by_cases h : j = k
  · subst h; simp
  · have hne : k ≠ j := fun heq => h heq.symm
    simp [h, hne]

theorem Bitmap256.testBit_empty (b : UInt8) : Bitmap256.empty.testBit b = false := by
  unfold Bitmap256.testBit Bitmap256.empty
  have : b.toNat / 64 = 0 ∨ b.toNat / 64 = 1 ∨ b.toNat / 64 = 2 ∨ b.toNat / 64 = 3 := by
    have := UInt8.toNat_lt b; omega
  rcases this with h | h | h | h <;> simp [Bitmap256.wordAt, h]

theorem Bitmap256.testBit_setBit (bm : Bitmap256) (b c : UInt8) :
    (bm.setBit b).testBit c = (bm.testBit c || (c == b)) := by
  unfold Bitmap256.setBit Bitmap256.testBit
  have hb : b.toNat < 256 := UInt8.toNat_lt b
  have hc : c.toNat < 256 := UInt8.toNat_lt c
  have hbw : b.toNat / 64 = 0 ∨ b.toNat / 64 = 1 ∨ b.toNat / 64 = 2 ∨ b.toNat / 64 = 3 := by omega
  have hcw : c.toNat / 64 = 0 ∨ c.toNat / 64 = 1 ∨ c.toNat / 64 = 2 ∨ c.toNat / 64 = 3 := by omega
  have heq_iff : (c == b) = decide (c.toNat / 64 = b.toNat / 64 ∧ c.toNat % 64 = b.toNat % 64) := by
    by_cases h : c = b
    · subst h; simp
    · have hne : c.toNat ≠ b.toNat := fun heq => h (UInt8.toNat_inj.mp heq)
      have h1 : (c == b) = false := beq_false_of_ne h
      rw [h1]; symm; apply decide_eq_false; omega
  rw [heq_iff]
  rcases hbw with h1 | h1 | h1 | h1 <;> rcases hcw with h2 | h2 | h2 | h2 <;>
    simp only [h1, h2, Bitmap256.wordAt, UInt64.toNat_or, Nat.testBit_or,
               testBit_one_shiftLeft64 _ _ (Nat.mod_lt _ (by decide))] <;>
    simp

/--
  Scans words strictly below word `wIdx` (`wIdx - 1` down to `0`) for the highest set bit.
-/
def Bitmap256.prevInLowerWords (bm : Bitmap256) : Nat → Option UInt8
  | 0 => none
  | w + 1 =>
    match highestBit64 (bm.wordAt w) with
    | some bit => some (UInt8.ofNat (w * 64 + bit))
    | none => bm.prevInLowerWords w

/--
  Exact model of Wormhole's O(1) `prevSetBit` on `long[4]`:
  1. Masks word `b / 64` by `(1L << (b % 64)) - 1` (bits strictly `< b % 64`) and checks `highestBit64`.
  2. Otherwise scans words `(b / 64) - 1` down to `0`.
-/
def Bitmap256.prevSetBit (bm : Bitmap256) (b : UInt8) : Option UInt8 :=
  let wIdx := b.toNat / 64
  let bitIdx := b.toNat % 64
  let lowMask : UInt64 := ((1 : UInt64) <<< (UInt64.ofNat bitIdx)) - 1
  let masked := bm.wordAt wIdx &&& lowMask
  match highestBit64 masked with
  | some bit => some (UInt8.ofNat (wIdx * 64 + bit))
  | none => bm.prevInLowerWords wIdx

private theorem testBit_lowMask64 (k j : Nat) (hk : k < 64) :
    Nat.testBit (((1 : UInt64) <<< (UInt64.ofNat k)) - 1).toNat j = decide (j < k) := by
  have hshift : ((1 : UInt64) <<< (UInt64.ofNat k)).toNat = 2 ^ k :=
    one_shiftLeft64_toNat k hk
  have hsub : (((1 : UInt64) <<< (UInt64.ofNat k)) - 1).toNat = 2 ^ k - 1 := by
    rw [UInt64.toNat_sub_of_le]
    · rw [hshift]; rfl
    · rw [UInt64.le_iff_toNat_le, hshift]
      exact Nat.one_le_two_pow
  rw [hsub, Nat.testBit_two_pow_sub_one]

private theorem prevInLowerWords_some {bm : Bitmap256} {w : Nat} {c : UInt8}
    (hw : w ≤ 4) (h : bm.prevInLowerWords w = some c) :
    c.toNat < w * 64 ∧ bm.testBit c = true ∧
      ∀ d : UInt8, c < d → d.toNat < w * 64 → bm.testBit d = false := by
  induction w with
  | zero => simp [Bitmap256.prevInLowerWords] at h
  | succ w' ih =>
    simp only [Bitmap256.prevInLowerWords] at h
    cases hhb : highestBit64 (bm.wordAt w') with
    | some bit =>
      rw [hhb] at h
      cases h
      obtain ⟨hbit_lt, hbit_true, hbit_hi⟩ := highestBitAux_some hhb
      have hc_lt256 : w' * 64 + bit < 256 := by omega
      have hc_val : (UInt8.ofNat (w' * 64 + bit)).toNat = w' * 64 + bit := by
        change (w' * 64 + bit) % 256 = w' * 64 + bit
        exact Nat.mod_eq_of_lt hc_lt256
      refine ⟨by omega, ?_, ?_⟩
      · unfold Bitmap256.testBit
        rw [hc_val, show (w' * 64 + bit) / 64 = w' by omega,
            show (w' * 64 + bit) % 64 = bit by omega]
        exact hbit_true
      · intro d hd_gt hd_lt
        rw [UInt8.lt_iff_toNat_lt, hc_val] at hd_gt
        unfold Bitmap256.testBit
        have hdw : d.toNat / 64 = w' := by omega
        rw [hdw]
        exact hbit_hi (d.toNat % 64) (by omega) (Nat.mod_lt _ (by decide))
    | none =>
      rw [hhb] at h
      have hnone := highestBitAux_none hhb
      obtain ⟨h1, h2, h3⟩ := ih (by omega) h
      refine ⟨by omega, h2, ?_⟩
      intro d hd_gt hd_lt
      by_cases hdw : d.toNat < w' * 64
      · exact h3 d hd_gt hdw
      · unfold Bitmap256.testBit
        have hdiv : d.toNat / 64 = w' := by omega
        rw [hdiv]
        exact hnone (d.toNat % 64) (Nat.mod_lt _ (by decide))

private theorem prevInLowerWords_none {bm : Bitmap256} {w : Nat}
    (h : bm.prevInLowerWords w = none) :
    ∀ d : UInt8, d.toNat < w * 64 → bm.testBit d = false := by
  induction w with
  | zero => intro d hd; omega
  | succ w' ih =>
    simp only [Bitmap256.prevInLowerWords] at h
    cases hhb : highestBit64 (bm.wordAt w') with
    | some _ => rw [hhb] at h; simp at h
    | none =>
      rw [hhb] at h
      have hnone := highestBitAux_none hhb
      intro d hd
      by_cases hlt : d.toNat < w' * 64
      · exact ih h d hlt
      · unfold Bitmap256.testBit
        have hdiv : d.toNat / 64 = w' := by omega
        rw [hdiv]
        exact hnone (d.toNat % 64) (Nat.mod_lt _ (by decide))

/-- **Exact `prevSetBit` Specification (`some c`)**:
    `c < b`, `bm.testBit c = true`, and NO byte `d` strictly between `c` and `b` is set! -/
theorem Bitmap256.prevSetBit_some {bm : Bitmap256} {b c : UInt8}
    (h : bm.prevSetBit b = some c) :
    c < b ∧ bm.testBit c = true ∧ ∀ d : UInt8, c < d → d < b → bm.testBit d = false := by
  unfold Bitmap256.prevSetBit at h
  dsimp only at h
  have hb256 : b.toNat < 256 := UInt8.toNat_lt b
  cases hhb : highestBit64 (bm.wordAt (b.toNat / 64) &&& (((1 : UInt64) <<< (UInt64.ofNat (b.toNat % 64))) - 1)) with
  | some bit =>
    rw [hhb] at h
    cases h
    obtain ⟨hbit_lt, hbit_true, hbit_hi⟩ := highestBitAux_some hhb
    rw [UInt64.toNat_and, Nat.testBit_and,
        testBit_lowMask64 (b.toNat % 64) bit (Nat.mod_lt _ (by decide))] at hbit_true
    have hbit_lt_b : bit < b.toNat % 64 := by
      have h2 := (Bool.and_eq_true _ _).mp hbit_true |>.2
      exact of_decide_eq_true h2
    have hbit_w : Nat.testBit (bm.wordAt (b.toNat / 64)).toNat bit = true :=
      (Bool.and_eq_true _ _).mp hbit_true |>.1
    have hc_lt256 : b.toNat / 64 * 64 + bit < 256 := by omega
    have hc_val : (UInt8.ofNat (b.toNat / 64 * 64 + bit)).toNat = b.toNat / 64 * 64 + bit := by
      change (b.toNat / 64 * 64 + bit) % 256 = b.toNat / 64 * 64 + bit
      exact Nat.mod_eq_of_lt hc_lt256
    refine ⟨?_, ?_, ?_⟩
    · rw [UInt8.lt_iff_toNat_lt, hc_val]; omega
    · unfold Bitmap256.testBit
      rw [hc_val, show (b.toNat / 64 * 64 + bit) / 64 = b.toNat / 64 by omega,
          show (b.toNat / 64 * 64 + bit) % 64 = bit by omega]
      exact hbit_w
    · intro d hd_gt hd_lt
      rw [UInt8.lt_iff_toNat_lt, hc_val] at hd_gt
      rw [UInt8.lt_iff_toNat_lt] at hd_lt
      unfold Bitmap256.testBit
      have hdw : d.toNat / 64 = b.toNat / 64 := by omega
      have hdm_gt : bit < d.toNat % 64 := by omega
      have hdm_lt : d.toNat % 64 < b.toNat % 64 := by omega
      have hzero := hbit_hi (d.toNat % 64) hdm_gt (Nat.mod_lt _ (by decide))
      rw [UInt64.toNat_and, Nat.testBit_and,
          testBit_lowMask64 (b.toNat % 64) (d.toNat % 64) (Nat.mod_lt _ (by decide)),
          decide_eq_true hdm_lt, Bool.and_true] at hzero
      rw [hdw]; exact hzero
  | none =>
    rw [hhb] at h
    have hnone := highestBitAux_none hhb
    obtain ⟨hc_lt, hc_true, hc_hi⟩ := prevInLowerWords_some (by omega) h
    refine ⟨?_, hc_true, ?_⟩
    · rw [UInt8.lt_iff_toNat_lt]; omega
    · intro d hd_gt hd_lt
      rw [UInt8.lt_iff_toNat_lt] at hd_lt
      by_cases hlow : d.toNat < b.toNat / 64 * 64
      · exact hc_hi d hd_gt hlow
      · unfold Bitmap256.testBit
        have hdw : d.toNat / 64 = b.toNat / 64 := by omega
        have hdm_lt : d.toNat % 64 < b.toNat % 64 := by omega
        have hzero := hnone (d.toNat % 64) (Nat.mod_lt _ (by decide))
        rw [UInt64.toNat_and, Nat.testBit_and,
            testBit_lowMask64 (b.toNat % 64) (d.toNat % 64) (Nat.mod_lt _ (by decide)),
            decide_eq_true hdm_lt, Bool.and_true] at hzero
        rw [hdw]; exact hzero

/-- **Exact `prevSetBit` Specification (`none`)**:
    NO byte `d < b` is set in `bm`! -/
theorem Bitmap256.prevSetBit_none {bm : Bitmap256} {b : UInt8}
    (h : bm.prevSetBit b = none) :
    ∀ d : UInt8, d < b → bm.testBit d = false := by
  unfold Bitmap256.prevSetBit at h
  dsimp only at h
  cases hhb : highestBit64 (bm.wordAt (b.toNat / 64) &&& (((1 : UInt64) <<< (UInt64.ofNat (b.toNat % 64))) - 1)) with
  | some _ => rw [hhb] at h; simp at h
  | none =>
    rw [hhb] at h
    have hnone := highestBitAux_none hhb
    have hlow_none := prevInLowerWords_none h
    intro d hd_lt
    rw [UInt8.lt_iff_toNat_lt] at hd_lt
    by_cases hlow : d.toNat < b.toNat / 64 * 64
    · exact hlow_none d hlow
    · unfold Bitmap256.testBit
      have hdw : d.toNat / 64 = b.toNat / 64 := by omega
      have hdm_lt : d.toNat % 64 < b.toNat % 64 := by omega
      have hzero := hnone (d.toNat % 64) (Nat.mod_lt _ (by decide))
      rw [UInt64.toNat_and, Nat.testBit_and,
          testBit_lowMask64 (b.toNat % 64) (d.toNat % 64) (Nat.mod_lt _ (by decide)),
          decide_eq_true hdm_lt, Bool.and_true] at hzero
      rw [hdw]; exact hzero

/-! ### Part 3: Zero-False-Positive 8-Way SWAR 1-Byte Hash-Tag Filter (Wormhole Leaf Tags) -/

/-- Extracts byte lane `lane` (`0..7`) from a 64-bit packed word. -/
def getByteLane (x : UInt64) (lane : Nat) : UInt8 :=
  UInt8.ofNat ((x.toNat / 2 ^ (8 * lane)) % 2 ^ 8)

/--
  Zero-false-positive 8-way SWAR byte equality matcher for Wormhole leaf hash tags:
  sets bit `8 * lane + 7` iff byte `lane` of `tags8` equals `tag` (with ZERO cross-lane
  borrow false positives, unlike `(xor - 0x0101...) & ~xor & 0x8080...`).
-/
def swarEqByte8 (tags8 : UInt64) (tag : UInt8) : UInt64 :=
  let bcast : UInt64 := tag.toUInt64 * 0x0101010101010101
  let diff := tags8 ^^^ bcast
  let nonZero := ((diff &&& 0x7F7F7F7F7F7F7F7F) + 0x7F7F7F7F7F7F7F7F) ||| diff
  (~~~nonZero) &&& 0x8080808080808080

private theorem swar_byte_zero_exact (d : Nat) (hd : d < 2 ^ 8) :
    Nat.testBit (((d &&& 0x7F) + 0x7F) ||| d) 7 = decide (d ≠ 0) := by
  have hmod : d &&& 0x7F = d % 128 := Nat.and_two_pow_sub_one_eq_mod d 7
  rw [hmod, Nat.testBit_or]
  by_cases h0 : d = 0
  · subst h0; decide
  · rw [decide_eq_true h0]
    by_cases hlt : d < 128
    · rw [Nat.mod_eq_of_lt hlt]
      have h1 : Nat.testBit (d + 127) 7 = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : (d + 127) / 128 = 1 := by omega
        rw [hdiv]; decide
      rw [h1]; rfl
    · have h1 : Nat.testBit d 7 = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : d / 128 = 1 := by omega
        rw [hdiv]; decide
      rw [h1, Bool.or_true]

private theorem nat_div_add_of_mod_add_lt {a b m : Nat} (hm : 0 < m)
    (hlt : a % m + b % m < m) : (a + b) / m = a / m + b / m := by
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  have hsum : a + b = m * (a / m + b / m) + (a % m + b % m) := by
    rw [Nat.mul_add]; omega
  rw [hsum, Nat.mul_add_div hm, Nat.div_eq_of_lt hlt, Nat.add_zero]

/-- **Exact 8-Way SWAR Hash-Tag Match Theorem**:
    For ALL 64-bit packed `tags8`, ALL 8-bit `tag`, and ALL `lane < 8`:
    bit `8 * lane + 7` of `swarEqByte8 tags8 tag` is `true` **IFF**
    `getByteLane tags8 lane == tag`! -/
theorem swarEqByte8_correct (tags8 : UInt64) (tag : UInt8) (lane : Nat) (hlane : lane < 8) :
    Nat.testBit (swarEqByte8 tags8 tag).toNat (8 * lane + 7) = (getByteLane tags8 lane == tag) := by
  have hlane8 : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 ∨
                lane = 4 ∨ lane = 5 ∨ lane = 6 ∨ lane = 7 := by omega
  let bcast : UInt64 := tag.toUInt64 * 0x0101010101010101
  let diff := tags8 ^^^ bcast
  have hbcast_lane : ∀ k < 8, (bcast.toNat / 2 ^ (8 * k)) % 2 ^ 8 = tag.toNat := by
    intro k hk
    have htag : tag.toNat < 256 := UInt8.toNat_lt tag
    have hmul : bcast.toNat = tag.toNat * 0x0101010101010101 := by
      show (tag.toUInt64 * (0x0101010101010101 : UInt64)).toNat = _
      rw [UInt64.toNat_mul, UInt8.toNat_toUInt64]
      have h01 : (0x0101010101010101 : UInt64).toNat = 0x0101010101010101 := by decide
      rw [h01, Nat.mod_eq_of_lt (by omega)]
    rw [hmul]
    have hlane_div : ∀ (hi lo d : Nat), d > 0 → tag.toNat * lo < d →
        0x0101010101010101 = d * (256 * hi + 1) + lo →
        (tag.toNat * 0x0101010101010101 / d) % 256 = tag.toNat := by
      intro hi lo d hd hlo hdecomp
      have h1 : tag.toNat * 0x0101010101010101 = d * (tag.toNat * (256 * hi + 1)) + tag.toNat * lo := by
        rw [hdecomp, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm tag.toNat d, Nat.mul_assoc]
      rw [h1, Nat.mul_add_div hd, Nat.div_eq_of_lt hlo, Nat.add_zero]
      have h2 : tag.toNat * (256 * hi + 1) = 256 * (tag.toNat * hi) + tag.toNat := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm tag.toNat 256, Nat.mul_assoc]
      rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt htag]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hlane_div 0x01010101010101 0 1 (by decide) (by omega) (by decide)
    · exact hlane_div 0x010101010101 0x01 256 (by decide) (by omega) (by decide)
    · exact hlane_div 0x0101010101 0x0101 65536 (by decide) (by omega) (by decide)
    · exact hlane_div 0x01010101 0x010101 16777216 (by decide) (by omega) (by decide)
    · exact hlane_div 0x010101 0x01010101 4294967296 (by decide) (by omega) (by decide)
    · exact hlane_div 0x0101 0x0101010101 1099511627776 (by decide) (by omega) (by decide)
    · exact hlane_div 0x01 0x010101010101 281474976710656 (by decide) (by omega) (by decide)
    · exact hlane_div 0 0x01010101010101 72057594037927936 (by decide) (by omega) (by decide)
  have htest_div : ∀ a j, Nat.testBit (a / 2 ^ (8 * lane)) j = Nat.testBit a (8 * lane + j) := fun a j => by
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hdiff_lane : (diff.toNat / 2 ^ (8 * lane)) % 2 ^ 8 =
      (getByteLane tags8 lane).toNat ^^^ tag.toNat := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 8
    · rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_xor, htest_div]
      have hdt : Nat.testBit diff.toNat (8 * lane + j) =
          (Nat.testBit tags8.toNat (8 * lane + j) ^^ Nat.testBit bcast.toNat (8 * lane + j)) := by
        show Nat.testBit (tags8 ^^^ bcast).toNat (8 * lane + j) = _
        rw [UInt64.toNat_xor, Nat.testBit_xor]
      have h2 : Nat.testBit (getByteLane tags8 lane).toNat j = Nat.testBit tags8.toNat (8 * lane + j) := by
        unfold getByteLane
        have hlt : (tags8.toNat / 2 ^ (8 * lane)) % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by decide)
        have hval : (UInt8.ofNat ((tags8.toNat / 2 ^ (8 * lane)) % 2 ^ 8)).toNat =
            (tags8.toNat / 2 ^ (8 * lane)) % 2 ^ 8 := by
          change ((tags8.toNat / 2 ^ (8 * lane)) % 2 ^ 8) % 2 ^ 8 = _
          exact Nat.mod_eq_of_lt hlt
        rw [hval, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, htest_div]
      have h3 : Nat.testBit tag.toNat j = Nat.testBit bcast.toNat (8 * lane + j) := by
        rw [← hbcast_lane lane hlane, Nat.testBit_mod_two_pow, decide_eq_true hj,
            Bool.true_and, htest_div]
      rw [h2, h3, hdt]
    · have hpow : 2 ^ 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : (diff.toNat / 2 ^ (8 * lane)) % 2 ^ 8 < 2 ^ j :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) hpow
      have h2 : (getByteLane tags8 lane).toNat ^^^ tag.toNat < 2 ^ j :=
        Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow (UInt8.toNat_lt _) (UInt8.toNat_lt _)) hpow
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  let loMask : Nat := 0x7F7F7F7F7F7F7F7F
  have hsum_lane : ((((diff.toNat &&& loMask) + loMask) / 2 ^ (8 * lane)) % 2 ^ 8) =
      (((diff.toNat / 2 ^ (8 * lane)) % 2 ^ 8) &&& 0x7F) + 0x7F := by
    have hlo_byte : ∀ k < 8, (loMask / 2 ^ (8 * k)) % 2 ^ 8 = 0x7F := by
      intro k hk
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hnc : ((diff.toNat &&& loMask) % 2 ^ (8 * lane)) + (loMask % 2 ^ (8 * lane)) < 2 ^ (8 * lane) := by
      have hle : (diff.toNat &&& loMask) % 2 ^ (8 * lane) ≤ loMask % 2 ^ (8 * lane) := by
        have h1 : (diff.toNat &&& loMask) % 2 ^ (8 * lane) =
            (diff.toNat % 2 ^ (8 * lane)) &&& (loMask % 2 ^ (8 * lane)) := by
          rw [← Nat.and_two_pow_sub_one_eq_mod, ← Nat.and_two_pow_sub_one_eq_mod, ← Nat.and_two_pow_sub_one_eq_mod]
          apply Nat.eq_of_testBit_eq; intro j; simp [Nat.testBit_and, Bool.and_assoc, Bool.and_left_comm]
        rw [h1]
        exact Nat.and_le_right
      have h2 : loMask % 2 ^ (8 * lane) + loMask % 2 ^ (8 * lane) < 2 ^ (8 * lane) := by
        rcases hlane8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      omega
    have hdiv_add : ((diff.toNat &&& loMask) + loMask) / 2 ^ (8 * lane) =
        (diff.toNat &&& loMask) / 2 ^ (8 * lane) + loMask / 2 ^ (8 * lane) :=
      nat_div_add_of_mod_add_lt (Nat.two_pow_pos (8 * lane)) hnc
    rw [hdiv_add, Nat.add_mod]
    have hbyte_and : ((diff.toNat &&& loMask) / 2 ^ (8 * lane)) % 2 ^ 8 =
        ((diff.toNat / 2 ^ (8 * lane)) % 2 ^ 8) &&& 0x7F := by
      apply Nat.eq_of_testBit_eq; intro j
      by_cases hj : j < 8
      · rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_and,
            Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, htest_div, htest_div,
            Nat.testBit_and]
        congr 1
        have hlm : Nat.testBit ((loMask / 2 ^ (8 * lane)) % 2 ^ 8) j = Nat.testBit loMask (8 * lane + j) := by
          rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, htest_div]
        rw [← hlm, hlo_byte lane hlane]
      · have hpow : 2 ^ 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
        have h1 : ((diff.toNat &&& loMask) / 2 ^ (8 * lane)) % 2 ^ 8 < 2 ^ j :=
          Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) hpow
        have h2 : (((diff.toNat / 2 ^ (8 * lane)) % 2 ^ 8) &&& 0x7F) < 2 ^ j :=
          Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 0x7F < 2 ^ 8)) hpow
        rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
    rw [hbyte_and, hlo_byte lane hlane]
    have hlt256 : (((diff.toNat / 2 ^ (8 * lane)) % 2 ^ 8) &&& 0x7F) + 0x7F < 2 ^ 8 := by
      have : ((diff.toNat / 2 ^ (8 * lane)) % 2 ^ 8) &&& 0x7F ≤ 0x7F := Nat.and_le_right
      omega
    exact Nat.mod_eq_of_lt hlt256
  unfold swarEqByte8
  have hmask_bit : Nat.testBit (0x8080808080808080 : UInt64).toNat (8 * lane + 7) = true := by
    rcases hlane8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hnot_and : ∀ (x m : UInt64),
      Nat.testBit (~~~x &&& m).toNat (8 * lane + 7) =
        (!Nat.testBit x.toNat (8 * lane + 7) && Nat.testBit m.toNat (8 * lane + 7)) := fun x m => by
    have htb : ∀ u : UInt64, u.toBitVec.getLsbD (8 * lane + 7) = Nat.testBit u.toNat (8 * lane + 7) :=
      fun u => (BitVec.testBit_toNat (x := u.toBitVec) (i := 8 * lane + 7)).symm
    rw [← htb, ← htb, ← htb]
    simp [UInt64.toBitVec_and, UInt64.toBitVec_not, show 8 * lane + 7 < 64 by omega]
  rw [hnot_and, hmask_bit, Bool.and_true]
  have hsum_lt64 : (diff.toNat &&& loMask) + loMask < 2 ^ 64 := by
    have : diff.toNat &&& loMask ≤ loMask := Nat.and_le_right
    omega
  have hlo64 : (0x7F7F7F7F7F7F7F7F : UInt64).toNat = loMask := by decide
  have hnz_bit : Nat.testBit
      ((((diff &&& 0x7F7F7F7F7F7F7F7F) + 0x7F7F7F7F7F7F7F7F) ||| diff) : UInt64).toNat (8 * lane + 7) =
      decide (((diff.toNat / 2 ^ (8 * lane)) % 2 ^ 8) ≠ 0) := by
    rw [UInt64.toNat_or, UInt64.toNat_add, UInt64.toNat_and, hlo64, Nat.mod_eq_of_lt hsum_lt64,
        Nat.testBit_or]
    have ht : ∀ a, Nat.testBit a (8 * lane + 7) = Nat.testBit ((a / 2 ^ (8 * lane)) % 2 ^ 8) 7 := fun a => by
      rw [Nat.testBit_mod_two_pow, decide_eq_true (by decide : 7 < 8), Bool.true_and, htest_div]
    rw [ht ((diff.toNat &&& loMask) + loMask), ht diff.toNat, hsum_lane, ← Nat.testBit_or]
    exact swar_byte_zero_exact ((diff.toNat / 2 ^ (8 * lane)) % 2 ^ 8) (Nat.mod_lt _ (by decide))
  rw [hnz_bit, hdiff_lane]
  by_cases heq : getByteLane tags8 lane = tag
  · subst heq; simp [Nat.xor_self]
  · have hne_nat : (getByteLane tags8 lane).toNat ≠ tag.toNat := fun h => heq (UInt8.toNat_inj.mp h)
    have hxor_ne : (getByteLane tags8 lane).toNat ^^^ tag.toNat ≠ 0 := by
      intro hz
      apply hne_nat
      apply Nat.eq_of_testBit_eq
      intro j
      have hj0 : Nat.testBit ((getByteLane tags8 lane).toNat ^^^ tag.toNat) j = false := by
        rw [hz]; simp
      rw [Nat.testBit_xor] at hj0
      cases h1 : Nat.testBit (getByteLane tags8 lane).toNat j <;>
      cases h2 : Nat.testBit tag.toNat j <;> simp [h1, h2] at hj0 ⊢
    have hbeq : (getByteLane tags8 lane == tag) = false := beq_false_of_ne heq
    rw [hbeq, decide_eq_true hxor_ne]; rfl

end Wormhole

/-
  Wormhole/Prefix16.lean

  Machine-checked bit-level proofs for Wormhole's inline 16-byte prefix optimization:
  Stores `(p0, p1) : UInt64 × UInt64` directly inside each 48-byte `MetaNode` (0 B padding),
  eliminating 2 pointer dereferences (`MetaNode -> leftmost -> anchorBytes`) and ALL byte loops
  on every `MetaTrieHT` probe for prefixes of length `≤ 16` (100% of `Integer`/`Long` and short
  `String` anchors!).

  Proved theorems (standard axioms ONLY: `[propext, Classical.choice, Quot.sound]`):
  1. `testBit_packBE64`: bit `k < 64` of `packBE64 bs` is bit `k % 8` of `bs[7 - k / 8]?.getD 0`.
  2. `extractByte64_packBE64`: extracting byte `i < 8` from `packBE64 bs` yields `bs[i]?.getD 0`.
  3. `maskTopBytes64_packBE64`: masking `packBE64 bs` with `~~~0 <<< ((8 - n) * 8)` (`1 ≤ n ≤ 8`)
     equals `packBE64 (bs.take n)` (avoids Java's shift-by-64 trap since `8 - n ∈ [0, 7]`).
  4. `packBE64_append_byte`: extending an `n`-byte (`n < 8`) prefix `p` with byte `c` equals
     `packBE64 p ||| (c.toUInt64 <<< ((7 - n) * 8))` (zero-loop `getChild` prefix construction).
  5. `prefix16_eq_iff`: `prefix16 a n = prefix16 b n ↔ a.take n = b.take n` for `n ≤ 16`.
-/

import Wormhole.Key

namespace Wormhole

/-- Packs the first up-to-8 bytes of `bs` into a big-endian `UInt64` (zero-padded on the right). -/
def packBE64 (bs : Bytes) : UInt64 :=
  ((bs[0]?.getD 0).toUInt64 <<< UInt64.ofNat 56) |||
  ((bs[1]?.getD 0).toUInt64 <<< UInt64.ofNat 48) |||
  ((bs[2]?.getD 0).toUInt64 <<< UInt64.ofNat 40) |||
  ((bs[3]?.getD 0).toUInt64 <<< UInt64.ofNat 32) |||
  ((bs[4]?.getD 0).toUInt64 <<< UInt64.ofNat 24) |||
  ((bs[5]?.getD 0).toUInt64 <<< UInt64.ofNat 16) |||
  ((bs[6]?.getD 0).toUInt64 <<< UInt64.ofNat 8) |||
  (bs[7]?.getD 0).toUInt64

/-- Extracts byte `i` (`0 ≤ i < 8`) from a big-endian `UInt64`. -/
def extractByte64 (w : UInt64) (i : Nat) : UInt8 :=
  UInt8.ofNat ((w >>> UInt64.ofNat ((7 - i) * 8)) &&& (0xFF : UInt64)).toNat

/-- Keeps the top `n` bytes (`0 ≤ n ≤ 8`) of a big-endian `UInt64` (avoids shift-by-64!). -/
def maskTopBytes64 (w : UInt64) (n : Nat) : UInt64 :=
  if n == 0 then 0
  else if n >= 8 then w
  else w &&& ((~~~(0 : UInt64)) <<< UInt64.ofNat ((8 - n) * 8))

/-- Inline 16-byte prefix pair `(p0, p1)` for `bs.take n`. -/
def prefix16 (bs : Bytes) (n : Nat) : UInt64 × UInt64 :=
  if n ≤ 8 then
    (maskTopBytes64 (packBE64 bs) n, 0)
  else
    (packBE64 bs, maskTopBytes64 (packBE64 (bs.drop 8)) (n - 8))

private theorem uint64_eq_of_testBit {a b : UInt64}
    (h : ∀ k, k < 64 → Nat.testBit a.toNat k = Nat.testBit b.toNat k) : a = b := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 64
  · exact h k hk
  · have ha : a.toNat < 2 ^ 64 := UInt64.toNat_lt a
    have hb : b.toNat < 2 ^ 64 := UInt64.toNat_lt b
    have hpow : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

private theorem uint8_eq_of_testBit {a b : UInt8}
    (h : ∀ k, k < 8 → Nat.testBit a.toNat k = Nat.testBit b.toNat k) : a = b := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8
  · exact h k hk
  · have ha : a.toNat < 2 ^ 8 := UInt8.toNat_lt a
    have hb : b.toNat < 2 ^ 8 := UInt8.toNat_lt b
    have hpow : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

private theorem testBit_byte_shift (b : UInt8) (s : Nat) (hs : s < 64) (k : Nat) (hk : k < 64) :
    Nat.testBit (b.toUInt64 <<< UInt64.ofNat s).toNat k =
      (decide (s ≤ k ∧ k < s + 8) && Nat.testBit b.toNat (k - s)) := by
  have hsn : (UInt64.ofNat s).toNat = s := by
    change s % 2 ^ 64 = s; exact Nat.mod_eq_of_lt (by omega)
  have hb : b.toUInt64.toNat = b.toNat := rfl
  rw [UInt64.toNat_shiftLeft, hsn, Nat.mod_eq_of_lt hs, hb,
      Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and, Nat.testBit_shiftLeft]
  by_cases h1 : s ≤ k
  · by_cases h2 : k < s + 8
    · simp [h1, h2]
    · have hblt : b.toNat < 2 ^ 8 := UInt8.toNat_lt b
      have hpow : 2 ^ 8 ≤ 2 ^ (k - s) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega)]
      simp [h1, h2]
  · simp [h1]

/-- Exact bit-level formula for bit `k < 64` of `packBE64 bs`:
    bit `k` comes from byte `7 - k / 8`, bit `k % 8`! -/
theorem testBit_packBE64 (bs : Bytes) (k : Nat) (hk : k < 64) :
    Nat.testBit (packBE64 bs).toNat k = Nat.testBit (bs[7 - k / 8]?.getD 0).toNat (k % 8) := by
  unfold packBE64
  simp only [UInt64.toNat_or, Nat.testBit_or]
  have h0 := testBit_byte_shift (bs[0]?.getD 0) 56 (by omega) k hk
  have h1 := testBit_byte_shift (bs[1]?.getD 0) 48 (by omega) k hk
  have h2 := testBit_byte_shift (bs[2]?.getD 0) 40 (by omega) k hk
  have h3 := testBit_byte_shift (bs[3]?.getD 0) 32 (by omega) k hk
  have h4 := testBit_byte_shift (bs[4]?.getD 0) 24 (by omega) k hk
  have h5 := testBit_byte_shift (bs[5]?.getD 0) 16 (by omega) k hk
  have h6 := testBit_byte_shift (bs[6]?.getD 0) 8 (by omega) k hk
  have h7 : Nat.testBit (bs[7]?.getD 0).toUInt64.toNat k =
      (decide (k < 8) && Nat.testBit (bs[7]?.getD 0).toNat k) := by
    have hb : (bs[7]?.getD 0).toUInt64.toNat = (bs[7]?.getD 0).toNat := rfl
    rw [hb]
    by_cases hlt : k < 8
    · simp [hlt]
    · have hblt : (bs[7]?.getD 0).toNat < 2 ^ 8 := UInt8.toNat_lt _
      have hpow : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega)]; simp [hlt]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hdiv : k / 8 = 0 ∨ k / 8 = 1 ∨ k / 8 = 2 ∨ k / 8 = 3 ∨
              k / 8 = 4 ∨ k / 8 = 5 ∨ k / 8 = 6 ∨ k / 8 = 7 := by omega
  rcases hdiv with hd | hd | hd | hd | hd | hd | hd | hd
  · have hmod : k % 8 = k := by omega
    have c0 : ¬(56 ≤ k ∧ k < 64) := by omega
    have c1 : ¬(48 ≤ k ∧ k < 56) := by omega
    have c2 : ¬(40 ≤ k ∧ k < 48) := by omega
    have c3 : ¬(32 ≤ k ∧ k < 40) := by omega
    have c4 : ¬(24 ≤ k ∧ k < 32) := by omega
    have c5 : ¬(16 ≤ k ∧ k < 24) := by omega
    have c6 : ¬(8 ≤ k ∧ k < 16) := by omega
    have c7 : k < 8 := by omega
    simp [hd, hmod, c0, c1, c2, c3, c4, c5, c6, c7]
  · have hmod : k % 8 = k - 8 := by omega
    have c0 : ¬(56 ≤ k ∧ k < 64) := by omega
    have c1 : ¬(48 ≤ k ∧ k < 56) := by omega
    have c2 : ¬(40 ≤ k ∧ k < 48) := by omega
    have c3 : ¬(32 ≤ k ∧ k < 40) := by omega
    have c4 : ¬(24 ≤ k ∧ k < 32) := by omega
    have c5 : ¬(16 ≤ k ∧ k < 24) := by omega
    have c6 : 8 ≤ k ∧ k < 16 := by omega
    have c7 : ¬(k < 8) := by omega
    simp [hd, hmod, c0, c1, c2, c3, c4, c5, c6, c7]
  · have hmod : k % 8 = k - 16 := by omega
    have c0 : ¬(56 ≤ k ∧ k < 64) := by omega
    have c1 : ¬(48 ≤ k ∧ k < 56) := by omega
    have c2 : ¬(40 ≤ k ∧ k < 48) := by omega
    have c3 : ¬(32 ≤ k ∧ k < 40) := by omega
    have c4 : ¬(24 ≤ k ∧ k < 32) := by omega
    have c5 : 16 ≤ k ∧ k < 24 := by omega
    have c6 : ¬(8 ≤ k ∧ k < 16) := by omega
    have c7 : ¬(k < 8) := by omega
    simp [hd, hmod, c0, c1, c2, c3, c4, c5, c6, c7]
  · have hmod : k % 8 = k - 24 := by omega
    have c0 : ¬(56 ≤ k ∧ k < 64) := by omega
    have c1 : ¬(48 ≤ k ∧ k < 56) := by omega
    have c2 : ¬(40 ≤ k ∧ k < 48) := by omega
    have c3 : ¬(32 ≤ k ∧ k < 40) := by omega
    have c4 : 24 ≤ k ∧ k < 32 := by omega
    have c5 : ¬(16 ≤ k ∧ k < 24) := by omega
    have c6 : ¬(8 ≤ k ∧ k < 16) := by omega
    have c7 : ¬(k < 8) := by omega
    simp [hd, hmod, c0, c1, c2, c3, c4, c5, c6, c7]
  · have hmod : k % 8 = k - 32 := by omega
    have c0 : ¬(56 ≤ k ∧ k < 64) := by omega
    have c1 : ¬(48 ≤ k ∧ k < 56) := by omega
    have c2 : ¬(40 ≤ k ∧ k < 48) := by omega
    have c3 : 32 ≤ k ∧ k < 40 := by omega
    have c4 : ¬(24 ≤ k ∧ k < 32) := by omega
    have c5 : ¬(16 ≤ k ∧ k < 24) := by omega
    have c6 : ¬(8 ≤ k ∧ k < 16) := by omega
    have c7 : ¬(k < 8) := by omega
    simp [hd, hmod, c0, c1, c2, c3, c4, c5, c6, c7]
  · have hmod : k % 8 = k - 40 := by omega
    have c0 : ¬(56 ≤ k ∧ k < 64) := by omega
    have c1 : ¬(48 ≤ k ∧ k < 56) := by omega
    have c2 : 40 ≤ k ∧ k < 48 := by omega
    have c3 : ¬(32 ≤ k ∧ k < 40) := by omega
    have c4 : ¬(24 ≤ k ∧ k < 32) := by omega
    have c5 : ¬(16 ≤ k ∧ k < 24) := by omega
    have c6 : ¬(8 ≤ k ∧ k < 16) := by omega
    have c7 : ¬(k < 8) := by omega
    simp [hd, hmod, c0, c1, c2, c3, c4, c5, c6, c7]
  · have hmod : k % 8 = k - 48 := by omega
    have c0 : ¬(56 ≤ k ∧ k < 64) := by omega
    have c1 : 48 ≤ k ∧ k < 56 := by omega
    have c2 : ¬(40 ≤ k ∧ k < 48) := by omega
    have c3 : ¬(32 ≤ k ∧ k < 40) := by omega
    have c4 : ¬(24 ≤ k ∧ k < 32) := by omega
    have c5 : ¬(16 ≤ k ∧ k < 24) := by omega
    have c6 : ¬(8 ≤ k ∧ k < 16) := by omega
    have c7 : ¬(k < 8) := by omega
    simp [hd, hmod, c0, c1, c2, c3, c4, c5, c6, c7]
  · have hmod : k % 8 = k - 56 := by omega
    have c0 : 56 ≤ k ∧ k < 64 := by omega
    have c1 : ¬(48 ≤ k ∧ k < 56) := by omega
    have c2 : ¬(40 ≤ k ∧ k < 48) := by omega
    have c3 : ¬(32 ≤ k ∧ k < 40) := by omega
    have c4 : ¬(24 ≤ k ∧ k < 32) := by omega
    have c5 : ¬(16 ≤ k ∧ k < 24) := by omega
    have c6 : ¬(8 ≤ k ∧ k < 16) := by omega
    have c7 : ¬(k < 8) := by omega
    simp [hd, hmod, c0, c1, c2, c3, c4, c5, c6, c7]

/-- Extracting byte `i < 8` from `packBE64 bs` returns the exact byte `bs[i]?.getD 0`. -/
theorem extractByte64_packBE64 (bs : Bytes) (i : Nat) (hi : i < 8) :
    extractByte64 (packBE64 bs) i = bs[i]?.getD 0 := by
  apply uint8_eq_of_testBit
  intro j hj
  unfold extractByte64
  have hsn : (UInt64.ofNat ((7 - i) * 8)).toNat = (7 - i) * 8 := by
    change ((7 - i) * 8) % 2 ^ 64 = (7 - i) * 8; exact Nat.mod_eq_of_lt (by omega)
  have hto8 : (UInt8.ofNat ((packBE64 bs >>> UInt64.ofNat ((7 - i) * 8)) &&& (0xFF : UInt64)).toNat).toNat =
      ((packBE64 bs >>> UInt64.ofNat ((7 - i) * 8)) &&& (0xFF : UInt64)).toNat % 2 ^ 8 := rfl
  rw [hto8, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and,
      UInt64.toNat_and, Nat.testBit_and]
  have hff : Nat.testBit (0xFF : UInt64).toNat j = true := by
    match j with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
    | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
  rw [hff, Bool.and_true, UInt64.toNat_shiftRight, hsn, Nat.mod_eq_of_lt (by omega),
      Nat.testBit_shiftRight, testBit_packBE64 bs ((7 - i) * 8 + j) (by omega)]
  have hd : 7 - ((7 - i) * 8 + j) / 8 = i := by omega
  have hm : ((7 - i) * 8 + j) % 8 = j := by omega
  rw [hd, hm]

/-- **Mask-Prefix Equivalence**: masking `packBE64 bs` to top `n` bytes equals `packBE64 (bs.take n)`. -/
theorem maskTopBytes64_packBE64 (bs : Bytes) (n : Nat) (hn : n ≤ 8) :
    maskTopBytes64 (packBE64 bs) n = packBE64 (bs.take n) := by
  apply uint64_eq_of_testBit
  intro k hk
  rw [testBit_packBE64 (bs.take n) k hk]
  have htake : (bs.take n)[7 - k / 8]?.getD 0 =
      if 7 - k / 8 < n then bs[7 - k / 8]?.getD 0 else 0 := by
    by_cases hlt : 7 - k / 8 < n
    · simp [hlt, List.getElem?_take_of_lt hlt]
    · have hge : (bs.take n).length ≤ 7 - k / 8 := by simp; omega
      simp [hlt, List.getElem?_eq_none hge]
  rw [htake]
  unfold maskTopBytes64
  by_cases h0 : n = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, Nat.not_lt_zero]
    change Nat.testBit 0 k = Nat.testBit 0 (k % 8)
    simp
  · by_cases h8 : n = 8
    · subst h8
      have hlt : 7 - k / 8 < 8 := by omega
      simp only [beq_iff_eq, h0, ↓reduceIte, ge_iff_le, Nat.le_refl, hlt]
      exact testBit_packBE64 bs k hk
    · have hlt8 : ¬(n ≥ 8) := by omega
      have hbe : (n == 0) = false := beq_false_of_ne h0
      simp only [hbe, Bool.false_eq_true, ↓reduceIte, hlt8]
      rw [UInt64.toNat_and, Nat.testBit_and, testBit_packBE64 bs k hk]
      have hsn : (UInt64.ofNat ((8 - n) * 8)).toNat = (8 - n) * 8 := by
        change ((8 - n) * 8) % 2 ^ 64 = (8 - n) * 8; exact Nat.mod_eq_of_lt (by omega)
      have hmod64 : ((8 - n) * 8) % 64 = (8 - n) * 8 := Nat.mod_eq_of_lt (by omega)
      rw [UInt64.toNat_shiftLeft, hsn, hmod64,
          Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and, Nat.testBit_shiftLeft]
      have hnot0 : (~~~(0 : UInt64)).toNat = 2 ^ 64 - 1 := rfl
      rw [hnot0]
      by_cases hin : 7 - k / 8 < n
      · have hge : (8 - n) * 8 ≤ k := by omega
        have hsub : k - (8 - n) * 8 < 64 := by omega
        have h1 : Nat.testBit (2 ^ 64 - 1) (k - (8 - n) * 8) = true := by
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hsub
        simp [hin, hge, h1]
      · have hlt_k : ¬((8 - n) * 8 ≤ k) := by omega
        simp [hin, hlt_k]

/-- **Zero-Loop Child Prefix Construction**: for `p.length < 8`, appending byte `c` equals OR-ing
    `c` into byte slot `p.length` of `packBE64 p`. -/
theorem packBE64_append_byte (p : Bytes) (c : UInt8) (hlen : p.length < 8) :
    packBE64 (p ++ [c]) = packBE64 p ||| (c.toUInt64 <<< UInt64.ofNat ((7 - p.length) * 8)) := by
  apply uint64_eq_of_testBit
  intro k hk
  rw [testBit_packBE64 (p ++ [c]) k hk, UInt64.toNat_or, Nat.testBit_or,
      testBit_packBE64 p k hk, testBit_byte_shift c ((7 - p.length) * 8) (by omega) k hk]
  by_cases h1 : 7 - k / 8 < p.length
  · have hnot : ¬((7 - p.length) * 8 ≤ k ∧ k < (7 - p.length) * 8 + 8) := by omega
    rw [List.getElem?_append_left h1]
    simp [hnot]
  · by_cases h2 : 7 - k / 8 = p.length
    · have hin : (7 - p.length) * 8 ≤ k ∧ k < (7 - p.length) * 8 + 8 := by omega
      have hp_none : p[7 - k / 8]? = none := List.getElem?_eq_none (by omega)
      have happ : (p ++ [c])[7 - k / 8]? = some c := by
        rw [h2, List.getElem?_append_right (Nat.le_refl _)]; simp
      have hsub : k - (7 - p.length) * 8 = k % 8 := by omega
      rw [happ, hp_none, hsub]
      simp [hin]
    · have hnot : ¬((7 - p.length) * 8 ≤ k ∧ k < (7 - p.length) * 8 + 8) := by omega
      have hp_none : p[7 - k / 8]? = none := List.getElem?_eq_none (by omega)
      have happ_none : (p ++ [c])[7 - k / 8]? = none := List.getElem?_eq_none (by simp; omega)
      rw [happ_none, hp_none]
      simp [hnot]

/-- **16-Byte Inline Prefix Equality Theorem**:
    For any two byte keys `a`, `b` of length `≥ n` (`n ≤ 16`), their packed 16-byte register pairs
    `prefix16 a n` and `prefix16 b n` are equal IFF `a.take n = b.take n`!
    Certifies replacing `equalsPrefix(key, node.leftmost.anchorBytes, n)` with 2 register compares! -/
theorem prefix16_eq_iff (a b : Bytes) (n : Nat) (hn : n ≤ 16)
    (ha : n ≤ a.length) (hb : n ≤ b.length) :
    prefix16 a n = prefix16 b n ↔ a.take n = b.take n := by
  constructor
  · intro heq
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      have hin : i < n := by simp at hi1; omega
      have hia : i < a.length := by omega
      have hib : i < b.length := by omega
      rw [List.getElem_take, List.getElem_take]
      by_cases h8 : n ≤ 8
      · unfold prefix16 at heq
        simp only [h8, ↓reduceIte, Prod.mk.injEq] at heq
        have hp := heq.1
        rw [maskTopBytes64_packBE64 a n h8, maskTopBytes64_packBE64 b n h8] at hp
        have hex := congrArg (fun w => extractByte64 w i) hp
        rw [extractByte64_packBE64 _ i (by omega), extractByte64_packBE64 _ i (by omega)] at hex
        rw [List.getElem?_take_of_lt hin, List.getElem?_take_of_lt hin,
            List.getElem?_eq_getElem hia, List.getElem?_eq_getElem hib] at hex
        exact hex
      · unfold prefix16 at heq
        simp only [h8, ↓reduceIte, Prod.mk.injEq] at heq
        by_cases hi8 : i < 8
        · have hex := congrArg (fun w => extractByte64 w i) heq.1
          rw [extractByte64_packBE64 _ i hi8, extractByte64_packBE64 _ i hi8,
              List.getElem?_eq_getElem hia, List.getElem?_eq_getElem hib] at hex
          exact hex
        · have hp2 := heq.2
          rw [maskTopBytes64_packBE64 _ (n - 8) (by omega),
              maskTopBytes64_packBE64 _ (n - 8) (by omega)] at hp2
          have hex := congrArg (fun w => extractByte64 w (i - 8)) hp2
          rw [extractByte64_packBE64 _ (i - 8) (by omega),
              extractByte64_packBE64 _ (i - 8) (by omega)] at hex
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
              List.getElem?_drop, List.getElem?_drop] at hex
          have hidx : 8 + (i - 8) = i := by omega
          simp only [hidx, List.getElem?_eq_getElem hia, List.getElem?_eq_getElem hib] at hex
          exact hex
  · intro heq
    unfold prefix16
    by_cases h8 : n ≤ 8
    · simp only [h8, ↓reduceIte, maskTopBytes64_packBE64 _ n h8, heq]
    · simp only [h8, ↓reduceIte, Prod.mk.injEq]
      constructor
      · have h8_eq : a.take 8 = b.take 8 := by
          have := congrArg (List.take 8) heq
          simpa [List.take_take, Nat.min_eq_left (by omega : 8 ≤ n)] using this
        have ha8 := maskTopBytes64_packBE64 a 8 (Nat.le_refl 8)
        have hb8 := maskTopBytes64_packBE64 b 8 (Nat.le_refl 8)
        have hm8 : ∀ w : UInt64, maskTopBytes64 w 8 = w := by intro w; rfl
        rw [hm8] at ha8 hb8
        rw [ha8, hb8, h8_eq]
      · rw [maskTopBytes64_packBE64 _ (n - 8) (by omega),
            maskTopBytes64_packBE64 _ (n - 8) (by omega)]
        have hdrop : (a.drop 8).take (n - 8) = (b.drop 8).take (n - 8) := by
          have := congrArg (List.drop 8) heq
          simpa [List.drop_take] using this
        rw [hdrop]

end Wormhole

/-
  Roart.Swar
  ----------
  Formal verification of the 8-byte SWAR fingerprint matcher used in ROART's
  64-entry Leaf-Array (`fp[0..63]` scanned 8 bytes at a time via `VarHandle`).
  Proves lane-0 SWAR zero-byte detection and the non-zero tag invariant
  (`makeTag h ≠ 0`, guaranteeing occupied fingerprints never match empty `0x00` slots),
  using standard Lean 4 axioms only.
-/

namespace Roart

def MASK_LO : UInt64 := 0x0101010101010101
def MASK_HI : UInt64 := 0x8080808080808080

/-- Broadcast a single byte into all 8 lanes of a `UInt64`. -/
def broadcastByte (b : UInt8) : UInt64 :=
  b.toUInt64 * MASK_LO

/-- Standard SWAR zero-byte detector: sets bit `8*i + 7` iff byte `i` of `x` is `0`. -/
def swarHasZeroByte (x : UInt64) : UInt64 :=
  (x - MASK_LO) &&& (~~~x) &&& MASK_HI

/-- SWAR byte-equality mask: sets bit `8*i + 7` iff byte `i` of `word` equals `tag`. -/
def swarMatchByte (word : UInt64) (tag : UInt8) : UInt64 :=
  swarHasZeroByte (word ^^^ broadcastByte tag)

/-- Extract byte `i` (`0 ≤ i < 8`) from a little-endian `UInt64`. -/
def laneByte (x : UInt64) (i : Nat) : UInt8 :=
  UInt8.ofNat ((x.toNat >>> (8 * i)) % 256)

/-- Whether the high bit `8*i + 7` of `mask` is set. -/
def laneHighBit (mask : UInt64) (i : Nat) : Bool :=
  ((mask.toNat >>> (8 * i + 7)) % 2) == 1

private theorem nat_testBit_iff_div (n k : Nat) :
    n.testBit k = true ↔ (n >>> k) % 2 = 1 := by
  rw [Nat.testBit, Nat.one_and_eq_mod_two]
  have hlt : (n >>> k) % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h : (n >>> k) % 2 with
  | zero => simp
  | succ m =>
    have hm : m = 0 := by omega
    subst hm
    simp

/-- Lane 0 SWAR zero-byte equivalence (`(x - MASK_LO) &&& (~x) &&& MASK_HI`). -/
theorem swarHasZeroByte_lane0 (x : UInt64) :
    laneHighBit (swarHasZeroByte x) 0 = true ↔ laneByte x 0 = 0 := by
  have hx : x.toNat < 2^64 := x.toBitVec.isLt
  have hmlo : MASK_LO.toNat = 72340172838076673 := by simp [MASK_LO]
  have hsubNat : (x - MASK_LO).toNat = (2^64 - MASK_LO.toNat + x.toNat) % 2^64 := by
    change (x.toBitVec - MASK_LO.toBitVec).toNat = _
    exact BitVec.toNat_sub x.toBitVec MASK_LO.toBitVec
  have hsub : ((x - MASK_LO).toNat % 256) = (x.toNat % 256 + 255) % 256 := by
    rw [hsubNat, hmlo]
    omega
  have hnot : ((~~~x).toNat % 256) = 255 - (x.toNat % 256) := by
    have hcomp : (~~~x).toNat = 2^64 - 1 - x.toNat := by
      change (~~~x.toBitVec).toNat = 2^64 - 1 - x.toBitVec.toNat
      exact BitVec.toNat_not
    rw [hcomp]
    omega
  have hbit : laneHighBit (swarHasZeroByte x) 0 = true ↔
      ((x - MASK_LO).toNat.testBit 7 = true ∧ (~~~x).toNat.testBit 7 = true) := by
    unfold laneHighBit swarHasZeroByte
    simp only [Nat.mul_zero, Nat.zero_add, beq_iff_eq, ← nat_testBit_iff_div]
    simp only [UInt64.toNat_and, Nat.testBit_and, Bool.and_eq_true]
    have hhi : MASK_HI.toNat.testBit 7 = true := by decide
    simp [hhi]
  rw [hbit, nat_testBit_iff_div, nat_testBit_iff_div]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have h2 : (2^7 : Nat) = 128 := by decide
  rw [h2]
  have hmod1 : (x - MASK_LO).toNat / 128 % 2 = (x - MASK_LO).toNat % 256 / 128 % 2 := by omega
  have hmod2 : (~~~x).toNat / 128 % 2 = (~~~x).toNat % 256 / 128 % 2 := by omega
  rw [hmod1, hmod2, hsub, hnot]
  have hbyte : laneByte x 0 = 0 ↔ x.toNat % 256 = 0 := by
    unfold laneByte
    simp only [Nat.mul_zero, Nat.shiftRight_zero]
    constructor
    · intro h
      have hv := congrArg UInt8.toNat h
      simpa [UInt8.toNat_ofNat, Nat.mod_mod] using hv
    · intro h
      rw [h]; rfl
  rw [hbyte]
  omega

/-- Key SWAR invariant for ROART fingerprints:
    every occupied fingerprint has bit 7 set (`tag ≥ 0x80`), whereas empty slots store `0x00`.
    Therefore, no occupied fingerprint can ever equal an empty slot `0x00`. -/
def makeTag (hash : UInt8) : UInt8 :=
  hash ||| 0x80

theorem makeTag_ne_zero (h : UInt8) : makeTag h ≠ 0 := by
  intro heq
  have hv := congrArg (fun x : UInt8 => x.toNat.testBit 7) heq
  simp only [makeTag, UInt8.toNat_or, Nat.testBit_or] at hv
  have h80 : (0x80 : UInt8).toNat.testBit 7 = true := by decide
  have h0 : (0 : UInt8).toNat.testBit 7 = false := by decide
  rw [h80, h0] at hv
  simp at hv

end Roart

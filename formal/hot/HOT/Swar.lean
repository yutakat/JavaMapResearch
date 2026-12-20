/-
  HOT/Swar.lean

  Machine-checked proofs of JDK 25 SWAR (SIMD-Within-A-Register) and Byte-Gather optimizations:
  1. Generic carry-free lane arithmetic & Mycroft zero-lane detector for arbitrary lane width `W`
  2. 8-bit SWAR SPK matching (8 SPKs per `long`) + `Long.compress(..., 0x8080...)` movemask
  3. 16-bit SWAR SPK matching (4 SPKs per `long`) + `Long.compress(..., 0x8000...)` movemask
  4. 32-bit SWAR SPK matching (2 SPKs per `long`, exploiting `discBits.length ≤ 31` => MSB = 0)
  5. Byte-Gather `MultiMask` (`gatherBytes64`): proves that ANY discriminative bit set touching
     ≤ 8 distinct byte positions at arbitrary offsets extracts via a SINGLE `Long.compress`.

  All theorems use pure kernel proofs (zero `sorry`, zero `trustCompiler`).
-/

import HOT.CompoundNode

namespace HOT

/-! ### Part 1: Generic Zero-Lane Detector & Carry-Free Multi-Lane SWAR Arithmetic -/

/-- Extracts lane `lane` of width `W` bits from natural number `x`. -/
def getLane (W x lane : Nat) : Nat :=
  (x / 2 ^ (W * lane)) % 2 ^ W

theorem getLane_lt (W x lane : Nat) : getLane W x lane < 2 ^ W :=
  Nat.mod_lt _ (Nat.two_pow_pos W)

theorem testBit_getLane (W x lane b : Nat) (hb : b < W) :
    Nat.testBit (getLane W x lane) b = Nat.testBit x (W * lane + b) := by
  unfold getLane
  rw [Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and]
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]

/-- Packing `n` lanes of width `W` from a function `f : Nat → Nat` (little-endian lane order:
    lane 0 in bits `[0, W)`, lane `k` in bits `[W*k, W*(k+1))`). -/
def packLanes (W : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => packLanes W f n + (f n) * 2 ^ (W * n)

theorem packLanes_lt (W : Nat) (f : Nat → Nat) (n : Nat)
    (hf : ∀ i < n, f i < 2 ^ W) :
    packLanes W f n < 2 ^ (W * n) := by
  induction n with
  | zero => simp [packLanes]
  | succ n' ih =>
    simp only [packLanes]
    have hlt := ih (fun i hi => hf i (by omega))
    have hfn : f n' < 2 ^ W := hf n' (by omega)
    have hpow : 2 ^ (W * (n' + 1)) = 2 ^ (W * n') * 2 ^ W := by
      rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one]
    rw [hpow]
    have h1 : f n' + 1 ≤ 2 ^ W := hfn
    have h2 : (f n' + 1) * 2 ^ (W * n') ≤ 2 ^ W * 2 ^ (W * n') :=
      Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ W)] at h2
    omega

theorem getLane_packLanes (W : Nat) (f : Nat → Nat) (n lane : Nat)
    (hf : ∀ i < n, f i < 2 ^ W) (hlane : lane < n) :
    getLane W (packLanes W f n) lane = f lane := by
  induction n with
  | zero => omega
  | succ n' ih =>
    unfold packLanes
    by_cases hlast : lane = n'
    · subst hlast
      unfold getLane
      have hlow := packLanes_lt W f lane (fun i hi => hf i (by omega))
      rw [Nat.mul_comm (f lane), Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hlow, Nat.zero_add, Nat.mod_eq_of_lt (hf lane (by omega))]
    · have hlt : lane < n' := by omega
      unfold getLane
      have hpow : 2 ^ (W * n') = 2 ^ (W * lane) * 2 ^ (W * (n' - lane)) := by
        rw [← Nat.pow_add]; congr 1
        have : W * lane + W * (n' - lane) = W * (lane + (n' - lane)) := by rw [Nat.mul_add]
        rw [this]; congr 1; omega
      have hmul : packLanes W f n' + f n' * 2 ^ (W * n') =
                  packLanes W f n' + 2 ^ (W * lane) * (f n' * 2 ^ (W * (n' - lane))) := by
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (f n') (2 ^ (W * lane)), Nat.mul_assoc]
      rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
      have hdvd : 2 ^ W ∣ 2 ^ (W * (n' - lane)) :=
        Nat.pow_dvd_pow 2 (by
          have : 1 ≤ n' - lane := by omega
          have := Nat.mul_le_mul_left W this
          simpa using this)
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, ← Nat.mul_assoc, Nat.mul_comm (f n') (2 ^ W), Nat.mul_assoc, Nat.add_mul_mod_self_left]
      exact ih (fun i hi => hf i (by omega)) hlt

/-- Every `x < 2^(W * n)` equals `packLanes W (getLane W x) n`. -/
theorem packLanes_getLane (W x n : Nat) (hx : x < 2 ^ (W * n)) :
    packLanes W (getLane W x) n = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < W * n
  · have hW : 0 < W := by
      cases W with
      | zero => simp at hj
      | succ _ => omega
    have hlane : j / W < n := Nat.div_lt_of_lt_mul hj
    have hmod : j % W < W := Nat.mod_lt j hW
    have hpack := getLane_packLanes W (getLane W x) n (j / W) (fun i _ => getLane_lt W x i) hlane
    have htb := testBit_getLane W (packLanes W (getLane W x) n) (j / W) (j % W) hmod
    have hjeq : W * (j / W) + j % W = j := Nat.div_add_mod j W
    rw [hjeq] at htb
    rw [← htb, hpack, testBit_getLane W x (j / W) (j % W) hmod, hjeq]
  · have h1 : packLanes W (getLane W x) n < 2 ^ j :=
      Nat.lt_of_lt_of_le (packLanes_lt W (getLane W x) n (fun i _ => getLane_lt W x i))
        (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : x < 2 ^ j :=
      Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- **Carry-Free Lane Addition**:
    Adding two packed multi-lane words adds each lane independently whenever no lane overflows `2^W`. -/
theorem packLanes_add (W : Nat) (f g : Nat → Nat) (n : Nat) :
    packLanes W f n + packLanes W g n = packLanes W (fun i => f i + g i) n := by
  induction n with
  | zero => simp [packLanes]
  | succ n' ih =>
    simp only [packLanes]
    rw [Nat.add_mul]
    omega

/-- **Lane-wise Broadcast**: multiplying `c` by `packLanes W (fun _ => 1) n` broadcasts `c` to every lane. -/
theorem mul_broadcast_eq_packLanes (W c n : Nat) :
    c * packLanes W (fun _ => 1) n = packLanes W (fun _ => c) n := by
  induction n with
  | zero => simp [packLanes]
  | succ n' ih =>
    simp only [packLanes, Nat.one_mul, Nat.mul_add, ih]

/-- **Generic Single-Lane Mycroft Zero-Detector (valid for ANY lane width `W ≥ 1`)**:
    For any unsigned `W`-bit value `d < 2^W`, bit `W - 1` of
    `((d &&& (2^(W-1) - 1)) + (2^(W-1) - 1)) ||| d` is `true` iff `d ≠ 0`! -/
theorem swar_zero_lane_correct (W d : Nat) (hW : 1 ≤ W) (hd : d < 2 ^ W) :
    Nat.testBit (((d &&& (2 ^ (W - 1) - 1)) + (2 ^ (W - 1) - 1)) ||| d) (W - 1) =
      decide (d ≠ 0) := by
  have hmod : d &&& (2 ^ (W - 1) - 1) = d % 2 ^ (W - 1) := Nat.and_two_pow_sub_one_eq_mod d (W - 1)
  rw [hmod, Nat.testBit_or]
  have hpowW : 2 ^ W = 2 ^ (W - 1) * 2 := by
    have : W = (W - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.pow_succ]
  by_cases h0 : d = 0
  · subst h0
    simp only [Nat.zero_mod, Nat.zero_add, ne_eq, not_true_eq_false, decide_false, Nat.zero_testBit,
               Bool.or_false]
    apply Nat.testBit_lt_two_pow
    have := Nat.two_pow_pos (W - 1)
    omega
  · rw [decide_eq_true h0]
    by_cases hlt : d < 2 ^ (W - 1)
    · rw [Nat.mod_eq_of_lt hlt]
      have hhi : Nat.testBit (d + (2 ^ (W - 1) - 1)) (W - 1) = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpos := Nat.two_pow_pos (W - 1)
        have hdiv : (d + (2 ^ (W - 1) - 1)) / 2 ^ (W - 1) = 1 := by
          have h1 : 1 ≤ (d + (2 ^ (W - 1) - 1)) / 2 ^ (W - 1) :=
            (Nat.le_div_iff_mul_le hpos).mpr (by omega)
          have h2 : (d + (2 ^ (W - 1) - 1)) / 2 ^ (W - 1) < 2 :=
            (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
          omega
        rw [hdiv]; decide
      rw [hhi]; rfl
    · have hhi : Nat.testBit d (W - 1) = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpos := Nat.two_pow_pos (W - 1)
        have hdiv : d / 2 ^ (W - 1) = 1 := by
          have h1 : 1 ≤ d / 2 ^ (W - 1) := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
          have h2 : d / 2 ^ (W - 1) < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
          omega
        rw [hdiv]; decide
      rw [hhi, Bool.or_true]

/-- **Fast 2-Instruction Zero-Lane Detector when MSB is Guaranteed 0** (used for 32-bit SPKs
    since `HotNode.discBits_le_31` proves bit 31 is always `0`!):
    For any `d < 2^(W - 1)`, bit `W - 1` of `d + (2^(W - 1) - 1)` is `true` iff `d ≠ 0`! -/
theorem swar_zero_lane_msb0_correct (W d : Nat) (hW : 1 ≤ W) (hd : d < 2 ^ (W - 1)) :
    Nat.testBit (d + (2 ^ (W - 1) - 1)) (W - 1) = decide (d ≠ 0) := by
  have h1 := swar_zero_lane_correct W d hW (by
    have : 2 ^ W = 2 ^ (W - 1) * 2 := by
      have : W = (W - 1) + 1 := by omega
      conv => lhs; rw [this]
      rw [Nat.pow_succ]
    omega)
  have hmod : d &&& (2 ^ (W - 1) - 1) = d := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hd]
  have hd0 : Nat.testBit d (W - 1) = false := Nat.testBit_lt_two_pow hd
  rw [hmod, Nat.testBit_or, hd0, Bool.or_false] at h1
  exact h1

/-- Lane-wise bitwise operations preserve `getLane`. -/
theorem getLane_and (W a b lane : Nat) :
    getLane W (a &&& b) lane = getLane W a lane &&& getLane W b lane := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < W
  · rw [Nat.testBit_and, testBit_getLane W (a &&& b) lane j hj,
        testBit_getLane W a lane j hj, testBit_getLane W b lane j hj, Nat.testBit_and]
  · have h1 : getLane W (a &&& b) lane < 2 ^ j :=
      Nat.lt_of_lt_of_le (getLane_lt W _ lane) (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : getLane W a lane < 2 ^ j :=
      Nat.lt_of_lt_of_le (getLane_lt W a lane) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_and, Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2, Bool.false_and]

theorem getLane_or (W a b lane : Nat) :
    getLane W (a ||| b) lane = getLane W a lane ||| getLane W b lane := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < W
  · rw [Nat.testBit_or, testBit_getLane W (a ||| b) lane j hj,
        testBit_getLane W a lane j hj, testBit_getLane W b lane j hj, Nat.testBit_or]
  · have h1 : getLane W (a ||| b) lane < 2 ^ j :=
      Nat.lt_of_lt_of_le (getLane_lt W _ lane) (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : getLane W a lane < 2 ^ j :=
      Nat.lt_of_lt_of_le (getLane_lt W a lane) (Nat.pow_le_pow_right (by omega) (by omega))
    have h3 : getLane W b lane < 2 ^ j :=
      Nat.lt_of_lt_of_le (getLane_lt W b lane) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_or, Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2, Nat.testBit_lt_two_pow h3,
        Bool.false_or]

/-! ### Part 2: Exact 64-Bit SWAR Formulas for 8-Bit, 16-Bit, and 32-Bit SPKs -/

/-- Exact 8-bit SWAR SPK matcher (8 packed SPKs in one 64-bit `UInt64`), matching Java 25. -/
def swarMatch8 (spk8 : UInt64) (dense8 : UInt8) : UInt64 :=
  let notD : UInt64 := (~~~dense8).toUInt64 * 0x0101010101010101
  let diff := spk8 &&& notD
  let nonZero := ((diff &&& 0x7F7F7F7F7F7F7F7F) + 0x7F7F7F7F7F7F7F7F) ||| diff
  (~~~nonZero) &&& 0x8080808080808080

/-- Exact 16-bit SWAR SPK matcher (4 packed SPKs in one 64-bit `UInt64`), matching Java 25. -/
def swarMatch16 (spk4 : UInt64) (dense16 : UInt16) : UInt64 :=
  let notD : UInt64 := (~~~dense16).toUInt64 * 0x0001000100010001
  let diff := spk4 &&& notD
  let nonZero := ((diff &&& 0x7FFF7FFF7FFF7FFF) + 0x7FFF7FFF7FFF7FFF) ||| diff
  (~~~nonZero) &&& 0x8000800080008000

/-- Exact 32-bit SWAR SPK matcher (2 packed 31-bit SPKs in one 64-bit `UInt64`), matching Java 25. -/
def swarMatch32 (spk2 : UInt64) (dense32 : UInt32) : UInt64 :=
  let notD : UInt64 := (~~~dense32 &&& 0x7FFFFFFF).toUInt64 * 0x0000000100000001
  let diff := spk2 &&& notD
  (~~~(diff + 0x7FFFFFFF7FFFFFFF)) &&& 0x8000000080000000

/-- Master theorem proving any `n`-lane SWAR word (`W * n = 64`) sets each lane's MSB iff
    `(spk_lane & notDense) == 0`! -/
private theorem swar_master_lane_msb (W n : Nat) (hW : 1 ≤ W) (h64 : W * n = 64)
    (spk : UInt64) (notDense : Nat) (hnd : notDense < 2 ^ W) (lane : Nat) (hlane : lane < n) :
    let loMask := packLanes W (fun _ => 2 ^ (W - 1) - 1) n
    let notD := notDense * packLanes W (fun _ => 1) n
    let diff := spk.toNat &&& notD
    let nonZero := ((diff &&& loMask) + loMask) ||| diff
    Nat.testBit nonZero (W * lane + (W - 1)) =
      decide ((getLane W spk.toNat lane &&& notDense) ≠ 0) := by
  intro loMask notD diff nonZero
  have hpowW : 2 ^ W = 2 ^ (W - 1) * 2 := by
    have : W = (W - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.pow_succ]
  have hnotD_pack : notD = packLanes W (fun _ => notDense) n :=
    mul_broadcast_eq_packLanes W notDense n
  have hdiff_lt : diff < 2 ^ (W * n) := by
    have hsp : spk.toNat < 2 ^ (W * n) := by rw [h64]; exact UInt64.toNat_lt spk
    exact Nat.lt_of_le_of_lt (Nat.and_le_left) hsp
  have hdiff_and_lt : diff &&& loMask < 2 ^ (W * n) :=
    Nat.lt_of_le_of_lt Nat.and_le_left hdiff_lt
  have hdiff_and_lane : ∀ i < n, getLane W (diff &&& loMask) i =
      getLane W diff i &&& (2 ^ (W - 1) - 1) := by
    intro i hi
    rw [getLane_and, getLane_packLanes W (fun _ => 2 ^ (W - 1) - 1) n i
          (fun _ _ => by omega) hi]
  have hdiff_and_pack : diff &&& loMask =
      packLanes W (fun i => getLane W diff i &&& (2 ^ (W - 1) - 1)) n := by
    have h1 := packLanes_getLane W (diff &&& loMask) n hdiff_and_lt
    rw [← h1]
    have hcongr : ∀ m ≤ n, packLanes W (getLane W (diff &&& loMask)) m =
        packLanes W (fun i => getLane W diff i &&& (2 ^ (W - 1) - 1)) m := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m' ihm =>
        simp only [packLanes, ihm (by omega), hdiff_and_lane m' (by omega)]
    exact hcongr n (Nat.le_refl n)
  have hsum_pack : (diff &&& loMask) + loMask =
      packLanes W (fun i => (getLane W diff i &&& (2 ^ (W - 1) - 1)) + (2 ^ (W - 1) - 1)) n := by
    rw [hdiff_and_pack]
    exact packLanes_add W _ _ n
  have hsum_lt : ∀ i < n, (getLane W diff i &&& (2 ^ (W - 1) - 1)) + (2 ^ (W - 1) - 1) < 2 ^ W := by
    intro i _
    have hle : getLane W diff i &&& (2 ^ (W - 1) - 1) ≤ 2 ^ (W - 1) - 1 := Nat.and_le_right
    have := Nat.two_pow_pos (W - 1)
    omega
  have hdiff_lane : getLane W diff lane = getLane W spk.toNat lane &&& notDense := by
    rw [getLane_and, hnotD_pack, getLane_packLanes W (fun _ => notDense) n lane (fun _ _ => hnd) hlane]
  have hlane_nz :
      getLane W nonZero lane =
        ((getLane W diff lane &&& (2 ^ (W - 1) - 1)) + (2 ^ (W - 1) - 1)) ||| getLane W diff lane := by
    show getLane W (((diff &&& loMask) + loMask) ||| diff) lane = _
    rw [getLane_or, hsum_pack, getLane_packLanes W _ n lane hsum_lt hlane]
  rw [← testBit_getLane W nonZero lane (W - 1) (by omega), hlane_nz, hdiff_lane]
  exact swar_zero_lane_correct W (getLane W spk.toNat lane &&& notDense) hW
    (Nat.lt_of_le_of_lt Nat.and_le_right hnd)

/-- Helper: `spkMatches` equivalence with `(lane &&& notDense) == 0` for `W`-bit values. -/
private theorem spkMatches_iff_and_not_zero (W spk dense : Nat)
    (hspk : spk < 2 ^ W) (hdense : dense < 2 ^ W) :
    spkMatches spk dense = decide ((spk &&& (2 ^ W - 1 - dense)) = 0) := by
  have hcomp : ∀ j < W, Nat.testBit (2 ^ W - 1 - dense) j = !Nat.testBit dense j := by
    intro j hj
    have heq : BitVec.ofNat W (2 ^ W - 1 - dense) = ~~~(BitVec.ofNat W dense) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_not,
                 Nat.mod_eq_of_lt hdense, Nat.mod_eq_of_lt (by omega : 2 ^ W - 1 - dense < 2 ^ W)]
    have hbv := congrArg (fun bv => bv.getLsbD j) heq
    simp only [BitVec.getLsbD_ofNat, BitVec.getLsbD_not, hj, decide_true, Bool.true_and] at hbv
    exact hbv
  cases h : spkMatches spk dense
  · symm; apply decide_eq_false
    intro hz
    have hm : spkMatches spk dense = true := by
      rw [spkMatches_iff_testBit]
      intro j hsj
      have hj : j < W := by
        by_cases hlt : j < W
        · exact hlt
        · exfalso
          have hpow : 2 ^ W ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
          have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hspk hpow)
          rw [this] at hsj; contradiction
      have h0 : Nat.testBit (spk &&& (2 ^ W - 1 - dense)) j = false := by rw [hz]; simp
      rw [Nat.testBit_and, hsj, Bool.true_and, hcomp j hj, Bool.not_eq_false'] at h0
      exact h0
    rw [hm] at h; contradiction
  · rw [spkMatches_iff_testBit] at h
    symm; apply decide_eq_true
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit, Nat.testBit_and]
    by_cases hj : j < W
    · cases hs : Nat.testBit spk j
      · simp
      · rw [hcomp j hj, h j hs]; simp
    · have hpow : 2 ^ W ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hspk hpow)
      rw [this]; simp

/-- Helper: bit `b` (`< 64`) of `(~~~x &&& mask)` on `UInt64`. -/
private theorem testBit_uint64_not_and (x mask : UInt64) (b : Nat) (hb : b < 64) :
    Nat.testBit (~~~x &&& mask).toNat b = (!Nat.testBit x.toNat b && Nat.testBit mask.toNat b) := by
  have h1 : (~~~x &&& mask).toBitVec.getLsbD b =
            (!x.toBitVec.getLsbD b && mask.toBitVec.getLsbD b) := by
    simp [UInt64.toBitVec_and, UInt64.toBitVec_not, hb]
  have htb : ∀ u : UInt64, u.toBitVec.getLsbD b = Nat.testBit u.toNat b := fun u =>
    (BitVec.testBit_toNat (x := u.toBitVec) (i := b)).symm
  rw [← htb (~~~x &&& mask), ← htb x, ← htb mask]
  exact h1

/--
  **8-Bit SWAR Correctness Theorem**:
  For ALL 64-bit packed `spk8`, ALL 8-bit `dense8`, and ALL `lane < 8`:
  bit `8 * lane + 7` of `swarMatch8 spk8 dense8` is `true` **IFF**
  `spkMatches (getLane 8 spk8.toNat lane) dense8.toNat = true`!
-/
theorem swarMatch8_correct (spk8 : UInt64) (dense8 : UInt8) (lane : Nat) (hlane : lane < 8) :
    Nat.testBit (swarMatch8 spk8 dense8).toNat (8 * lane + 7) =
      spkMatches (getLane 8 spk8.toNat lane) dense8.toNat := by
  have hmsb := swar_master_lane_msb 8 8 (by decide) (by decide) spk8 (~~~dense8).toNat (UInt8.toNat_lt _) lane hlane
  have hloMask : packLanes 8 (fun _ => 2 ^ (8 - 1) - 1) 8 = 0x7F7F7F7F7F7F7F7F := by decide
  have honeMask : packLanes 8 (fun _ => 1) 8 = 0x0101010101010101 := by decide
  have hnd_lt : (~~~dense8).toNat * 0x0101010101010101 < 2 ^ 64 := by
    have := UInt8.toNat_lt (~~~dense8); omega
  have hnotD_eq : ((~~~dense8).toUInt64 * (0x0101010101010101 : UInt64)).toNat =
                  (~~~dense8).toNat * 0x0101010101010101 := by
    rw [UInt64.toNat_mul, UInt8.toNat_toUInt64]
    have h01 : (0x0101010101010101 : UInt64).toNat = 0x0101010101010101 := by decide
    rw [h01, Nat.mod_eq_of_lt hnd_lt]
  have hsum_lt : ((spk8.toNat &&& ((~~~dense8).toNat * 0x0101010101010101)) &&& 0x7F7F7F7F7F7F7F7F) +
                 0x7F7F7F7F7F7F7F7F < 2 ^ 64 := by
    have : (spk8.toNat &&& ((~~~dense8).toNat * 0x0101010101010101)) &&& 0x7F7F7F7F7F7F7F7F ≤
           0x7F7F7F7F7F7F7F7F := Nat.and_le_right
    omega
  have hmask_bit : Nat.testBit (0x8080808080808080 : UInt64).toNat (8 * lane + 7) = true := by
    have : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 ∨ lane = 4 ∨ lane = 5 ∨ lane = 6 ∨ lane = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold swarMatch8
  rw [testBit_uint64_not_and _ _ (8 * lane + 7) (by omega), hmask_bit, Bool.and_true]
  simp only [UInt64.toNat_or, UInt64.toNat_add, UInt64.toNat_and, hnotD_eq]
  have h7f : (0x7F7F7F7F7F7F7F7F : UInt64).toNat = 0x7F7F7F7F7F7F7F7F := by decide
  rw [h7f, Nat.mod_eq_of_lt hsum_lt]
  simp only [hloMask, honeMask] at hmsb
  rw [hmsb]
  have hcomp : (~~~dense8).toNat = 2 ^ 8 - 1 - dense8.toNat := by
    have h1 : (~~~dense8.toBitVec).toNat = 2 ^ 8 - 1 - dense8.toBitVec.toNat := BitVec.toNat_not
    exact h1
  rw [hcomp, spkMatches_iff_and_not_zero 8 (getLane 8 spk8.toNat lane) dense8.toNat
        (getLane_lt 8 _ lane) (UInt8.toNat_lt dense8)]
  by_cases hz : (getLane 8 spk8.toNat lane &&& (2 ^ 8 - 1 - dense8.toNat)) = 0 <;> simp [hz]

/--
  **16-Bit SWAR Correctness Theorem**:
  For ALL 64-bit packed `spk4`, ALL 16-bit `dense16`, and ALL `lane < 4`:
  bit `16 * lane + 15` of `swarMatch16 spk4 dense16` is `true` **IFF**
  `spkMatches (getLane 16 spk4.toNat lane) dense16.toNat = true`!
-/
theorem swarMatch16_correct (spk4 : UInt64) (dense16 : UInt16) (lane : Nat) (hlane : lane < 4) :
    Nat.testBit (swarMatch16 spk4 dense16).toNat (16 * lane + 15) =
      spkMatches (getLane 16 spk4.toNat lane) dense16.toNat := by
  have hmsb := swar_master_lane_msb 16 4 (by decide) (by decide) spk4 (~~~dense16).toNat (UInt16.toNat_lt _) lane hlane
  have hloMask : packLanes 16 (fun _ => 2 ^ (16 - 1) - 1) 4 = 0x7FFF7FFF7FFF7FFF := by decide
  have honeMask : packLanes 16 (fun _ => 1) 4 = 0x0001000100010001 := by decide
  have hnd_lt : (~~~dense16).toNat * 0x0001000100010001 < 2 ^ 64 := by
    have := UInt16.toNat_lt (~~~dense16); omega
  have hnotD_eq : ((~~~dense16).toUInt64 * (0x0001000100010001 : UInt64)).toNat =
                  (~~~dense16).toNat * 0x0001000100010001 := by
    rw [UInt64.toNat_mul, UInt16.toNat_toUInt64]
    have h01 : (0x0001000100010001 : UInt64).toNat = 0x0001000100010001 := by decide
    rw [h01, Nat.mod_eq_of_lt hnd_lt]
  have hsum_lt : ((spk4.toNat &&& ((~~~dense16).toNat * 0x0001000100010001)) &&& 0x7FFF7FFF7FFF7FFF) +
                 0x7FFF7FFF7FFF7FFF < 2 ^ 64 := by
    have : (spk4.toNat &&& ((~~~dense16).toNat * 0x0001000100010001)) &&& 0x7FFF7FFF7FFF7FFF ≤
           0x7FFF7FFF7FFF7FFF := Nat.and_le_right
    omega
  have hmask_bit : Nat.testBit (0x8000800080008000 : UInt64).toNat (16 * lane + 15) = true := by
    have : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  unfold swarMatch16
  rw [testBit_uint64_not_and _ _ (16 * lane + 15) (by omega), hmask_bit, Bool.and_true]
  simp only [UInt64.toNat_or, UInt64.toNat_add, UInt64.toNat_and, hnotD_eq]
  have h7f : (0x7FFF7FFF7FFF7FFF : UInt64).toNat = 0x7FFF7FFF7FFF7FFF := by decide
  rw [h7f, Nat.mod_eq_of_lt hsum_lt]
  simp only [hloMask, honeMask] at hmsb
  rw [hmsb]
  have hcomp : (~~~dense16).toNat = 2 ^ 16 - 1 - dense16.toNat := by
    have h1 : (~~~dense16.toBitVec).toNat = 2 ^ 16 - 1 - dense16.toBitVec.toNat := BitVec.toNat_not
    exact h1
  rw [hcomp, spkMatches_iff_and_not_zero 16 (getLane 16 spk4.toNat lane) dense16.toNat
        (getLane_lt 16 _ lane) (UInt16.toNat_lt dense16)]
  by_cases hz : (getLane 16 spk4.toNat lane &&& (2 ^ 16 - 1 - dense16.toNat)) = 0 <;> simp [hz]

/--
  **32-Bit SWAR Correctness Theorem (2-Instruction Fast Path)**:
  Because `HotNode.discBits_le_31` proves every 32-bit SPK has bit 31 = `0`,
  `swarMatch32` checks 2 packed 31-bit SPKs with a single addition and no cross-lane carry!
-/
theorem swarMatch32_correct (spk2 : UInt64) (dense32 : UInt32) (lane : Nat) (hlane : lane < 2)
    (h31 : ∀ i < 2, getLane 32 spk2.toNat i < 2 ^ 31) :
    Nat.testBit (swarMatch32 spk2 dense32).toNat (32 * lane + 31) =
      spkMatches (getLane 32 spk2.toNat lane) dense32.toNat := by
  have hmask_bit : Nat.testBit (0x8000000080000000 : UInt64).toNat (32 * lane + 31) = true := by
    have : lane = 0 ∨ lane = 1 := by omega
    rcases this with rfl | rfl <;> decide
  unfold swarMatch32
  rw [testBit_uint64_not_and _ _ (32 * lane + 31) (by omega), hmask_bit, Bool.and_true]
  let nd := (~~~dense32 &&& (0x7FFFFFFF : UInt32)).toNat
  have hnd_lt31 : nd < 2 ^ 31 := by
    show (~~~dense32 &&& (0x7FFFFFFF : UInt32)).toNat < 2 ^ 31
    rw [UInt32.toNat_and]
    have : (0x7FFFFFFF : UInt32).toNat = 2 ^ 31 - 1 := by decide
    rw [this]
    have := Nat.and_le_right (n := (~~~dense32).toNat) (m := 2 ^ 31 - 1)
    omega
  have hnd_mul_lt : nd * 0x0000000100000001 < 2 ^ 64 := by omega
  have hnotD_eq : ((~~~dense32 &&& 0x7FFFFFFF).toUInt64 * (0x0000000100000001 : UInt64)).toNat =
                  nd * 0x0000000100000001 := by
    rw [UInt64.toNat_mul, UInt32.toNat_toUInt64]
    have h01 : (0x0000000100000001 : UInt64).toNat = 0x0000000100000001 := by decide
    rw [h01, Nat.mod_eq_of_lt hnd_mul_lt]
  have hloMask : packLanes 32 (fun _ => 2 ^ 31 - 1) 2 = 0x7FFFFFFF7FFFFFFF := by decide
  have honeMask : packLanes 32 (fun _ => 1) 2 = 0x0000000100000001 := by decide
  let diff := spk2.toNat &&& (nd * 0x0000000100000001)
  have hdiff_lt64 : diff < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left (UInt64.toNat_lt spk2)
  have hdiff_lane : ∀ i < 2, getLane 32 diff i = getLane 32 spk2.toNat i &&& nd := by
    intro i hi
    show getLane 32 (spk2.toNat &&& (nd * 0x0000000100000001)) i = _
    rw [getLane_and, ← honeMask, mul_broadcast_eq_packLanes 32 nd 2,
        getLane_packLanes 32 (fun _ => nd) 2 i (fun _ _ => by omega) hi]
  have hdiff_lane_lt31 : ∀ i < 2, getLane 32 diff i < 2 ^ 31 := by
    intro i hi
    rw [hdiff_lane i hi]
    exact Nat.lt_of_le_of_lt Nat.and_le_right hnd_lt31
  have hdiff_pack : diff = packLanes 32 (fun i => getLane 32 diff i) 2 :=
    (packLanes_getLane 32 diff 2 (by simpa using hdiff_lt64)).symm
  have hsum_pack : diff + 0x7FFFFFFF7FFFFFFF =
      packLanes 32 (fun i => getLane 32 diff i + (2 ^ 31 - 1)) 2 := by
    conv => lhs; rw [hdiff_pack, ← hloMask]
    exact packLanes_add 32 (fun i => getLane 32 diff i) (fun _ => 2 ^ 31 - 1) 2
  have hsum_lt64 : diff + 0x7FFFFFFF7FFFFFFF < 2 ^ 64 := by
    rw [hsum_pack]
    exact packLanes_lt 32 _ 2 (fun i hi => by have := hdiff_lane_lt31 i hi; omega)
  rw [UInt64.toNat_add, UInt64.toNat_and, hnotD_eq]
  have h7f : (0x7FFFFFFF7FFFFFFF : UInt64).toNat = 0x7FFFFFFF7FFFFFFF := by decide
  rw [h7f, Nat.mod_eq_of_lt hsum_lt64]
  rw [← testBit_getLane 32 (diff + 0x7FFFFFFF7FFFFFFF) lane 31 (by decide), hsum_pack,
      getLane_packLanes 32 _ 2 lane (fun i hi => by have := hdiff_lane_lt31 i hi; omega) hlane]
  rw [swar_zero_lane_msb0_correct 32 (getLane 32 diff lane) (by decide) (hdiff_lane_lt31 lane hlane)]
  rw [hdiff_lane lane hlane]
  -- Since `getLane 32 spk2.toNat lane < 2^31`, bit 31 of `~~~dense32` does not matter
  have hnd_eq : getLane 32 spk2.toNat lane &&& nd =
                getLane 32 spk2.toNat lane &&& (2 ^ 32 - 1 - dense32.toNat) := by
    have hcomp32 : (~~~dense32).toNat = 2 ^ 32 - 1 - dense32.toNat := by
      have h1 : (~~~dense32.toBitVec).toNat = 2 ^ 32 - 1 - dense32.toBitVec.toNat := BitVec.toNat_not
      exact h1
    have hnd_val : nd = (2 ^ 32 - 1 - dense32.toNat) &&& (2 ^ 31 - 1) := by
      show (~~~dense32 &&& (0x7FFFFFFF : UInt32)).toNat = _
      rw [UInt32.toNat_and, hcomp32]; rfl
    rw [hnd_val]
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_and]
    by_cases hj : j < 31
    · have h1 : Nat.testBit (2 ^ 31 - 1) j = true := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj
      rw [h1, Bool.and_true]
    · have h0 : Nat.testBit (getLane 32 spk2.toNat lane) j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (h31 lane hlane) (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0, Bool.false_and, Bool.false_and]
  rw [hnd_eq, spkMatches_iff_and_not_zero 32 (getLane 32 spk2.toNat lane) dense32.toNat
        (Nat.lt_trans (h31 lane hlane) (by decide)) (UInt32.toNat_lt dense32)]
  by_cases hz : (getLane 32 spk2.toNat lane &&& (2 ^ 32 - 1 - dense32.toNat)) = 0 <;> simp [hz]

/-! ### Part 3: `Long.compress` Movemask Equivalence (`pext` with MSB Mask) -/

/-- Proves that `pext word (packLanes W (fun _ => 2^(W-1)) n) (W * n)` extracts bit `(W * lane + W - 1)`
    of `word` directly into bit `lane` of the result — certifying Java's
    `Long.compress(matchBits, 0x8080_8080_8080_8080L)` (`_mm_movemask_epi8` in 1 instruction!). -/
private theorem testBit_msbMask (W n j : Nat) (hW : 1 ≤ W) :
    Nat.testBit (packLanes W (fun _ => 2 ^ (W - 1)) n) j =
      decide (j < W * n ∧ j % W = W - 1) := by
  by_cases hj : j < W * n
  · have hlane : j / W < n := Nat.div_lt_of_lt_mul hj
    have hmod : j % W < W := Nat.mod_lt j (by omega)
    have hjeq : W * (j / W) + j % W = j := Nat.div_add_mod j W
    rw [← hjeq, ← testBit_getLane W _ (j / W) (j % W) hmod,
        getLane_packLanes W (fun _ => 2 ^ (W - 1)) n (j / W)
          (fun _ _ => Nat.pow_lt_pow_right (by omega) (by omega)) hlane,
        Nat.testBit_two_pow, hjeq]
    by_cases heq : j % W = W - 1
    · simp [hj, heq]
    · simp [hj, heq]; omega
  · have hlt : packLanes W (fun _ => 2 ^ (W - 1)) n < 2 ^ j :=
      Nat.lt_of_lt_of_le
        (packLanes_lt W (fun _ => 2 ^ (W - 1)) n
          (fun _ _ => Nat.pow_lt_pow_right (by omega) (by omega)))
        (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt]
    simp [hj]

theorem pext_movemask_correct (W n : Nat) (hW : 1 ≤ W) (word : Nat) :
    pext word (packLanes W (fun _ => 2 ^ (W - 1)) n) (W * n) =
      packLanes 1 (fun i => if Nat.testBit word (W * i + (W - 1)) then 1 else 0) n ∧
    pextPopcount (packLanes W (fun _ => 2 ^ (W - 1)) n) (W * n) = n := by
  let msbMask := packLanes W (fun _ => 2 ^ (W - 1)) n
  have hstep : ∀ k < n, ∀ r ≤ W - 1,
      pext word msbMask (W * k + r) = pext word msbMask (W * k) ∧
      pextPopcount msbMask (W * k + r) = pextPopcount msbMask (W * k) := by
    intro k hk r hr
    induction r with
    | zero => simp
    | succ r' ihr =>
      obtain ⟨h1, h2⟩ := ihr (by omega)
      have hmod : (W * k + r') % W = r' := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hne : (W * k + r') % W ≠ W - 1 := by omega
      have hbit : Nat.testBit msbMask (W * k + r') = false := by
        show Nat.testBit (packLanes W (fun _ => 2 ^ (W - 1)) n) (W * k + r') = false
        rw [testBit_msbMask W n (W * k + r') hW, hmod]
        simp [show r' ≠ W - 1 by omega]
      have hadd : W * k + (r' + 1) = (W * k + r') + 1 := by omega
      rw [hadd]
      simp only [pext, pextPopcount, hbit, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ⟨h1, h2⟩
  suffices h : ∀ k ≤ n,
      pext word msbMask (W * k) =
        packLanes 1 (fun i => if Nat.testBit word (W * i + (W - 1)) then 1 else 0) k ∧
      pextPopcount msbMask (W * k) = k by
    exact h n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => simp [pext, pextPopcount, packLanes]
  | succ k' ihk =>
    obtain ⟨hp1, hp2⟩ := ihk (by omega)
    obtain ⟨hs1, hs2⟩ := hstep k' (by omega) (W - 1) (Nat.le_refl _)
    have hmul : W * (k' + 1) = (W * k' + (W - 1)) + 1 := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hlt : W * k' + (W - 1) < W * n := by
      have hle : W * (k' + 1) ≤ W * n := Nat.mul_le_mul_left W hk
      omega
    have hmod : (W * k' + (W - 1)) % W = W - 1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hbit : Nat.testBit msbMask (W * k' + (W - 1)) = true := by
      show Nat.testBit (packLanes W (fun _ => 2 ^ (W - 1)) n) (W * k' + (W - 1)) = true
      rw [testBit_msbMask W n (W * k' + (W - 1)) hW]
      simp [hlt, hmod]
    rw [hmul]
    simp only [pext, pextPopcount, hbit, ↓reduceIte, hs1, hs2, hp1, hp2, packLanes,
               Nat.shiftLeft_eq, Nat.one_mul]
    constructor
    · cases Nat.testBit word (W * k' + (W - 1)) <;> simp [Nat.add_comm]
    · omega

/-- Corollary: `Long.compress(swarMatch8 spk8 dense8, 0x8080_8080_8080_8080L)` computes the
    EXACT 8-bit `matchMask` (`bit lane = spkMatches spk_lane dense8`) in ONE instruction! -/
theorem movemask8_swarMatch8 (spk8 : UInt64) (dense8 : UInt8) (lane : Nat) (hlane : lane < 8) :
    Nat.testBit (pext (swarMatch8 spk8 dense8).toNat 0x8080808080808080 64) lane =
      spkMatches (getLane 8 spk8.toNat lane) dense8.toNat := by
  have hmask : packLanes 8 (fun _ => 2 ^ (8 - 1)) 8 = 0x8080808080808080 := by decide
  have h := (pext_movemask_correct 8 8 (by decide) (swarMatch8 spk8 dense8).toNat).1
  rw [hmask] at h
  rw [h]
  have htb := testBit_getLane 1
    (packLanes 1 (fun i => if Nat.testBit (swarMatch8 spk8 dense8).toNat (8 * i + 7) then 1 else 0) 8)
    lane 0 (by decide)
  simp only [Nat.one_mul, Nat.add_zero] at htb
  rw [← htb, getLane_packLanes 1 _ 8 lane (fun _ _ => by split <;> decide) hlane]
  rw [swarMatch8_correct spk8 dense8 lane hlane]
  cases spkMatches (getLane 8 spk8.toNat lane) dense8.toNat <;> decide

/-! ### Part 4: Byte-Gather `MultiMask` (Single `Long.compress` for Arbitrary ≤ 8 Distinct Bytes) -/

/--
  Gathers bytes at arbitrary strictly increasing offsets `offsets = [b_0 < b_1 < ... < b_{m-1}]`
  into a big-endian packed word (`offsets[0]` in the highest byte, `offsets[m-1]` in byte 0).
  When `m ≤ 8`, this fits in a single Java `long` and extracts ALL discriminative bits in
  ONE `Long.compress` instruction, even when byte offsets span > 8 bytes (e.g., long URLs)!
-/
def gatherBytes (k : ByteKey) : List Nat → Nat
  | [] => 0
  | b :: bs => ((byteAt k b).toNat <<< (8 * bs.length)) + gatherBytes k bs

theorem gatherBytes_lt_pow (k : ByteKey) (offsets : List Nat) :
    gatherBytes k offsets < 2 ^ (8 * offsets.length) := by
  induction offsets with
  | nil => simp [gatherBytes]
  | cons b bs ih =>
    simp only [gatherBytes, List.length_cons, Nat.shiftLeft_eq]
    have hbyte : (byteAt k b).toNat < 2 ^ 8 := UInt8.toNat_lt _
    have hpow : 2 ^ (8 * (bs.length + 1)) = 2 ^ 8 * 2 ^ (8 * bs.length) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow]
    have h1 : (byteAt k b).toNat + 1 ≤ 2 ^ 8 := hbyte
    have h2 : ((byteAt k b).toNat + 1) * 2 ^ (8 * bs.length) ≤ 2 ^ 8 * 2 ^ (8 * bs.length) :=
      Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega

/-- Bit `j` (`0 ≤ j < 8 * offsets.length`) of `gatherBytes k offsets` equals
    `bitAt k (8 * offsets[offsets.length - 1 - j / 8] + (7 - j % 8))`. -/
theorem testBit_gatherBytes (k : ByteKey) (offsets : List Nat) (j : Nat) (hj : j < 8 * offsets.length) :
    Nat.testBit (gatherBytes k offsets) j =
      bitAt k (8 * offsets[offsets.length - 1 - j / 8]'(by omega) + (7 - j % 8)) := by
  induction offsets generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    simp only [List.length_cons] at hj
    simp only [gatherBytes]
    rw [testBit_shiftLeft_add (gatherBytes_lt_pow k bs)]
    by_cases hlt : j < 8 * bs.length
    · simp only [hlt, ↓reduceIte, List.length_cons]
      rw [ih j hlt]
      have hidx : bs.length + 1 - 1 - j / 8 = (bs.length - 1 - j / 8) + 1 := by omega
      simp only [hidx, List.getElem_cons_succ]
    · simp only [hlt, ↓reduceIte, List.length_cons]
      have hidx : bs.length + 1 - 1 - j / 8 = 0 := by omega
      have hmod : j - 8 * bs.length = j % 8 := by omega
      simp only [hidx, List.getElem_cons_zero, hmod]
      unfold bitAt
      have hdiv : (8 * b + (7 - j % 8)) / 8 = b := by omega
      have hmod2 : 7 - (8 * b + (7 - j % 8)) % 8 = j % 8 := by omega
      rw [hdiv, hmod2]

/-- Builds the bitmask inside the gathered `8 * offsets.length`-bit word for discriminative bits `D`. -/
def buildGatherMask (D offsets : List Nat) : Nat :=
  match D with
  | [] => 0
  | p :: ps =>
    match bitIndexOf offsets (p / 8) with
    | some idx =>
      let bitInWord := 8 * (offsets.length - 1 - idx) + (7 - p % 8)
      (1 <<< bitInWord) ||| buildGatherMask ps offsets
    | none => buildGatherMask ps offsets

/-- Helper: strict monotonicity of `xs` lifts to strict monotonicity of indexing. -/
private theorem strictSorted_getElem_lt {xs : List Nat} (hs : StrictSorted xs)
    {a b : Nat} (ha : a < xs.length) (hb : b < xs.length) (hab : a < b) :
    xs[a] < xs[b] := by
  induction xs generalizing a b with
  | nil => simp at ha
  | cons x rest ih =>
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hb' : b' < rest.length := by simp at hb; omega
        exact strictSorted_head_lt_mem hs rest[b'] (List.getElem_mem hb')
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.getElem_cons_succ]
        exact ih (strictSorted_tail hs) (by simp at ha; omega) (by simp at hb; omega) (by omega)

private theorem testBit_buildGatherMask (D offsets : List Nat) (j : Nat)
    (hsortO : StrictSorted offsets) (hj : j < 8 * offsets.length)
    (hin : ∀ p ∈ D, p / 8 ∈ offsets) :
    let bytePos := offsets[offsets.length - 1 - j / 8]'(by omega)
    Nat.testBit (buildGatherMask D offsets) j = decide ((8 * bytePos + (7 - j % 8)) ∈ D) := by
  intro bytePos
  induction D with
  | nil => simp [buildGatherMask]
  | cons p ps ih =>
    have hp_mem : p / 8 ∈ offsets := hin p (by simp)
    obtain ⟨idx, hidx, hidx_lt, hidx_get⟩ := bitIndexOf_spec hp_mem
    have hps_in : ∀ q ∈ ps, q / 8 ∈ offsets := fun q hq => hin q (List.mem_cons_of_mem p hq)
    simp only [buildGatherMask, hidx, Nat.testBit_or, List.mem_cons]
    rw [ih hps_in]
    have hbitInWord : 8 * (offsets.length - 1 - idx) + (7 - p % 8) < 8 * offsets.length := by omega
    have hshift : Nat.testBit (1 <<< (8 * (offsets.length - 1 - idx) + (7 - p % 8))) j =
                  decide (j = 8 * (offsets.length - 1 - idx) + (7 - p % 8)) := by
      rw [Nat.testBit_shiftLeft]
      by_cases hge : j ≥ 8 * (offsets.length - 1 - idx) + (7 - p % 8)
      · rw [decide_eq_true hge, Bool.true_and]
        by_cases heq : j = 8 * (offsets.length - 1 - idx) + (7 - p % 8)
        · subst heq; simp
        · rw [decide_eq_false heq]
          have hne0 : j - (8 * (offsets.length - 1 - idx) + (7 - p % 8)) ≠ 0 := by omega
          cases hsub : j - (8 * (offsets.length - 1 - idx) + (7 - p % 8)) with
          | zero => exact absurd hsub hne0
          | succ m => simp [Nat.testBit_succ]
      · have hne : j ≠ 8 * (offsets.length - 1 - idx) + (7 - p % 8) := by omega
        simp [hge, hne]
    rw [hshift]
    have hoff_idx : offsets[idx] = p / 8 := by
      rw [List.getElem?_eq_getElem hidx_lt] at hidx_get
      exact Option.some.inj hidx_get
    have hoff_inj : ∀ a b (ha : a < offsets.length) (hb : b < offsets.length),
        offsets[a] = offsets[b] → a = b := by
      intro a b ha hb heq
      rcases Nat.lt_trichotomy a b with h1 | h2 | h3
      · exact absurd heq (Nat.ne_of_lt (strictSorted_getElem_lt hsortO ha hb h1))
      · exact h2
      · exact absurd heq.symm (Nat.ne_of_lt (strictSorted_getElem_lt hsortO hb ha h3))
    have hequiv : (j = 8 * (offsets.length - 1 - idx) + (7 - p % 8)) ↔
                  (8 * bytePos + (7 - j % 8) = p) := by
      constructor
      · intro hj_eq
        have hj_div : j / 8 = offsets.length - 1 - idx := by omega
        have hj_mod : j % 8 = 7 - p % 8 := by omega
        have hidx_eq : offsets.length - 1 - j / 8 = idx := by omega
        have hbp : bytePos = p / 8 := by
          show offsets[offsets.length - 1 - j / 8] = p / 8
          simp only [hidx_eq, hoff_idx]
        omega
      · intro hp_eq
        have hbp : bytePos = p / 8 := by omega
        have hidx_eq : offsets.length - 1 - j / 8 = idx :=
          hoff_inj _ _ (by omega) hidx_lt (hbp.trans hoff_idx.symm)
        omega
    by_cases heq : j = 8 * (offsets.length - 1 - idx) + (7 - p % 8)
    · have heq' := hequiv.mp heq
      rw [decide_eq_true heq, Bool.true_or, heq']; simp
    · have hne' : 8 * bytePos + (7 - j % 8) ≠ p := fun h => heq (hequiv.mpr h)
      rw [decide_eq_false heq, Bool.false_or]; simp [hne']

/-- Helper: congruence of `pext` and `pextPopcount` when two masks agree on `[0, n)`. -/
private theorem pext_congr_mask' (word m1 m2 : Nat) (n : Nat)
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

/--
  **Byte-Gather MultiMask PEXT Equivalence Theorem**:
  For ANY strictly increasing list of discriminative bits `D` and ANY strictly increasing list of
  byte offsets `offsets` covering `D` (e.g., `offsets.length ≤ 8` for a single 64-bit `long` gather):
  a SINGLE `pext (gatherBytes k offsets) (buildGatherMask D offsets) (8 * offsets.length)`
  (`Long.compress`) computes the EXACT dense partial key `extractDense D k`!
-/
theorem pext_gatherBytes_eq_extractDense (k : ByteKey) (D offsets : List Nat)
    (hsortD : StrictSorted D) (hsortO : StrictSorted offsets)
    (hin : ∀ p ∈ D, p / 8 ∈ offsets) :
    pext (gatherBytes k offsets) (buildGatherMask D offsets) (8 * offsets.length) =
      extractDense D k := by
  -- Map each bit `j < 8 * offsets.length` (from MSB down to 0) to its key bit position
  let keyBit (j : Nat) (hj : j < 8 * offsets.length) : Nat :=
    8 * offsets[offsets.length - 1 - j / 8]'(by omega) + (7 - j % 8)
  have hkeyBit_anti : ∀ j1 j2 (h1 : j1 < 8 * offsets.length) (h2 : j2 < 8 * offsets.length),
      j1 < j2 → keyBit j2 h2 < keyBit j1 h1 := by
    intro j1 j2 h1 h2 hlt
    show 8 * offsets[offsets.length - 1 - j2 / 8] + (7 - j2 % 8) <
         8 * offsets[offsets.length - 1 - j1 / 8] + (7 - j1 % 8)
    by_cases hdiv : j1 / 8 = j2 / 8
    · simp only [hdiv]; omega
    · have hdiv_lt : offsets.length - 1 - j2 / 8 < offsets.length - 1 - j1 / 8 := by omega
      have hltO := strictSorted_getElem_lt hsortO (by omega) (by omega) hdiv_lt
      omega
  suffices h : ∀ w (hw : w ≤ 8 * offsets.length) (Ds : List Nat),
      StrictSorted Ds →
      (∀ p ∈ Ds, p / 8 ∈ offsets) →
      (∀ p ∈ Ds, ∃ j, ∃ (hj : j < w), keyBit j (by omega) = p) →
      pext (gatherBytes k offsets) (buildGatherMask Ds offsets) w = extractDense Ds k ∧
      pextPopcount (buildGatherMask Ds offsets) w = Ds.length by
    apply (h (8 * offsets.length) (Nat.le_refl _) D hsortD hin _).1
    intro p hp
    obtain ⟨idx, _, hidx_lt, hidx_get⟩ := bitIndexOf_spec (hin p hp)
    have hoff_idx : offsets[idx] = p / 8 := by
      rw [List.getElem?_eq_getElem hidx_lt] at hidx_get; exact Option.some.inj hidx_get
    refine ⟨8 * (offsets.length - 1 - idx) + (7 - p % 8), by omega, ?_⟩
    show 8 * offsets[offsets.length - 1 - (8 * (offsets.length - 1 - idx) + (7 - p % 8)) / 8] +
         (7 - (8 * (offsets.length - 1 - idx) + (7 - p % 8)) % 8) = p
    have hdiv : offsets.length - 1 - (8 * (offsets.length - 1 - idx) + (7 - p % 8)) / 8 = idx := by omega
    have hmod : 7 - (8 * (offsets.length - 1 - idx) + (7 - p % 8)) % 8 = p % 8 := by omega
    simp only [hdiv, hmod, hoff_idx]
    omega
  intro w
  induction w with
  | zero =>
    intro _ Ds _ _ hcov
    cases Ds with
    | nil => simp [pext, pextPopcount, extractDense]
    | cons p ps =>
      obtain ⟨j, hj, _⟩ := hcov p (by simp)
      omega
  | succ w' ih =>
    intro hw Ds hsortDs hinDs hcov
    have hw' : w' < 8 * offsets.length := by omega
    have hmask := testBit_buildGatherMask Ds offsets w' hsortO hw' hinDs
    cases Ds with
    | nil =>
      have h0 : Nat.testBit (buildGatherMask [] offsets) w' = false := by simp [buildGatherMask]
      simp only [pext, pextPopcount, h0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih (by omega) [] trivial (fun _ h => by contradiction) (fun _ h => by contradiction)
    | cons p ps =>
      have htail_gt : ∀ q ∈ ps, p < q := strictSorted_head_lt_mem hsortDs
      by_cases hhit : p = keyBit w' hw'
      · have hmem : keyBit w' hw' ∈ (p :: ps) := by simp [hhit]
        have hbitTrue : Nat.testBit (buildGatherMask (p :: ps) offsets) w' = true := by
          rw [hmask]; exact decide_eq_true hmem
        have hps_in : ∀ q ∈ ps, q / 8 ∈ offsets := fun q hq => hinDs q (List.mem_cons_of_mem p hq)
        have hps_cov : ∀ q ∈ ps, ∃ j, ∃ (hj : j < w'), keyBit j (by omega) = q := by
          intro q hq
          obtain ⟨j, hj, hkb⟩ := hcov q (List.mem_cons_of_mem p hq)
          have hqgt : keyBit w' hw' < q := by rw [← hhit]; exact htail_gt q hq
          have hj_ne : j ≠ w' := by intro heq; subst heq; omega
          exact ⟨j, by omega, hkb⟩
        have hmask_eq_lower : ∀ j < w',
            Nat.testBit (buildGatherMask (p :: ps) offsets) j =
            Nat.testBit (buildGatherMask ps offsets) j := by
          intro j hj
          rw [testBit_buildGatherMask (p :: ps) offsets j hsortO (by omega) hinDs]
          rw [testBit_buildGatherMask ps offsets j hsortO (by omega) hps_in]
          have hgt : p < keyBit j (by omega) := by rw [hhit]; exact hkeyBit_anti j w' (by omega) hw' hj
          have hne : keyBit j (by omega) ≠ p := by omega
          show decide (keyBit j (by omega) ∈ p :: ps) = decide (keyBit j (by omega) ∈ ps)
          simp [hne]
        obtain ⟨hcg_val, hcg_cnt⟩ := pext_congr_mask' (gatherBytes k offsets)
          (buildGatherMask (p :: ps) offsets) (buildGatherMask ps offsets) w' hmask_eq_lower
        obtain ⟨hrec_val, hrec_cnt⟩ := ih (by omega) ps (strictSorted_tail hsortDs) hps_in hps_cov
        simp only [pext, pextPopcount, hbitTrue, ↓reduceIte, extractDense, List.length_cons]
        rw [hcg_val, hcg_cnt, hrec_val, hrec_cnt, testBit_gatherBytes k offsets w' hw']
        show (if bitAt k (keyBit w' hw') = true then 1 <<< ps.length else 0) + extractDense ps k =
             (if bitAt k p = true then 1 <<< ps.length else 0) + extractDense ps k ∧
             1 + ps.length = ps.length + 1
        rw [← hhit]
        exact ⟨rfl, by omega⟩
      · have hnotmem : ¬(keyBit w' hw' ∈ (p :: ps)) := by
          intro hm
          cases hm with
          | head => exact hhit rfl
          | tail _ hq =>
            obtain ⟨jp, hjp, hkbp⟩ := hcov p (by simp)
            have hjp_lt : jp < w' := by
              by_cases heq : jp = w'
              · subst heq; exact absurd hkbp.symm hhit
              · omega
            have hgt : keyBit w' hw' < p := by rw [← hkbp]; exact hkeyBit_anti jp w' (by omega) hw' hjp_lt
            have := htail_gt _ hq
            omega
        have hbitFalse : Nat.testBit (buildGatherMask (p :: ps) offsets) w' = false := by
          rw [hmask]; exact decide_eq_false hnotmem
        have hcov' : ∀ q ∈ (p :: ps), ∃ j, ∃ (hj : j < w'), keyBit j (by omega) = q := by
          intro q hq
          obtain ⟨j, hj, hkb⟩ := hcov q hq
          have hj_ne : j ≠ w' := by
            intro heq; subst heq; exact hnotmem (by rw [hkb]; exact hq)
          exact ⟨j, by omega, hkb⟩
        obtain ⟨hrec_val, hrec_cnt⟩ := ih (by omega) (p :: ps) hsortDs hinDs hcov'
        simp only [pext, pextPopcount, hbitFalse, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ⟨hrec_val, hrec_cnt⟩

end HOT


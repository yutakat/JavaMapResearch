/-
  BPlusTree.Key
  -------------
  Unsigned lexicographic byte-key ordering (`ByteKey := List UInt8`) and
  order-preserving signed 32-bit integer encoding (`v XOR 0x80000000` in big-endian
  bytes), matching `Codecs.intOrderPreserving()` and `Arrays.compareUnsigned` in Java.
-/

namespace BPlusTree

abbrev ByteKey := List UInt8

/-- Three-way unsigned lexicographic comparison on byte lists. -/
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
  | cons x xs ih => simp [lexCmp, UInt8.lt_irrefl, ih]

theorem lexCmp_eq_iff (a b : ByteKey) : lexCmp a b = .eq ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [lexCmp]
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
  | nil => cases b <;> rfl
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

theorem lexLe_of_lt {a b : ByteKey} (h : lexLt a b) : lexLe a b :=
  (lexLe_iff_lt_or_eq a b).mpr (Or.inl h)

theorem lexLt_asymm {a b : ByteKey} (h : lexLt a b) : ¬ lexLt b a := by
  intro h2
  have hgt : lexCmp a b = .gt := (lexCmp_gt_iff a b).mpr h2
  rw [lexLt] at h
  rw [h] at hgt
  cases hgt

theorem lexNot_lt_iff_le (a b : ByteKey) : ¬ lexLt a b ↔ lexLe b a := by
  simp [lexLe, lexCmp_gt_iff]

theorem lexNot_le_iff_lt (a b : ByteKey) : ¬ lexLe a b ↔ lexLt b a := by
  rw [lexLe, Classical.not_not, lexCmp_gt_iff]

theorem lexLt_trans {a b c : ByteKey} (hab : lexLt a b) (hbc : lexLt b c) : lexLt a c := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => simp [lexLt, lexCmp] at hab
    | cons _ _ =>
      cases c with
      | nil => simp [lexLt, lexCmp] at hbc
      | cons _ _ => simp [lexLt, lexCmp]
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
          · by_cases hzy : z < y
            · simp [hyz, hzy] at hbc
            · have hyzeq : y = z := UInt8.le_antisymm (UInt8.not_lt.mp hzy) (UInt8.not_lt.mp hyz)
              subst hyzeq
              simp [hxy]
        · by_cases hyx : y < x
          · simp [hxy, hyx] at hab
          · have hxyeq : x = y := UInt8.le_antisymm (UInt8.not_lt.mp hyx) (UInt8.not_lt.mp hxy)
            subst hxyeq
            simp [UInt8.lt_irrefl] at hab
            by_cases hxz : x < z
            · simp [hxz]
            · by_cases hzx : z < x
              · simp [hxz, hzx] at hbc
              · simp [hxz, hzx] at hbc ⊢
                exact ih hab hbc

theorem lexLt_of_lt_of_le {a b c : ByteKey} (hab : lexLt a b) (hbc : lexLe b c) : lexLt a c := by
  rcases (lexLe_iff_lt_or_eq b c).mp hbc with hlt | rfl
  · exact lexLt_trans hab hlt
  · exact hab

theorem lexLt_of_le_of_lt {a b c : ByteKey} (hab : lexLe a b) (hbc : lexLt b c) : lexLt a c := by
  rcases (lexLe_iff_lt_or_eq a b).mp hab with hlt | rfl
  · exact lexLt_trans hlt hbc
  · exact hbc

theorem lexLe_trans {a b c : ByteKey} (hab : lexLe a b) (hbc : lexLe b c) : lexLe a c := by
  rcases (lexLe_iff_lt_or_eq a b).mp hab with hlt | rfl
  · exact lexLe_of_lt (lexLt_of_lt_of_le hlt hbc)
  · exact hbc

theorem lexLt_ne {a b : ByteKey} (h : lexLt a b) : a ≠ b := by
  intro heq; subst heq; exact lexLt_irrefl a h

/-- Order-preserving 4-byte big-endian encoding of a signed 32-bit integer:
    flips the sign bit (`x ^^^ 0x80000000`) and emits 4 big-endian unsigned bytes. -/
def encodeInt32 (x : Int32) : ByteKey :=
  let u : UInt32 := x.toUInt32 ^^^ 0x80000000
  [ UInt8.ofNat ((u.toNat >>> 24) % 256),
    UInt8.ofNat ((u.toNat >>> 16) % 256),
    UInt8.ofNat ((u.toNat >>> 8) % 256),
    UInt8.ofNat (u.toNat % 256) ]

private theorem uint8_ofNat_lt_iff {a b : Nat} (ha : a < 256) (hb : b < 256) :
    UInt8.ofNat a < UInt8.ofNat b ↔ a < b := by
  constructor
  · intro h
    have hval : (UInt8.ofNat a).toNat < (UInt8.ofNat b).toNat := h
    simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hval
  · intro h
    change (UInt8.ofNat a).toNat < (UInt8.ofNat b).toNat
    simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h

/-- Big-endian 4-byte unsigned lexicographic order equals natural `<` on `UInt32`. -/
theorem be4_lexLt_iff (u v : UInt32) :
    lexLt
      [ UInt8.ofNat ((u.toNat >>> 24) % 256),
        UInt8.ofNat ((u.toNat >>> 16) % 256),
        UInt8.ofNat ((u.toNat >>> 8) % 256),
        UInt8.ofNat (u.toNat % 256) ]
      [ UInt8.ofNat ((v.toNat >>> 24) % 256),
        UInt8.ofNat ((v.toNat >>> 16) % 256),
        UInt8.ofNat ((v.toNat >>> 8) % 256),
        UInt8.ofNat (v.toNat % 256) ]
    ↔ u < v := by
  have hu : u.toNat < 2^32 := u.toBitVec.isLt
  have hv : v.toNat < 2^32 := v.toBitVec.isLt
  change lexCmp _ _ = .lt ↔ u.toNat < v.toNat
  simp only [lexCmp, uint8_ofNat_lt_iff (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
  have hu3 : u.toNat >>> 24 = u.toNat / 16777216 := by simp [Nat.shiftRight_eq_div_pow]
  have hv3 : v.toNat >>> 24 = v.toNat / 16777216 := by simp [Nat.shiftRight_eq_div_pow]
  have hu2 : u.toNat >>> 16 = u.toNat / 65536 := by simp [Nat.shiftRight_eq_div_pow]
  have hv2 : v.toNat >>> 16 = v.toNat / 65536 := by simp [Nat.shiftRight_eq_div_pow]
  have hu1 : u.toNat >>> 8 = u.toNat / 256 := by simp [Nat.shiftRight_eq_div_pow]
  have hv1 : v.toNat >>> 8 = v.toNat / 256 := by simp [Nat.shiftRight_eq_div_pow]
  rw [hu3, hv3, hu2, hv2, hu1, hv1]
  repeat' split
  all_goals simp_all <;> omega

private theorem testBit_add_two_pow_of_lt (m i : Nat) (hi : i < 31) :
    (m + 2^31).testBit i = m.testBit i := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hdiv : 2^31 = 2^i * 2^(31 - i) := by rw [← Nat.pow_add]; congr 1; omega
  rw [hdiv, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
  have heven : 2^(31 - i) % 2 = 0 := by
    cases hm : 31 - i with
    | zero => omega
    | succ k => simp [Nat.pow_succ]
  have hmod : (m / 2^i + 2^(31 - i)) % 2 = (m / 2^i) % 2 := by omega
  simp [hmod]

private theorem xor_signBit_toNat (x : BitVec 32) :
    (x ^^^ 0x80000000#32).toNat =
      if x.toNat < 2^31 then x.toNat + 2^31 else x.toNat - 2^31 := by
  have hx : x.toNat < 2^32 := x.isLt
  have hdef : (x ^^^ 0x80000000#32).toNat = x.toNat ^^^ 2^31 := by
    simp [BitVec.toNat_xor]
  rw [hdef]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hlt : x.toNat < 2^31
  · simp only [hlt, ↓reduceIte]
    by_cases hi : i = 31
    · subst hi
      have hzero : x.toNat.testBit 31 = false := Nat.testBit_lt_two_pow hlt
      have hone : (x.toNat + 2^31).testBit 31 = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : (x.toNat + 2^31) / 2^31 = 1 := by omega
        simp [this]
      have hbit31 : (2^31 : Nat).testBit 31 = true := by decide
      simp [hzero, hone, hbit31]
    · have h231 : (2^31 : Nat).testBit i = false := by
        rw [Nat.testBit_two_pow]; simp [Ne.symm hi]
      rw [h231, Bool.xor_false]
      by_cases hgt : 31 < i
      · have h1 : x.toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_trans hlt (Nat.pow_lt_pow_right (by omega) hgt))
        have h2 : (x.toNat + 2^31).testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have hpowle : 2^32 ≤ 2^i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [h1, h2]
      · exact (testBit_add_two_pow_of_lt x.toNat i (by omega)).symm
  · simp only [hlt, ↓reduceIte]
    have hsub : x.toNat - 2^31 < 2^31 := by omega
    by_cases hi : i = 31
    · subst hi
      have hone : x.toNat.testBit 31 = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : x.toNat / 2^31 = 1 := by omega
        simp [this]
      have hzero : (x.toNat - 2^31).testBit 31 = false := Nat.testBit_lt_two_pow hsub
      have hbit31 : (2^31 : Nat).testBit 31 = true := by decide
      simp [hone, hzero, hbit31]
    · have h231 : (2^31 : Nat).testBit i = false := by
        rw [Nat.testBit_two_pow]; simp [Ne.symm hi]
      rw [h231, Bool.xor_false]
      by_cases hgt : 31 < i
      · have h1 : x.toNat.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have hpowle : 2^32 ≤ 2^i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have h2 : (x.toNat - 2^31).testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_trans hsub (Nat.pow_lt_pow_right (by omega) hgt))
        rw [h1, h2]
      · have hadd : x.toNat = (x.toNat - 2^31) + 2^31 := by omega
        have htb := testBit_add_two_pow_of_lt (x.toNat - 2^31) i (by omega)
        rwa [← hadd] at htb

/-- Sign-bit-flipped `UInt32` order matches signed `Int32` order (standard axioms only). -/
theorem signFlip_lt_iff (a b : Int32) :
    (a.toUInt32 ^^^ 0x80000000) < (b.toUInt32 ^^^ 0x80000000) ↔ a < b := by
  have ha : a.toBitVec.toNat < 2^32 := a.toBitVec.isLt
  have hb : b.toBitVec.toNat < 2^32 := b.toBitVec.isLt
  have h1 : (a.toUInt32 ^^^ 0x80000000) < (b.toUInt32 ^^^ 0x80000000) ↔
      (a.toBitVec ^^^ 0x80000000#32).toNat < (b.toBitVec ^^^ 0x80000000#32).toNat := by
    simp [UInt32.lt_iff_toBitVec_lt, BitVec.lt_def]
  have h2 : a < b ↔ a.toBitVec.toInt < b.toBitVec.toInt := by
    simp [Int32.lt_iff_toBitVec_slt, BitVec.slt_iff_toInt_lt]
  rw [h1, h2, xor_signBit_toNat, xor_signBit_toNat, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  split <;> split <;> omega

/-- **Order-Preserving Int32 Codec Theorem**: `encodeInt32` strictly preserves signed
    32-bit integer order under unsigned byte-lexicographic comparison. -/
theorem encodeInt32_order_preserving (a b : Int32) :
    lexLt (encodeInt32 a) (encodeInt32 b) ↔ a < b := by
  unfold encodeInt32
  rw [be4_lexLt_iff, signFlip_lt_iff]

end BPlusTree

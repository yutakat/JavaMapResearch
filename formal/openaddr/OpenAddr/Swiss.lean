/-
  OpenAddr/Swiss.lean

  Machine-checked Lean 4 formal model of Google Abseil's SwissTable (`SwissHashMap`),
  verifying all bit-level SWAR operations, triangular probing bijectivity, and
  Abseil's tombstone-minimizing smart deletion invariant with zero `sorry`s and
  standard Lean 4 axioms only.

  Main theorems:
  1. `swiss_h2_disjoint_sentinels`: 7-bit H2 tags (`0..127`) never collide with `EMPTY (0x80)` or `DELETED (0xFE)`.
  2. `swiss_matchEmptyOrDeleted_spec`: 1-op SWAR `word &&& 0x8080_8080_8080_8080` detects `EMPTY | DELETED`.
  3. `swiss_matchEmpty_spec`: 3-op borrow-free SWAR `word &&& ~(word <<< 1) &&& 0x8080_8080_8080_8080`
     detects `EMPTY (0x80)` exactly across all 8 lanes for valid SwissTable control bytes.
  4. `triangular_step_recurrence` & `triangular_injective`: triangular probing `g_k = (g0 + k*(k+1)/2) % 2^e`
     matches the iterative `g = (g + step) & mask; step++` loop and visits all `2^e` groups bijectively.
  5. `swiss_empty_wf`, `swiss_lookup_eq_flatLookup`, `swiss_insert_preserves_wf`,
     `swiss_lookup_insert_self`, `swiss_lookup_insert_other`,
     `swiss_smartDelete_preserves_wf`, `swiss_lookup_delete_self`, `swiss_lookup_delete_other`.
-/

import OpenAddr.Table
import OpenAddr.Optimized

namespace OpenAddr

/-! ### 0. Helper on `flatLookup` -/

private theorem exists_getElem_of_flatLookup_eq_some [DecidableEq K] {t : Table K V} {k : K} {v : V}
    (hf : flatLookup t k = some v) :
    ∃ idx, ∃ hi : idx < t.length, t[idx] = .occupied k v := by
  induction t with
  | nil => simp [flatLookup] at hf
  | cons s rest ih =>
    cases s with
    | empty =>
      obtain ⟨idx, hi, hslot⟩ := ih hf
      exact ⟨idx + 1, Nat.succ_lt_succ hi, hslot⟩
    | tombstone =>
      obtain ⟨idx, hi, hslot⟩ := ih hf
      exact ⟨idx + 1, Nat.succ_lt_succ hi, hslot⟩
    | occupied k0 v0 =>
      simp only [flatLookup] at hf
      by_cases heq : k0 = k
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hf
        subst hf
        exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      · have hbe : (k0 == k) = false := beq_false_of_ne heq
        simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hf
        obtain ⟨idx, hi, hslot⟩ := ih hf
        exact ⟨idx + 1, Nat.succ_lt_succ hi, hslot⟩

/-! ### 1. Abseil SwissTable Control-Byte SWAR Proofs -/

def SWISS_CTRL_EMPTY : Nat := 0x80
def SWISS_CTRL_DELETED : Nat := 0xFE
def SWISS_MSB_MASK : Nat := 0x8080808080808080

/-- A byte `b < 256` is a valid SwissTable control byte iff it is a 7-bit H2 tag (`< 128`),
    `EMPTY (0x80)`, or `DELETED (0xFE)`. -/
def ValidSwissCtrlByte (b : Nat) : Prop :=
  b < 128 ∨ b = SWISS_CTRL_EMPTY ∨ b = SWISS_CTRL_DELETED

theorem swiss_h2_disjoint_sentinels {tag : Nat} (ht : tag < 128) :
    tag ≠ SWISS_CTRL_EMPTY ∧ tag ≠ SWISS_CTRL_DELETED := by
  unfold SWISS_CTRL_EMPTY SWISS_CTRL_DELETED
  omega

/-- 16-bit (`ShortVector.SPECIES_256`) control tags: 15-bit H2 (`0..32767`), `EMPTY = 0x8080` (`memset`-friendly), `DELETED = 0xFEFE`. -/
def SWISS16_CTRL_EMPTY : Nat := 0x8080
def SWISS16_CTRL_DELETED : Nat := 0xFEFE

def ValidSwiss16Ctrl (b : Nat) : Prop :=
  b < 32768 ∨ b = SWISS16_CTRL_EMPTY ∨ b = SWISS16_CTRL_DELETED

theorem swiss16_h2_disjoint_sentinels {tag : Nat} (ht : tag < 32768) :
    tag ≠ SWISS16_CTRL_EMPTY ∧ tag ≠ SWISS16_CTRL_DELETED := by
  unfold SWISS16_CTRL_EMPTY SWISS16_CTRL_DELETED
  omega

theorem swiss16_empty_or_deleted_iff_msb {b : Nat} (hb : ValidSwiss16Ctrl b) :
    32768 ≤ b ↔ b = SWISS16_CTRL_EMPTY ∨ b = SWISS16_CTRL_DELETED := by
  unfold ValidSwiss16Ctrl SWISS16_CTRL_EMPTY SWISS16_CTRL_DELETED at *
  omega

/-- Extracts lane `lane < 8` (unsigned byte `0..255`) from a 64-bit little-endian word. -/
def ctrlByte (w : Nat) (lane : Nat) : Nat :=
  (w >>> (8 * lane)) % 256

private theorem testBit_msbMask (lane : Nat) (hl : lane < 8) :
    Nat.testBit SWISS_MSB_MASK (8 * lane + 7) = true := by
  unfold SWISS_MSB_MASK
  have hcases : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 ∨
                lane = 4 ∨ lane = 5 ∨ lane = 6 ∨ lane = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem testBit_ctrlByte_7 (w lane : Nat) :
    Nat.testBit w (8 * lane + 7) = decide (128 ≤ ctrlByte w lane) := by
  unfold ctrlByte
  have h256 : (256 : Nat) = 2 ^ 8 := by decide
  have htb : Nat.testBit w (8 * lane + 7) = Nat.testBit ((w >>> (8 * lane)) % 2 ^ 8) 7 := by
    rw [Nat.testBit_mod_two_pow]
    have hlt : (7 : Nat) < 8 := by decide
    simp [hlt, Nat.testBit_shiftRight]
  rw [h256, htb]
  generalize hx : (w >>> (8 * lane)) % 2 ^ 8 = x
  have hxl : x < 256 := by rw [← hx]; exact Nat.mod_lt _ (by decide)
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h128 : (2 : Nat) ^ 7 = 128 := by decide
  rw [h128]
  by_cases h : 128 ≤ x
  · have hd : x / 128 = 1 := by omega
    simp [h, hd]
  · have hd : x / 128 = 0 := by omega
    simp [h, hd]

private theorem testBit_ctrlByte_6 (w lane : Nat) :
    Nat.testBit w (8 * lane + 6) = decide (64 ≤ ctrlByte w lane % 128) := by
  unfold ctrlByte
  have h256 : (256 : Nat) = 2 ^ 8 := by decide
  have htb : Nat.testBit w (8 * lane + 6) = Nat.testBit ((w >>> (8 * lane)) % 2 ^ 8) 6 := by
    rw [Nat.testBit_mod_two_pow]
    have hlt : (6 : Nat) < 8 := by decide
    simp [hlt, Nat.testBit_shiftRight]
  rw [h256, htb]
  generalize hx : (w >>> (8 * lane)) % 2 ^ 8 = x
  have hxl : x < 256 := by rw [← hx]; exact Nat.mod_lt _ (by decide)
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h64 : (2 : Nat) ^ 6 = 64 := by decide
  rw [h64]
  by_cases h : 64 ≤ x % 128
  · have hd : (x / 64) % 2 = 1 := by omega
    simp [h, hd]
  · have hd : (x / 64) % 2 = 0 := by omega
    simp [h, hd]

/-- **1-Instruction `matchEmptyOrDeleted` Theorem**:
    Bit `8*lane + 7` of `w &&& 0x8080_8080_8080_8080` is `1` iff lane `lane` is `EMPTY` or `DELETED`
    (equivalently, `ctrlByte w lane ≥ 128`). -/
theorem swiss_matchEmptyOrDeleted_spec (w lane : Nat) (hl : lane < 8)
    (hvalid : ValidSwissCtrlByte (ctrlByte w lane)) :
    Nat.testBit (w &&& SWISS_MSB_MASK) (8 * lane + 7) = true ↔
      (ctrlByte w lane = SWISS_CTRL_EMPTY ∨ ctrlByte w lane = SWISS_CTRL_DELETED) := by
  rw [Nat.testBit_and, testBit_msbMask lane hl, Bool.and_true, testBit_ctrlByte_7, decide_eq_true_eq]
  unfold ValidSwissCtrlByte SWISS_CTRL_EMPTY SWISS_CTRL_DELETED at *
  rcases hvalid with h | h | h <;> omega

/-- **3-Instruction Borrow-Free `matchEmpty` Theorem**:
    For any 64-bit word of valid SwissTable control bytes, bit `8*lane + 7` of
    `w &&& (SWISS_MSB_MASK ^^^ ((w <<< 1) &&& SWISS_MSB_MASK))` — i.e., in 64-bit arithmetic,
    `w & ~(w << 1) & 0x8080_8080_8080_8080L` — is `1` **if and only if** lane `lane` is `EMPTY (0x80)`.
    Zero carries between lanes! -/
theorem swiss_matchEmpty_spec (w lane : Nat) (hl : lane < 8)
    (hvalid : ValidSwissCtrlByte (ctrlByte w lane)) :
    Nat.testBit (w &&& (SWISS_MSB_MASK ^^^ ((w <<< 1) &&& SWISS_MSB_MASK))) (8 * lane + 7) = true ↔
      ctrlByte w lane = SWISS_CTRL_EMPTY := by
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, testBit_msbMask lane hl,
      Bool.and_true, Nat.testBit_shiftLeft]
  have hge : 1 ≤ 8 * lane + 7 := by omega
  have hsub : 8 * lane + 7 - 1 = 8 * lane + 6 := by omega
  rw [hsub]
  simp only [hge, decide_true, Bool.true_and, Bool.true_xor, Bool.and_eq_true, Bool.not_eq_true']
  rw [testBit_ctrlByte_7, testBit_ctrlByte_6, decide_eq_true_eq, decide_eq_false_iff_not]
  unfold ValidSwissCtrlByte SWISS_CTRL_EMPTY SWISS_CTRL_DELETED at *
  rcases hvalid with h | h | h <;> omega

/-! ### 2. Triangular Probing Bijection mod `2^e` -/

/-- `k`-th triangular number `T(k) = k * (k + 1) / 2`. -/
def tri (k : Nat) : Nat := k * (k + 1) / 2

theorem tri_succ (k : Nat) : tri (k + 1) = tri k + (k + 1) := by
  unfold tri
  have heven : 2 ∣ k * (k + 1) := by
    by_cases h : k % 2 = 0
    · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero h) (k + 1)
    · have h2 : (k + 1) % 2 = 0 := by omega
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero h2) k
  have hmul : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
    calc (k + 1) * (k + 2) = (k + 1) * k + (k + 1) * 2 := Nat.mul_add (k + 1) k 2
      _ = k * (k + 1) + 2 * (k + 1) := by rw [Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
  rw [hmul]
  omega

/-- Iterative recurrence certifying `g = (g + step) & groupMask; step++` in Java. -/
theorem triangular_step_recurrence (g0 k M : Nat) :
    (g0 + tri (k + 1)) % M = ((g0 + tri k) % M + (k + 1)) % M := by
  rw [tri_succ, ← Nat.add_assoc, Nat.mod_add_mod]

/-- Power-of-2 divisibility helper: if `2^n ∣ a * b` and `b` is odd, then `2^n ∣ a`. -/
private theorem pow2_dvd_of_mul_odd_any {n a b : Nat} (hodd : b % 2 = 1) (hdvd : 2 ^ n ∣ a * b) :
    2 ^ n ∣ a := by
  induction n generalizing a with
  | zero => exact Nat.one_dvd a
  | succ n ih =>
    have h2 : 2 ∣ a * b :=
      Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 (2 ^ n)) hdvd
    have ha_even : 2 ∣ a := by
      have hm := Nat.mod_eq_zero_of_dvd h2
      rw [Nat.mul_mod, hodd, Nat.mul_one] at hm
      exact Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨a', rfl⟩ := ha_even
    have hcancel : 2 ^ n ∣ a' * b := by
      rw [Nat.pow_succ] at hdvd
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      have h1 : 2 * (a' * b) = 2 * (2 ^ n * q) := by
        calc 2 * (a' * b) = 2 * a' * b := (Nat.mul_assoc 2 a' b).symm
          _ = 2 ^ n * 2 * q := hq
          _ = 2 * (2 ^ n * q) := by rw [Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h1
    obtain ⟨m, hm⟩ := ih hcancel
    refine ⟨m, ?_⟩
    rw [hm, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]

/-- Difference of two triangular numbers: `2 * (tri b - tri a) = (b - a) * (a + b + 1)`. -/
private theorem two_mul_tri_sub {a b : Nat} (hle : a ≤ b) :
    2 * (tri b - tri a) = (b - a) * (a + b + 1) := by
  have h2t : ∀ n, 2 * tri n = n * (n + 1) := by
    intro n
    unfold tri
    have heven : 2 ∣ n * (n + 1) := by
      by_cases h : n % 2 = 0
      · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero h) (n + 1)
      · have h2 : (n + 1) % 2 = 0 := by omega
        exact Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero h2) n
    omega
  have hmono : tri a ≤ tri b := by
    have ha := h2t a
    have hb := h2t b
    have hmul : a * (a + 1) ≤ b * (b + 1) := Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)
    omega
  rw [Nat.mul_sub_left_distrib, h2t b, h2t a]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hsub : a + d - a = d := Nat.add_sub_cancel_left a d
  rw [hsub]
  have h1 : (a + d) * (a + d + 1) = a * (a + 1) + d * (a + (a + d) + 1) := by
    have hL : (a + d) * (a + d + 1) = a * a + a * d + a + (d * a + d * d + d) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
    have hR : a * (a + 1) + d * (a + (a + d) + 1) = a * a + a + (d * a + d * a + d * d + d) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    rw [hL, hR]
    have hcomm : a * d = d * a := Nat.mul_comm a d
    omega
  omega

/-- **Triangular Probing Injectivity Theorem**:
    For any power-of-2 group count `2^e` and start group `g0`, the first `2^e` triangular probes
    `p ↦ (g0 + p * (p + 1) / 2) % 2^e` are pairwise distinct (hence form a full bijection on `Fin (2^e)`!). -/
theorem triangular_injective (e g0 : Nat) {p1 p2 : Nat}
    (hp1 : p1 < 2 ^ e) (hp2 : p2 < 2 ^ e)
    (heq : (g0 + tri p1) % 2 ^ e = (g0 + tri p2) % 2 ^ e) :
    p1 = p2 := by
  have haux : ∀ a b, a < 2 ^ e → b < 2 ^ e → a ≤ b →
      (g0 + tri a) % 2 ^ e = (g0 + tri b) % 2 ^ e → a = b := by
    intro a b ha hb hle he
    by_cases hab : a = b
    · exact hab
    · exfalso
      have hlt : a < b := by omega
      have htri_le : tri a ≤ tri b := by
        have := two_mul_tri_sub hle
        have hpos : 0 < (b - a) * (a + b + 1) := Nat.mul_pos (by omega) (by omega)
        omega
      have hdvd : 2 ^ e ∣ tri b - tri a := by
        have hda := Nat.div_add_mod (g0 + tri a) (2 ^ e)
        have hdb := Nat.div_add_mod (g0 + tri b) (2 ^ e)
        have hqle : (g0 + tri a) / 2 ^ e ≤ (g0 + tri b) / 2 ^ e :=
          Nat.div_le_div_right (Nat.add_le_add_left htri_le g0)
        refine ⟨(g0 + tri b) / 2 ^ e - (g0 + tri a) / 2 ^ e, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      have hdvd2 : 2 ^ (e + 1) ∣ 2 * (tri b - tri a) := by
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨q, ?_⟩
        rw [Nat.pow_succ, hq]
        rw [Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
      rw [two_mul_tri_sub hle] at hdvd2
      by_cases hodd : (b - a) % 2 = 1
      · have hd2 : 2 ^ (e + 1) ∣ a + b + 1 := by
          rw [Nat.mul_comm] at hdvd2
          exact pow2_dvd_of_mul_odd_any hodd hdvd2
        obtain ⟨q, hq⟩ := hd2
        cases q with
        | zero => simp at hq
        | succ q' =>
          have hge : 2 ^ (e + 1) ≤ a + b + 1 := by
            rw [hq]
            exact Nat.le_mul_of_pos_right _ (Nat.succ_pos q')
          rw [Nat.pow_succ] at hge
          omega
      · have hodd2 : (a + b + 1) % 2 = 1 := by omega
        have hd1 : 2 ^ (e + 1) ∣ b - a := pow2_dvd_of_mul_odd_any hodd2 hdvd2
        obtain ⟨q, hq⟩ := hd1
        cases q with
        | zero => simp at hq; omega
        | succ q' =>
          have hge : 2 ^ (e + 1) ≤ b - a := by
            rw [hq]
            exact Nat.le_mul_of_pos_right _ (Nat.succ_pos q')
          rw [Nat.pow_succ] at hge
          omega
  by_cases hle : p1 ≤ p2
  · exact haux p1 p2 hp1 hp2 hle heq
  · exact (haux p2 p1 hp2 hp1 (by omega) heq.symm).symm

/-! ### 3. SwissTable State Machine & Abseil Smart Deletion Soundness -/

/-- SwissTable configuration: `2 ^ exp` groups, each of `groupSize` (e.g. 8) slots. -/
structure SwissConfig where
  exp : Nat
  groupSize : Nat
  hGroupPos : 0 < groupSize

def SwissConfig.numGroups (cfg : SwissConfig) : Nat := 2 ^ cfg.exp
def SwissConfig.cap (cfg : SwissConfig) : Nat := cfg.numGroups * cfg.groupSize

theorem SwissConfig.numGroups_pos (cfg : SwissConfig) : 0 < cfg.numGroups :=
  Nat.two_pow_pos cfg.exp

theorem SwissConfig.cap_pos (cfg : SwissConfig) : 0 < cfg.cap :=
  Nat.mul_pos cfg.numGroups_pos cfg.hGroupPos

/-- Group index visited at triangular probe step `step` starting from `h1 k`. -/
def swissGroup (cfg : SwissConfig) (h1 : K → Nat) (k : K) (step : Nat) : Nat :=
  (h1 k + tri step) % cfg.numGroups

/-- Global slot index for `(group, lane)`. -/
def swissSlot (cfg : SwissConfig) (g lane : Nat) : Nat :=
  g * cfg.groupSize + lane

theorem swissSlot_lt_cap (cfg : SwissConfig) {g lane : Nat}
    (hg : g < cfg.numGroups) (hl : lane < cfg.groupSize) :
    swissSlot cfg g lane < cfg.cap := by
  unfold swissSlot SwissConfig.cap
  have h1 : (g + 1) * cfg.groupSize ≤ cfg.numGroups * cfg.groupSize :=
    Nat.mul_le_mul_right cfg.groupSize hg
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem swissSlot_div (cfg : SwissConfig) (g lane : Nat) (hl : lane < cfg.groupSize) :
    swissSlot cfg g lane / cfg.groupSize = g := by
  unfold swissSlot
  rw [Nat.mul_comm, Nat.mul_add_div cfg.hGroupPos, Nat.div_eq_of_lt hl, Nat.add_zero]

/-- Whether group `g` contains at least one `Slot.empty` slot. -/
def groupHasEmpty (cfg : SwissConfig) (t : Table K V) (g : Nat) : Bool :=
  (List.range cfg.groupSize).any fun lane =>
    match t[swissSlot cfg g lane]? with
    | some .empty => true
    | _ => false

theorem groupHasEmpty_eq_true_iff (cfg : SwissConfig) (t : Table K V) (g : Nat) :
    groupHasEmpty cfg t g = true ↔
      ∃ lane, lane < cfg.groupSize ∧ t[swissSlot cfg g lane]? = some .empty := by
  unfold groupHasEmpty
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨lane, hl, hmatch⟩
    refine ⟨lane, hl, ?_⟩
    cases h : t[swissSlot cfg g lane]? with
    | none => simp [h] at hmatch
    | some s => cases s <;> simp [h] at hmatch ⊢
  · rintro ⟨lane, hl, hs⟩
    exact ⟨lane, hl, by simp [hs]⟩

/-- Scans lanes `start .. groupSize - 1` of group `g` for key `k`. -/
def scanGroupForKeyGo [DecidableEq K] (cfg : SwissConfig) (t : Table K V) (g : Nat) (k : K)
    (lane : Nat) : Option (Nat × V) :=
  if lane < cfg.groupSize then
    let s := swissSlot cfg g lane
    match t[s]? with
    | some (.occupied k' v) => if k' == k then some (s, v) else scanGroupForKeyGo cfg t g k (lane + 1)
    | _ => scanGroupForKeyGo cfg t g k (lane + 1)
  else none
termination_by cfg.groupSize - lane

def scanGroupForKey [DecidableEq K] (cfg : SwissConfig) (t : Table K V) (g : Nat) (k : K) :
    Option (Nat × V) :=
  scanGroupForKeyGo cfg t g k 0

private theorem scanGroupForKeyGo_spec [DecidableEq K] (cfg : SwissConfig) (t : Table K V)
    (g : Nat) (k : K) (start : Nat) :
    (∀ s v, scanGroupForKeyGo cfg t g k start = some (s, v) →
        ∃ lane, start ≤ lane ∧ lane < cfg.groupSize ∧ s = swissSlot cfg g lane ∧
          t[s]? = some (.occupied k v)) ∧
    (scanGroupForKeyGo cfg t g k start = none →
        ∀ lane, start ≤ lane → lane < cfg.groupSize →
          ∀ v, t[swissSlot cfg g lane]? ≠ some (.occupied k v)) := by
  by_cases hlt : start < cfg.groupSize
  · have ih := scanGroupForKeyGo_spec cfg t g k (start + 1)
    have hunf : scanGroupForKeyGo cfg t g k start =
        match t[swissSlot cfg g start]? with
        | some (.occupied k' v) =>
          if k' == k then some (swissSlot cfg g start, v) else scanGroupForKeyGo cfg t g k (start + 1)
        | _ => scanGroupForKeyGo cfg t g k (start + 1) := by
      rw [scanGroupForKeyGo]; simp [hlt]
    rw [hunf]
    cases hget : t[swissSlot cfg g start]? with
    | none =>
      refine ⟨fun s v hs => ?_, fun hn lane hge hl v hocc => ?_⟩
      · obtain ⟨l, hge, hl, hss, ht⟩ := ih.1 s v hs
        exact ⟨l, by omega, hl, hss, ht⟩
      · by_cases heq : lane = start
        · subst heq; rw [hget] at hocc; cases hocc
        · exact ih.2 hn lane (by omega) hl v hocc
    | some sl =>
      cases sl with
      | empty =>
        refine ⟨fun s v hs => ?_, fun hn lane hge hl v hocc => ?_⟩
        · obtain ⟨l, hge, hl, hss, ht⟩ := ih.1 s v hs
          exact ⟨l, by omega, hl, hss, ht⟩
        · by_cases heq : lane = start
          · subst heq; rw [hget] at hocc; cases hocc
          · exact ih.2 hn lane (by omega) hl v hocc
      | tombstone =>
        refine ⟨fun s v hs => ?_, fun hn lane hge hl v hocc => ?_⟩
        · obtain ⟨l, hge, hl, hss, ht⟩ := ih.1 s v hs
          exact ⟨l, by omega, hl, hss, ht⟩
        · by_cases heq : lane = start
          · subst heq; rw [hget] at hocc; cases hocc
          · exact ih.2 hn lane (by omega) hl v hocc
      | occupied k' v' =>
        by_cases hk : k' = k
        · subst hk
          simp only [beq_self_eq_true, ↓reduceIte]
          exact ⟨fun s v hs => by
                   cases hs; exact ⟨start, Nat.le_refl _, hlt, rfl, hget⟩,
                 fun hn => by cases hn⟩
        · have hbe : (k' == k) = false := beq_false_of_ne hk
          simp only [hbe, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun s v hs => ?_, fun hn lane hge hl v hocc => ?_⟩
          · obtain ⟨l, hge, hl, hss, ht⟩ := ih.1 s v hs
            exact ⟨l, by omega, hl, hss, ht⟩
          · by_cases heq : lane = start
            · subst heq; rw [hget] at hocc; cases hocc; exact hk rfl
            · exact ih.2 hn lane (by omega) hl v hocc
  · have hunf : scanGroupForKeyGo cfg t g k start = none := by
      rw [scanGroupForKeyGo]; simp [hlt]
    rw [hunf]
    exact ⟨(fun _ _ h => by cases h), (fun _ lane hge hl _ _ => by omega)⟩
termination_by cfg.groupSize - start

/-- Scans lanes `start .. groupSize - 1` of group `g` for the first `EMPTY` or `DELETED` slot. -/
def scanGroupForAvailGo (cfg : SwissConfig) (t : Table K V) (g lane : Nat) : Option Nat :=
  if lane < cfg.groupSize then
    let s := swissSlot cfg g lane
    match t[s]? with
    | some .empty => some s
    | some .tombstone => some s
    | _ => scanGroupForAvailGo cfg t g (lane + 1)
  else none
termination_by cfg.groupSize - lane

def scanGroupForAvail (cfg : SwissConfig) (t : Table K V) (g : Nat) : Option Nat :=
  scanGroupForAvailGo cfg t g 0

private theorem scanGroupForAvailGo_spec (cfg : SwissConfig) (t : Table K V) (g start : Nat) :
    (∀ s, scanGroupForAvailGo cfg t g start = some s →
        ∃ lane, start ≤ lane ∧ lane < cfg.groupSize ∧ s = swissSlot cfg g lane ∧
          (t[s]? = some .empty ∨ t[s]? = some .tombstone)) ∧
    (scanGroupForAvailGo cfg t g start = none →
        ∀ lane, start ≤ lane → lane < cfg.groupSize →
          t[swissSlot cfg g lane]? ≠ some .empty ∧ t[swissSlot cfg g lane]? ≠ some .tombstone) := by
  by_cases hlt : start < cfg.groupSize
  · have ih := scanGroupForAvailGo_spec cfg t g (start + 1)
    have hunf : scanGroupForAvailGo cfg t g start =
        match t[swissSlot cfg g start]? with
        | some .empty => some (swissSlot cfg g start)
        | some .tombstone => some (swissSlot cfg g start)
        | _ => scanGroupForAvailGo cfg t g (start + 1) := by
      rw [scanGroupForAvailGo]; simp [hlt]
    rw [hunf]
    cases hget : t[swissSlot cfg g start]? with
    | none =>
      refine ⟨fun s hs => ?_, fun hn lane hge hl => ?_⟩
      · obtain ⟨l, hge, hl, hss, ht⟩ := ih.1 s hs
        exact ⟨l, by omega, hl, hss, ht⟩
      · by_cases heq : lane = start
        · subst heq; simp [hget]
        · exact ih.2 hn lane (by omega) hl
    | some sl =>
      cases sl with
      | empty =>
        exact ⟨fun s hs => by cases hs; exact ⟨start, Nat.le_refl _, hlt, rfl, Or.inl hget⟩,
               fun hn => by cases hn⟩
      | tombstone =>
        exact ⟨fun s hs => by cases hs; exact ⟨start, Nat.le_refl _, hlt, rfl, Or.inr hget⟩,
               fun hn => by cases hn⟩
      | occupied _ _ =>
        refine ⟨fun s hs => ?_, fun hn lane hge hl => ?_⟩
        · obtain ⟨l, hge, hl, hss, ht⟩ := ih.1 s hs
          exact ⟨l, by omega, hl, hss, ht⟩
        · by_cases heq : lane = start
          · subst heq; simp [hget]
          · exact ih.2 hn lane (by omega) hl
  · have hunf : scanGroupForAvailGo cfg t g start = none := by
      rw [scanGroupForAvailGo]; simp [hlt]
    rw [hunf]
    exact ⟨(fun _ h => by cases h), (fun _ lane hge hl => by omega)⟩
termination_by cfg.groupSize - start

/-- **SwissTable Lookup**: probes groups via triangular sequence `swissGroup cfg h1 k step`,
    returning immediately on key match OR stopping at the first group containing any `EMPTY` slot! -/
def swissFindGo [DecidableEq K] (cfg : SwissConfig) (h1 : K → Nat) (t : Table K V) (k : K)
    (step : Nat) : Option (Nat × V) :=
  if step < cfg.numGroups then
    let g := swissGroup cfg h1 k step
    match scanGroupForKey cfg t g k with
    | some res => some res
    | none =>
      if groupHasEmpty cfg t g then none
      else swissFindGo cfg h1 t k (step + 1)
  else none
termination_by cfg.numGroups - step

def swissFind [DecidableEq K] (cfg : SwissConfig) (h1 : K → Nat) (t : Table K V) (k : K) :
    Option (Nat × V) :=
  swissFindGo cfg h1 t k 0

def swissLookup [DecidableEq K] (cfg : SwissConfig) (h1 : K → Nat) (t : Table K V) (k : K) :
    Option V :=
  (swissFind cfg h1 t k).map Prod.snd

/-- **SwissTable Well-Formedness (`SwissWF`)**:
    1. Table length equals `cfg.cap`.
    2. `NoDupKeys t`: every live key appears in at most one slot.
    3. **Early-Exit Group-Prefix Invariant**: every live key `k` at slot `idx` sits in some group
       `swissGroup cfg h1 k p` (`p < cfg.numGroups`), and EVERY strictly earlier group `q < p` along
       `k`'s triangular probe sequence has **zero `EMPTY` slots** (`groupHasEmpty = false`)! -/
structure SwissWF (cfg : SwissConfig) (h1 : K → Nat) (t : Table K V) : Prop where
  hlen : t.length = cfg.cap
  nodup : NoDupKeys t
  groupPrefix : ∀ idx (hi : idx < t.length) k v, t[idx] = .occupied k v →
    ∃ p lane, p < cfg.numGroups ∧ lane < cfg.groupSize ∧
      idx = swissSlot cfg (swissGroup cfg h1 k p) lane ∧
      ∀ q, q < p → groupHasEmpty cfg t (swissGroup cfg h1 k q) = false

def swissEmpty (cfg : SwissConfig) : Table K V :=
  List.replicate cfg.cap .empty

theorem swiss_empty_wf (cfg : SwissConfig) (h1 : K → Nat) :
    SwissWF cfg h1 (swissEmpty (K := K) (V := V) cfg) where
  hlen := by simp [swissEmpty]
  nodup := by
    intro i j hi hj k v1 v2 h1' _
    simp [swissEmpty] at h1'
  groupPrefix := by
    intro idx hi k v hocc
    simp [swissEmpty] at hocc

private theorem swissFindGo_some [DecidableEq K] (cfg : SwissConfig) (h1 : K → Nat)
    (t : Table K V) (k : K) (step : Nat) :
    ∀ s v, swissFindGo cfg h1 t k step = some (s, v) →
      ∃ p lane, step ≤ p ∧ p < cfg.numGroups ∧ lane < cfg.groupSize ∧
        s = swissSlot cfg (swissGroup cfg h1 k p) lane ∧
        t[s]? = some (.occupied k v) := by
  by_cases hlt : step < cfg.numGroups
  · have hunf : swissFindGo cfg h1 t k step =
        match scanGroupForKey cfg t (swissGroup cfg h1 k step) k with
        | some res => some res
        | none =>
          if groupHasEmpty cfg t (swissGroup cfg h1 k step) then none
          else swissFindGo cfg h1 t k (step + 1) := by
      rw [swissFindGo]; simp [hlt]
    rw [hunf]
    cases hscan : scanGroupForKey cfg t (swissGroup cfg h1 k step) k with
    | some res =>
      intro s v hEq
      cases hEq
      obtain ⟨lane, _, hl, hs, ht⟩ :=
        (scanGroupForKeyGo_spec cfg t (swissGroup cfg h1 k step) k 0).1 s v hscan
      exact ⟨step, lane, Nat.le_refl _, hlt, hl, hs, ht⟩
    | none =>
      by_cases hemp : groupHasEmpty cfg t (swissGroup cfg h1 k step) = true
      · simp only [hemp, ↓reduceIte]
        intro _ _ h; cases h
      · simp only [hemp]
        intro s v hsome
        obtain ⟨p, lane, hge, hp, hl, hs, ht⟩ := swissFindGo_some cfg h1 t k (step + 1) s v hsome
        exact ⟨p, lane, by omega, hp, hl, hs, ht⟩
  · have hunf : swissFindGo cfg h1 t k step = none := by
      rw [swissFindGo]; simp [hlt]
    rw [hunf]
    intro _ _ h; cases h
termination_by cfg.numGroups - step

private theorem swissFindGo_finds_target [DecidableEq K] (cfg : SwissConfig) (h1 : K → Nat)
    (t : Table K V) (k : K) (v : V) (p lane : Nat)
    (hp : p < cfg.numGroups) (hl : lane < cfg.groupSize)
    (hnd : NoDupKeys t) (hlen : t.length = cfg.cap)
    (hslot : t[swissSlot cfg (swissGroup cfg h1 k p) lane]? = some (.occupied k v))
    (hnoEmpty : ∀ q, q < p → groupHasEmpty cfg t (swissGroup cfg h1 k q) = false)
    (step : Nat) (hle : step ≤ p) :
    swissFindGo cfg h1 t k step = some (swissSlot cfg (swissGroup cfg h1 k p) lane, v) := by
  have hlt : step < cfg.numGroups := by omega
  have hunf : swissFindGo cfg h1 t k step =
      match scanGroupForKey cfg t (swissGroup cfg h1 k step) k with
      | some res => some res
      | none =>
        if groupHasEmpty cfg t (swissGroup cfg h1 k step) then none
        else swissFindGo cfg h1 t k (step + 1) := by
    rw [swissFindGo]; simp [hlt]
  rw [hunf]
  cases hscan : scanGroupForKey cfg t (swissGroup cfg h1 k step) k with
  | some res =>
    obtain ⟨s', v'⟩ := res
    obtain ⟨l', _, hl', hs', ht'⟩ :=
      (scanGroupForKeyGo_spec cfg t (swissGroup cfg h1 k step) k 0).1 s' v' hscan
    have hlt1 : swissSlot cfg (swissGroup cfg h1 k p) lane < t.length := by
      rw [hlen]; exact swissSlot_lt_cap cfg (Nat.mod_lt _ cfg.numGroups_pos) hl
    have hlt2 : s' < t.length := by
      rw [hs', hlen]; exact swissSlot_lt_cap cfg (Nat.mod_lt _ cfg.numGroups_pos) hl'
    have h1' : t[swissSlot cfg (swissGroup cfg h1 k p) lane]'hlt1 = .occupied k v := by
      rw [List.getElem?_eq_getElem hlt1] at hslot
      exact Option.some.inj hslot
    have h2' : t[s']'hlt2 = .occupied k v' := by
      rw [List.getElem?_eq_getElem hlt2] at ht'
      exact Option.some.inj ht'
    have heqIdx : swissSlot cfg (swissGroup cfg h1 k p) lane = s' := hnd _ _ hlt1 hlt2 k v v' h1' h2'
    have heqV : v = v' := by
      rw [← heqIdx] at ht'
      rw [hslot] at ht'
      cases ht'; rfl
    subst heqIdx; subst heqV; rfl
  | none =>
    by_cases hsp : step = p
    · subst hsp
      exfalso
      exact (scanGroupForKeyGo_spec cfg t (swissGroup cfg h1 k step) k 0).2 hscan lane (Nat.zero_le _) hl v hslot
    · have hne : groupHasEmpty cfg t (swissGroup cfg h1 k step) = false := hnoEmpty step (by omega)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact swissFindGo_finds_target cfg h1 t k v p lane hp hl hnd hlen hslot hnoEmpty (step + 1) (by omega)
termination_by cfg.numGroups - step

/-- **SwissTable Lookup Equivalence Theorem**:
    On any well-formed SwissTable, early-exit triangular group lookup returns the EXACT same
    value as ground-truth `flatLookup`. -/
theorem swiss_lookup_eq_flatLookup [DecidableEq K] {cfg : SwissConfig} {h1 : K → Nat}
    {t : Table K V} (hwf : SwissWF cfg h1 t) (k : K) :
    swissLookup cfg h1 t k = flatLookup t k := by
  unfold swissLookup
  cases hflat : flatLookup t k with
  | none =>
    rw [flatLookup_eq_none_iff] at hflat
    cases hfind : swissFind cfg h1 t k with
    | none => rfl
    | some res =>
      exfalso
      obtain ⟨s, v⟩ := res
      obtain ⟨p, lane, _, hp, hl, hs, ht⟩ := swissFindGo_some cfg h1 t k 0 s v hfind
      have hlt : s < t.length := by
        rw [hs, hwf.hlen]; exact swissSlot_lt_cap cfg (Nat.mod_lt _ cfg.numGroups_pos) hl
      rw [List.getElem?_eq_getElem hlt] at ht
      exact hflat s hlt v (Option.some.inj ht)
  | some v =>
    obtain ⟨idx, hlt, hocc⟩ := exists_getElem_of_flatLookup_eq_some hflat
    obtain ⟨p, lane, hp, hl, hidx, hnoEmpty⟩ := hwf.groupPrefix idx hlt k v hocc
    have hslot : t[swissSlot cfg (swissGroup cfg h1 k p) lane]? = some (.occupied k v) := by
      rw [← hidx, List.getElem?_eq_getElem hlt, hocc]
    have hfind := swissFindGo_finds_target cfg h1 t k v p lane hp hl hwf.nodup hwf.hlen hslot hnoEmpty 0 (Nat.zero_le _)
    unfold swissFind
    rw [hfind]
    rfl

/-- Finds the first available (`EMPTY` or `DELETED`) slot along `k`'s triangular probe sequence. -/
def swissFindInsertSlotGo (cfg : SwissConfig) (h1 : K → Nat) (t : Table K V) (k : K)
    (step : Nat) : Option Nat :=
  if step < cfg.numGroups then
    let g := swissGroup cfg h1 k step
    match scanGroupForAvail cfg t g with
    | some s => some s
    | none => swissFindInsertSlotGo cfg h1 t k (step + 1)
  else none
termination_by cfg.numGroups - step

def swissFindInsertSlot (cfg : SwissConfig) (h1 : K → Nat) (t : Table K V) (k : K) : Option Nat :=
  swissFindInsertSlotGo cfg h1 t k 0

private theorem swissFindInsertSlotGo_spec (cfg : SwissConfig) (h1 : K → Nat)
    (t : Table K V) (k : K) (step : Nat) :
    ∀ s, swissFindInsertSlotGo cfg h1 t k step = some s →
      ∃ p lane, step ≤ p ∧ p < cfg.numGroups ∧ lane < cfg.groupSize ∧
        s = swissSlot cfg (swissGroup cfg h1 k p) lane ∧
        (t[s]? = some .empty ∨ t[s]? = some .tombstone) ∧
        ∀ q, step ≤ q → q < p → groupHasEmpty cfg t (swissGroup cfg h1 k q) = false := by
  by_cases hlt : step < cfg.numGroups
  · have hunf : swissFindInsertSlotGo cfg h1 t k step =
        match scanGroupForAvail cfg t (swissGroup cfg h1 k step) with
        | some s => some s
        | none => swissFindInsertSlotGo cfg h1 t k (step + 1) := by
      rw [swissFindInsertSlotGo]; simp [hlt]
    rw [hunf]
    cases hav : scanGroupForAvail cfg t (swissGroup cfg h1 k step) with
    | some s0 =>
      intro s hs
      cases hs
      obtain ⟨lane, _, hl, hslot, hkind⟩ :=
        (scanGroupForAvailGo_spec cfg t (swissGroup cfg h1 k step) 0).1 s0 hav
      exact ⟨step, lane, Nat.le_refl _, hlt, hl, hslot, hkind, fun _ hge hlt' => by omega⟩
    | none =>
      intro s hsome
      obtain ⟨p, lane, hge, hp, hl, hslot, hkind, hno⟩ :=
        swissFindInsertSlotGo_spec cfg h1 t k (step + 1) s hsome
      refine ⟨p, lane, by omega, hp, hl, hslot, hkind, ?_⟩
      intro q hqge hqlt
      by_cases hqs : q = step
      · subst hqs
        cases he : groupHasEmpty cfg t (swissGroup cfg h1 k q) with
        | false => rfl
        | true =>
          exfalso
          rw [groupHasEmpty_eq_true_iff] at he
          obtain ⟨l0, hl0, hemp⟩ := he
          exact ((scanGroupForAvailGo_spec cfg t (swissGroup cfg h1 k q) 0).2 hav l0 (Nat.zero_le _) hl0).1 hemp
      · exact hno q (by omega) hqlt
  · have hunf : swissFindInsertSlotGo cfg h1 t k step = none := by
      rw [swissFindInsertSlotGo]; simp [hlt]
    rw [hunf]
    intro _ h; cases h
termination_by cfg.numGroups - step

/-- **SwissTable Insert**: updates in place if `k` exists, otherwise writes into the first
    `EMPTY` or `DELETED` slot along `k`'s triangular probe sequence. -/
def swissInsert [DecidableEq K] (cfg : SwissConfig) (h1 : K → Nat) (t : Table K V) (k : K) (v : V) :
    Option (Table K V) :=
  match swissFind cfg h1 t k with
  | some (s, _) => some (t.set s (.occupied k v))
  | none =>
    match swissFindInsertSlot cfg h1 t k with
    | some s => some (t.set s (.occupied k v))
    | none => none

/-- **Abseil Smart Deletion**:
    - If `k`'s group ALREADY contains at least one `EMPTY` slot, replace `k`'s slot with `Slot.empty`
      (zero tombstone created!).
    - Otherwise (group is 100% full, so other keys may have probed past it), write `Slot.tombstone`. -/
def swissSmartDelete [DecidableEq K] (cfg : SwissConfig) (h1 : K → Nat) (t : Table K V) (k : K) :
    Table K V :=
  match swissFind cfg h1 t k with
  | none => t
  | some (s, _) =>
    let g := s / cfg.groupSize
    let replacement := if groupHasEmpty cfg t g then Slot.empty else Slot.tombstone
    t.set s replacement

private theorem groupHasEmpty_set_nonEmpty (cfg : SwissConfig) (t : Table K V)
    (s : Nat) (sl : Slot K V) (hne : sl ≠ .empty) (g : Nat)
    (hfalse : groupHasEmpty cfg t g = false) :
    groupHasEmpty cfg (t.set s sl) g = false := by
  cases h : groupHasEmpty cfg (t.set s sl) g with
  | false => rfl
  | true =>
    exfalso
    rw [groupHasEmpty_eq_true_iff] at h
    obtain ⟨lane, hl, hemp⟩ := h
    by_cases hEq : swissSlot cfg g lane = s
    · rw [hEq] at hemp
      by_cases hlt : s < t.length
      · rw [List.getElem?_set_self hlt] at hemp
        cases hemp
        exact hne rfl
      · rw [List.getElem?_eq_none (by simp; omega)] at hemp
        cases hemp
    · rw [List.getElem?_set_ne (Ne.symm hEq)] at hemp
      have ht : groupHasEmpty cfg t g = true :=
        (groupHasEmpty_eq_true_iff cfg t g).2 ⟨lane, hl, hemp⟩
      rw [hfalse] at ht
      cases ht

/-- **SwissTable Insert Preserves Well-Formedness** (`SwissWF`). -/
theorem swiss_insert_preserves_wf [DecidableEq K] {cfg : SwissConfig} {h1 : K → Nat}
    {t t' : Table K V} (hwf : SwissWF cfg h1 t) (k : K) (v : V)
    (hins : swissInsert cfg h1 t k v = some t') :
    SwissWF cfg h1 t' := by
  unfold swissInsert at hins
  cases hfind : swissFind cfg h1 t k with
  | some res =>
    obtain ⟨s, v0⟩ := res
    rw [hfind] at hins
    cases hins
    obtain ⟨p, lane, _, hp, hl, hs, ht⟩ := swissFindGo_some cfg h1 t k 0 s v0 hfind
    have hslt : s < t.length := by
      rw [hs, hwf.hlen]; exact swissSlot_lt_cap cfg (Nat.mod_lt _ cfg.numGroups_pos) hl
    have ht_eq : t[s]'hslt = .occupied k v0 := by
      rw [List.getElem?_eq_getElem hslt] at ht; exact Option.some.inj ht
    refine ⟨by simp [hwf.hlen], ?_, ?_⟩
    · intro i j hi hj k' v1 v2 h1' h2'
      simp only [List.length_set] at hi hj
      by_cases his : i = s <;> by_cases hjs : j = s
      · omega
      · subst his
        rw [List.getElem_set_self] at h1'; cases h1'
        rw [List.getElem_set_ne (Ne.symm hjs)] at h2'
        exact hwf.nodup i j hslt (by simpa using hj) k v0 v2 ht_eq h2'
      · subst hjs
        rw [List.getElem_set_self] at h2'; cases h2'
        rw [List.getElem_set_ne (Ne.symm his)] at h1'
        exact hwf.nodup i j (by simpa using hi) hslt k v1 v0 h1' ht_eq
      · rw [List.getElem_set_ne (Ne.symm his)] at h1'
        rw [List.getElem_set_ne (Ne.symm hjs)] at h2'
        exact hwf.nodup i j hi hj k' v1 v2 h1' h2'
    · intro idx hi k' v' hocc
      simp only [List.length_set] at hi
      by_cases hidx : idx = s
      · subst hidx
        rw [List.getElem_set_self] at hocc; cases hocc
        obtain ⟨p', lane', hp', hl', hs', hno⟩ := hwf.groupPrefix idx hslt k v0 ht_eq
        exact ⟨p', lane', hp', hl', hs', fun q hq =>
          groupHasEmpty_set_nonEmpty cfg t idx (.occupied k v) (by simp) _ (hno q hq)⟩
      · rw [List.getElem_set_ne (Ne.symm hidx)] at hocc
        obtain ⟨p', lane', hp', hl', hs', hno⟩ := hwf.groupPrefix idx hi k' v' hocc
        exact ⟨p', lane', hp', hl', hs', fun q hq =>
          groupHasEmpty_set_nonEmpty cfg t s (.occupied k v) (by simp) _ (hno q hq)⟩
  | none =>
    rw [hfind] at hins
    cases hav : swissFindInsertSlot cfg h1 t k with
    | none => rw [hav] at hins; cases hins
    | some s =>
      rw [hav] at hins; cases hins
      obtain ⟨p, lane, _, hp, hl, hs, _, hno⟩ :=
        swissFindInsertSlotGo_spec cfg h1 t k 0 s hav
      have hslt : s < t.length := by
        rw [hs, hwf.hlen]; exact swissSlot_lt_cap cfg (Nat.mod_lt _ cfg.numGroups_pos) hl
      have hnotPresent : ∀ idx (hi : idx < t.length) v', t[idx] ≠ .occupied k v' := by
        have hfl : flatLookup t k = none := by
          rw [← swiss_lookup_eq_flatLookup hwf k]
          unfold swissLookup; rw [hfind]; rfl
        exact flatLookup_eq_none_iff.mp hfl
      refine ⟨by simp [hwf.hlen], ?_, ?_⟩
      · intro i j hi hj k' v1 v2 h1' h2'
        simp only [List.length_set] at hi hj
        by_cases his : i = s <;> by_cases hjs : j = s
        · omega
        · subst his
          rw [List.getElem_set_self] at h1'; cases h1'
          rw [List.getElem_set_ne (Ne.symm hjs)] at h2'
          exact absurd h2' (hnotPresent j (by simpa using hj) v2)
        · subst hjs
          rw [List.getElem_set_self] at h2'; cases h2'
          rw [List.getElem_set_ne (Ne.symm his)] at h1'
          exact absurd h1' (hnotPresent i (by simpa using hi) v1)
        · rw [List.getElem_set_ne (Ne.symm his)] at h1'
          rw [List.getElem_set_ne (Ne.symm hjs)] at h2'
          exact hwf.nodup i j hi hj k' v1 v2 h1' h2'
      · intro idx hi k' v' hocc
        simp only [List.length_set] at hi
        by_cases hidx : idx = s
        · subst hidx
          rw [List.getElem_set_self] at hocc; cases hocc
          exact ⟨p, lane, hp, hl, hs, fun q hq =>
            groupHasEmpty_set_nonEmpty cfg t idx (.occupied k v) (by simp) _ (hno q (Nat.zero_le _) hq)⟩
        · rw [List.getElem_set_ne (Ne.symm hidx)] at hocc
          obtain ⟨p', lane', hp', hl', hs', hno'⟩ := hwf.groupPrefix idx hi k' v' hocc
          exact ⟨p', lane', hp', hl', hs', fun q hq =>
            groupHasEmpty_set_nonEmpty cfg t s (.occupied k v) (by simp) _ (hno' q hq)⟩

theorem swiss_lookup_insert_self [DecidableEq K] {cfg : SwissConfig} {h1 : K → Nat}
    {t t' : Table K V} (hwf : SwissWF cfg h1 t) (k : K) (v : V)
    (hins : swissInsert cfg h1 t k v = some t') :
    swissLookup cfg h1 t' k = some v := by
  have hwf' := swiss_insert_preserves_wf hwf k v hins
  rw [swiss_lookup_eq_flatLookup hwf']
  unfold swissInsert at hins
  cases hfind : swissFind cfg h1 t k with
  | some res =>
    obtain ⟨s, v0⟩ := res
    rw [hfind] at hins; cases hins
    obtain ⟨p, lane, _, _, hl, hs, _⟩ := swissFindGo_some cfg h1 t k 0 s v0 hfind
    have hslt : s < t.length := by
      rw [hs, hwf.hlen]; exact swissSlot_lt_cap cfg (Nat.mod_lt _ cfg.numGroups_pos) hl
    exact flatLookup_eq_some_of_getElem hwf'.nodup (idx := s) (by simp [hslt]) (by simp)
  | none =>
    rw [hfind] at hins
    cases hav : swissFindInsertSlot cfg h1 t k with
    | none => rw [hav] at hins; cases hins
    | some s =>
      rw [hav] at hins; cases hins
      obtain ⟨p, lane, _, _, hl, hs, _, _⟩ := swissFindInsertSlotGo_spec cfg h1 t k 0 s hav
      have hslt : s < t.length := by
        rw [hs, hwf.hlen]; exact swissSlot_lt_cap cfg (Nat.mod_lt _ cfg.numGroups_pos) hl
      exact flatLookup_eq_some_of_getElem hwf'.nodup (idx := s) (by simp [hslt]) (by simp)

theorem swiss_lookup_insert_other [DecidableEq K] {cfg : SwissConfig} {h1 : K → Nat}
    {t t' : Table K V} (hwf : SwissWF cfg h1 t) (k k' : K) (v : V) (hne : k' ≠ k)
    (hins : swissInsert cfg h1 t k v = some t') :
    swissLookup cfg h1 t' k' = swissLookup cfg h1 t k' := by
  have hwf' := swiss_insert_preserves_wf hwf k v hins
  rw [swiss_lookup_eq_flatLookup hwf', swiss_lookup_eq_flatLookup hwf]
  have hset : ∀ s, (hslt : s < t.length) → (∀ v0, t[s]'hslt ≠ .occupied k' v0) →
      NoDupKeys (t.set s (.occupied k v)) →
      flatLookup (t.set s (.occupied k v)) k' = flatLookup t k' := by
    intro s hslt hnotk' hnd'
    cases hf : flatLookup t k' with
    | none =>
      rw [flatLookup_eq_none_iff] at hf ⊢
      intro idx hi v1
      simp only [List.length_set] at hi
      by_cases hEq : idx = s
      · subst hEq; rw [List.getElem_set_self]; intro hc; cases hc; exact hne rfl
      · rw [List.getElem_set_ne (Ne.symm hEq)]; exact hf idx hi v1
    | some v1 =>
      obtain ⟨idx, hlt, hocc⟩ := exists_getElem_of_flatLookup_eq_some hf
      have hneIdx : idx ≠ s := by intro heq; subst heq; exact hnotk' v1 hocc
      exact flatLookup_eq_some_of_getElem hnd' (idx := idx) (by simp [hlt])
        (by rw [List.getElem_set_ne (Ne.symm hneIdx)]; exact hocc)
  unfold swissInsert at hins
  cases hfind : swissFind cfg h1 t k with
  | some res =>
    obtain ⟨s, v0⟩ := res
    rw [hfind] at hins; cases hins
    obtain ⟨p, lane, _, _, hl, hs, ht⟩ := swissFindGo_some cfg h1 t k 0 s v0 hfind
    have hslt : s < t.length := by
      rw [hs, hwf.hlen]; exact swissSlot_lt_cap cfg (Nat.mod_lt _ cfg.numGroups_pos) hl
    exact hset s hslt (fun v1 hocc => by
      rw [List.getElem?_eq_getElem hslt, hocc] at ht; cases ht; exact hne rfl) hwf'.nodup
  | none =>
    rw [hfind] at hins
    cases hav : swissFindInsertSlot cfg h1 t k with
    | none => rw [hav] at hins; cases hins
    | some s =>
      rw [hav] at hins; cases hins
      obtain ⟨p, lane, _, _, hl, hs, hkind, _⟩ := swissFindInsertSlotGo_spec cfg h1 t k 0 s hav
      have hslt : s < t.length := by
        rw [hs, hwf.hlen]; exact swissSlot_lt_cap cfg (Nat.mod_lt _ cfg.numGroups_pos) hl
      exact hset s hslt (fun v1 hocc => by
        rw [List.getElem?_eq_getElem hslt, hocc] at hkind
        rcases hkind with h1' | h2'
        · cases h1'
        · cases h2') hwf'.nodup

/-- **Abseil Smart Deletion Soundness Theorem**:
    Replacing a deleted key's slot with `Slot.empty` when its group ALREADY has an `EMPTY` slot
    (and `Slot.tombstone` otherwise) preserves `SwissWF` for ALL remaining live keys! -/
theorem swiss_smartDelete_preserves_wf [DecidableEq K] {cfg : SwissConfig} {h1 : K → Nat}
    {t : Table K V} (hwf : SwissWF cfg h1 t) (k : K) :
    SwissWF cfg h1 (swissSmartDelete cfg h1 t k) := by
  unfold swissSmartDelete
  cases hfind : swissFind cfg h1 t k with
  | none => exact hwf
  | some res =>
    obtain ⟨s, v0⟩ := res
    obtain ⟨p, lane, _, hp, hl, hs, _⟩ := swissFindGo_some cfg h1 t k 0 s v0 hfind
    have hslt : s < t.length := by
      rw [hs, hwf.hlen]; exact swissSlot_lt_cap cfg (Nat.mod_lt _ cfg.numGroups_pos) hl
    dsimp only
    refine ⟨by simp [hwf.hlen], ?_, ?_⟩
    · intro i j hi hj k' v1 v2 h1' h2'
      simp only [List.length_set] at hi hj
      by_cases his : i = s
      · subst his; rw [List.getElem_set_self] at h1'; split at h1' <;> cases h1'
      · by_cases hjs : j = s
        · subst hjs; rw [List.getElem_set_self] at h2'; split at h2' <;> cases h2'
        · rw [List.getElem_set_ne (Ne.symm his)] at h1'
          rw [List.getElem_set_ne (Ne.symm hjs)] at h2'
          exact hwf.nodup i j hi hj k' v1 v2 h1' h2'
    · intro idx hi k' v' hocc
      simp only [List.length_set] at hi
      by_cases hidx : idx = s
      · subst hidx; rw [List.getElem_set_self] at hocc; split at hocc <;> cases hocc
      · rw [List.getElem_set_ne (Ne.symm hidx)] at hocc
        obtain ⟨p', lane', hp', hl', hs', hno'⟩ := hwf.groupPrefix idx hi k' v' hocc
        refine ⟨p', lane', hp', hl', hs', ?_⟩
        intro q hq
        have hqFalse : groupHasEmpty cfg t (swissGroup cfg h1 k' q) = false := hno' q hq
        by_cases hge : groupHasEmpty cfg t (s / cfg.groupSize) = true
        · simp only [hge, ↓reduceIte]
          have hdiffGroup : swissGroup cfg h1 k' q ≠ s / cfg.groupSize := by
            intro heq; rw [heq, hge] at hqFalse; cases hqFalse
          cases hcheck : groupHasEmpty cfg (t.set s .empty) (swissGroup cfg h1 k' q) with
          | false => rfl
          | true =>
            exfalso
            rw [groupHasEmpty_eq_true_iff] at hcheck
            obtain ⟨l0, hl0, hemp⟩ := hcheck
            have hneSlot : swissSlot cfg (swissGroup cfg h1 k' q) l0 ≠ s := by
              intro hEq
              have hd := swissSlot_div cfg (swissGroup cfg h1 k' q) l0 hl0
              rw [hEq] at hd
              exact hdiffGroup hd.symm
            rw [List.getElem?_set_ne (Ne.symm hneSlot)] at hemp
            have ht : groupHasEmpty cfg t (swissGroup cfg h1 k' q) = true :=
              (groupHasEmpty_eq_true_iff cfg t _).2 ⟨l0, hl0, hemp⟩
            rw [hqFalse] at ht; cases ht
        · simp only [hge]
          exact groupHasEmpty_set_nonEmpty cfg t s .tombstone (by simp) _ hqFalse

theorem swiss_lookup_delete_self [DecidableEq K] {cfg : SwissConfig} {h1 : K → Nat}
    {t : Table K V} (hwf : SwissWF cfg h1 t) (k : K) :
    swissLookup cfg h1 (swissSmartDelete cfg h1 t k) k = none := by
  have hwf' := swiss_smartDelete_preserves_wf hwf k
  rw [swiss_lookup_eq_flatLookup hwf', flatLookup_eq_none_iff]
  unfold swissSmartDelete
  cases hfind : swissFind cfg h1 t k with
  | none =>
    have hfl : flatLookup t k = none := by
      rw [← swiss_lookup_eq_flatLookup hwf k]; unfold swissLookup; rw [hfind]; rfl
    exact flatLookup_eq_none_iff.mp hfl
  | some res =>
    obtain ⟨s, v0⟩ := res
    obtain ⟨p, lane, _, _, hl, hs, ht⟩ := swissFindGo_some cfg h1 t k 0 s v0 hfind
    have hslt : s < t.length := by
      rw [hs, hwf.hlen]; exact swissSlot_lt_cap cfg (Nat.mod_lt _ cfg.numGroups_pos) hl
    have ht_eq : t[s]'hslt = .occupied k v0 := by
      rw [List.getElem?_eq_getElem hslt] at ht; exact Option.some.inj ht
    intro idx hi v1
    simp only [List.length_set] at hi
    by_cases hEq : idx = s
    · subst hEq; rw [List.getElem_set_self]; split <;> simp
    · rw [List.getElem_set_ne (Ne.symm hEq)]
      intro hocc
      exact hEq (hwf.nodup idx s hi hslt k v1 v0 hocc ht_eq)

theorem swiss_lookup_delete_other [DecidableEq K] {cfg : SwissConfig} {h1 : K → Nat}
    {t : Table K V} (hwf : SwissWF cfg h1 t) (k k' : K) (hne : k' ≠ k) :
    swissLookup cfg h1 (swissSmartDelete cfg h1 t k) k' = swissLookup cfg h1 t k' := by
  have hwf' := swiss_smartDelete_preserves_wf hwf k
  rw [swiss_lookup_eq_flatLookup hwf', swiss_lookup_eq_flatLookup hwf]
  unfold swissSmartDelete
  cases hfind : swissFind cfg h1 t k with
  | none => rfl
  | some res =>
    obtain ⟨s, v0⟩ := res
    obtain ⟨p, lane, _, _, hl, hs, ht⟩ := swissFindGo_some cfg h1 t k 0 s v0 hfind
    have hslt : s < t.length := by
      rw [hs, hwf.hlen]; exact swissSlot_lt_cap cfg (Nat.mod_lt _ cfg.numGroups_pos) hl
    cases hf : flatLookup t k' with
    | none =>
      rw [flatLookup_eq_none_iff] at hf ⊢
      intro idx hi v1
      simp only [List.length_set] at hi
      by_cases hEq : idx = s
      · subst hEq; rw [List.getElem_set_self]; split <;> simp
      · rw [List.getElem_set_ne (Ne.symm hEq)]; exact hf idx hi v1
    | some v1 =>
      obtain ⟨idx, hlt, hocc⟩ := exists_getElem_of_flatLookup_eq_some hf
      have hneIdx : idx ≠ s := by
        intro heq; subst heq
        rw [List.getElem?_eq_getElem hslt, hocc] at ht; cases ht; exact hne rfl
      have hnd' : NoDupKeys (t.set s (if groupHasEmpty cfg t (s / cfg.groupSize) then .empty else .tombstone)) := by
        have := hwf'.nodup
        unfold swissSmartDelete at this
        rw [hfind] at this
        exact this
      exact flatLookup_eq_some_of_getElem hnd' (idx := idx) (by simp [hlt])
        (by rw [List.getElem_set_ne (Ne.symm hneIdx)]; exact hocc)

/-! ### 4. Executable `#guard` Sanity Checks -/

private def swissTestCfg : SwissConfig := ⟨3, 8, by decide⟩
private def swissTestH1 (k : Nat) : Nat := (k * 2654435761) >>> 24

#guard ((List.range 8).map (fun p => (5 + tri p) % 8)).eraseDups.length == 8
#guard ((List.range 16).map (fun p => (9 + tri p) % 16)).eraseDups.length == 16

private def sampleCtrlWord : Nat :=
  0x80 + (0xFE <<< 8) + (0x00 <<< 16) + (0x7F <<< 24) +
  (0x80 <<< 32) + (0x01 <<< 40) + (0xFE <<< 48) + (0x42 <<< 56)

#guard (sampleCtrlWord &&& (SWISS_MSB_MASK ^^^ ((sampleCtrlWord <<< 1) &&& SWISS_MSB_MASK))) ==
       ((0x80 : Nat) + (0x80 <<< 32))
#guard (sampleCtrlWord &&& SWISS_MSB_MASK) ==
       ((0x80 : Nat) + (0x80 <<< 8) + (0x80 <<< 32) + (0x80 <<< 48))

private def swissRunTest (cfg : SwissConfig) : Bool :=
  let t0 : Table Nat Nat := swissEmpty cfg
  let t1 := (List.range 56).foldl (fun acc k =>
    match swissInsert cfg swissTestH1 acc k (k * 10 + 3) with
    | some t' => t'
    | none => acc) t0
  let ok1 := (List.range 56).all (fun k => swissLookup cfg swissTestH1 t1 k == some (k * 10 + 3))
  let okMiss := (List.range 20).all (fun k => swissLookup cfg swissTestH1 t1 (1000 + k) == none)
  let t2 := (List.range 28).foldl (fun acc k => swissSmartDelete cfg swissTestH1 acc (k * 2)) t1
  let ok2 := (List.range 56).all (fun k =>
    swissLookup cfg swissTestH1 t2 k == (if k % 2 == 0 then none else some (k * 10 + 3)))
  let t3 := (List.range 14).foldl (fun acc k =>
    match swissInsert cfg swissTestH1 acc (k * 2) (k * 100) with
    | some t' => t'
    | none => acc) t2
  let ok3 := (List.range 56).all (fun k =>
    let expected :=
      if k % 2 == 1 then some (k * 10 + 3)
      else if k < 28 then some ((k / 2) * 100)
      else none
    swissLookup cfg swissTestH1 t3 k == expected)
  ok1 && okMiss && ok2 && ok3

#guard swissRunTest swissTestCfg == true
#guard swissRunTest ⟨2, 16, by decide⟩ == true

end OpenAddr

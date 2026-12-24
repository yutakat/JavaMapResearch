/-!
Formal verification of Wide Arena-ART node variants (`WideArenaArtMap`):
1. Sorted SIMD / SWAR lane lookup (`Node8` 64-bit SWAR, `Node32` 256-bit AVX2,
   `Node64V` 2×256-bit AVX2) with zero-padded unused lanes — including the subtle
   `b = 0` virtual terminator case.
2. 256-bit Bitmap + precomputed 4-word `prefixCnt` + `POPCNT` rank lookup
   (`Node64Popcnt`, `Node128Popcnt`): exact equivalence to global sorted rank,
   strict monotonicity, and in-bounds guarantees.
-/

namespace Art.WideNodes

/-! ### 1. Sorted Zero-Padded SIMD / SWAR Lane Lookup (`Node8`, `Node32`, `Node64V`) -/

/-- A fixed-width sorted key/child lane table (`W = 8, 32, or 64`) where:
    - Lanes `0 .. cnt-1` hold strictly ascending keys with non-zero children.
    - Unused lanes `cnt .. W-1` hold key `0` and child `0` (`TAG_EMPTY`). -/
structure SortedLaneTable (W : Nat) where
  cnt : Nat
  hCnt : cnt ≤ W
  keys : Fin W → UInt8
  children : Fin W → Nat
  hSorted : ∀ (i j : Fin W), i.val < j.val → j.val < cnt → keys i < keys j
  hUnusedKey : ∀ (i : Fin W), cnt ≤ i.val → keys i = 0
  hUnusedChild : ∀ (i : Fin W), cnt ≤ i.val → children i = 0

/-- Exact specification: search only the valid prefix `0 .. cnt-1`. -/
def specLookupAux {W : Nat} (t : SortedLaneTable W) (b : UInt8) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if h : n < W then
      let prev := specLookupAux t b n
      if prev ≠ 0 then prev
      else if t.keys ⟨n, h⟩ == b then t.children ⟨n, h⟩
      else 0
    else 0

/-- First matching lane across ALL `W` lanes (`0 .. W-1`), modeling `tzcnt(mask)` on
    SWAR (`Node8`), 256-bit AVX2 (`Node32`), or 2×256-bit AVX2 (`Node64V`). -/
def firstMatchFrom {W : Nat} (t : SortedLaneTable W) (b : UInt8) (idx : Nat) : Nat :=
  if h : idx < W then
    if t.keys ⟨idx, h⟩ == b then t.children ⟨idx, h⟩
    else firstMatchFrom t b (idx + 1)
  else 0
termination_by W - idx

def simdLookup {W : Nat} (t : SortedLaneTable W) (b : UInt8) : Nat :=
  firstMatchFrom t b 0

/-- Linear scan over ONLY valid lanes `0 .. cnt-1`. -/
def validScanFrom {W : Nat} (t : SortedLaneTable W) (b : UInt8) (idx : Nat) : Nat :=
  if h : idx < t.cnt then
    if t.keys ⟨idx, Nat.lt_of_lt_of_le h t.hCnt⟩ == b then
      t.children ⟨idx, Nat.lt_of_lt_of_le h t.hCnt⟩
    else validScanFrom t b (idx + 1)
  else 0
termination_by t.cnt - idx

def validLookup {W : Nat} (t : SortedLaneTable W) (b : UInt8) : Nat :=
  validScanFrom t b 0

theorem firstMatchFrom_eq_zero_of_ge_cnt {W : Nat} (t : SortedLaneTable W) (b : UInt8)
    (idx : Nat) (hge : t.cnt ≤ idx) :
    firstMatchFrom t b idx = 0 := by
  unfold firstMatchFrom
  split
  · rename_i hlt
    split
    · exact t.hUnusedChild ⟨idx, hlt⟩ hge
    · exact firstMatchFrom_eq_zero_of_ge_cnt t b (idx + 1) (Nat.le_succ_of_le hge)
  · rfl
termination_by W - idx

theorem firstMatchFrom_eq_validScanFrom {W : Nat} (t : SortedLaneTable W) (b : UInt8)
    (idx : Nat) :
    firstMatchFrom t b idx = validScanFrom t b idx := by
  by_cases hlt : idx < t.cnt
  · have hW : idx < W := Nat.lt_of_lt_of_le hlt t.hCnt
    rw [firstMatchFrom, validScanFrom]
    simp only [hW, hlt, ↓reduceDIte]
    split
    · rfl
    · exact firstMatchFrom_eq_validScanFrom t b (idx + 1)
  · have hge : t.cnt ≤ idx := Nat.le_of_not_lt hlt
    rw [validScanFrom]
    simp only [hlt, ↓reduceDIte]
    exact firstMatchFrom_eq_zero_of_ge_cnt t b idx hge
termination_by W - idx

/-- Theorem 1: Unmasked `tzcnt`-style SIMD/SWAR lookup across all `W` lanes (`8`, `32`, or `64`)
    is 100% equivalent to exact lookup over only valid lanes `0 .. cnt-1` — even for `b = 0`! -/
theorem simdLookup_eq_validLookup {W : Nat} (t : SortedLaneTable W) (b : UInt8) :
    simdLookup t b = validLookup t b :=
  firstMatchFrom_eq_validScanFrom t b 0

/-! ### 2. 256-Bit Bitmap + Precomputed 4-Word `prefixCnt` + `POPCNT` (`Node64P` / `Node128P`) -/

/-- Number of set bits in `bm` strictly below `limit`. -/
def countBelow (bm : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countBelow bm n + (if bm n then 1 else 0)

/-- Number of set bits in `bm` in the half-open interval `[lo, lo + len)`. -/
def countRange (bm : Nat → Bool) (lo : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => countRange bm lo len + (if bm (lo + len) then 1 else 0)

theorem countBelow_add (bm : Nat → Bool) (lo len : Nat) :
    countBelow bm (lo + len) = countBelow bm lo + countRange bm lo len := by
  induction len with
  | zero => simp [countRange]
  | succ k ih =>
    rw [Nat.add_succ, countBelow, countRange, ih, Nat.add_assoc]

/-- Word-level precomputed prefix popcount (`prefixCnt[w]` for `w ∈ {0, 1, 2, 3}`). -/
def wordPrefixCnt (bm : Nat → Bool) (w : Nat) : Nat :=
  countBelow bm (64 * w)

/-- Intra-word popcount of bits `< bit` inside 64-bit word `w`, modeling
    `Long.bitCount(bm[w] & ((1L << bit) - 1L))`. -/
def intraWordPopcnt (bm : Nat → Bool) (w bit : Nat) : Nat :=
  countRange bm (64 * w) bit

/-- O(1) branchless rank computation: `prefixCnt[b >>> 6] + popcnt(bm[b >>> 6] & ((1L << (b & 63)) - 1))`. -/
def fastPopcntRank (bm : Nat → Bool) (b : Nat) : Nat :=
  wordPrefixCnt bm (b / 64) + intraWordPopcnt bm (b / 64) (b % 64)

/-- Theorem 2: The single-`POPCNT` rank formula equals the exact global sorted rank `countBelow bm b`. -/
theorem fastPopcntRank_eq_countBelow (bm : Nat → Bool) (b : Nat) :
    fastPopcntRank bm b = countBelow bm b := by
  unfold fastPopcntRank wordPrefixCnt intraWordPopcnt
  rw [← countBelow_add, Nat.div_add_mod]

theorem countBelow_mono_le (bm : Nat → Bool) {a b : Nat} (hle : a ≤ b) :
    countBelow bm a ≤ countBelow bm b := by
  induction hle with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [countBelow]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- Theorem 3: For any two present bytes `a < b`, their `POPCNT` ranks are strictly increasing
    (proving `children[rank]` is strictly sorted in ascending byte order). -/
theorem fastPopcntRank_strict_mono (bm : Nat → Bool) {a b : Nat}
    (hlt : a < b) (ha : bm a = true) :
    fastPopcntRank bm a < fastPopcntRank bm b := by
  rw [fastPopcntRank_eq_countBelow, fastPopcntRank_eq_countBelow]
  have h1 : countBelow bm a < countBelow bm (a + 1) := by
    simp [countBelow, ha]
  exact Nat.lt_of_lt_of_le h1 (countBelow_mono_le bm hlt)

/-- Theorem 4: Every present byte `b < 256` maps to an in-bounds index `< totalPopcnt`. -/
theorem fastPopcntRank_lt_total (bm : Nat → Bool) {b : Nat}
    (hb : b < 256) (hset : bm b = true) :
    fastPopcntRank bm b < countBelow bm 256 := by
  rw [fastPopcntRank_eq_countBelow]
  have h1 : countBelow bm b < countBelow bm (b + 1) := by
    simp [countBelow, hset]
  exact Nat.lt_of_lt_of_le h1 (countBelow_mono_le bm hb)

/-- Setting a previously absent bit `k` shifts every rank `> k` by `+1` and leaves ranks `≤ k` unchanged. -/
def setBit (bm : Nat → Bool) (k : Nat) : Nat → Bool :=
  fun i => if i == k then true else bm i

theorem countBelow_setBit_le (bm : Nat → Bool) {k x : Nat} (hle : x ≤ k) :
    countBelow (setBit bm k) x = countBelow bm x := by
  induction x with
  | zero => rfl
  | succ n ih =>
    have hlt : n < k := Nat.lt_of_succ_le hle
    have hne : (n == k) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
    simp only [countBelow, setBit, hne, Bool.false_eq_true, ↓reduceIte]
    rw [ih (Nat.le_of_lt hlt)]

/-- Theorem 5: Inserting a new byte `k` into a `Node64P`/`Node128P` bitmap increments `rank(x)` by
    exactly `+1` for all `x > k` and leaves `rank(x)` unchanged for all `x ≤ k` — proving
    shifting `children[rank(k) .. cnt-1]` right by 1 preserves exact child lookup for all bytes! -/
theorem countBelow_setBit_gt (bm : Nat → Bool) {k x : Nat}
    (habs : bm k = false) (hgt : k < x) :
    countBelow (setBit bm k) x = countBelow bm x + 1 := by
  induction x with
  | zero => cases hgt
  | succ n ih =>
    by_cases hkn : k = n
    · subst hkn
      simp only [countBelow, setBit, beq_self_eq_true, ↓reduceIte, habs, Bool.false_eq_true, Nat.add_zero]
      rw [countBelow_setBit_le bm (Nat.le_refl k)]
    · have hlt : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hgt) hkn
      have hne : (n == k) = false := beq_false_of_ne (Ne.symm hkn)
      simp only [countBelow, setBit, hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih hlt]
      omega

end Art.WideNodes

/-
  Art/Key.lean

  Order-preserving unsigned byte-sequence key model for the Adaptive Radix Tree
  (Leis, Kemper, Neumann, ICDE 2013).
-/

namespace Art

/-- Unsigned byte sequence (zero-padded past end of key). -/
abbrev KeyBytes := List Nat

/-- Reads byte `i` of `kb`, returning `0` past the end of `kb`. -/
def byteAt (kb : KeyBytes) (i : Nat) : Nat :=
  (kb[i]?).getD 0

/-- Every byte in `kb` is in `[0, 255]`. -/
def ValidBytes (kb : KeyBytes) : Prop :=
  ∀ i (hi : i < kb.length), kb[i] < 256

theorem byteAt_lt_256 {kb : KeyBytes} (hv : ValidBytes kb) (i : Nat) :
    byteAt kb i < 256 := by
  unfold byteAt
  cases Nat.lt_or_ge i kb.length with
  | inl hlt =>
    rw [List.getElem?_eq_getElem hlt]
    exact hv i hlt
  | inr hge =>
    rw [List.getElem?_eq_none hge]
    decide

theorem byteAt_of_ge_length (kb : KeyBytes) {i : Nat} (hge : kb.length ≤ i) :
    byteAt kb i = 0 := by
  unfold byteAt
  rw [List.getElem?_eq_none hge]
  rfl

/-- An encoder `enc : K → KeyBytes` is byte-injective iff distinct keys differ at some byte index. -/
def ByteInjective (enc : K → KeyBytes) : Prop :=
  ∀ k1 k2, (∀ i, byteAt (enc k1) i = byteAt (enc k2) i) → k1 = k2

/-- Checks whether `kb` agrees with prefix `pfx` starting at offset `depth`. -/
def prefixMatches (kb pfx : KeyBytes) (depth : Nat) : Bool :=
  (List.range pfx.length).all (fun i => byteAt kb (depth + i) == (pfx[i]?).getD 0)

theorem prefixMatches_iff {kb pfx : KeyBytes} {depth : Nat} :
    prefixMatches kb pfx depth = true ↔
      ∀ i (hi : i < pfx.length), byteAt kb (depth + i) = pfx[i] := by
  unfold prefixMatches
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have hmem : i ∈ List.range pfx.length := List.mem_range.mpr hi
    have hb := h i hmem
    rw [List.getElem?_eq_getElem hi] at hb
    exact beq_iff_eq.mp hb
  · intro h i hi
    have hlt : i < pfx.length := List.mem_range.mp hi
    rw [List.getElem?_eq_getElem hlt]
    exact beq_iff_eq.mpr (h i hlt)

/-- Checks the first `min 8 pfx.length` bytes (inline `prefix8` optimistic check). -/
def prefix8Matches (kb pfx : KeyBytes) (depth : Nat) : Bool :=
  prefixMatches kb (pfx.take 8) depth

theorem prefix8Matches_of_prefixMatches {kb pfx : KeyBytes} {depth : Nat}
    (hm : prefixMatches kb pfx depth = true) :
    prefix8Matches kb pfx depth = true := by
  unfold prefix8Matches
  rw [prefixMatches_iff] at hm ⊢
  intro i hi
  have hlt : i < pfx.length := by
    rw [List.length_take] at hi
    omega
  rw [List.getElem_take]
  exact hm i hlt

/-- Extracts `len` bytes from `kb` starting at `depth`. -/
def sliceBytes (kb : KeyBytes) (depth len : Nat) : KeyBytes :=
  (List.range len).map (fun i => byteAt kb (depth + i))

theorem sliceBytes_length (kb : KeyBytes) (depth len : Nat) :
    (sliceBytes kb depth len).length = len := by
  simp [sliceBytes]

theorem sliceBytes_getElem (kb : KeyBytes) (depth len i : Nat) (hi : i < (sliceBytes kb depth len).length) :
    (sliceBytes kb depth len)[i] = byteAt kb (depth + i) := by
  simp [sliceBytes]

theorem sliceBytes_valid {kb : KeyBytes} (hv : ValidBytes kb) (depth len : Nat) :
    ValidBytes (sliceBytes kb depth len) := by
  intro i hi
  rw [sliceBytes_getElem]
  exact byteAt_lt_256 hv (depth + i)

/-- Finds the first byte index `i ∈ [depth, bound)` where `kb1` and `kb2` differ. -/
def firstDiffByteGo (kb1 kb2 : KeyBytes) (depth bound : Nat) : Option Nat :=
  if depth < bound then
    if byteAt kb1 depth == byteAt kb2 depth then
      firstDiffByteGo kb1 kb2 (depth + 1) bound
    else
      some depth
  else
    none
termination_by bound - depth

def firstDiffByte (kb1 kb2 : KeyBytes) (depth : Nat) : Option Nat :=
  firstDiffByteGo kb1 kb2 depth (max kb1.length kb2.length)

theorem firstDiffByteGo_spec {kb1 kb2 : KeyBytes} {depth bound d : Nat}
    (hf : firstDiffByteGo kb1 kb2 depth bound = some d) :
    depth ≤ d ∧ d < bound ∧
    (∀ i, depth ≤ i → i < d → byteAt kb1 i = byteAt kb2 i) ∧
    byteAt kb1 d ≠ byteAt kb2 d := by
  unfold firstDiffByteGo at hf
  split at hf
  · rename_i hlt
    by_cases heq : byteAt kb1 depth = byteAt kb2 depth
    · have hbe : (byteAt kb1 depth == byteAt kb2 depth) = true := beq_iff_eq.mpr heq
      simp only [hbe, ↓reduceIte] at hf
      obtain ⟨hle, hdb, hall, hne⟩ := firstDiffByteGo_spec hf
      refine ⟨by omega, hdb, ?_, hne⟩
      intro i hi1 hi2
      by_cases hid : i = depth
      · subst hid; exact heq
      · exact hall i (by omega) hi2
    · have hbe : (byteAt kb1 depth == byteAt kb2 depth) = false := beq_false_of_ne heq
      simp only [hbe, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hf
      subst hf
      exact ⟨Nat.le_refl _, hlt, fun _ h1 h2 => absurd h1 (by omega), heq⟩
  · cases hf
termination_by bound - depth

theorem firstDiffByteGo_none_spec {kb1 kb2 : KeyBytes} {depth bound : Nat}
    (hf : firstDiffByteGo kb1 kb2 depth bound = none) :
    ∀ i, depth ≤ i → i < bound → byteAt kb1 i = byteAt kb2 i := by
  intro i h1 h2
  unfold firstDiffByteGo at hf
  have hlt : depth < bound := by omega
  simp only [hlt, ↓reduceIte] at hf
  by_cases heq : byteAt kb1 depth = byteAt kb2 depth
  · have hbe : (byteAt kb1 depth == byteAt kb2 depth) = true := beq_iff_eq.mpr heq
    simp only [hbe, ↓reduceIte] at hf
    by_cases hid : i = depth
    · subst hid; exact heq
    · exact firstDiffByteGo_none_spec hf i (by omega) h2
  · have hbe : (byteAt kb1 depth == byteAt kb2 depth) = false := beq_false_of_ne heq
    simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hf
    cases hf
termination_by bound - depth

/-- If two byte-distinct keys agree on `[0, depth)`, `firstDiffByte` returns `some d` with `d ≥ depth`. -/
theorem firstDiffByte_some_of_ne {K : Type} {enc : K → KeyBytes} (hinj : ByteInjective enc)
    {k1 k2 : K} (hne : k1 ≠ k2) {depth : Nat}
    (hpre : ∀ i, i < depth → byteAt (enc k1) i = byteAt (enc k2) i) :
    ∃ d, firstDiffByte (enc k1) (enc k2) depth = some d ∧
      depth ≤ d ∧
      (∀ i, depth ≤ i → i < d → byteAt (enc k1) i = byteAt (enc k2) i) ∧
      byteAt (enc k1) d ≠ byteAt (enc k2) d := by
  unfold firstDiffByte
  cases hf : firstDiffByteGo (enc k1) (enc k2) depth (max (enc k1).length (enc k2).length) with
  | some d =>
    obtain ⟨hle, _, hall, hdiff⟩ := firstDiffByteGo_spec hf
    exact ⟨d, rfl, hle, hall, hdiff⟩
  | none =>
    exfalso
    apply hne
    apply hinj
    intro i
    cases Nat.lt_or_ge i depth with
    | inl hlt => exact hpre i hlt
    | inr hge =>
      cases Nat.lt_or_ge i (max (enc k1).length (enc k2).length) with
      | inl hlt2 => exact firstDiffByteGo_none_spec hf i hge hlt2
      | inr hge2 =>
        have h1 : (enc k1).length ≤ i := by omega
        have h2 : (enc k2).length ≤ i := by omega
        rw [byteAt_of_ge_length _ h1, byteAt_of_ge_length _ h2]

/-- Lexicographical order on unsigned byte sequences up to `bound`. -/
def bytesLt (kb1 kb2 : KeyBytes) : Prop :=
  ∃ d, (∀ i, i < d → byteAt kb1 i = byteAt kb2 i) ∧ byteAt kb1 d < byteAt kb2 d

end Art

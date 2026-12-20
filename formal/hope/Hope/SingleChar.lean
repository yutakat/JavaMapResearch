import Hope.BitCode

namespace Hope

/-- A payload byte in `1..255` (`0` is reserved for virtual `END_OF_KEY`). -/
abbrev PayloadByte := { b : Nat // 1 ≤ b ∧ b < 256 }

/-- A byte-encoded string key (no embedded `0` bytes; fast-ASCII or escaped UTF-8). -/
abbrev Key := List PayloadByte

/-- Strict lexicographic ordering on `Key`. -/
def keyLt : Key → Key → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | a :: as, b :: bs => a.val < b.val ∨ (a = b ∧ keyLt as bs)

/-- Convert a `Key` into a `0`-terminated rank stream over `Fin 256`. -/
def keyToRanks : Key → List (Fin 256)
  | [] => [⟨0, by omega⟩]
  | b :: bs => ⟨b.val, b.property.2⟩ :: keyToRanks bs

/-- Single-Char HOPE encoding: encode the `0`-terminated rank stream using `OPCodebook 256`. -/
def singleCharEncode (cb : OPCodebook 256) (k : Key) : Bits :=
  encodeRanks cb (keyToRanks k)

/-- `0`-termination converts `keyLt` into `finListLt` with NO prefix ambiguity. -/
theorem keyToRanks_lt_iff (k1 k2 : Key) :
    keyLt k1 k2 ↔ finListLt (keyToRanks k1) (keyToRanks k2) := by
  induction k1 generalizing k2 with
  | nil =>
    cases k2 with
    | nil => simp [keyLt, keyToRanks, finListLt]
    | cons b bs =>
      have hb : 0 < b.val := by have := b.property.1; omega
      simp [keyLt, keyToRanks, finListLt, hb]
  | cons a as ih =>
    cases k2 with
    | nil =>
      have ha0 : a.val ≠ 0 := by have := a.property.1; omega
      simp [keyLt, keyToRanks, finListLt, ha0]
    | cons b bs =>
      simp only [keyLt, keyToRanks, finListLt]
      constructor
      · intro h
        rcases h with hlt | ⟨heq, htail⟩
        · exact Or.inl hlt
        · subst heq
          exact Or.inr ⟨rfl, (ih bs).mp htail⟩
      · intro h
        rcases h with hlt | ⟨heq, htail⟩
        · exact Or.inl hlt
        · have hab : a = b := Subtype.ext (congrArg Fin.val heq)
          subst hab
          exact Or.inr ⟨rfl, (ih bs).mpr htail⟩

/-- Distinct keys produce strictly non-prefix rank streams (because `END = 0` occurs ONLY at the end). -/
theorem singleCharEncode_not_prefix (cb : OPCodebook 256) {k1 k2 : Key} (hne : k1 ≠ k2) :
    ¬ isPrefix (singleCharEncode cb k1) (singleCharEncode cb k2) := by
  unfold singleCharEncode
  induction k1 generalizing k2 with
  | nil =>
    cases k2 with
    | nil => exact absurd rfl hne
    | cons b bs =>
      simp only [keyToRanks, encodeRanks, List.append_nil]
      intro hp
      have hneRank : (⟨0, by omega⟩ : Fin 256) ≠ ⟨b.val, b.property.2⟩ := by
        intro h
        have hv : 0 = b.val := congrArg Fin.val h
        have := b.property.1
        omega
      -- `code 0` is a prefix of `code b ++ rest`; hence one of `code 0`, `code b` is a prefix of the other!
      have aux : ∀ p q r : Bits, isPrefix p (q ++ r) → isPrefix p q ∨ isPrefix q p := by
        intro p q r
        induction p generalizing q with
        | nil => intro _; exact Or.inl trivial
        | cons x xs ihp =>
          cases q with
          | nil => intro _; exact Or.inr trivial
          | cons y ys =>
            intro hpx
            rcases hpx with ⟨hxy, htail⟩
            subst hxy
            rcases ihp ys htail with h1 | h2
            · exact Or.inl ⟨rfl, h1⟩
            · exact Or.inr ⟨rfl, h2⟩
      rcases aux _ _ _ hp with h1 | h2
      · exact cb.prefixFree _ _ hneRank h1
      · exact cb.prefixFree _ _ (Ne.symm hneRank) h2
  | cons a as ih =>
    cases k2 with
    | nil =>
      simp only [keyToRanks, encodeRanks, List.append_nil]
      intro hp
      have hneRank : (⟨a.val, a.property.2⟩ : Fin 256) ≠ ⟨0, by omega⟩ := by
        intro h
        have hv : a.val = 0 := congrArg Fin.val h
        have := a.property.1
        omega
      have aux : ∀ p q r : Bits, isPrefix (p ++ r) q → isPrefix p q ∨ isPrefix q p := by
        intro p q r
        induction p generalizing q with
        | nil => intro _; exact Or.inl trivial
        | cons x xs ihp =>
          cases q with
          | nil => intro h; cases h
          | cons y ys =>
            intro hpx
            rcases hpx with ⟨hxy, htail⟩
            subst hxy
            rcases ihp ys htail with h1 | h2
            · exact Or.inl ⟨rfl, h1⟩
            · exact Or.inr ⟨rfl, h2⟩
      rcases aux _ _ _ hp with h1 | h2
      · exact cb.prefixFree _ _ hneRank h1
      · exact cb.prefixFree _ _ (Ne.symm hneRank) h2
    | cons b bs =>
      simp only [keyToRanks, encodeRanks]
      by_cases hab : a = b
      · subst hab
        intro hp
        have htail : isPrefix (encodeRanks cb (keyToRanks as)) (encodeRanks cb (keyToRanks bs)) := by
          have drop : ∀ p r s : Bits, isPrefix (p ++ r) (p ++ s) → isPrefix r s := by
            intro p r s
            induction p with
            | nil => exact id
            | cons x xs ihp => intro h; exact ihp h.2
          exact drop _ _ _ hp
        have hne' : as ≠ bs := fun h => hne (congrArg (List.cons a) h)
        exact ih hne' htail
      · intro hp
        have hneRank : (⟨a.val, a.property.2⟩ : Fin 256) ≠ ⟨b.val, b.property.2⟩ := by
          intro h
          exact hab (Subtype.ext (congrArg Fin.val h))
        have aux : ∀ p r q s : Bits, isPrefix (p ++ r) (q ++ s) → isPrefix p q ∨ isPrefix q p := by
          intro p r q s
          induction p generalizing q with
          | nil => intro _; exact Or.inl trivial
          | cons x xs ihp =>
            cases q with
            | nil => intro _; exact Or.inr trivial
            | cons y ys =>
              intro hpx
              rcases hpx with ⟨hxy, htail⟩
              subst hxy
              rcases ihp ys htail with h1 | h2
              · exact Or.inl ⟨rfl, h1⟩
              · exact Or.inr ⟨rfl, h2⟩
        rcases aux _ _ _ _ hp with h1 | h2
        · exact cb.prefixFree _ _ hneRank h1
        · exact cb.prefixFree _ _ (Ne.symm hneRank) h2

/-- Single-Char HOPE Theorem 1: exact order preservation on raw bitstrings. -/
theorem singleCharEncode_lt_iff (cb : OPCodebook 256) (k1 k2 : Key) :
    keyLt k1 k2 ↔ bitsLt (singleCharEncode cb k1) (singleCharEncode cb k2) := by
  rw [keyToRanks_lt_iff, encodeRanks_lt_iff]
  rfl

/-- Single-Char HOPE Theorem 2: exact order preservation AFTER zero-padding to byte boundaries!
    This justifies storing HOPE-compressed byte keys directly inside ART's byte-oriented trie. -/
theorem singleCharEncode_padded_lt_of_lt (cb : OPCodebook 256) {k1 k2 : Key} (hlt : keyLt k1 k2) :
    bitsLt (padToByte (singleCharEncode cb k1)) (padToByte (singleCharEncode cb k2)) := by
  have hne : k1 ≠ k2 := by
    intro heq
    subst heq
    have : bitsLt (singleCharEncode cb k1) (singleCharEncode cb k1) :=
      (singleCharEncode_lt_iff cb k1 k1).mp hlt
    exact bitsLt_irrefl _ this
  exact padToByte_lt_of_not_prefix
    ((singleCharEncode_lt_iff cb k1 k2).mp hlt)
    (singleCharEncode_not_prefix cb hne)

theorem keyToRanks_injective {k1 k2 : Key} (hr : keyToRanks k1 = keyToRanks k2) : k1 = k2 := by
  induction k1 generalizing k2 with
  | nil =>
    cases k2 with
    | nil => rfl
    | cons b bs =>
      simp only [keyToRanks, List.cons.injEq] at hr
      have hv : 0 = b.val := congrArg Fin.val hr.1
      have := b.property.1
      omega
  | cons a as ih =>
    cases k2 with
    | nil =>
      simp only [keyToRanks, List.cons.injEq] at hr
      have hv : a.val = 0 := congrArg Fin.val hr.1
      have := a.property.1
      omega
    | cons b bs =>
      simp only [keyToRanks, List.cons.injEq] at hr
      have hab : a = b := Subtype.ext (congrArg Fin.val hr.1)
      rw [hab, ih hr.2]

/-- Single-Char HOPE Theorem 3: lossless injectivity (guarantees unique decoding). -/
theorem singleCharEncode_injective (cb : OPCodebook 256) {k1 k2 : Key}
    (h : singleCharEncode cb k1 = singleCharEncode cb k2) : k1 = k2 :=
  keyToRanks_injective (encodeRanks_injective cb h)

end Hope

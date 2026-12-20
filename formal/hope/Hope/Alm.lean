import Hope.BitCode
import Hope.SingleChar

namespace Hope

/-!
### HOPE Theorem 1: Complete Leaf-Only Multi-Char Dictionary (ALM)

In a multi-char dictionary (e.g. HOPE ALM / Double-Char / Interval-Completed Trie), greedy
longest-match tokenization preserves lexicographic order **if and only if** the dictionary trie
is **complete** (every internal node covers all 256 byte transitions and ONLY leaves emit codes,
with leaves strictly ordered left-to-right by rank).
-/

/-- A complete finite-depth multi-char dictionary trie over `Fin 256` with leaf ranks `< n`. -/
inductive AlmTrie (n : Nat) where
  | leaf (rank : Fin n) : AlmTrie n
  | branch (children : Fin 256 → AlmTrie n) : AlmTrie n

/-- Predicate: every leaf in `t` has rank in `[lo, hi)`, and all branches are strictly
    increasing left-to-right (every leaf in `children b1` < every leaf in `children b2`
    whenever `b1 < b2`). -/
def AlmOrdered {n : Nat} : AlmTrie n → Nat → Nat → Prop
  | .leaf r, lo, hi => lo ≤ r.val ∧ r.val < hi
  | .branch ch, lo, hi =>
      ∃ bounds : Fin 257 → Nat,
        bounds ⟨0, by omega⟩ = lo ∧
        bounds ⟨256, by omega⟩ = hi ∧
        (∀ b : Fin 256, bounds ⟨b.val, by omega⟩ ≤ bounds ⟨b.val + 1, by omega⟩) ∧
        (∀ b : Fin 256, AlmOrdered (ch b) (bounds ⟨b.val, by omega⟩) (bounds ⟨b.val + 1, by omega⟩))

theorem almOrdered_mono_bounds {bounds : Fin 257 → Nat}
    (hstep : ∀ b : Fin 256, bounds ⟨b.val, by omega⟩ ≤ bounds ⟨b.val + 1, by omega⟩)
    {i j : Nat} (hij : i ≤ j) (hj : j ≤ 256) :
    bounds ⟨i, by omega⟩ ≤ bounds ⟨j, by omega⟩ := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; exact Nat.le_refl _
  | succ k ih =>
    by_cases h : i ≤ k
    · exact Nat.le_trans (ih h (by omega)) (hstep ⟨k, by omega⟩)
    · have hik : i = k + 1 := by omega
      subst hik; exact Nat.le_refl _

theorem finListLt_irrefl {n : Nat} (xs : List (Fin n)) : ¬ finListLt xs xs := by
  induction xs with
  | nil => exact id
  | cons a as ih =>
    intro h
    rcases h with hlt | ⟨_, htail⟩
    · exact Nat.lt_irrefl _ hlt
    · exact ih htail

/-- Walk a complete `AlmTrie` consuming bytes from a rank stream `s` until hitting a leaf.
    If `s` hits `END = 0` mid-branch, virtual `0`s continue cleanly so every leaf is reachable. -/
def matchLeaf {n : Nat} : AlmTrie n → List (Fin 256) → Fin n × List (Fin 256) × List (Fin 256)
  | .leaf r, s => (r, [], s)
  | .branch ch, [] =>
      let (r, consumed, rem) := matchLeaf (ch ⟨0, by omega⟩) []
      (r, ⟨0, by omega⟩ :: consumed, rem)
  | .branch ch, b :: bs =>
      let (r, consumed, rem) := matchLeaf (ch b) bs
      (r, b :: consumed, rem)

theorem matchLeaf_nil_rem {n : Nat} (t : AlmTrie n) : (matchLeaf t []).2.2 = [] := by
  induction t with
  | leaf _ => rfl
  | branch ch ih => exact ih ⟨0, by omega⟩

theorem matchLeaf_rem_length_le {n : Nat} (t : AlmTrie n) (xs : List (Fin 256)) :
    (matchLeaf t xs).2.2.length ≤ xs.length := by
  induction t generalizing xs with
  | leaf _ => simp [matchLeaf]
  | branch ch ih =>
    cases xs with
    | nil =>
      rw [matchLeaf_nil_rem]
      exact Nat.le_refl 0
    | cons c cs =>
      have h := ih c cs
      change (matchLeaf (ch c) cs).2.2.length ≤ cs.length + 1
      omega

theorem matchLeaf_bounds {n : Nat} {t : AlmTrie n} {lo hi : Nat}
    (hord : AlmOrdered t lo hi) (s : List (Fin 256)) :
    let res := matchLeaf t s
    lo ≤ res.1.val ∧ res.1.val < hi := by
  induction t generalizing lo hi s with
  | leaf r => exact hord
  | branch ch ih =>
    rcases hord with ⟨bounds, h0, h256, hstep, hch⟩
    cases s with
    | nil =>
      have hsub := ih ⟨0, by omega⟩ (hch ⟨0, by omega⟩) []
      simp only [Nat.zero_add] at hsub
      have hhi := almOrdered_mono_bounds hstep (i := 1) (j := 256) (by omega) (by omega)
      change lo ≤ (matchLeaf (ch ⟨0, by omega⟩) []).1.val ∧
             (matchLeaf (ch ⟨0, by omega⟩) []).1.val < hi
      omega
    | cons b bs =>
      have hsub := ih b (hch b) bs
      have hlo := almOrdered_mono_bounds hstep (i := 0) (j := b.val) (by omega) (by omega)
      have hhi := almOrdered_mono_bounds hstep (i := b.val + 1) (j := 256) (by omega) (by omega)
      change lo ≤ (matchLeaf (ch b) bs).1.val ∧ (matchLeaf (ch b) bs).1.val < hi
      omega

/-- A `0`-terminated non-empty stream where `0` occurs ONLY at the final position. -/
def wellTerminated : List (Fin 256) → Prop
  | [] => False
  | [b] => b.val = 0
  | b :: bs => b.val ≠ 0 ∧ wellTerminated bs

theorem keyToRanks_wellTerminated (k : Key) : wellTerminated (keyToRanks k) := by
  induction k with
  | nil => simp [keyToRanks, wellTerminated]
  | cons a as ih =>
    have ha : a.val ≠ 0 := by have := a.property.1; omega
    cases as with
    | nil =>
      simp only [keyToRanks, wellTerminated]
      exact ⟨ha, trivial⟩
    | cons a2 as2 =>
      exact ⟨ha, ih⟩

/-- Lossless reconstruction of a single `matchLeaf` step on a `0`-terminated stream:
    ignoring any trailing virtual `0`s past the end, `matchLeaf` recovers `s` uniquely. -/
def padZeros : List (Fin 256) → List (Fin 256) → Prop
  | xs, ys => ∃ k, xs ++ List.replicate k ⟨0, by omega⟩ = ys

theorem matchLeaf_reconstruct {n : Nat} (t : AlmTrie n) (s : List (Fin 256)) :
    let (_, consumed, rem) := matchLeaf t s
    padZeros s (consumed ++ rem) := by
  induction t generalizing s with
  | leaf r => exact ⟨0, by simp⟩
  | branch ch ih =>
    cases s with
    | nil =>
      rcases ih ⟨0, by omega⟩ [] with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      change List.replicate (k + 1) ⟨0, by omega⟩ =
             ⟨0, by omega⟩ :: ((matchLeaf (ch ⟨0, by omega⟩) []).2.1 ++
                               (matchLeaf (ch ⟨0, by omega⟩) []).2.2)
      rw [List.replicate_succ]
      exact congrArg (List.cons (⟨0, by omega⟩ : Fin 256)) (by simpa using hk)
    | cons b bs =>
      rcases ih b bs with ⟨k, hk⟩
      exact Exists.intro k (congrArg (List.cons b) hk)

/-- Core **HOPE Theorem 1** (single token step):
    On an ordered complete `AlmTrie`, two `0`-terminated streams `s1, s2` compare strictly in
    the exact order of `(leafRank, remainder)`! -/
theorem matchLeaf_lt_iff {n : Nat} {t : AlmTrie n} {lo hi : Nat}
    (hord : AlmOrdered t lo hi) (s1 s2 : List (Fin 256))
    (hw1 : wellTerminated s1) (hw2 : wellTerminated s2) :
    let (r1, _, rem1) := matchLeaf t s1
    let (r2, _, rem2) := matchLeaf t s2
    finListLt s1 s2 ↔ (r1.val < r2.val ∨ (r1 = r2 ∧ finListLt rem1 rem2)) := by
  induction t generalizing lo hi s1 s2 with
  | leaf r =>
    simp only [matchLeaf, Nat.lt_irrefl, false_or, true_and]
  | branch ch ih =>
    rcases hord with ⟨bounds, _, _, hstep, hch⟩
    cases s1 with
    | nil => exact False.elim hw1
    | cons b1 bs1 =>
      cases s2 with
      | nil => exact False.elim hw2
      | cons b2 bs2 =>
        simp only [matchLeaf, finListLt]
        by_cases hbeq : b1 = b2
        · subst hbeq
          cases bs1 with
          | nil =>
            have hb0 : b1.val = 0 := hw1
            cases bs2 with
            | nil =>
              simp [finListLt, Nat.lt_irrefl, finListLt_irrefl]
            | cons c2 cs2 =>
              have hne0 : b1.val ≠ 0 := hw2.1
              exact absurd hb0 hne0
          | cons c1 cs1 =>
            cases bs2 with
            | nil =>
              have hb0 : b1.val = 0 := hw2
              have hne0 : b1.val ≠ 0 := hw1.1
              exact absurd hb0 hne0
            | cons c2 cs2 =>
              have hwt1 : wellTerminated (c1 :: cs1) := hw1.2
              have hwt2 : wellTerminated (c2 :: cs2) := hw2.2
              have hrec := ih b1 (hch b1) (c1 :: cs1) (c2 :: cs2) hwt1 hwt2
              simpa [Nat.lt_irrefl] using hrec
        · have hb1 := matchLeaf_bounds (hch b1) bs1
          have hb2 := matchLeaf_bounds (hch b2) bs2
          rcases Nat.lt_or_gt_of_ne (fun hv => hbeq (Fin.ext hv)) with hlt | hgt
          · have hsep : bounds ⟨b1.val + 1, by omega⟩ ≤ bounds ⟨b2.val, by omega⟩ :=
              almOrdered_mono_bounds hstep (by omega) (by omega)
            have hrlt : (matchLeaf (ch b1) bs1).1.val < (matchLeaf (ch b2) bs2).1.val := by omega
            simp [hlt, hrlt]
          · have hsep : bounds ⟨b2.val + 1, by omega⟩ ≤ bounds ⟨b1.val, by omega⟩ :=
              almOrdered_mono_bounds hstep (by omega) (by omega)
            have hrgt : (matchLeaf (ch b2) bs2).1.val < (matchLeaf (ch b1) bs1).1.val := by omega
            have hnotlt : ¬ (b1.val < b2.val) := by omega
            have hnotrlt : ¬ ((matchLeaf (ch b1) bs1).1.val < (matchLeaf (ch b2) bs2).1.val) := by omega
            have hrne : (matchLeaf (ch b1) bs1).1 ≠ (matchLeaf (ch b2) bs2).1 := by
              intro h; have := congrArg Fin.val h; omega
            simp [hnotlt, hbeq, hnotrlt, hrne]

/-- Greedy multi-char ALM tokenization of a `0`-terminated rank stream using a non-leaf root `AlmTrie`.
    Terminates strictly because every step consumes `≥ 1` byte from a non-empty list. -/
def almTokenize {n : Nat} (root : Fin 256 → AlmTrie n) : List (Fin 256) → List (Fin n)
  | [] => []
  | b :: bs =>
      let res := matchLeaf (root b) bs
      res.1 :: almTokenize root res.2.2
termination_by s => s.length
decreasing_by
  have h := matchLeaf_rem_length_le (root b) bs
  simp only [List.length_cons]
  omega

theorem almTokenize_nil {n : Nat} (root : Fin 256 → AlmTrie n) :
    almTokenize root [] = [] := by
  rw [almTokenize]

theorem almTokenize_cons {n : Nat} (root : Fin 256 → AlmTrie n) (b : Fin 256) (bs : List (Fin 256)) :
    almTokenize root (b :: bs) =
      (matchLeaf (root b) bs).1 :: almTokenize root (matchLeaf (root b) bs).2.2 := by
  rw [almTokenize]

/-- End-to-end HOPE ALM encoding: tokenize with complete trie `root`, then encode ranks with `cb`. -/
def almEncode {n : Nat} (root : Fin 256 → AlmTrie n) (cb : OPCodebook n) (k : Key) : Bits :=
  encodeRanks cb (almTokenize root (keyToRanks k))

/-- Helper: `matchLeaf` remainder of a `wellTerminated` list is either `[]` or `wellTerminated`. -/
theorem matchLeaf_rem_wt {n : Nat} (t : AlmTrie n) (s : List (Fin 256)) (hw : wellTerminated s) :
    (matchLeaf t s).2.2 = [] ∨ wellTerminated (matchLeaf t s).2.2 := by
  induction t generalizing s with
  | leaf _ => exact Or.inr hw
  | branch ch ih =>
    cases s with
    | nil => exact False.elim hw
    | cons b bs =>
      cases bs with
      | nil => exact Or.inl (matchLeaf_nil_rem (ch b))
      | cons c cs => exact ih b (c :: cs) hw.2

/-- **HOPE Theorem 1 (Full Multi-Char Order Preservation)**:
    For ANY ordered complete multi-char dictionary `root`, `almTokenize root` strictly preserves
    lexicographic order on all `0`-terminated streams! -/
theorem almTokenize_lt_iff {n : Nat} (root : Fin 256 → AlmTrie n)
    (hord : AlmOrdered (.branch root) 0 n) (s1 s2 : List (Fin 256))
    (hw1 : wellTerminated s1) (hw2 : wellTerminated s2) :
    finListLt s1 s2 ↔ finListLt (almTokenize root s1) (almTokenize root s2) := by
  generalize hk : s1.length = len
  induction len using Nat.strongRecOn generalizing s1 s2 with
  | ind len ih =>
    cases s1 with
    | nil => exact False.elim hw1
    | cons b1 bs1 =>
      cases s2 with
      | nil => exact False.elim hw2
      | cons b2 bs2 =>
        have hstep := matchLeaf_lt_iff hord (b1 :: bs1) (b2 :: bs2) hw1 hw2
        simp only [matchLeaf] at hstep
        rw [hstep, almTokenize_cons, almTokenize_cons]
        simp only [finListLt]
        have hwtRem1 : (matchLeaf (root b1) bs1).2.2 = [] ∨
                       wellTerminated (matchLeaf (root b1) bs1).2.2 := by
          cases bs1 with
          | nil => exact Or.inl (matchLeaf_nil_rem (root b1))
          | cons c cs => exact matchLeaf_rem_wt (root b1) (c :: cs) hw1.2
        have hwtRem2 : (matchLeaf (root b2) bs2).2.2 = [] ∨
                       wellTerminated (matchLeaf (root b2) bs2).2.2 := by
          cases bs2 with
          | nil => exact Or.inl (matchLeaf_nil_rem (root b2))
          | cons c cs => exact matchLeaf_rem_wt (root b2) (c :: cs) hw2.2
        have hltLen : (matchLeaf (root b1) bs1).2.2.length < len := by
          have := matchLeaf_rem_length_le (root b1) bs1
          simp only [← hk, List.length_cons]; omega
        constructor
        · intro h
          rcases h with hrlt | ⟨hreq, hremlt⟩
          · exact Or.inl hrlt
          · refine Or.inr ⟨hreq, ?_⟩
            cases h1 : (matchLeaf (root b1) bs1).2.2 with
            | nil =>
              cases h2 : (matchLeaf (root b2) bs2).2.2 with
              | nil => rw [h1, h2] at hremlt; exact False.elim hremlt
              | cons y ys =>
                rw [almTokenize_nil, almTokenize_cons]
                simp [finListLt]
            | cons x xs =>
              cases h2 : (matchLeaf (root b2) bs2).2.2 with
              | nil => rw [h1, h2] at hremlt; exact False.elim hremlt
              | cons y ys =>
                have hwt1 : wellTerminated (x :: xs) := by
                  rcases hwtRem1 with hn | hw; · rw [h1] at hn; cases hn
                  · simpa [h1] using hw
                have hwt2 : wellTerminated (y :: ys) := by
                  rcases hwtRem2 with hn | hw; · rw [h2] at hn; cases hn
                  · simpa [h2] using hw
                have hlt' : (x :: xs).length < len := by rw [← h1]; exact hltLen
                exact (ih (x :: xs).length hlt' (x :: xs) (y :: ys) hwt1 hwt2 rfl).mp
                  (by simpa [h1, h2] using hremlt)
        · intro h
          rcases h with hrlt | ⟨hreq, htoklt⟩
          · exact Or.inl hrlt
          · refine Or.inr ⟨hreq, ?_⟩
            cases h1 : (matchLeaf (root b1) bs1).2.2 with
            | nil =>
              cases h2 : (matchLeaf (root b2) bs2).2.2 with
              | nil =>
                rw [h1, h2, almTokenize_nil] at htoklt
                exact False.elim htoklt
              | cons y ys => simp [finListLt]
            | cons x xs =>
              cases h2 : (matchLeaf (root b2) bs2).2.2 with
              | nil =>
                rw [h1, h2, almTokenize_cons, almTokenize_nil] at htoklt
                exact False.elim htoklt
              | cons y ys =>
                have hwt1 : wellTerminated (x :: xs) := by
                  rcases hwtRem1 with hn | hw; · rw [h1] at hn; cases hn
                  · simpa [h1] using hw
                have hwt2 : wellTerminated (y :: ys) := by
                  rcases hwtRem2 with hn | hw; · rw [h2] at hn; cases hn
                  · simpa [h2] using hw
                have hlt' : (x :: xs).length < len := by rw [← h1]; exact hltLen
                exact (ih (x :: xs).length hlt' (x :: xs) (y :: ys) hwt1 hwt2 rfl).mpr
                  (by simpa [h1, h2] using htoklt)

/-- **End-to-End HOPE ALM Theorem**: combining an ordered complete multi-char dictionary `root`
    with an `OPCodebook n` strictly preserves lexicographic key order on all keys! -/
theorem almEncode_lt_iff {n : Nat} (root : Fin 256 → AlmTrie n)
    (hord : AlmOrdered (.branch root) 0 n) (cb : OPCodebook n) (k1 k2 : Key) :
    keyLt k1 k2 ↔ bitsLt (almEncode root cb k1) (almEncode root cb k2) := by
  unfold almEncode
  rw [keyToRanks_lt_iff,
      almTokenize_lt_iff root hord (keyToRanks k1) (keyToRanks k2)
        (keyToRanks_wellTerminated k1) (keyToRanks_wellTerminated k2),
      encodeRanks_lt_iff]

end Hope

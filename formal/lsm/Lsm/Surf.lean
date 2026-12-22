/-
  Lsm.Surf
  --------
  Formal model of SuRF (Succinct Range Filter, Zhang et al. SIGMOD 2018) with
  path-compressed truncated minimal prefixes plus optional hash and real suffix bits
  (`LsmSurfFilter` in Java).

  Proves (zero `sorry`, standard axioms only):
  1. `lexLe_of_isPrefix`: any prefix `p` of `k` satisfies `p ≤ k` in unsigned lex order.
  2. `lexLt_of_isPrefix_and_lt`: if `p` is a prefix of `k` and `k < hi`, then `p < hi`.
  3. `lo_le_or_prefix_of_isPrefix`: if `p` is a prefix of `k` and `lo ≤ k`, then
     `lo ≤ p ∨ isPrefix p lo`.
  4. `surf_point_no_false_negatives`: every present key passes `surfMightContain`
     (including hash-suffix and real-suffix checks).
  5. `lookupRunWithSurf_eq`: gating point lookup behind SuRF preserves exact semantics.
  6. `surf_range_no_false_negatives`: if any key in `r` lies in half-open `[lo, hi)`,
     `surfMightContainRange` returns `true` (so skipping an SSTable on `false` never
     drops any live key in a range scan!).
-/

import Lsm.Levels

namespace Lsm

def lexLe (a b : ByteKey) : Prop := lexCmp a b ≠ .gt

instance : DecidableRel lexLe := fun a b => inferInstanceAs (Decidable (lexCmp a b ≠ .gt))

theorem lexLe_refl (a : ByteKey) : lexLe a a := by
  simp [lexLe, lexCmp_refl]

theorem lexLe_iff_lt_or_eq (a b : ByteKey) : lexLe a b ↔ lexLt a b ∨ a = b := by
  rw [lexLe, lexLt, ← lexCmp_eq_iff a b]
  cases lexCmp a b <;> simp

theorem lexLe_of_lt {a b : ByteKey} (h : lexLt a b) : lexLe a b :=
  (lexLe_iff_lt_or_eq a b).mpr (Or.inl h)

theorem lexLt_of_le_of_lt {a b c : ByteKey} (hab : lexLe a b) (hbc : lexLt b c) : lexLt a c := by
  rcases (lexLe_iff_lt_or_eq a b).mp hab with hlt | rfl
  · exact lexLt_trans hlt hbc
  · exact hbc

theorem lexLe_trans {a b c : ByteKey} (hab : lexLe a b) (hbc : lexLe b c) : lexLe a c := by
  rcases (lexLe_iff_lt_or_eq a b).mp hab with h1 | rfl
  · rcases (lexLe_iff_lt_or_eq b c).mp hbc with h2 | rfl
    · exact lexLe_of_lt (lexLt_trans h1 h2)
    · exact lexLe_of_lt h1
  · exact hbc

/-- Decidable byte-prefix predicate (`p` is a prefix of `k`). -/
def isPrefixBool : ByteKey → ByteKey → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && isPrefixBool as bs

def isPrefix (p k : ByteKey) : Prop := isPrefixBool p k = true

theorem isPrefix_iff_append (p k : ByteKey) : isPrefix p k ↔ ∃ rest, k = p ++ rest := by
  induction p generalizing k with
  | nil =>
    simp [isPrefix, isPrefixBool]
  | cons a as ih =>
    cases k with
    | nil =>
      simp [isPrefix, isPrefixBool]
    | cons b bs =>
      simp only [isPrefix, isPrefixBool, Bool.and_eq_true, beq_iff_eq, List.cons_append, List.cons.injEq]
      constructor
      · rintro ⟨rfl, htail⟩
        rcases (ih bs).mp htail with ⟨rest, rfl⟩
        exact ⟨rest, rfl, rfl⟩
      · rintro ⟨rest, rfl, rfl⟩
        exact ⟨rfl, (ih _).mpr ⟨rest, rfl⟩⟩

theorem lexLe_of_isPrefix {p k : ByteKey} (h : isPrefix p k) : lexLe p k := by
  rcases (isPrefix_iff_append p k).mp h with ⟨rest, rfl⟩
  clear h
  induction p with
  | nil =>
    cases rest <;> simp [lexLe, lexCmp]
  | cons a as ih =>
    simp only [List.cons_append, lexLe, lexCmp, UInt8.lt_irrefl, ↓reduceIte]
    exact ih

theorem lexLt_of_isPrefix_and_lt {p k hi : ByteKey}
    (hp : isPrefix p k) (hlt : lexLt k hi) : lexLt p hi :=
  lexLt_of_le_of_lt (lexLe_of_isPrefix hp) hlt

/--
  Core SuRF lower-bound lemma: if `p` is a prefix of `k` and `lo ≤ k`, then either
  `lo ≤ p` or `p` is itself a prefix of `lo`.
-/
theorem lo_le_or_prefix_of_isPrefix {p k lo : ByteKey}
    (hp : isPrefix p k) (hle : lexLe lo k) : lexLe lo p ∨ isPrefix p lo := by
  rcases (isPrefix_iff_append p k).mp hp with ⟨rest, rfl⟩
  clear hp
  induction p generalizing lo with
  | nil =>
    exact Or.inr (by simp [isPrefix, isPrefixBool])
  | cons a as ih =>
    cases lo with
    | nil =>
      exact Or.inl (by simp [lexLe, lexCmp])
    | cons b bs =>
      simp only [List.cons_append, lexLe, lexCmp] at hle
      by_cases hba : b < a
      · left
        simp [lexLe, lexCmp, hba]
      · by_cases hab : a < b
        · simp [hba, hab] at hle
        · have heq : b = a := UInt8.le_antisymm (UInt8.not_lt.mp hab) (UInt8.not_lt.mp hba)
          subst heq
          simp only [UInt8.lt_irrefl, ↓reduceIte] at hle
          rcases ih hle with h1 | h2
          · left
            simp only [lexLe, lexCmp, UInt8.lt_irrefl, ↓reduceIte]
            exact h1
          · right
            simp only [isPrefix, isPrefixBool, beq_self_eq_true, Bool.true_and]
            exact h2

/-! ### Abstract SuRF Model (Truncated Prefix + Optional Hash & Real Suffix) -/

/-- A leaf entry in a SuRF trie: truncated minimal prefix, real suffix prefix, and hash tag. -/
structure SurfLeaf where
  truncPrefix : ByteKey
  realSuffix  : ByteKey
  hashTag     : Nat
  deriving Repr, DecidableEq

/-- The full real prefix retained by a SuRF leaf (`truncPrefix ++ realSuffix`). -/
def SurfLeaf.fullRealPrefix (l : SurfLeaf) : ByteKey :=
  l.truncPrefix ++ l.realSuffix

/-- A SuRF filter is valid for a run `r` if every key in `r` is covered by a leaf whose
    `truncPrefix ++ realSuffix` is a prefix of `k` and whose `hashTag` equals `hashFn k`. -/
def ValidSurf {V : Type} (hashFn : ByteKey → Nat) (r : Run V) (leaves : List SurfLeaf) : Prop :=
  ∀ k e, (k, e) ∈ r →
    ∃ l ∈ leaves, isPrefix l.fullRealPrefix k ∧ l.hashTag = hashFn k

def surfLeafMatchesPoint (hashFn : ByteKey → Nat) (l : SurfLeaf) (k : ByteKey) : Bool :=
  isPrefixBool l.fullRealPrefix k && (l.hashTag == hashFn k)

def surfMightContain (hashFn : ByteKey → Nat) (leaves : List SurfLeaf) (k : ByteKey) : Bool :=
  leaves.any (fun l => surfLeafMatchesPoint hashFn l k)

/-- Half-open `[lo, hi)` range match for a single SuRF leaf (`lo = none` or `hi = none` = unbounded). -/
def surfLeafMatchesRange (l : SurfLeaf) (lo hi : Option ByteKey) : Bool :=
  let p := l.fullRealPrefix
  let loOk := match lo with
    | none => true
    | some loKey => decide (lexLe loKey p) || isPrefixBool p loKey
  let hiOk := match hi with
    | none => true
    | some hiKey => decide (lexLt p hiKey)
  loOk && hiOk

def surfMightContainRange (leaves : List SurfLeaf) (lo hi : Option ByteKey) : Bool :=
  leaves.any (fun l => surfLeafMatchesRange l lo hi)

private theorem lookupRun_some_mem' {V : Type} {r : Run V} {k : ByteKey} {e : Entry V}
    (h : lookupRun r k = some e) : (k, e) ∈ r := by
  induction r with
  | nil => simp [lookupRun] at h
  | cons p rest ih =>
    rcases p with ⟨k', e'⟩
    simp only [lookupRun] at h
    by_cases hk : k' = k
    · subst hk
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      simp
    · simp only [hk, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Zero false negatives for SuRF point lookups (SuRF-Base, SuRF-Hash, SuRF-Real, SuRF-Mixed). -/
theorem surf_point_no_false_negatives {V : Type} (hashFn : ByteKey → Nat)
    {r : Run V} {leaves : List SurfLeaf} (hvalid : ValidSurf hashFn r leaves)
    {k : ByteKey} {e : Entry V} (hlook : lookupRun r k = some e) :
    surfMightContain hashFn leaves k = true := by
  rcases hvalid k e (lookupRun_some_mem' hlook) with ⟨l, hlMem, hpref, hhash⟩
  simp only [surfMightContain, List.any_eq_true]
  refine ⟨l, hlMem, ?_⟩
  simp [surfLeafMatchesPoint, isPrefix] at hpref ⊢
  exact ⟨hpref, hhash⟩

def lookupRunWithSurf {V : Type} (hashFn : ByteKey → Nat)
    (leaves : List SurfLeaf) (r : Run V) (k : ByteKey) : Option (Entry V) :=
  if surfMightContain hashFn leaves k then lookupRun r k else none

/-- Gating SSTable point lookups behind SuRF preserves exact lookup semantics. -/
theorem lookupRunWithSurf_eq {V : Type} (hashFn : ByteKey → Nat)
    {r : Run V} {leaves : List SurfLeaf} (hvalid : ValidSurf hashFn r leaves) (k : ByteKey) :
    lookupRunWithSurf hashFn leaves r k = lookupRun r k := by
  unfold lookupRunWithSurf
  cases h : lookupRun r k with
  | none =>
    cases surfMightContain hashFn leaves k <;> rfl
  | some e =>
    have hs := surf_point_no_false_negatives hashFn hvalid h
    simp [hs]

/--
  Zero false negatives for SuRF half-open `[lo, hi)` range queries:
  if any entry `(k, e) ∈ r` lies within `[lo, hi)` (where `none` is unbounded),
  `surfMightContainRange` is guaranteed to return `true`.
-/
theorem surf_range_no_false_negatives {V : Type} (hashFn : ByteKey → Nat)
    {r : Run V} {leaves : List SurfLeaf} (hvalid : ValidSurf hashFn r leaves)
    {lo hi : Option ByteKey} {k : ByteKey} {e : Entry V}
    (hmem : (k, e) ∈ r)
    (hlo : match lo with | none => True | some loKey => lexLe loKey k)
    (hhi : match hi with | none => True | some hiKey => lexLt k hiKey) :
    surfMightContainRange leaves lo hi = true := by
  rcases hvalid k e hmem with ⟨l, hlMem, hpref, _⟩
  simp only [surfMightContainRange, List.any_eq_true]
  refine ⟨l, hlMem, ?_⟩
  simp only [surfLeafMatchesRange, Bool.and_eq_true]
  constructor
  · cases lo with
    | none => rfl
    | some loKey =>
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact lo_le_or_prefix_of_isPrefix hpref hlo
  · cases hi with
    | none => rfl
    | some hiKey =>
      simp only [decide_eq_true_eq]
      exact lexLt_of_isPrefix_and_lt hpref hhi

end Lsm

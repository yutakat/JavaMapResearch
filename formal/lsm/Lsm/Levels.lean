/-
  Lsm.Levels
  ----------
  Formal model of a leveled on-disk LSM-Tree (`LsmEngine` in Java):
  - Keys are unsigned byte sequences (`ByteKey := List UInt8`).
  - Entries are either live values (`Entry.val v`) or deletions (`Entry.tombstone`).
  - Each MemTable / SSTable run is a strictly sorted `List (ByteKey × Entry V)`.
  - Reads resolve newest-to-oldest (`MemTable :: L0_runs ++ [L1, L_max]`) with
    shadow override and tombstone masking.

  Key Theorems (zero `sorry`, standard axioms only):
  1. `mergeRuns_sorted`: merging two strictly sorted runs yields a strictly sorted run.
  2. `lookupRun_mergeRuns`: lookup in `mergeRuns newer older` equals
     `(lookupRun newer k).or (lookupRun older k)` (newer shadows older).
  3. `compactAdjacent_preserves_lookup`: compacting any adjacent pair `[r1, r2]`
     into `[mergeRuns r1 r2]` preserves `lookupLevels` and `externalLookup` for all keys.
  4. `dropTombstones_sorted`: stripping tombstones preserves strict sortedness.
  5. `compactBottom_preserves_external`: compacting the final two runs `[r1, r2]`
     into `[dropTombstones (mergeRuns r1 r2)]` (bottom archive `L_max`) preserves
     `externalLookup` for all keys.
-/

namespace Lsm

abbrev ByteKey := List UInt8

def lexCmp : ByteKey → ByteKey → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if a < b then .lt
    else if b < a then .gt
    else lexCmp as bs

def lexLt (a b : ByteKey) : Prop := lexCmp a b = .lt

instance : DecidableRel lexLt := fun a b => inferInstanceAs (Decidable (lexCmp a b = .lt))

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
      · simp [h1]; intro h; subst h; exact absurd h1 (UInt8.lt_irrefl _)
      · by_cases h2 : y < x
        · simp [h1, h2]; intro h; subst h; exact absurd h2 (UInt8.lt_irrefl _)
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

theorem lexLt_trans {a b c : ByteKey} (hab : lexLt a b) (hbc : lexLt b c) : lexLt a c := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => simp [lexLt, lexCmp] at hab
    | cons _ _ =>
      cases c with
      | nil => simp [lexLt, lexCmp] at hbc
      | cons _ _ => rfl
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
            · have heq : y = z := UInt8.le_antisymm (UInt8.not_lt.mp hzy) (UInt8.not_lt.mp hyz)
              subst heq; simp [hxy]
        · by_cases hyx : y < x
          · simp [hxy, hyx] at hab
          · have heq : x = y := UInt8.le_antisymm (UInt8.not_lt.mp hyx) (UInt8.not_lt.mp hxy)
            subst heq
            simp only [hxy, ↓reduceIte] at hab
            by_cases hxz : x < z
            · simp [hxz]
            · by_cases hzx : z < x
              · simp [hxz, hzx] at hbc
              · simp only [hxz, hzx, ↓reduceIte] at hbc ⊢
                exact ih hab hbc

/-! ### Entries, Sorted Runs, and Shadow-Override Lookup -/

inductive Entry (V : Type) where
  | val (v : V)
  | tombstone
  deriving Repr, DecidableEq

abbrev Run (V : Type) := List (ByteKey × Entry V)

def AllGt {V : Type} (k : ByteKey) (r : Run V) : Prop :=
  ∀ p ∈ r, lexLt k p.1

inductive StrictSorted {V : Type} : Run V → Prop where
  | nil : StrictSorted []
  | cons {k e r} : AllGt k r → StrictSorted r → StrictSorted ((k, e) :: r)

theorem allGt_of_lt {V : Type} {k1 k2 : ByteKey} {r : Run V}
    (h12 : lexLt k1 k2) (h : AllGt k2 r) : AllGt k1 r :=
  fun p hp => lexLt_trans h12 (h p hp)

def lookupRun {V : Type} : Run V → ByteKey → Option (Entry V)
  | [], _ => none
  | (k', e) :: rest, k =>
    if k' = k then some e else lookupRun rest k

theorem lookupRun_none_of_allGt {V : Type} {k k0 : ByteKey} {r : Run V}
    (hlt : lexLt k k0) (hgt : AllGt k0 r) : lookupRun r k = none := by
  induction r with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', e⟩
    have hkk' : lexLt k k' := lexLt_trans hlt (hgt (k', e) (by simp))
    have hne : k' ≠ k := fun h => by subst h; exact lexLt_irrefl _ hkk'
    simp only [lookupRun, hne, ↓reduceIte]
    exact ih (fun q hq => hgt q (by simp [hq]))

theorem lookupRun_none_of_allGt_self {V : Type} {k : ByteKey} {r : Run V}
    (hgt : AllGt k r) : lookupRun r k = none := by
  induction r with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', e⟩
    have hkk' : lexLt k k' := hgt (k', e) (by simp)
    have hne : k' ≠ k := fun h => by subst h; exact lexLt_irrefl _ hkk'
    simp only [lookupRun, hne, ↓reduceIte]
    exact ih (fun q hq => hgt q (by simp [hq]))

def lookupLevels {V : Type} : List (Run V) → ByteKey → Option (Entry V)
  | [], _ => none
  | r :: rs, k => (lookupRun r k).or (lookupLevels rs k)

def resolveEntry {V : Type} : Option (Entry V) → Option V
  | some (.val v) => some v
  | some .tombstone => none
  | none => none

def externalLookup {V : Type} (levels : List (Run V)) (k : ByteKey) : Option V :=
  resolveEntry (lookupLevels levels k)

theorem lookupLevels_append {V : Type} (l1 l2 : List (Run V)) (k : ByteKey) :
    lookupLevels (l1 ++ l2) k = (lookupLevels l1 k).or (lookupLevels l2 k) := by
  induction l1 with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append, lookupLevels, ih]
    cases lookupRun r k <;> rfl

/-! ### K-Way (2-Way) Shadow-Preserving Compaction Merge -/

def mergeRuns {V : Type} : Run V → Run V → Run V
  | [], r2 => r2
  | r1, [] => r1
  | (k1, e1) :: t1, (k2, e2) :: t2 =>
    match lexCmp k1 k2 with
    | .lt => (k1, e1) :: mergeRuns t1 ((k2, e2) :: t2)
    | .eq => (k1, e1) :: mergeRuns t1 t2
    | .gt => (k2, e2) :: mergeRuns ((k1, e1) :: t1) t2

theorem mem_mergeRuns_key {V : Type} {r1 r2 : Run V} {p : ByteKey × Entry V}
    (hp : p ∈ mergeRuns r1 r2) :
    (∃ e, (p.1, e) ∈ r1) ∨ (∃ e, (p.1, e) ∈ r2) := by
  rcases p with ⟨pk, pe⟩
  induction r1 generalizing r2 with
  | nil =>
    simp only [mergeRuns] at hp
    exact Or.inr ⟨pe, hp⟩
  | cons p1 t1 ih1 =>
    rcases p1 with ⟨k1, e1⟩
    induction r2 with
    | nil =>
      simp only [mergeRuns] at hp
      exact Or.inl ⟨pe, hp⟩
    | cons p2 t2 ih2 =>
      rcases p2 with ⟨k2, e2⟩
      simp only [mergeRuns] at hp
      cases hcmp : lexCmp k1 k2 with
      | lt =>
        rw [hcmp] at hp
        simp only [List.mem_cons] at hp
        rcases hp with h | htail
        · cases h; exact Or.inl ⟨pe, by simp⟩
        · rcases ih1 htail with ⟨e, h⟩ | ⟨e, h⟩
          · exact Or.inl ⟨e, by simp [h]⟩
          · exact Or.inr ⟨e, h⟩
      | eq =>
        rw [hcmp] at hp
        simp only [List.mem_cons] at hp
        rcases hp with h | htail
        · cases h; exact Or.inl ⟨pe, by simp⟩
        · rcases ih1 htail with ⟨e, h⟩ | ⟨e, h⟩
          · exact Or.inl ⟨e, by simp [h]⟩
          · exact Or.inr ⟨e, by simp [h]⟩
      | gt =>
        rw [hcmp] at hp
        simp only [List.mem_cons] at hp
        rcases hp with h | htail
        · cases h; exact Or.inr ⟨pe, by simp⟩
        · rcases ih2 htail with ⟨e, h⟩ | ⟨e, h⟩
          · exact Or.inl ⟨e, h⟩
          · exact Or.inr ⟨e, by simp [h]⟩

theorem allGt_mergeRuns {V : Type} {k : ByteKey} {r1 r2 : Run V}
    (h1 : AllGt k r1) (h2 : AllGt k r2) : AllGt k (mergeRuns r1 r2) := by
  intro p hp
  rcases mem_mergeRuns_key hp with ⟨e, he⟩ | ⟨e, he⟩
  · exact h1 (p.1, e) he
  · exact h2 (p.1, e) he

theorem mergeRuns_sorted {V : Type} {r1 r2 : Run V}
    (hs1 : StrictSorted r1) (hs2 : StrictSorted r2) :
    StrictSorted (mergeRuns r1 r2) := by
  induction hs1 generalizing r2 with
  | nil =>
    simp only [mergeRuns]
    exact hs2
  | @cons k1 e1 t1 hgt1 hs1 ih1 =>
    induction hs2 with
    | nil =>
      simp only [mergeRuns]
      exact StrictSorted.cons hgt1 hs1
    | @cons k2 e2 t2 hgt2 hs2 ih2 =>
      simp only [mergeRuns]
      cases hcmp : lexCmp k1 k2 with
      | lt =>
        have h12 : lexLt k1 k2 := hcmp
        have hgt2' : AllGt k1 ((k2, e2) :: t2) := by
          intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | ht
          · exact h12
          · exact lexLt_trans h12 (hgt2 p ht)
        exact StrictSorted.cons (allGt_mergeRuns hgt1 hgt2') (ih1 (StrictSorted.cons hgt2 hs2))
      | eq =>
        have heq : k1 = k2 := (lexCmp_eq_iff k1 k2).mp hcmp
        subst heq
        exact StrictSorted.cons (allGt_mergeRuns hgt1 hgt2) (ih1 hs2)
      | gt =>
        have h21 : lexLt k2 k1 := (lexCmp_gt_iff k1 k2).mp hcmp
        have hgt1' : AllGt k2 ((k1, e1) :: t1) := by
          intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | ht
          · exact h21
          · exact lexLt_trans h21 (hgt1 p ht)
        exact StrictSorted.cons (allGt_mergeRuns hgt1' hgt2) ih2

theorem lookupRun_mergeRuns {V : Type} {r1 r2 : Run V}
    (hs1 : StrictSorted r1) (hs2 : StrictSorted r2) (k : ByteKey) :
    lookupRun (mergeRuns r1 r2) k = (lookupRun r1 k).or (lookupRun r2 k) := by
  induction hs1 generalizing r2 with
  | nil => simp [mergeRuns, lookupRun]
  | @cons k1 e1 t1 hgt1 hs1 ih1 =>
    induction hs2 with
    | nil =>
      simp only [mergeRuns, lookupRun]
      cases (if k1 = k then some e1 else lookupRun t1 k) <;> rfl
    | @cons k2 e2 t2 hgt2 hs2 ih2 =>
      simp only [mergeRuns]
      cases hcmp : lexCmp k1 k2 with
      | lt =>
        have h12 : lexLt k1 k2 := hcmp
        simp only [lookupRun]
        by_cases hk1 : k1 = k
        · subst hk1
          simp
        · simp only [hk1, ↓reduceIte]
          exact ih1 (StrictSorted.cons hgt2 hs2)
      | eq =>
        have heq : k1 = k2 := (lexCmp_eq_iff k1 k2).mp hcmp
        subst heq
        simp only [lookupRun]
        by_cases hk1 : k1 = k
        · subst hk1
          simp
        · simp only [hk1, ↓reduceIte]
          exact ih1 hs2
      | gt =>
        have h21 : lexLt k2 k1 := (lexCmp_gt_iff k1 k2).mp hcmp
        simp only [lookupRun]
        by_cases hk2 : k2 = k
        · subst hk2
          have hne : k1 ≠ k2 := fun h => by subst h; exact lexLt_irrefl _ h21
          have hnone : lookupRun t1 k2 = none := lookupRun_none_of_allGt h21 hgt1
          simp [hne, hnone]
        · simp only [hk2, ↓reduceIte]
          by_cases hk1 : k1 = k
          · subst hk1
            rw [ih2]
            simp [lookupRun]
          · rw [ih2]
            simp [lookupRun, hk1]

/-! ### Level Compaction Equivalence & Bottom Tombstone Reclamation -/

theorem compactAdjacent_preserves_lookup {V : Type}
    (pre post : List (Run V)) {r1 r2 : Run V}
    (hs1 : StrictSorted r1) (hs2 : StrictSorted r2) (k : ByteKey) :
    lookupLevels (pre ++ mergeRuns r1 r2 :: post) k =
    lookupLevels (pre ++ r1 :: r2 :: post) k := by
  rw [lookupLevels_append, lookupLevels_append]
  simp only [lookupLevels, lookupRun_mergeRuns hs1 hs2]
  cases lookupLevels pre k <;> cases lookupRun r1 k <;> cases lookupRun r2 k <;> rfl

theorem compactAdjacent_preserves_external {V : Type}
    (pre post : List (Run V)) {r1 r2 : Run V}
    (hs1 : StrictSorted r1) (hs2 : StrictSorted r2) (k : ByteKey) :
    externalLookup (pre ++ mergeRuns r1 r2 :: post) k =
    externalLookup (pre ++ r1 :: r2 :: post) k := by
  simp only [externalLookup, compactAdjacent_preserves_lookup pre post hs1 hs2 k]

def dropTombstones {V : Type} : Run V → Run V
  | [] => []
  | (k, .val v) :: rest => (k, .val v) :: dropTombstones rest
  | (_, .tombstone) :: rest => dropTombstones rest

theorem allGt_dropTombstones {V : Type} {k : ByteKey} {r : Run V}
    (h : AllGt k r) : AllGt k (dropTombstones r) := by
  induction r with
  | nil => intro p hp; cases hp
  | cons p rest ih =>
    rcases p with ⟨k', e⟩
    cases e with
    | val v =>
      intro q hq
      simp only [dropTombstones, List.mem_cons] at hq
      rcases hq with rfl | ht
      · exact h (k', .val v) (by simp)
      · exact ih (fun x hx => h x (by simp [hx])) q ht
    | tombstone =>
      exact ih (fun x hx => h x (by simp [hx]))

theorem dropTombstones_sorted {V : Type} {r : Run V} (hs : StrictSorted r) :
    StrictSorted (dropTombstones r) := by
  induction hs with
  | nil => exact StrictSorted.nil
  | @cons k e rest hgt _ ih =>
    cases e with
    | val v =>
      exact StrictSorted.cons (allGt_dropTombstones hgt) ih
    | tombstone =>
      exact ih

theorem resolveEntry_dropTombstones {V : Type} {r : Run V}
    (hs : StrictSorted r) (k : ByteKey) :
    resolveEntry (lookupRun (dropTombstones r) k) = resolveEntry (lookupRun r k) := by
  induction hs with
  | nil => rfl
  | @cons k' e rest hgt _ ih =>
    cases e with
    | val v =>
      simp only [dropTombstones, lookupRun]
      by_cases hk : k' = k
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        exact ih
    | tombstone =>
      simp only [dropTombstones, lookupRun]
      by_cases hk : k' = k
      · subst hk
        have hnone : lookupRun (dropTombstones rest) k' = none :=
          lookupRun_none_of_allGt_self (allGt_dropTombstones hgt)
        simp [hnone, resolveEntry]
      · simp only [hk, ↓reduceIte]
        exact ih

/--
  Bottom-level archive compaction soundness: when compacting the final two runs
  `[r1, r2]` at the bottom of the LSM tree (`post = []`), stripping all tombstones
  from `mergeRuns r1 r2` preserves exact external `Option V` lookup semantics.
-/
theorem compactBottom_preserves_external {V : Type}
    (pre : List (Run V)) {r1 r2 : Run V}
    (hs1 : StrictSorted r1) (hs2 : StrictSorted r2) (k : ByteKey) :
    externalLookup (pre ++ [dropTombstones (mergeRuns r1 r2)]) k =
    externalLookup (pre ++ [r1, r2]) k := by
  have h1 := compactAdjacent_preserves_external pre [] hs1 hs2 k
  rw [← h1]
  simp only [externalLookup, lookupLevels_append, lookupLevels]
  cases hpre : lookupLevels pre k with
  | some e =>
    simp [Option.or]
  | none =>
    simp only [Option.or_none, Option.none_or]
    exact resolveEntry_dropTombstones (mergeRuns_sorted hs1 hs2) k

end Lsm

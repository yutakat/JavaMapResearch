/-!
Formal verification of `BurstArtMap` (`NodeWH` + Arena-ART Burst Trie):
1. Unsorted `NodeWH` 1-byte SWAR tag-filtered lookup equals exact full lookup.
2. Unsorted `NodeWH` O(1) insert/overwrite satisfies exact read-after-write semantics.
3. Radix burst (`NodeWH` -> `Node1(lcp) + Branch(b ↦ child_b)`) preserves lookup equivalence
   for all keys and guarantees every child bucket is strictly smaller (single-step termination).
4. Bottom-up subtree fold (`compact()`) preserves lookup equivalence.
5. Canonical prefix-free suffix order (`NoZero`) is preserved under prefix stripping.
-/

namespace BurstArt

abbrev ByteKey := List UInt8

/-- Canonical encoded bytes contain no `0x00` payload byte (since `0x00` is the virtual terminator). -/
def NoZero (k : ByteKey) : Prop :=
  ∀ b ∈ k, b ≠ 0

/-- Virtual branching byte at the head of a suffix: `0` for empty suffix, `b` (≥ 1) otherwise. -/
def headByte : ByteKey → UInt8
  | [] => 0
  | b :: _ => b

/-- Remaining suffix after consuming the virtual branching byte. -/
def tailKey : ByteKey → ByteKey
  | [] => []
  | _ :: rest => rest

/-- Longest common prefix of two byte keys. -/
def lcp2 : ByteKey → ByteKey → ByteKey
  | a :: as, b :: bs => if a == b then a :: lcp2 as bs else []
  | _, _ => []

/-- Longest common prefix of a non-empty list of byte keys. -/
def lcpList : List ByteKey → ByteKey
  | [] => []
  | [k] => k
  | k :: ks => lcp2 k (lcpList ks)

/-- Strip an exact prefix `p` from key `k` if `p` is a prefix of `k`. -/
def stripPrefix : ByteKey → ByteKey → Option ByteKey
  | [], k => some k
  | a :: as, b :: bs => if a == b then stripPrefix as bs else none
  | _ :: _, [] => none

/-- Exact list lookup on an unsorted `NodeWH` entry list. -/
def fullLookup {V : Type} : List (ByteKey × V) → ByteKey → Option V
  | [], _ => none
  | (k, v) :: rest, q => if k == q then some v else fullLookup rest q

/-- 1-byte SWAR tag-filtered lookup on an unsorted `NodeWH` entry list. -/
def swarLookup {V : Type} (tagOf : ByteKey → UInt8) :
    List (ByteKey × V) → ByteKey → Option V
  | [], _ => none
  | (k, v) :: rest, q =>
      if tagOf k == tagOf q then
        if k == q then some v else swarLookup tagOf rest q
      else
        swarLookup tagOf rest q

/-- Theorem 1: 1-byte SWAR tag filtering has zero false negatives and exact lookup equivalence. -/
theorem swarLookup_eq_fullLookup {V : Type} (tagOf : ByteKey → UInt8)
    (entries : List (ByteKey × V)) (q : ByteKey) :
    swarLookup tagOf entries q = fullLookup entries q := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [swarLookup, fullLookup]
    by_cases hkq : k = q
    · subst hkq
      simp
    · have hbeq : (k == q) = false := beq_false_of_ne hkq
      by_cases ht : tagOf k = tagOf q
      · simp [ht, hbeq, ih]
      · have htbeq : (tagOf k == tagOf q) = false := beq_false_of_ne ht
        simp [htbeq, hbeq, ih]

/-- Unsorted `NodeWH` insert: update existing slot in-place, or append at the end in O(1). -/
def whInsert {V : Type} : List (ByteKey × V) → ByteKey → V → List (ByteKey × V)
  | [], q, v => [(q, v)]
  | (k, old) :: rest, q, v =>
      if k == q then (k, v) :: rest
      else (k, old) :: whInsert rest q v

/-- Theorem 2: Unsorted `NodeWH` insert satisfies exact map read-after-write semantics. -/
theorem whInsert_lookup {V : Type} (entries : List (ByteKey × V)) (k q : ByteKey) (v : V) :
    fullLookup (whInsert entries k v) q =
      if k == q then some v else fullLookup entries q := by
  induction entries with
  | nil =>
    simp [whInsert, fullLookup]
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    simp only [whInsert]
    by_cases h0 : k0 = k
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, fullLookup]
      by_cases hq : k0 = q
      · subst hq; simp
      · have hqb : (k0 == q) = false := beq_false_of_ne hq
        simp [hqb]
    · have h0b : (k0 == k) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte, fullLookup]
      by_cases hq : k0 = q
      · subst hq
        have hkb : (k == k0) = false := beq_false_of_ne (Ne.symm h0)
        simp [hkb]
      · have hqb : (k0 == q) = false := beq_false_of_ne hq
        simp [hqb, ih]

/-! ### Prefix & `lcp` Properties -/

theorem stripPrefix_append (p s : ByteKey) :
    stripPrefix p (p ++ s) = some s := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [stripPrefix, ih]

theorem stripPrefix_eq_some_iff (p k s : ByteKey) :
    stripPrefix p k = some s ↔ k = p ++ s := by
  induction p generalizing k with
  | nil =>
    simp [stripPrefix]
  | cons a as ih =>
    cases k with
    | nil => simp [stripPrefix]
    | cons b bs =>
      simp only [stripPrefix, List.cons_append]
      by_cases hab : a = b
      · subst hab
        simp [ih]
      · have habb : (a == b) = false := beq_false_of_ne hab
        simp [habb, Ne.symm hab]

theorem lcp2_isPrefix_left (a b : ByteKey) : ∃ r, a = lcp2 a b ++ r := by
  induction a generalizing b with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    cases b with
    | nil => exact ⟨x :: xs, rfl⟩
    | cons y ys =>
      simp only [lcp2]
      by_cases hxy : x = y
      · subst hxy
        simp only [beq_self_eq_true, ↓reduceIte]
        rcases ih ys with ⟨r, hr⟩
        exact ⟨r, by rw [List.cons_append, ← hr]⟩
      · have hxyb : (x == y) = false := beq_false_of_ne hxy
        simp only [hxyb, Bool.false_eq_true, ↓reduceIte]
        exact ⟨x :: xs, rfl⟩

theorem lcp2_isPrefix_right (a b : ByteKey) : ∃ r, b = lcp2 a b ++ r := by
  induction a generalizing b with
  | nil => exact ⟨b, rfl⟩
  | cons x xs ih =>
    cases b with
    | nil => exact ⟨[], rfl⟩
    | cons y ys =>
      simp only [lcp2]
      by_cases hxy : x = y
      · subst hxy
        simp only [beq_self_eq_true, ↓reduceIte]
        rcases ih ys with ⟨r, hr⟩
        exact ⟨r, by rw [List.cons_append, ← hr]⟩
      · have hxyb : (x == y) = false := beq_false_of_ne hxy
        simp only [hxyb, Bool.false_eq_true, ↓reduceIte]
        exact ⟨y :: ys, rfl⟩

theorem lcp2_append_eq {a b p r1 r2 : ByteKey}
    (h1 : a = p ++ r1) (h2 : b = p ++ r2) :
    ∃ t, lcp2 a b = p ++ t := by
  subst h1; subst h2
  induction p with
  | nil => exact ⟨lcp2 r1 r2, rfl⟩
  | cons x xs ih =>
    rcases ih with ⟨t, ht⟩
    exact ⟨t, by simp [lcp2, ht]⟩

theorem lcp2_diff_head {a b : ByteKey} (hne : a ≠ b)
    (r1 r2 : ByteKey) (h1 : a = lcp2 a b ++ r1) (h2 : b = lcp2 a b ++ r2)
    (hz1 : NoZero a) (hz2 : NoZero b) :
    headByte r1 ≠ headByte r2 := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact absurd rfl hne
    | cons y ys =>
      simp only [lcp2, List.nil_append] at h1 h2
      subst h1; subst h2
      have hy : y ≠ 0 := hz2 y (by simp)
      simp [headByte, Ne.symm hy]
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [lcp2, List.nil_append] at h1 h2
      subst h1; subst h2
      have hx : x ≠ 0 := hz1 x (by simp)
      simp [headByte, hx]
    | cons y ys =>
      simp only [lcp2] at h1 h2
      by_cases hxy : x = y
      · subst hxy
        simp only [beq_self_eq_true, ↓reduceIte, List.cons_append, List.cons.injEq, true_and] at h1 h2
        have hxs : xs ≠ ys := fun h => hne (by simp [h])
        exact ih hxs h1 h2
          (fun c hc => hz1 c (by simp [hc]))
          (fun c hc => hz2 c (by simp [hc]))
      · have hxyb : (x == y) = false := beq_false_of_ne hxy
        simp only [hxyb, Bool.false_eq_true, ↓reduceIte, List.nil_append] at h1 h2
        subst h1; subst h2
        simp [headByte, hxy]

theorem lcpList_isPrefix (ks : List ByteKey) (k : ByteKey) (hk : k ∈ ks) :
    ∃ r, k = lcpList ks ++ r := by
  induction ks with
  | nil => cases hk
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at hk
      subst hk
      exact ⟨[], by simp [lcpList]⟩
    | cons y ys =>
      simp only [lcpList]
      rcases List.mem_cons.mp hk with rfl | hmem
      · exact lcp2_isPrefix_left k (lcpList (y :: ys))
      · rcases ih hmem with ⟨r1, hr1⟩
        rcases lcp2_isPrefix_right x (lcpList (y :: ys)) with ⟨r2, hr2⟩
        refine ⟨r2 ++ r1, ?_⟩
        rw [← List.append_assoc, ← hr2, ← hr1]

/-! ### Radix Burst Model & Theorems -/

/-- Strip prefix `p` from every entry in a `NodeWH`. -/
def stripEntries {V : Type} (p : ByteKey) (entries : List (ByteKey × V)) : List (ByteKey × V) :=
  entries.filterMap fun (k, v) =>
    match stripPrefix p k with
    | some r => some (r, v)
    | none => none

/-- Select entries belonging to radix bucket `b` and strip their leading branching byte. -/
def bucketOf {V : Type} (entries : List (ByteKey × V)) (b : UInt8) : List (ByteKey × V) :=
  entries.filterMap fun (k, v) =>
    if headByte k == b then some (tailKey k, v) else none

/-- Lookup inside a bursted `Node1(p) -> Branch(b ↦ bucketOf (stripEntries p entries) b)`. -/
def burstedLookup {V : Type} (p : ByteKey) (entries : List (ByteKey × V)) (q : ByteKey) :
    Option V :=
  match stripPrefix p q with
  | none => none
  | some rem =>
      let b := headByte rem
      fullLookup (bucketOf (stripEntries p entries) b) (tailKey rem)

theorem noZero_tail_eq {k1 k2 : ByteKey} (hz1 : NoZero k1) (hz2 : NoZero k2)
    (hh : headByte k1 = headByte k2) (ht : tailKey k1 = tailKey k2) : k1 = k2 := by
  cases k1 with
  | nil =>
    cases k2 with
    | nil => rfl
    | cons y ys =>
      have hy : y ≠ 0 := hz2 y (by simp)
      simp [headByte] at hh
      exact absurd hh.symm hy
  | cons x xs =>
    cases k2 with
    | nil =>
      have hx : x ≠ 0 := hz1 x (by simp)
      simp [headByte] at hh
      exact absurd hh hx
    | cons y ys =>
      simp [headByte] at hh
      simp [tailKey] at ht
      simp [hh, ht]

theorem fullLookup_bucketOf {V : Type} (entries : List (ByteKey × V)) (q : ByteKey)
    (hAll : ∀ p ∈ entries, NoZero p.1) (hq : NoZero q) :
    fullLookup (bucketOf entries (headByte q)) (tailKey q) = fullLookup entries q := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have hk : NoZero k := hAll (k, v) (by simp)
    have htl : ∀ p ∈ tl, NoZero p.1 := fun p hp => hAll p (by simp [hp])
    have hbucket : bucketOf ((k, v) :: tl) (headByte q) =
        if headByte k == headByte q then (tailKey k, v) :: bucketOf tl (headByte q)
        else bucketOf tl (headByte q) := by
      unfold bucketOf
      simp only [List.filterMap_cons]
      by_cases h : (headByte k == headByte q) = true
      · simp [h]
      · simp [h]
    rw [hbucket]
    by_cases hh : headByte k = headByte q
    · simp only [hh, beq_self_eq_true, ↓reduceIte, fullLookup]
      by_cases ht : tailKey k = tailKey q
      · have hkq : k = q := noZero_tail_eq hk hq hh ht
        simp [hkq]
      · have htb : (tailKey k == tailKey q) = false := beq_false_of_ne ht
        have hne : k ≠ q := fun h => ht (by simp [h])
        have hneb : (k == q) = false := beq_false_of_ne hne
        simp only [htb, hneb, Bool.false_eq_true, ↓reduceIte]
        exact ih htl
    · have hhb : (headByte k == headByte q) = false := beq_false_of_ne hh
      have hne : k ≠ q := fun h => hh (by simp [h])
      have hneb : (k == q) = false := beq_false_of_ne hne
      simp only [hhb, Bool.false_eq_true, ↓reduceIte, fullLookup, hneb]
      exact ih htl

theorem fullLookup_stripEntries {V : Type} (p : ByteKey) (entries : List (ByteKey × V))
    (rem : ByteKey) (hPref : ∀ e ∈ entries, ∃ r, e.1 = p ++ r) :
    fullLookup (stripEntries p entries) rem = fullLookup entries (p ++ rem) := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rcases hPref (k, v) (by simp) with ⟨r, hr⟩
    have htl : ∀ e ∈ tl, ∃ r, e.1 = p ++ r := fun e he => hPref e (by simp [he])
    subst hr
    have hstrip : stripEntries p ((p ++ r, v) :: tl) = (r, v) :: stripEntries p tl := by
      unfold stripEntries
      simp [stripPrefix_append]
    rw [hstrip]
    simp only [fullLookup]
    by_cases hrr : r = rem
    · subst hrr; simp
    · have h1 : (r == rem) = false := beq_false_of_ne hrr
      have h2 : (p ++ r == p ++ rem) = false := beq_false_of_ne (fun h => hrr (List.append_cancel_left h))
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact ih htl

theorem fullLookup_none_of_strip_none {V : Type} (p : ByteKey) (entries : List (ByteKey × V))
    (q : ByteKey) (hPref : ∀ e ∈ entries, ∃ r, e.1 = p ++ r) (hNone : stripPrefix p q = none) :
    fullLookup entries q = none := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rcases hPref (k, v) (by simp) with ⟨r, hr⟩
    have htl : ∀ e ∈ tl, ∃ r, e.1 = p ++ r := fun e he => hPref e (by simp [he])
    subst hr
    simp only [fullLookup]
    have hne : p ++ r ≠ q := by
      intro heq
      subst heq
      rw [stripPrefix_append] at hNone
      cases hNone
    have hneb : (p ++ r == q) = false := beq_false_of_ne hne
    simp [hneb, ih htl]

/-- Theorem 4: Radix burst (`NodeWH` -> `Node1(p) + Branch(b ↦ bucket_b)`) preserves exact
    lookup equivalence for every canonical query key `q`. -/
theorem burst_lookup_equiv {V : Type} (p : ByteKey) (entries : List (ByteKey × V)) (q : ByteKey)
    (hPref : ∀ e ∈ entries, ∃ r, e.1 = p ++ r)
    (hAll : ∀ e ∈ entries, NoZero e.1) (hq : NoZero q) :
    burstedLookup p entries q = fullLookup entries q := by
  simp only [burstedLookup]
  cases hsp : stripPrefix p q with
  | none =>
    exact (fullLookup_none_of_strip_none p entries q hPref hsp).symm
  | some rem =>
    have hqeq : q = p ++ rem := (stripPrefix_eq_some_iff p q rem).mp hsp
    have hremNZ : NoZero rem := fun c hc => hq c (by rw [hqeq]; simp [hc])
    have hStripNZ : ∀ e ∈ stripEntries p entries, NoZero e.1 := by
      intro e he
      simp only [stripEntries, List.mem_filterMap] at he
      rcases he with ⟨⟨k, v⟩, hmem, hopt⟩
      cases hsk : stripPrefix p k with
      | none => simp [hsk] at hopt
      | some r =>
        simp [hsk] at hopt
        rcases hopt with ⟨rfl, rfl⟩
        have hkeq : k = p ++ r := (stripPrefix_eq_some_iff p k r).mp hsk
        exact fun c hc => hAll (k, v) hmem c (by rw [hkeq]; simp [hc])
    simp only []
    rw [fullLookup_bucketOf (stripEntries p entries) rem hStripNZ hremNZ]
    rw [fullLookup_stripEntries p entries rem hPref]
    rw [← hqeq]

/-- Theorem 5 (Fold / `compact()` equivalence): Collapsing a `Node1(p) + Branch` back into a
    single `NodeWH` preserves exact lookup equivalence for all keys. -/
theorem fold_lookup_equiv {V : Type} (p : ByteKey) (entries : List (ByteKey × V)) (q : ByteKey)
    (hPref : ∀ e ∈ entries, ∃ r, e.1 = p ++ r)
    (hAll : ∀ e ∈ entries, NoZero e.1) (hq : NoZero q) :
    fullLookup entries q = burstedLookup p entries q :=
  (burst_lookup_equiv p entries q hPref hAll hq).symm

/-! ### Single-Step Burst Termination -/

theorem filterMap_length_lt_of_drop {α β : Type} (f : α → Option β) (xs : List α)
    (x : α) (hx : x ∈ xs) (hdrop : f x = none) :
    (xs.filterMap f).length < xs.length := by
  induction xs with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · simp only [List.filterMap_cons, hdrop, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filterMap_le f tl)
    · have hlt := ih hmem
      simp only [List.filterMap_cons, List.length_cons]
      cases f hd with
      | none => exact Nat.lt_trans hlt (Nat.lt_succ_self _)
      | some _ => exact Nat.succ_lt_succ hlt

theorem length_stripEntries_eq {V : Type} (p : ByteKey) (entries : List (ByteKey × V))
    (hPref : ∀ e ∈ entries, ∃ r, e.1 = p ++ r) :
    (stripEntries p entries).length = entries.length := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rcases hPref (k, v) (by simp) with ⟨r, hr⟩
    subst hr
    simp only [stripEntries, List.filterMap_cons, stripPrefix_append, List.length_cons]
    exact congrArg Nat.succ (ih (fun e he => hPref e (by simp [he])))

/-- Theorem 3: If a `NodeWH` contains at least two entries with distinct keys whose shared prefix `p`
    cannot be extended further (i.e., their remainders after `p` have distinct head bytes), then
    EVERY radix bucket `bucketOf (stripEntries p entries) b` is strictly smaller than `entries`.
    Hence every burst makes strict progress in ONE step without recursion. -/
theorem burst_strictly_smaller {V : Type} (p : ByteKey) (entries : List (ByteKey × V))
    (e1 e2 : ByteKey × V) (r1 r2 : ByteKey)
    (h1 : e1 ∈ entries) (h2 : e2 ∈ entries)
    (hp1 : e1.1 = p ++ r1) (hp2 : e2.1 = p ++ r2)
    (hPref : ∀ e ∈ entries, ∃ r, e.1 = p ++ r)
    (hDiff : headByte r1 ≠ headByte r2) (b : UInt8) :
    (bucketOf (stripEntries p entries) b).length < entries.length := by
  have hlen : (stripEntries p entries).length = entries.length :=
    length_stripEntries_eq p entries hPref
  rw [← hlen]
  have hm1 : (r1, e1.2) ∈ stripEntries p entries := by
    simp only [stripEntries, List.mem_filterMap]
    exact ⟨e1, h1, by rw [hp1, stripPrefix_append]⟩
  have hm2 : (r2, e2.2) ∈ stripEntries p entries := by
    simp only [stripEntries, List.mem_filterMap]
    exact ⟨e2, h2, by rw [hp2, stripPrefix_append]⟩
  by_cases hb1 : headByte r1 = b
  · have hb2 : headByte r2 ≠ b := fun h => hDiff (hb1.trans h.symm)
    have hdrop : (if headByte r2 == b then some (tailKey r2, e2.2) else none) = none := by
      simp [beq_false_of_ne hb2]
    exact filterMap_length_lt_of_drop _ (stripEntries p entries) (r2, e2.2) hm2 hdrop
  · have hdrop : (if headByte r1 == b then some (tailKey r1, e1.2) else none) = none := by
      simp [beq_false_of_ne hb1]
    exact filterMap_length_lt_of_drop _ (stripEntries p entries) (r1, e1.2) hm1 hdrop

/-! ### Lexicographic Order Preservation under Prefix Stripping -/

/-- Lexicographic strict order on canonical byte keys. -/
def lexLt : ByteKey → ByteKey → Prop
  | [], _ :: _ => True
  | _, [] => False
  | a :: as, b :: bs => a < b ∨ (a = b ∧ lexLt as bs)

/-- Theorem 6: Stripping any shared prefix `p` preserves exact lexicographic key order. -/
theorem lexLt_append_left (p s1 s2 : ByteKey) :
    lexLt (p ++ s1) (p ++ s2) ↔ lexLt s1 s2 := by
  induction p with
  | nil => exact Iff.rfl
  | cons a as ih =>
    simp only [List.cons_append, lexLt, UInt8.lt_irrefl, false_or, true_and]
    exact ih

/-- Empty suffix (representing virtual `0x00` terminator) is strictly less than any non-empty suffix. -/
theorem lexLt_nil_cons (b : UInt8) (bs : ByteKey) : lexLt [] (b :: bs) :=
  trivial

end BurstArt

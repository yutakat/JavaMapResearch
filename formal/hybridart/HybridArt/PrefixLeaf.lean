/-
  HybridArt.PrefixLeaf
  --------------------
  Formal model of a per-leaf LCP prefix-compressed sorted slotted leaf page
  (`PrefixLeafPage` in Java): stores one shared `prefix : ByteKey` and sorted
  `(suffix, value)` pairs.

  Proves:
  1. `lexCmp_append_left`: `lexCmp (p ++ a) (p ++ b) = lexCmp a b` (prefix-skipping).
  2. `lookupPrefixLeaf_eq_decode`: stripping `leaf.prefix` once and searching suffixes
     returns the exact same result as searching the decoded full `(key, value)` list.
  3. `shrinkPrefix_preserves_decode`: shrinking `leaf.prefix = p1 ++ p2` down to `p1`
     (prepending `p2` to every suffix) preserves the exact decoded full-key list and
     strict suffix sorting.
-/

namespace HybridArt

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
def lexLe (a b : ByteKey) : Prop := lexCmp a b ≠ .gt

instance : DecidableRel lexLt := fun a b => inferInstanceAs (Decidable (lexCmp a b = .lt))
instance : DecidableRel lexLe := fun a b => inferInstanceAs (Decidable (lexCmp a b ≠ .gt))

theorem lexCmp_refl (a : ByteKey) : lexCmp a a = .eq := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [lexCmp, UInt8.lt_irrefl, ih]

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
  have heq : lexCmp a b = .eq ↔ a = b := by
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
  rw [lexLe, lexLt, ← heq]
  cases lexCmp a b <;> simp

theorem lexLe_of_lt {a b : ByteKey} (h : lexLt a b) : lexLe a b :=
  (lexLe_iff_lt_or_eq a b).mpr (Or.inl h)

theorem lexLt_trans {a b c : ByteKey} (hab : lexLt a b) (hbc : lexLt b c) : lexLt a c := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => simp [lexLt, lexCmp] at hab
    | cons _ _ => cases c with | nil => simp [lexLt, lexCmp] at hbc | cons _ _ => simp [lexLt, lexCmp]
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
          · simp [UInt8.lt_trans hxy hyz]
          · by_cases hzy : z < y
            · simp [hyz, hzy] at hbc
            · have hyzeq : y = z := UInt8.le_antisymm (UInt8.not_lt.mp hzy) (UInt8.not_lt.mp hyz)
              subst hyzeq; simp [hxy]
        · by_cases hyx : y < x
          · simp [hxy, hyx] at hab
          · have hxyeq : x = y := UInt8.le_antisymm (UInt8.not_lt.mp hyx) (UInt8.not_lt.mp hxy)
            subst hxyeq; simp [UInt8.lt_irrefl] at hab
            by_cases hxz : x < z
            · simp [hxz]
            · by_cases hzx : z < x
              · simp [hxz, hzx] at hbc
              · simp [hxz, hzx] at hbc ⊢; exact ih hab hbc

theorem lexLt_of_lt_of_le {a b c : ByteKey} (hab : lexLt a b) (hbc : lexLe b c) : lexLt a c := by
  rcases (lexLe_iff_lt_or_eq b c).mp hbc with hlt | rfl
  · exact lexLt_trans hab hlt
  · exact hab

theorem lexLe_trans {a b c : ByteKey} (hab : lexLe a b) (hbc : lexLe b c) : lexLe a c := by
  rcases (lexLe_iff_lt_or_eq a b).mp hab with hlt | rfl
  · exact lexLe_of_lt (lexLt_of_lt_of_le hlt hbc)
  · exact hbc

/-- **Prefix-Skipping Comparison Theorem**: comparing two keys with shared prefix `p`
    is identical to comparing their suffixes. -/
theorem lexCmp_append_left (p a b : ByteKey) :
    lexCmp (p ++ a) (p ++ b) = lexCmp a b := by
  induction p with
  | nil => rfl
  | cons x xs ih => simp [lexCmp, UInt8.lt_irrefl, ih]

theorem lexLt_append_left_iff (p a b : ByteKey) :
    lexLt (p ++ a) (p ++ b) ↔ lexLt a b := by
  simp [lexLt, lexCmp_append_left]

def stripPrefix : ByteKey → ByteKey → Option ByteKey
  | [], rem => some rem
  | _ :: _, [] => none
  | p :: ps, r :: rs => if p = r then stripPrefix ps rs else none

theorem stripPrefix_append (p s : ByteKey) : stripPrefix p (p ++ s) = some s := by
  induction p with
  | nil => rfl
  | cons x xs ih => simp [stripPrefix, ih]

theorem stripPrefix_some_iff (p rem suf : ByteKey) :
    stripPrefix p rem = some suf ↔ rem = p ++ suf := by
  induction p generalizing rem with
  | nil => simp [stripPrefix]
  | cons x xs ih =>
    cases rem with
    | nil => simp [stripPrefix]
    | cons y ys =>
      simp only [stripPrefix, List.cons_append]
      by_cases hxy : x = y
      · subst hxy; simp [ih ys]
      · simp [hxy, Ne.symm hxy]

def KeysStrictlySorted {V : Type} : List (ByteKey × V) → Prop
  | [] => True
  | [_] => True
  | (k1, _) :: (k2, v2) :: rest => lexLt k1 k2 ∧ KeysStrictlySorted ((k2, v2) :: rest)

def lookupList {V : Type} (q : ByteKey) : List (ByteKey × V) → Option V
  | [] => none
  | (k, v) :: rest => if k = q then some v else lookupList q rest

theorem lookupList_append {V : Type} (q : ByteKey) (xs ys : List (ByteKey × V)) :
    lookupList q (xs ++ ys) =
      match lookupList q xs with
      | some v => some v
      | none => lookupList q ys := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.cons_append, lookupList]
    by_cases h : k = q
    · simp [h]
    · simp [h, ih]

theorem lookupList_none_of_not_mem {V : Type} {q : ByteKey} {xs : List (ByteKey × V)}
    (h : ∀ e ∈ xs, e.1 ≠ q) : lookupList q xs = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have hk : k ≠ q := h (k, v) (List.mem_cons_self ..)
    have htl : ∀ e ∈ tl, e.1 ≠ q := fun e he => h e (List.mem_cons_of_mem _ he)
    simp [lookupList, hk, ih htl]

/-- A prefix-compressed sorted leaf page storing one shared `leafPrefix` and sorted `(suffix, value)` pairs. -/
structure PrefixLeaf (V : Type) where
  leafPrefix : ByteKey
  suffixes : List (ByteKey × V)

/-- Decode a `PrefixLeaf` into its full `(key, value)` entries. -/
def PrefixLeaf.decode {V : Type} (L : PrefixLeaf V) : List (ByteKey × V) :=
  L.suffixes.map (fun e => (L.leafPrefix ++ e.1, e.2))

/-- Fast prefix-skipping lookup inside a `PrefixLeaf`: checks `leafPrefix` once, then searches suffixes. -/
def PrefixLeaf.lookup {V : Type} (L : PrefixLeaf V) (q : ByteKey) : Option V :=
  match stripPrefix L.leafPrefix q with
  | none => none
  | some qSuf => lookupList qSuf L.suffixes

/-- **PrefixLeaf Lookup Equivalence Theorem**: Stripping `leafPrefix` once and searching
    suffixes returns the exact same result as searching the decoded full-key entries. -/
theorem PrefixLeaf.lookup_eq_decode {V : Type} (L : PrefixLeaf V) (q : ByteKey) :
    L.lookup q = lookupList q L.decode := by
  unfold PrefixLeaf.lookup PrefixLeaf.decode
  cases hsp : stripPrefix L.leafPrefix q with
  | none =>
    symm
    apply lookupList_none_of_not_mem
    intro e he heq
    rcases List.mem_map.mp he with ⟨s, _, rfl⟩
    dsimp only at heq
    rw [← heq, stripPrefix_append] at hsp
    cases hsp
  | some qSuf =>
    have hq : q = L.leafPrefix ++ qSuf := (stripPrefix_some_iff L.leafPrefix q qSuf).mp hsp
    rw [hq]
    induction L.suffixes with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨s, v⟩
      simp only [List.map_cons, lookupList]
      have hiff : L.leafPrefix ++ s = L.leafPrefix ++ qSuf ↔ s = qSuf :=
        ⟨List.append_cancel_left, fun h => h ▸ rfl⟩
      by_cases h : s = qSuf
      · simp [h]
      · have h' : L.leafPrefix ++ s ≠ L.leafPrefix ++ qSuf := fun heq => h (hiff.mp heq)
        simp [h, h', ih]

/-- Sorting of suffixes is equivalent to sorting of decoded full keys. -/
theorem PrefixLeaf.sorted_iff_decode_sorted {V : Type} (L : PrefixLeaf V) :
    KeysStrictlySorted L.suffixes ↔ KeysStrictlySorted L.decode := by
  unfold PrefixLeaf.decode
  induction L.suffixes with
  | nil => simp [KeysStrictlySorted]
  | cons hd tl ih =>
    rcases hd with ⟨s1, v1⟩
    cases tl with
    | nil => simp [KeysStrictlySorted]
    | cons hd2 tl2 =>
      rcases hd2 with ⟨s2, v2⟩
      simp only [List.map_cons, KeysStrictlySorted, lexLt_append_left_iff]
      exact and_congr_right (fun _ => ih)

/-- Shrink a leaf's shared prefix from `p1 ++ p2` to `p1` by prepending `p2` to every suffix. -/
def PrefixLeaf.shrinkPrefix {V : Type} (p1 p2 : ByteKey) (sufs : List (ByteKey × V)) : PrefixLeaf V :=
  { leafPrefix := p1, suffixes := sufs.map (fun e => (p2 ++ e.1, e.2)) }

/-- **Prefix-Shrink Preservation Theorem**: Shrinking `leafPrefix` from `p1 ++ p2` to `p1`
    produces the exact same decoded full `(key, value)` list and preserves strict sorting. -/
theorem PrefixLeaf.shrinkPrefix_preserves_decode {V : Type} (p1 p2 : ByteKey) (sufs : List (ByteKey × V)) :
    (PrefixLeaf.shrinkPrefix p1 p2 sufs).decode =
      ({ leafPrefix := p1 ++ p2, suffixes := sufs } : PrefixLeaf V).decode := by
  unfold PrefixLeaf.shrinkPrefix PrefixLeaf.decode
  induction sufs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨s, v⟩
    simp [List.append_assoc, ih]

theorem PrefixLeaf.shrinkPrefix_preserves_sorted {V : Type} {p1 p2 : ByteKey}
    {sufs : List (ByteKey × V)} (h : KeysStrictlySorted sufs) :
    KeysStrictlySorted (PrefixLeaf.shrinkPrefix p1 p2 sufs).suffixes := by
  rw [PrefixLeaf.sorted_iff_decode_sorted, PrefixLeaf.shrinkPrefix_preserves_decode]
  exact (PrefixLeaf.sorted_iff_decode_sorted { leafPrefix := p1 ++ p2, suffixes := sufs }).mp h

/-- An order-preserving suffix encoder `enc` satisfies `lexLt a b ↔ lexLt (enc a) (enc b)`.
    (Proven for HOPE `SINGLE_CHAR` and `ALM` in `formal/hope/`.) -/
def OrderPreserving (enc : ByteKey → ByteKey) : Prop :=
  ∀ a b, lexLt a b ↔ lexLt (enc a) (enc b)

theorem orderPreserving_injective {enc : ByteKey → ByteKey} (h : OrderPreserving enc)
    {a b : ByteKey} (heq : enc a = enc b) : a = b := by
  cases hcmp : lexCmp a b with
  | eq =>
    have := (lexLe_iff_lt_or_eq a b).mp (by simp [lexLe, hcmp])
    rcases this with hlt | heq'
    · rw [lexLt, hcmp] at hlt; cases hlt
    · exact heq'
  | lt =>
    have h1 : lexLt (enc a) (enc b) := (h a b).mp hcmp
    rw [heq] at h1
    exact False.elim (lexLt_irrefl (enc b) h1)
  | gt =>
    have hba : lexLt b a := (lexCmp_gt_iff a b).mp hcmp
    have h1 : lexLt (enc b) (enc a) := (h b a).mp hba
    rw [heq] at h1
    exact False.elim (lexLt_irrefl (enc b) h1)

/-- Suffix-HOPE compressed leaf view: raw `leafPrefix` stored once + `enc`-encoded suffixes. -/
def PrefixLeaf.encodeSuffixes {V : Type} (enc : ByteKey → ByteKey) (L : PrefixLeaf V) :
    List (ByteKey × V) :=
  L.suffixes.map (fun e => (enc e.1, e.2))

/-- Lookup inside a suffix-HOPE compressed leaf: strips raw `leafPrefix` once (zero encoding on
    prefix mismatch!), then encodes only the short suffix `qSuf` and searches `encodeSuffixes`. -/
def PrefixLeaf.lookupSuffixEncoded {V : Type} (enc : ByteKey → ByteKey) (L : PrefixLeaf V) (q : ByteKey) :
    Option V :=
  match stripPrefix L.leafPrefix q with
  | none => none
  | some qSuf => lookupList (enc qSuf) (L.encodeSuffixes enc)

/-- **Suffix-Only HOPE Lookup Equivalence Theorem**: Stripping raw `leafPrefix` once and
    searching `enc qSuf` over HOPE-encoded suffixes equals full-key lookup on `L.decode`. -/
theorem PrefixLeaf.lookupSuffixEncoded_eq_decode {V : Type} {enc : ByteKey → ByteKey}
    (hop : OrderPreserving enc) (L : PrefixLeaf V) (q : ByteKey) :
    L.lookupSuffixEncoded enc q = lookupList q L.decode := by
  rw [← L.lookup_eq_decode q]
  unfold PrefixLeaf.lookupSuffixEncoded PrefixLeaf.lookup PrefixLeaf.encodeSuffixes
  cases stripPrefix L.leafPrefix q with
  | none => rfl
  | some qSuf =>
    induction L.suffixes with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨s, v⟩
      simp only [List.map_cons, lookupList]
      by_cases h : s = qSuf
      · subst h; simp
      · have hne : enc s ≠ enc qSuf := fun heq => h (orderPreserving_injective hop heq)
        simp [h, hne, ih]

/-- **Suffix-Only HOPE Sorting Theorem**: Encoded suffixes are strictly sorted iff the decoded
    full keys are strictly sorted. -/
theorem PrefixLeaf.encodeSuffixes_sorted_iff {V : Type} {enc : ByteKey → ByteKey}
    (hop : OrderPreserving enc) (L : PrefixLeaf V) :
    KeysStrictlySorted (L.encodeSuffixes enc) ↔ KeysStrictlySorted L.decode := by
  rw [← L.sorted_iff_decode_sorted]
  unfold PrefixLeaf.encodeSuffixes
  induction L.suffixes with
  | nil => simp [KeysStrictlySorted]
  | cons hd tl ih =>
    rcases hd with ⟨s1, v1⟩
    cases tl with
    | nil => simp [KeysStrictlySorted]
    | cons hd2 tl2 =>
      rcases hd2 with ⟨s2, v2⟩
      simp only [List.map_cons, KeysStrictlySorted]
      exact and_congr (hop s1 s2).symm ih

end HybridArt

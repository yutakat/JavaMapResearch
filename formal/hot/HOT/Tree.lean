/-
  HOT/Tree.lean

  Full Height Optimized Trie (HOT) formal specification and machine-checked proofs:
  - Reference Binary Patricia Trie (`Patricia`) with exact map semantics
  - Full `HotNode` / `HotTree` with compound node fanout bound `2 ≤ k ≤ 32` (`MAX_FANOUT = 32`)
  - Compiled bitmask lookup (`HotTree.lookupCompiled`) using `CompoundNode.lookup`
    (`extractDense` + `computeMatchMask` + `Nat.log2`)
  - Full `insert` (mismatch bit discovery, affected subtrie, BiNode integration,
    height-optimal root absorption, and 32-fanout node splitting)
  - Full `delete` (BiNode pruning and 1-child compound node collapse)
  - Machine-checked end-to-end proofs (zero `sorry`):
    * `HotTree.lookupCompiled_eq_lookup`: SPK bitmask lookup equals logical trie lookup
    * `HotTree.insert_preserves_wf`: preserves `2 ≤ fanout ≤ 32`, `discBits.length ≤ 31`, prefix ordering
    * `HotTree.delete_preserves_wf`: preserves all structural & fanout invariants
    * `HotTree.lookupCompiled_insert_self` / `HotTree.lookupCompiled_insert_other`
    * `HotTree.lookupCompiled_delete_self` / `HotTree.lookupCompiled_delete_other`
-/

import HOT.CompoundNode

namespace HOT

/-- Maximum children per HOT compound node (32-bit matchMask => ≤ 31 discriminative bits). -/
def MAX_FANOUT : Nat := 32

/-! ### Part 1: Reference Binary Patricia Trie (`Patricia`) -/

inductive Patricia (V : Type) where
  | leaf (key : ByteKey) (val : V) : Patricia V
  | branch (bit : Nat) (left right : Patricia V) : Patricia V
  deriving Repr, DecidableEq

namespace Patricia

/-- Descend to the candidate leaf along `k`'s discriminative bits. -/
def lookupLeaf : Patricia V → ByteKey → ByteKey × V
  | .leaf ek ev, _ => (ek, ev)
  | .branch p l r, k => if bitAt k p then r.lookupLeaf k else l.lookupLeaf k

/-- Full lookup: descend to candidate leaf and verify exact key equality. -/
def lookup (t : Patricia V) (k : ByteKey) : Option V :=
  let res := t.lookupLeaf k
  if res.1 == k then some res.2 else none

/-- Every key stored in `t` satisfies predicate `P`. -/
def AllKeys (P : ByteKey → Prop) : Patricia V → Prop
  | .leaf ek _ => P ek
  | .branch _ l r => l.AllKeys P ∧ r.AllKeys P

/-- Every internal branch bit in `t` is strictly greater than `bound`. -/
def BitsGt (bound : Nat) : Patricia V → Prop
  | .leaf _ _ => True
  | .branch p l r => bound < p ∧ l.BitsGt bound ∧ r.BitsGt bound

/-- Patricia well-formedness:
    1. Discriminative bits strictly increase down every path (`BitsGt p`).
    2. All keys in `left` have bit `p = false`; all keys in `right` have bit `p = true`.
    3. All keys in `left` and `right` share the same prefix on all bits `< p`. -/
def Valid : Patricia V → Prop
  | .leaf _ _ => True
  | .branch p l r =>
    l.BitsGt p ∧ r.BitsGt p ∧
    l.AllKeys (fun k => bitAt k p = false) ∧
    r.AllKeys (fun k => bitAt k p = true) ∧
    (∀ q < p, ∃ b, l.AllKeys (fun k => bitAt k q = b) ∧ r.AllKeys (fun k => bitAt k q = b)) ∧
    l.Valid ∧ r.Valid

theorem allKeys_mono {P Q : ByteKey → Prop} {t : Patricia V}
    (h : ∀ k, P k → Q k) (ht : t.AllKeys P) : t.AllKeys Q := by
  induction t with
  | leaf ek _ => exact h ek ht
  | branch _ _ _ ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩

theorem bitsGt_mono {a b : Nat} {t : Patricia V} (hab : a ≤ b) (ht : t.BitsGt b) : t.BitsGt a := by
  induction t with
  | leaf _ _ => trivial
  | branch p _ _ ihl ihr => exact ⟨Nat.lt_of_le_of_lt hab ht.1, ihl ht.2.1, ihr ht.2.2⟩

/-- The leaf returned by `lookupLeaf` is a key stored in `t` (satisfies any `AllKeys P`). -/
theorem lookupLeaf_mem_allKeys {P : ByteKey → Prop} {t : Patricia V} (ht : t.AllKeys P) (k : ByteKey) :
    P (t.lookupLeaf k).1 := by
  induction t with
  | leaf ek _ => exact ht
  | branch p l r ihl ihr =>
    unfold lookupLeaf
    split
    · exact ihr ht.2
    · exact ihl ht.1

theorem lookup_eq_none_of_allKeys_bit_ne {t : Patricia V} {k : ByteKey} {p : Nat} {b : Bool}
    (hall : t.AllKeys (fun ek => bitAt ek p = b)) (hne : bitAt k p ≠ b) :
    t.lookup k = none := by
  unfold lookup
  have hleaf := lookupLeaf_mem_allKeys hall k
  have hne_key : (t.lookupLeaf k).1 ≠ k := by
    intro heq
    rw [heq] at hleaf
    exact hne hleaf
  simp [hne_key]

theorem allKeys_agree_lt_of_bitsGt {t : Patricia V} {bound : Nat} (hval : t.Valid) (hgt : t.BitsGt bound)
    (ref : ByteKey) :
    ∀ q < bound, t.AllKeys (fun ek => bitAt ek q = bitAt (t.lookupLeaf ref).1 q) := by
  intro q hq
  cases t with
  | leaf ek _ => simp [AllKeys, lookupLeaf]
  | branch p l r =>
    obtain ⟨_, _, _, _, hpref, _, _⟩ := hval
    have hqp : q < p := by have := hgt.1; omega
    obtain ⟨b, hbl, hbr⟩ := hpref q hqp
    have hall : (branch p l r).AllKeys (fun ek => bitAt ek q = b) := ⟨hbl, hbr⟩
    have href : bitAt ((branch p l r).lookupLeaf ref).1 q = b := lookupLeaf_mem_allKeys hall ref
    rw [href]
    exact hall

theorem allKeys_agree_le_of_bitsGt {t : Patricia V} {mBit : Nat} (hval : t.Valid) (hgt : t.BitsGt mBit)
    (ref : ByteKey) :
    t.AllKeys (fun ek => bitAt ek mBit = bitAt (t.lookupLeaf ref).1 mBit) := by
  cases t with
  | leaf ek _ => simp [AllKeys, lookupLeaf]
  | branch p l r =>
    obtain ⟨_, _, _, _, hpref, _, _⟩ := hval
    obtain ⟨b, hbl, hbr⟩ := hpref mBit hgt.1
    have hall : (branch p l r).AllKeys (fun ek => bitAt ek mBit = b) := ⟨hbl, hbr⟩
    have href : bitAt ((branch p l r).lookupLeaf ref).1 mBit = b := lookupLeaf_mem_allKeys hall ref
    rw [href]
    exact hall

/-- Replace value at the leaf reached by `k` (used when `firstDiffBit ek k = none`). -/
def updateAt : Patricia V → ByteKey → V → Patricia V
  | .leaf _ _, k, v => .leaf k v
  | .branch p l r, k, v =>
    if bitAt k p then .branch p l (r.updateAt k v)
    else .branch p (l.updateAt k v) r

/-- Insert `(k, v)` at known mismatch bit `mBit` into `t`. -/
def insertAt : Patricia V → Nat → ByteKey → V → Patricia V
  | .leaf ek ev, mBit, k, v =>
    if bitAt k mBit then .branch mBit (.leaf ek ev) (.leaf k v)
    else .branch mBit (.leaf k v) (.leaf ek ev)
  | .branch p l r, mBit, k, v =>
    if mBit < p then
      if bitAt k mBit then .branch mBit (.branch p l r) (.leaf k v)
      else .branch mBit (.leaf k v) (.branch p l r)
    else
      if bitAt k p then .branch p l (r.insertAt mBit k v)
      else .branch p (l.insertAt mBit k v) r

/-- Full Patricia insert. -/
def insert (t : Patricia V) (k : ByteKey) (v : V) : Patricia V :=
  match firstDiffBit (t.lookupLeaf k).1 k with
  | none => t.updateAt k v
  | some mBit => t.insertAt mBit k v

/-- Full Patricia delete (returns `none` if the sole leaf was deleted). -/
def delete : Patricia V → ByteKey → Option (Patricia V)
  | .leaf ek ev, k => if ek == k then none else some (.leaf ek ev)
  | .branch p l r, k =>
    if bitAt k p then
      match r.delete k with
      | none => some l
      | some r' => some (.branch p l r')
    else
      match l.delete k with
      | none => some r
      | some l' => some (.branch p l' r)

/-! #### Patricia Correctness Proofs -/

theorem updateAt_allKeys {P : ByteKey → Prop} {t : Patricia V} {k : ByteKey} {v : V}
    (ht : t.AllKeys P) (hk : P k) : (t.updateAt k v).AllKeys P := by
  induction t with
  | leaf _ _ => exact hk
  | branch p l r ihl ihr =>
    unfold updateAt
    split
    · exact ⟨ht.1, ihr ht.2⟩
    · exact ⟨ihl ht.1, ht.2⟩

theorem updateAt_bitsGt {b : Nat} {t : Patricia V} {k : ByteKey} {v : V}
    (ht : t.BitsGt b) : (t.updateAt k v).BitsGt b := by
  induction t with
  | leaf _ _ => trivial
  | branch p l r ihl ihr =>
    unfold updateAt
    split
    · exact ⟨ht.1, ht.2.1, ihr ht.2.2⟩
    · exact ⟨ht.1, ihl ht.2.1, ht.2.2⟩

theorem updateAt_valid {t : Patricia V} {k : ByteKey} {v : V}
    (hval : t.Valid) (hbitEq : BitEq (t.lookupLeaf k).1 k) :
    (t.updateAt k v).Valid := by
  induction t with
  | leaf _ _ => trivial
  | branch p l r ihl ihr =>
    obtain ⟨hlgt, hrgt, hlp, hrp, hpref, hlv, hrv⟩ := hval
    unfold updateAt
    unfold lookupLeaf at hbitEq
    by_cases hkp : bitAt k p = true
    · simp only [hkp, ↓reduceIte] at hbitEq ⊢
      refine ⟨hlgt, updateAt_bitsGt hrgt, hlp, updateAt_allKeys hrp hkp, ?_, hlv, ihr hrv hbitEq⟩
      intro q hq
      obtain ⟨b, hbl, hbr⟩ := hpref q hq
      have hkb : bitAt k q = b := by
        rw [← hbitEq q]
        exact lookupLeaf_mem_allKeys hbr k
      exact ⟨b, hbl, updateAt_allKeys hbr hkb⟩
    · have hkp_f : bitAt k p = false := Bool.eq_false_iff.mpr hkp
      simp only [hkp_f, Bool.false_eq_true, ↓reduceIte] at hbitEq ⊢
      refine ⟨updateAt_bitsGt hlgt, hrgt, updateAt_allKeys hlp hkp_f, hrp, ?_, ihl hlv hbitEq, hrv⟩
      intro q hq
      obtain ⟨b, hbl, hbr⟩ := hpref q hq
      have hkb : bitAt k q = b := by
        rw [← hbitEq q]
        exact lookupLeaf_mem_allKeys hbl k
      exact ⟨b, updateAt_allKeys hbl hkb, hbr⟩

theorem updateAt_lookup_self {t : Patricia V} (k : ByteKey) (v : V) :
    (t.updateAt k v).lookup k = some v := by
  unfold lookup
  suffices h : (t.updateAt k v).lookupLeaf k = (k, v) by simp [h]
  induction t with
  | leaf _ _ => rfl
  | branch p l r ihl ihr =>
    unfold updateAt lookupLeaf
    cases hkp : bitAt k p <;> simp [hkp, ihl, ihr]

theorem updateAt_lookup_other {t : Patricia V} {k1 k2 : ByteKey} {v : V}
    (hval : t.Valid) (hbitEq : BitEq (t.lookupLeaf k1).1 k1) (hne : ¬ BitEq k1 k2) :
    (t.updateAt k1 v).lookup k2 = t.lookup k2 := by
  induction t with
  | leaf ek ev =>
    unfold updateAt lookup lookupLeaf
    unfold lookupLeaf at hbitEq
    have hne1 : k1 ≠ k2 := fun h => hne (by subst h; intro _; rfl)
    have hne2 : ek ≠ k2 := by
      intro h; subst h
      exact hne (fun p => (hbitEq p).symm)
    simp [hne1, hne2]
  | branch p l r ihl ihr =>
    obtain ⟨_, _, _, _, _, hlv, hrv⟩ := hval
    unfold updateAt lookup lookupLeaf
    unfold lookupLeaf at hbitEq
    cases h1 : bitAt k1 p <;> cases h2 : bitAt k2 p
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hbitEq
      simp only [Bool.false_eq_true, ↓reduceIte, h2]
      exact ihl hlv hbitEq
    · simp [h2]
    · simp [h2]
    · simp only [h1, ↓reduceIte] at hbitEq
      simp only [↓reduceIte, h2]
      exact ihr hrv hbitEq

theorem insertAt_allKeys {P : ByteKey → Prop} {t : Patricia V} {mBit : Nat} {k : ByteKey} {v : V}
    (ht : t.AllKeys P) (hk : P k) : (t.insertAt mBit k v).AllKeys P := by
  induction t with
  | leaf _ _ =>
    unfold insertAt; split <;> first | exact ⟨ht, hk⟩ | exact ⟨hk, ht⟩
  | branch p l r ihl ihr =>
    unfold insertAt
    split
    · split <;> first | exact ⟨ht, hk⟩ | exact ⟨hk, ht⟩
    · split
      · exact ⟨ht.1, ihr ht.2⟩
      · exact ⟨ihl ht.1, ht.2⟩

theorem insertAt_bitsGt {bound : Nat} {t : Patricia V} {mBit : Nat} {k : ByteKey} {v : V}
    (ht : t.BitsGt bound) (hm : bound < mBit) : (t.insertAt mBit k v).BitsGt bound := by
  induction t with
  | leaf _ _ =>
    unfold insertAt; split <;> exact ⟨hm, trivial, trivial⟩
  | branch p l r ihl ihr =>
    unfold insertAt
    split
    · split
      · exact ⟨hm, ht, trivial⟩
      · exact ⟨hm, trivial, ht⟩
    · split
      · exact ⟨ht.1, ht.2.1, ihr ht.2.2⟩
      · exact ⟨ht.1, ihl ht.2.1, ht.2.2⟩

theorem insertAt_valid {t : Patricia V} {mBit : Nat} {k : ByteKey} {v : V}
    (hval : t.Valid) (hdiff : firstDiffBit (t.lookupLeaf k).1 k = some mBit) :
    (t.insertAt mBit k v).Valid := by
  induction t with
  | leaf ek ev =>
    unfold lookupLeaf at hdiff
    have hneq := firstDiffBit_neq hdiff
    have hlt := firstDiffBit_lt_eq hdiff
    unfold insertAt
    cases hkm : bitAt k mBit
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hekm : bitAt ek mBit = true := by
        cases h : bitAt ek mBit
        · rw [h, hkm] at hneq; exact absurd rfl hneq
        · rfl
      refine ⟨trivial, trivial, hkm, hekm, ?_, trivial, trivial⟩
      intro q hq
      exact ⟨bitAt k q, rfl, hlt q hq⟩
    · simp only [↓reduceIte]
      have hekm : bitAt ek mBit = false := by
        cases h : bitAt ek mBit
        · rfl
        · rw [h, hkm] at hneq; exact absurd rfl hneq
      refine ⟨trivial, trivial, hekm, hkm, ?_, trivial, trivial⟩
      intro q hq
      exact ⟨bitAt k q, hlt q hq, rfl⟩
  | branch p l r ihl ihr =>
    obtain ⟨hlgt, hrgt, hlp, hrp, hpref, hlv, hrv⟩ := hval
    unfold insertAt
    by_cases hmp : mBit < p
    · simp only [hmp, ↓reduceIte]
      have hgt_t : (branch p l r).BitsGt mBit :=
        ⟨hmp, bitsGt_mono (by omega) hlgt, bitsGt_mono (by omega) hrgt⟩
      have hval_t : (branch p l r).Valid := ⟨hlgt, hrgt, hlp, hrp, hpref, hlv, hrv⟩
      have hneq := firstDiffBit_neq hdiff
      have hlt := firstDiffBit_lt_eq hdiff
      have hall_m := allKeys_agree_le_of_bitsGt hval_t hgt_t k
      have hall_lt := allKeys_agree_lt_of_bitsGt hval_t hgt_t k
      cases hkm : bitAt k mBit
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have htm : (branch p l r).AllKeys (fun ek => bitAt ek mBit = true) := by
          apply allKeys_mono _ hall_m
          intro ek hek
          cases hleaf : bitAt ((branch p l r).lookupLeaf k).1 mBit
          · rw [hleaf, hkm] at hneq; exact absurd rfl hneq
          · rw [hek, hleaf]
        refine ⟨trivial, hgt_t, hkm, htm, ?_, trivial, hval_t⟩
        intro q hq
        refine ⟨bitAt k q, rfl, ?_⟩
        apply allKeys_mono _ (hall_lt q hq)
        intro ek hek; rw [hek, hlt q hq]
      · simp only [↓reduceIte]
        have htm : (branch p l r).AllKeys (fun ek => bitAt ek mBit = false) := by
          apply allKeys_mono _ hall_m
          intro ek hek
          cases hleaf : bitAt ((branch p l r).lookupLeaf k).1 mBit
          · rw [hek, hleaf]
          · rw [hleaf, hkm] at hneq; exact absurd rfl hneq
        refine ⟨hgt_t, trivial, htm, hkm, ?_, hval_t, trivial⟩
        intro q hq
        refine ⟨bitAt k q, ?_, rfl⟩
        apply allKeys_mono _ (hall_lt q hq)
        intro ek hek; rw [hek, hlt q hq]
    · simp only [hmp, ↓reduceIte]
      unfold lookupLeaf at hdiff
      cases hkp : bitAt k p
      · simp only [hkp, Bool.false_eq_true, ↓reduceIte] at hdiff ⊢
        have hpm : p < mBit := by
          have hne_mp : mBit ≠ p := by
            intro heq; subst heq
            have h1 := lookupLeaf_mem_allKeys hlp k
            exact firstDiffBit_neq hdiff (h1.trans hkp.symm)
          omega
        refine ⟨insertAt_bitsGt hlgt hpm, hrgt, insertAt_allKeys hlp hkp, hrp, ?_, ihl hlv hdiff, hrv⟩
        intro q hq
        obtain ⟨b, hbl, hbr⟩ := hpref q hq
        have hkb : bitAt k q = b := by
          rw [← firstDiffBit_lt_eq hdiff q (by omega)]
          exact lookupLeaf_mem_allKeys hbl k
        exact ⟨b, insertAt_allKeys hbl hkb, hbr⟩
      · simp only [hkp, ↓reduceIte] at hdiff ⊢
        have hpm : p < mBit := by
          have hne_mp : mBit ≠ p := by
            intro heq; subst heq
            have h1 := lookupLeaf_mem_allKeys hrp k
            exact firstDiffBit_neq hdiff (h1.trans hkp.symm)
          omega
        refine ⟨hlgt, insertAt_bitsGt hrgt hpm, hlp, insertAt_allKeys hrp hkp, ?_, hlv, ihr hrv hdiff⟩
        intro q hq
        obtain ⟨b, hbl, hbr⟩ := hpref q hq
        have hkb : bitAt k q = b := by
          rw [← firstDiffBit_lt_eq hdiff q (by omega)]
          exact lookupLeaf_mem_allKeys hbr k
        exact ⟨b, hbl, insertAt_allKeys hbr hkb⟩

theorem insertAt_lookup_self {t : Patricia V} {mBit : Nat} (k : ByteKey) (v : V) :
    (t.insertAt mBit k v).lookup k = some v := by
  unfold lookup
  suffices h : (t.insertAt mBit k v).lookupLeaf k = (k, v) by simp [h]
  induction t with
  | leaf _ _ =>
    unfold insertAt
    cases hkm : bitAt k mBit <;> simp [lookupLeaf, hkm]
  | branch p l r ihl ihr =>
    unfold insertAt
    by_cases hmp : mBit < p
    · simp only [hmp, ↓reduceIte]
      cases hkm : bitAt k mBit <;> simp [lookupLeaf, hkm]
    · simp only [hmp, ↓reduceIte]
      cases hkp : bitAt k p <;> simp [lookupLeaf, hkp, ihl, ihr]

theorem insertAt_lookup_other {t : Patricia V} {mBit : Nat} {k1 k2 : ByteKey} {v : V}
    (hval : t.Valid) (hdiff : firstDiffBit (t.lookupLeaf k1).1 k1 = some mBit) (hne : k1 ≠ k2) :
    (t.insertAt mBit k1 v).lookup k2 = t.lookup k2 := by
  induction t with
  | leaf ek ev =>
    unfold lookupLeaf at hdiff
    have hneq := firstDiffBit_neq hdiff
    unfold insertAt lookup
    cases h1 : bitAt k1 mBit <;> cases h2 : bitAt k2 mBit
    · simp only [Bool.false_eq_true, ↓reduceIte, lookupLeaf, h2]
      have hek1 : bitAt ek mBit = true := by
        cases h : bitAt ek mBit
        · rw [h, h1] at hneq; exact absurd rfl hneq
        · rfl
      have hne_ek : ek ≠ k2 := by intro h; subst h; rw [hek1] at h2; contradiction
      simp [hne, hne_ek]
    · simp [lookupLeaf, h2]
    · simp [lookupLeaf, h2]
    · simp only [↓reduceIte, lookupLeaf, h2]
      have hek1 : bitAt ek mBit = false := by
        cases h : bitAt ek mBit
        · rfl
        · rw [h, h1] at hneq; exact absurd rfl hneq
      have hne_ek : ek ≠ k2 := by intro h; subst h; rw [hek1] at h2; contradiction
      simp [hne, hne_ek]
  | branch p l r ihl ihr =>
    obtain ⟨hlgt, hrgt, hlp, hrp, hpref, hlv, hrv⟩ := hval
    have hval_t : (branch p l r).Valid := ⟨hlgt, hrgt, hlp, hrp, hpref, hlv, hrv⟩
    unfold insertAt
    by_cases hmp : mBit < p
    · simp only [hmp, ↓reduceIte]
      have hgt_t : (branch p l r).BitsGt mBit :=
        ⟨hmp, bitsGt_mono (by omega) hlgt, bitsGt_mono (by omega) hrgt⟩
      have hall_m := allKeys_agree_le_of_bitsGt hval_t hgt_t k1
      have hneq := firstDiffBit_neq hdiff
      cases h1 : bitAt k1 mBit <;> cases h2 : bitAt k2 mBit
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have htm : (branch p l r).AllKeys (fun ek => bitAt ek mBit = true) := by
          apply allKeys_mono _ hall_m
          intro ek hek
          cases hleaf : bitAt ((branch p l r).lookupLeaf k1).1 mBit
          · rw [hleaf, h1] at hneq; exact absurd rfl hneq
          · rw [hek, hleaf]
        have hnone := lookup_eq_none_of_allKeys_bit_ne htm (by rw [h2]; decide)
        rw [hnone]
        simp [lookup, lookupLeaf, h2, hne]
      · simp [lookup, lookupLeaf, h2]
      · simp [lookup, lookupLeaf, h2]
      · simp only [↓reduceIte]
        have htm : (branch p l r).AllKeys (fun ek => bitAt ek mBit = false) := by
          apply allKeys_mono _ hall_m
          intro ek hek
          cases hleaf : bitAt ((branch p l r).lookupLeaf k1).1 mBit
          · rw [hek, hleaf]
          · rw [hleaf, h1] at hneq; exact absurd rfl hneq
        have hnone := lookup_eq_none_of_allKeys_bit_ne htm (by rw [h2]; decide)
        rw [hnone]
        simp [lookup, lookupLeaf, h2, hne]
    · simp only [hmp, ↓reduceIte]
      unfold lookupLeaf at hdiff
      cases h1 : bitAt k1 p <;> cases h2 : bitAt k2 p
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hdiff ⊢
        simpa [lookup, lookupLeaf, h2] using ihl hlv hdiff
      · simp [lookup, lookupLeaf, h2]
      · simp [lookup, lookupLeaf, h2]
      · simp only [h1, ↓reduceIte] at hdiff ⊢
        simpa [lookup, lookupLeaf, h2] using ihr hrv hdiff

theorem insert_valid {t : Patricia V} (hval : t.Valid) (k : ByteKey) (v : V) :
    (t.insert k v).Valid := by
  unfold insert
  cases h : firstDiffBit (t.lookupLeaf k).1 k with
  | none => exact updateAt_valid hval ((firstDiffBit_none_iff _ _).mp h)
  | some mBit => exact insertAt_valid hval h

theorem insert_lookup_self {t : Patricia V} (k : ByteKey) (v : V) :
    (t.insert k v).lookup k = some v := by
  unfold insert
  cases h : firstDiffBit (t.lookupLeaf k).1 k with
  | none => exact updateAt_lookup_self k v
  | some mBit => exact insertAt_lookup_self k v

theorem insert_lookup_other {t : Patricia V} {k1 k2 : ByteKey} {v : V}
    (hval : t.Valid) (hne : ¬ BitEq k1 k2) :
    (t.insert k1 v).lookup k2 = t.lookup k2 := by
  unfold insert
  cases h : firstDiffBit (t.lookupLeaf k1).1 k1 with
  | none => exact updateAt_lookup_other hval ((firstDiffBit_none_iff _ _).mp h) hne
  | some mBit =>
    have hneq : k1 ≠ k2 := fun heq => hne (by subst heq; intro _; rfl)
    exact insertAt_lookup_other hval h hneq

theorem delete_allKeys {P : ByteKey → Prop} {t t' : Patricia V} {k : ByteKey}
    (ht : t.AllKeys P) (hd : t.delete k = some t') : t'.AllKeys P := by
  induction t generalizing t' with
  | leaf ek ev =>
    unfold delete at hd
    split at hd
    · contradiction
    · injection hd with heq; subst heq; exact ht
  | branch p l r ihl ihr =>
    unfold delete at hd
    split at hd
    · cases hr : r.delete k with
      | none => rw [hr] at hd; injection hd with heq; subst heq; exact ht.1
      | some r' => rw [hr] at hd; injection hd with heq; subst heq; exact ⟨ht.1, ihr ht.2 hr⟩
    · cases hl : l.delete k with
      | none => rw [hl] at hd; injection hd with heq; subst heq; exact ht.2
      | some l' => rw [hl] at hd; injection hd with heq; subst heq; exact ⟨ihl ht.1 hl, ht.2⟩

theorem delete_bitsGt {bound : Nat} {t t' : Patricia V} {k : ByteKey}
    (ht : t.BitsGt bound) (hd : t.delete k = some t') : t'.BitsGt bound := by
  induction t generalizing t' with
  | leaf ek ev =>
    unfold delete at hd
    split at hd
    · contradiction
    · injection hd with heq; subst heq; trivial
  | branch p l r ihl ihr =>
    unfold delete at hd
    split at hd
    · cases hr : r.delete k with
      | none => rw [hr] at hd; injection hd with heq; subst heq; exact ht.2.1
      | some r' => rw [hr] at hd; injection hd with heq; subst heq; exact ⟨ht.1, ht.2.1, ihr ht.2.2 hr⟩
    · cases hl : l.delete k with
      | none => rw [hl] at hd; injection hd with heq; subst heq; exact ht.2.2
      | some l' => rw [hl] at hd; injection hd with heq; subst heq; exact ⟨ht.1, ihl ht.2.1 hl, ht.2.2⟩

theorem delete_valid {t t' : Patricia V} {k : ByteKey}
    (hval : t.Valid) (hd : t.delete k = some t') : t'.Valid := by
  induction t generalizing t' with
  | leaf ek ev =>
    unfold delete at hd
    split at hd
    · contradiction
    · injection hd with heq; subst heq; trivial
  | branch p l r ihl ihr =>
    obtain ⟨hlgt, hrgt, hlp, hrp, hpref, hlv, hrv⟩ := hval
    unfold delete at hd
    split at hd
    · cases hr : r.delete k with
      | none => rw [hr] at hd; injection hd with heq; subst heq; exact hlv
      | some r' =>
        rw [hr] at hd; injection hd with heq; subst heq
        refine ⟨hlgt, delete_bitsGt hrgt hr, hlp, delete_allKeys hrp hr, ?_, hlv, ihr hrv hr⟩
        intro q hq
        obtain ⟨b, hbl, hbr⟩ := hpref q hq
        exact ⟨b, hbl, delete_allKeys hbr hr⟩
    · cases hl : l.delete k with
      | none => rw [hl] at hd; injection hd with heq; subst heq; exact hrv
      | some l' =>
        rw [hl] at hd; injection hd with heq; subst heq
        refine ⟨delete_bitsGt hlgt hl, hrgt, delete_allKeys hlp hl, hrp, ?_, ihl hlv hl, hrv⟩
        intro q hq
        obtain ⟨b, hbl, hbr⟩ := hpref q hq
        exact ⟨b, delete_allKeys hbl hl, hbr⟩

theorem delete_lookup_self {t : Patricia V} {k : ByteKey} (hval : t.Valid) :
    match t.delete k with
    | none => True
    | some t' => t'.lookup k = none := by
  induction t with
  | leaf ek ev =>
    unfold delete
    by_cases heq : ek == k
    · simp [heq]
    · simp [heq, lookup, lookupLeaf]
  | branch p l r ihl ihr =>
    obtain ⟨_, _, hlp, hrp, _, hlv, hrv⟩ := hval
    unfold delete
    cases hkp : bitAt k p
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hrec := ihl hlv
      cases hl : l.delete k with
      | none =>
        exact lookup_eq_none_of_allKeys_bit_ne hrp (by rw [hkp]; decide)
      | some l' =>
        rw [hl] at hrec
        simpa [lookup, lookupLeaf, hkp] using hrec
    · simp only [↓reduceIte]
      have hrec := ihr hrv
      cases hr : r.delete k with
      | none =>
        exact lookup_eq_none_of_allKeys_bit_ne hlp (by rw [hkp]; decide)
      | some r' =>
        rw [hr] at hrec
        simpa [lookup, lookupLeaf, hkp] using hrec

theorem delete_lookup_other {t : Patricia V} {k1 k2 : ByteKey} (hval : t.Valid) (hne : k1 ≠ k2) :
    (match t.delete k1 with
     | none => none
     | some t' => t'.lookup k2) = t.lookup k2 := by
  induction t with
  | leaf ek ev =>
    unfold delete lookup lookupLeaf
    by_cases heq : (ek == k1) = true
    · have hek : ek = k1 := beq_iff_eq.mp heq
      subst hek
      simp [hne]
    · simp [heq]
  | branch p l r ihl ihr =>
    obtain ⟨_, _, hlp, hrp, _, hlv, hrv⟩ := hval
    unfold delete
    cases h1 : bitAt k1 p <;> cases h2 : bitAt k2 p
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hrec := ihl hlv
      cases hl : l.delete k1 with
      | none =>
        rw [hl] at hrec
        have hnone_l : l.lookup k2 = none := hrec.symm
        have hnone_r : r.lookup k2 = none := lookup_eq_none_of_allKeys_bit_ne hrp (by rw [h2]; decide)
        have hbr : (branch p l r).lookup k2 = l.lookup k2 := by simp [lookup, lookupLeaf, h2]
        dsimp only
        rw [hbr, hnone_r, hnone_l]
      | some l' =>
        rw [hl] at hrec
        simpa [lookup, lookupLeaf, h2] using hrec
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hl : l.delete k1 with
      | none => simp [lookup, lookupLeaf, h2]
      | some l' => simp [lookup, lookupLeaf, h2]
    · simp only [↓reduceIte]
      cases hr : r.delete k1 with
      | none => simp [lookup, lookupLeaf, h2]
      | some r' => simp [lookup, lookupLeaf, h2]
    · simp only [↓reduceIte]
      have hrec := ihr hrv
      cases hr : r.delete k1 with
      | none =>
        rw [hr] at hrec
        have hnone_r : r.lookup k2 = none := hrec.symm
        have hnone_l : l.lookup k2 = none := lookup_eq_none_of_allKeys_bit_ne hlp (by rw [h2]; decide)
        have hbr : (branch p l r).lookup k2 = r.lookup k2 := by simp [lookup, lookupLeaf, h2]
        dsimp only
        rw [hbr, hnone_l, hnone_r]
      | some r' =>
        rw [hr] at hrec
        simpa [lookup, lookupLeaf, h2] using hrec

end Patricia

/-! ### Part 2: Full Height Optimized Trie (`HotNode` & `HotTree`) -/

/--
  A node in a Height Optimized Trie:
  - `leaf key val`: key-value leaf entry
  - `compound bi`: compound node with fanout `2 ≤ bi.numLeaves ≤ 32`, compiled into a
    `CompoundNode` with SPKs (`CompoundNode.ofBiNode bi`) for SIMD/SWAR bitmask search.
-/
inductive HotNode (V : Type) where
  | leaf (key : ByteKey) (val : V) : HotNode V
  | compound (bi : BiNode (HotNode V)) : HotNode V
  deriving Repr

/-- Top-level HOT map (possibly empty). -/
inductive HotTree (V : Type) where
  | empty : HotTree V
  | nonEmpty (root : HotNode V) : HotTree V
  deriving Repr

/-- Flattens a `HotNode` into its exact equivalent Binary Patricia Trie. -/
def HotNode.flatten : HotNode V → Patricia V
  | .leaf k v => .leaf k v
  | .compound bi => flattenBi bi
where
  flattenBi : BiNode (HotNode V) → Patricia V
    | .leaf c => c.flatten
    | .branch p l r => .branch p (flattenBi l) (flattenBi r)

/-- Checks whether all discriminative bits inside `bi` are strictly greater than `mBit`. -/
def BiNode.allGtBool (mBit : Nat) : BiNode α → Bool
  | .leaf _ => true
  | .branch p l r => decide (mBit < p) && l.allGtBool mBit && r.allGtBool mBit

theorem BiNode.allGtBool_eq_true (mBit : Nat) (b : BiNode α) :
    b.allGtBool mBit = true ↔ b.AllGt mBit := by
  induction b with
  | leaf _ => simp [allGtBool, AllGt]
  | branch p l r ihl ihr =>
    simp [allGtBool, AllGt, ihl, ihr, Bool.and_eq_true, and_assoc]

/-- Height of a `HotNode` in compound-node levels (`leaf = 0`). -/
def HotNode.height : HotNode V → Nat
  | .leaf _ _ => 0
  | .compound bi => 1 + heightBi bi
where
  heightBi : BiNode (HotNode V) → Nat
    | .leaf c => c.height
    | .branch _ l r => max (heightBi l) (heightBi r)

/--
  Structural well-formedness of a `HotNode`:
  1. Every compound node satisfies `2 ≤ bi.numLeaves ≤ MAX_FANOUT` (32),
     which by `BiNode.discBits_length_lt_numLeaves` guarantees `bi.discBits.length ≤ 31`.
  2. Every compound node's internal `BiNode` satisfies `bi.WF`.
  3. All child `HotNode`s recursively satisfy `NodeWF`.
-/
def HotNode.NodeWF : HotNode V → Prop
  | .leaf _ _ => True
  | .compound bi =>
    2 ≤ bi.numLeaves ∧ bi.numLeaves ≤ MAX_FANOUT ∧ bi.WF ∧ childrenWF bi
where
  childrenWF : BiNode (HotNode V) → Prop
    | .leaf c => c.NodeWF
    | .branch _ l r => childrenWF l ∧ childrenWF r

/-- Full HOT invariant: compound-node fanout/SPK invariants + Patricia key/prefix validity. -/
def HotNode.WF (n : HotNode V) : Prop :=
  n.NodeWF ∧ n.flatten.Valid

def HotTree.WF : HotTree V → Prop
  | .empty => True
  | .nonEmpty r => r.WF

/-- Corollary: every compound node in a well-formed HOT has `≤ 31` discriminative bits
    (so every SPK fits in a 31-bit non-negative Java `int`). -/
theorem HotNode.discBits_le_31 {bi : BiNode (HotNode V)} (h : (HotNode.compound bi).NodeWF) :
    bi.discBits.length ≤ 31 := by
  have hlt := bi.discBits_length_lt_numLeaves
  have hmax := h.2.1
  unfold MAX_FANOUT at hmax
  omega

/-! ### Lookup: Direct vs Compiled SPK Bitmask Lookup -/

def HotNode.lookupLeaf : HotNode V → ByteKey → ByteKey × V
  | .leaf ek ev, _ => (ek, ev)
  | .compound bi, k => lookupBi bi k
where
  lookupBi : BiNode (HotNode V) → ByteKey → ByteKey × V
    | .leaf c, k => c.lookupLeaf k
    | .branch p l r, k => if bitAt k p then lookupBi r k else lookupBi l k

def HotNode.lookup (n : HotNode V) (k : ByteKey) : Option V :=
  let res := n.lookupLeaf k
  if res.1 == k then some res.2 else none

private theorem sizeOf_biNode_lookup_lt (b : BiNode (HotNode V)) (k : ByteKey) :
    sizeOf (b.lookup k) < sizeOf b := by
  induction b with
  | leaf c => simp [BiNode.lookup]
  | branch p l r ihl ihr =>
    simp only [BiNode.lookup]
    split <;> (simp only [BiNode.branch.sizeOf_spec]; omega)

/--
  **Compiled Bitmask Lookup** (mirrors the actual Java HOT lookup path):
  At every compound node, extracts dense partial key (`extractDense`), computes the
  32-bit `matchMask` (`computeMatchMask`), and selects child `entries[Nat.log2 matchMask]`
  (`31 - Integer.numberOfLeadingZeros(matchMask)`).
-/
def HotNode.lookupCompiled : HotNode V → ByteKey → Option V
  | .leaf ek ev, k => if ek == k then some ev else none
  | .compound bi, k =>
    let cnode := CompoundNode.ofBiNode bi
    match h : cnode.lookup k with
    | none => none
    | some child =>
      have : sizeOf child < 1 + sizeOf bi := by
        have hEq : child = bi.lookup k := by
          rw [CompoundNode.lookup_ofBiNode] at h
          exact Option.some.inj h.symm
        subst hEq
        have := sizeOf_biNode_lookup_lt bi k
        omega
      child.lookupCompiled k
termination_by n => sizeOf n

def HotTree.lookup : HotTree V → ByteKey → Option V
  | .empty, _ => none
  | .nonEmpty r, k => r.lookup k

def HotTree.lookupCompiled : HotTree V → ByteKey → Option V
  | .empty, _ => none
  | .nonEmpty r, k => r.lookupCompiled k

private theorem lookupBi_eq_biNode_lookup (b : BiNode (HotNode V)) (k : ByteKey) :
    HotNode.lookupLeaf.lookupBi b k = (b.lookup k).lookupLeaf k := by
  induction b with
  | leaf c => rfl
  | branch p l r ihl ihr =>
    unfold HotNode.lookupLeaf.lookupBi BiNode.lookup
    split
    · exact ihr
    · exact ihl

/-- **Compiled Lookup Equivalence Theorem**:
    HOT's SPK bitmask lookup (`extractDense` + `computeMatchMask` + `Nat.log2`)
    returns the EXACT same result as logical `HotNode.lookup`! -/
theorem HotNode.lookupCompiled_eq_lookup (n : HotNode V) (k : ByteKey) :
    n.lookupCompiled k = n.lookup k := by
  match n with
  | .leaf ek ev =>
    rw [lookupCompiled]
    rfl
  | .compound bi =>
    rw [lookupCompiled]
    have hcl := CompoundNode.lookup_ofBiNode bi k
    have hrec : (bi.lookup k).lookupCompiled k = (bi.lookup k).lookup k :=
      HotNode.lookupCompiled_eq_lookup (bi.lookup k) k
    have hEq :
        (match h : (CompoundNode.ofBiNode bi).lookup k with
         | none => none
         | some child => child.lookupCompiled k) = (bi.lookup k).lookupCompiled k := by
      revert hcl
      cases (CompoundNode.ofBiNode bi).lookup k with
      | none => intro h; contradiction
      | some c => intro h; injection h with hc; subst hc; rfl
    rw [hEq, hrec]
    unfold lookup
    have hstep : (HotNode.compound bi).lookupLeaf k = (bi.lookup k).lookupLeaf k := by
      conv => lhs; unfold lookupLeaf
      exact lookupBi_eq_biNode_lookup bi k
    rw [hstep]
termination_by sizeOf n
decreasing_by
  have := sizeOf_biNode_lookup_lt bi k
  simp only [HotNode.compound.sizeOf_spec]
  omega

mutual
  /-- **Flattening Lookup Theorem**:
      `HotNode.lookupLeaf n k` equals `n.flatten.lookupLeaf k`! -/
  theorem HotNode.lookupLeaf_eq_flatten (n : HotNode V) (k : ByteKey) :
      n.lookupLeaf k = n.flatten.lookupLeaf k := by
    match n with
    | .leaf ek ev => rfl
    | .compound bi =>
      unfold HotNode.lookupLeaf HotNode.flatten
      exact lookupBi_eq_flattenBi bi k
  termination_by sizeOf n

  private theorem lookupBi_eq_flattenBi (b : BiNode (HotNode V)) (k : ByteKey) :
      HotNode.lookupLeaf.lookupBi b k = (HotNode.flatten.flattenBi b).lookupLeaf k := by
    match b with
    | .leaf c => exact HotNode.lookupLeaf_eq_flatten c k
    | .branch p l r =>
      unfold HotNode.lookupLeaf.lookupBi HotNode.flatten.flattenBi Patricia.lookupLeaf
      split
      · exact lookupBi_eq_flattenBi r k
      · exact lookupBi_eq_flattenBi l k
  termination_by sizeOf b
end

theorem HotNode.lookup_eq_flatten (n : HotNode V) (k : ByteKey) :
    n.lookup k = n.flatten.lookup k := by
  unfold lookup Patricia.lookup
  rw [lookupLeaf_eq_flatten]

theorem HotTree.lookupCompiled_eq_lookup (t : HotTree V) (k : ByteKey) :
    t.lookupCompiled k = t.lookup k := by
  cases t with
  | empty => rfl
  | nonEmpty r => exact r.lookupCompiled_eq_lookup k

/-! ### Part 3: Full HOT Insert (BiNode Integration, Height-Optimal Absorption, & 32-Fanout Splitting) -/

/-- Wraps a `BiNode` into a `HotNode`, unwrapping single-child `BiNode.leaf` to prevent 1-child compounds. -/
def wrapBiNode : BiNode (HotNode V) → HotNode V
  | .leaf c => c
  | b => .compound b

/-- Result of inserting into a `HotNode`: either absorbed in place or split into a parent `BiNode`. -/
inductive InsertResult (V : Type) where
  | absorbed (node : HotNode V) : InsertResult V
  | split (bit : Nat) (left right : HotNode V) : InsertResult V

/-- In-place value update when `firstDiffBit ek k = none` (exact key match). -/
def HotNode.updateAt (n : HotNode V) (k : ByteKey) (v : V) : HotNode V :=
  match n with
  | .leaf _ _ => .leaf k v
  | .compound bi => .compound (updateBi bi)
where
  updateBi : BiNode (HotNode V) → BiNode (HotNode V)
    | .leaf c => .leaf (c.updateAt k v)
    | .branch p l r =>
      if bitAt k p then .branch p l (updateBi r)
      else .branch p (updateBi l) r

/--
  Inserts `(k, v)` with known mismatch bit `mBit` into a `HotNode`:
  - If `mBit` is above all discriminative bits of `n`, returns `.split mBit left right`
    so the parent compound node can integrate it (without increasing height if parent has `< 32` children).
  - If `mBit` lies inside/below a compound node `bi`, integrates into `bi`.
  - If `bi` grows from 32 to 33 leaves, splits `bi` at its root discriminative bit into two
    valid children (each with `≤ 32` leaves) and returns `.split rootBit leftChild rightChild`.
-/
def HotNode.insertAt (n : HotNode V) (mBit : Nat) (k : ByteKey) (v : V) : InsertResult V :=
  match n with
  | .leaf ek ev =>
    if bitAt k mBit then .split mBit (.leaf ek ev) (.leaf k v)
    else .split mBit (.leaf k v) (.leaf ek ev)
  | .compound bi =>
    if bi.allGtBool mBit then
      if bitAt k mBit then .split mBit (.compound bi) (.leaf k v)
      else .split mBit (.leaf k v) (.compound bi)
    else
      let bi' := insertBi bi
      if bi'.numLeaves ≤ MAX_FANOUT then
        .absorbed (.compound bi')
      else
        match bi' with
        | .branch rootBit l' r' => .split rootBit (wrapBiNode l') (wrapBiNode r')
        | .leaf c => .absorbed c
where
  insertBi : BiNode (HotNode V) → BiNode (HotNode V)
    | .leaf c =>
      match c.insertAt mBit k v with
      | .absorbed c' => .leaf c'
      | .split sBit l r => .branch sBit (.leaf l) (.leaf r)
    | .branch p l r =>
      if mBit < p then
        if bitAt k mBit then .branch mBit (.branch p l r) (.leaf (.leaf k v))
        else .branch mBit (.leaf (.leaf k v)) (.branch p l r)
      else
        if bitAt k p then .branch p l (insertBi r)
        else .branch p (insertBi l) r

/--
  Height-optimal root combination (Binna et al., SIGMOD 2018 §4.2):
  When root insertion produces `.split bit l r`, absorb into `l` or `r` directly if it is
  a compound node with `< MAX_FANOUT` children (avoiding an unnecessary height increase!).
-/
def combineRootSplit (bit : Nat) (l r : HotNode V) : HotNode V :=
  match l, r with
  | .leaf lk lv, .compound rb =>
    if rb.numLeaves < MAX_FANOUT && rb.allGtBool bit then
      .compound (.branch bit (.leaf (.leaf lk lv)) rb)
    else
      .compound (.branch bit (.leaf (.leaf lk lv)) (.leaf (.compound rb)))
  | .compound lb, .leaf rk rv =>
    if lb.numLeaves < MAX_FANOUT && lb.allGtBool bit then
      .compound (.branch bit lb (.leaf (.leaf rk rv)))
    else
      .compound (.branch bit (.leaf (.compound lb)) (.leaf (.leaf rk rv)))
  | _, _ =>
    .compound (.branch bit (.leaf l) (.leaf r))

/-- Full HOT insert. -/
def HotTree.insert (t : HotTree V) (k : ByteKey) (v : V) : HotTree V :=
  match t with
  | .empty => .nonEmpty (.leaf k v)
  | .nonEmpty root =>
    match firstDiffBit (root.lookupLeaf k).1 k with
    | none => .nonEmpty (root.updateAt k v)
    | some mBit =>
      match root.insertAt mBit k v with
      | .absorbed root' => .nonEmpty root'
      | .split bit l r => .nonEmpty (combineRootSplit bit l r)

/-! ### Part 4: Full HOT Delete (BiNode Pruning, 1-Child Collapse, & Sibling Merging) -/

/--
  Delete-time sibling merging (Binna et al., SIGMOD 2018 §4.4):
  Inlines child compound nodes into a parent compound node whenever their discriminative bits
  respect the ancestor branch bit (`cb.allGtBool p`) and total fanout stays `≤ MAX_FANOUT`.
  Prevents tree-height inflation and memory fragmentation after heavy deletes while
  preserving `HotNode.flatten` identically.
-/
def inlineCompounds (bound : Option Nat) (budget : Nat) :
    BiNode (HotNode V) → BiNode (HotNode V) × Nat
  | .leaf (.compound cb) =>
    let extra := cb.numLeaves - 1
    let okGt := match bound with | none => true | some p => cb.allGtBool p
    if extra ≤ budget && okGt then
      (cb, budget - extra)
    else
      (.leaf (.compound cb), budget)
  | .leaf (.leaf k v) => (.leaf (.leaf k v), budget)
  | .branch p l r =>
    let res1 := inlineCompounds (some p) budget l
    let res2 := inlineCompounds (some p) res1.2 r
    (.branch p res1.1 res2.1, res2.2)

/-- Deletes `k` from a `HotNode`, pruning empty branches, merging underfilled sibling
    compound nodes, and collapsing 1-child compound nodes. -/
def HotNode.delete (n : HotNode V) (k : ByteKey) : Option (HotNode V) :=
  match n with
  | .leaf ek ev => if ek == k then none else some (.leaf ek ev)
  | .compound bi =>
    (deleteBi bi).map fun bi' =>
      let merged := (inlineCompounds none (MAX_FANOUT - bi'.numLeaves) bi').1
      wrapBiNode merged
where
  deleteBi : BiNode (HotNode V) → Option (BiNode (HotNode V))
    | .leaf c => (c.delete k).map .leaf
    | .branch p l r =>
      if bitAt k p then
        match deleteBi r with
        | none => some l
        | some r' => some (.branch p l r')
      else
        match deleteBi l with
        | none => some r
        | some l' => some (.branch p l' r)

/-- Full HOT delete. -/
def HotTree.delete (t : HotTree V) (k : ByteKey) : HotTree V :=
  match t with
  | .empty => .empty
  | .nonEmpty root =>
    match root.delete k with
    | none => .empty
    | some root' => .nonEmpty root'

/-! ### Part 5: Machine-Checked Refinement & Invariant Proofs -/

theorem wrapBiNode_flatten (b : BiNode (HotNode V)) :
    (wrapBiNode b).flatten = HotNode.flatten.flattenBi b := by
  cases b with
  | leaf c => rfl
  | branch p l r => rfl

theorem wrapBiNode_nodeWF {b : BiNode (HotNode V)}
    (hmax : b.numLeaves ≤ MAX_FANOUT) (hwf : b.WF) (hc : HotNode.NodeWF.childrenWF b) :
    (wrapBiNode b).NodeWF := by
  cases b with
  | leaf c => exact hc
  | branch p l r =>
    have hl := l.numLeaves_pos
    have hr := r.numLeaves_pos
    exact ⟨by simp [BiNode.numLeaves]; omega, hmax, hwf, hc⟩

theorem combineRootSplit_flatten (bit : Nat) (l r : HotNode V) :
    (combineRootSplit bit l r).flatten = .branch bit l.flatten r.flatten := by
  cases l <;> cases r <;> simp only [combineRootSplit]
  · rfl
  · split <;> rfl
  · split <;> rfl
  · rfl

theorem combineRootSplit_nodeWF {bit : Nat} {l r : HotNode V}
    (hl : l.NodeWF) (hr : r.NodeWF) :
    (combineRootSplit bit l r).NodeWF := by
  cases l with
  | leaf lk lv =>
    cases r with
    | leaf rk rv =>
      exact ⟨by simp [BiNode.numLeaves], by simp [BiNode.numLeaves, MAX_FANOUT],
             ⟨trivial, trivial, trivial, trivial⟩, ⟨trivial, trivial⟩⟩
    | compound rb =>
      unfold combineRootSplit
      by_cases hc : (rb.numLeaves < MAX_FANOUT && rb.allGtBool bit) = true
      · simp only [hc, ↓reduceIte]
        rw [Bool.and_eq_true] at hc
        have hlt : rb.numLeaves < MAX_FANOUT := of_decide_eq_true hc.1
        have hgt : rb.AllGt bit := (BiNode.allGtBool_eq_true bit rb).mp hc.2
        obtain ⟨hmin, _, hbwf, hch⟩ := hr
        refine ⟨by simp [BiNode.numLeaves]; omega, by simp [BiNode.numLeaves]; omega,
                ⟨trivial, hgt, trivial, hbwf⟩, ⟨trivial, hch⟩⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by simp [BiNode.numLeaves], by simp [BiNode.numLeaves, MAX_FANOUT],
               ⟨trivial, trivial, trivial, trivial⟩, ⟨trivial, hr⟩⟩
  | compound lb =>
    cases r with
    | leaf rk rv =>
      unfold combineRootSplit
      by_cases hc : (lb.numLeaves < MAX_FANOUT && lb.allGtBool bit) = true
      · simp only [hc, ↓reduceIte]
        rw [Bool.and_eq_true] at hc
        have hlt : lb.numLeaves < MAX_FANOUT := of_decide_eq_true hc.1
        have hgt : lb.AllGt bit := (BiNode.allGtBool_eq_true bit lb).mp hc.2
        obtain ⟨hmin, _, hbwf, hch⟩ := hl
        refine ⟨by simp [BiNode.numLeaves]; omega, by simp [BiNode.numLeaves]; omega,
                ⟨hgt, trivial, hbwf, trivial⟩, ⟨hch, trivial⟩⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by simp [BiNode.numLeaves], by simp [BiNode.numLeaves, MAX_FANOUT],
               ⟨trivial, trivial, trivial, trivial⟩, ⟨hl, trivial⟩⟩
    | compound rb =>
      exact ⟨by simp [BiNode.numLeaves], by simp [BiNode.numLeaves, MAX_FANOUT],
             ⟨trivial, trivial, trivial, trivial⟩, ⟨hl, hr⟩⟩

/-! #### `updateAt` Simulation & Invariants -/

mutual
  theorem HotNode.updateAt_flatten (n : HotNode V) (k : ByteKey) (v : V) :
      (n.updateAt k v).flatten = n.flatten.updateAt k v := by
    match n with
    | .leaf _ _ => rfl
    | .compound bi =>
      unfold HotNode.updateAt HotNode.flatten
      exact updateBi_flatten bi k v
  termination_by sizeOf n

  private theorem updateBi_flatten (b : BiNode (HotNode V)) (k : ByteKey) (v : V) :
      HotNode.flatten.flattenBi (HotNode.updateAt.updateBi k v b) =
      (HotNode.flatten.flattenBi b).updateAt k v := by
    match b with
    | .leaf c => exact HotNode.updateAt_flatten c k v
    | .branch p l r =>
      unfold HotNode.updateAt.updateBi HotNode.flatten.flattenBi Patricia.updateAt
      cases hkp : bitAt k p
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [updateBi_flatten l k v]
      · simp only [↓reduceIte]
        rw [updateBi_flatten r k v]
  termination_by sizeOf b
end

mutual
  theorem HotNode.updateAt_nodeWF (n : HotNode V) (hn : n.NodeWF) (k : ByteKey) (v : V) :
      (n.updateAt k v).NodeWF := by
    match n with
    | .leaf _ _ => trivial
    | .compound bi =>
      obtain ⟨hmin, hmax, hbwf, hch⟩ := hn
      obtain ⟨hcnt, _, hwf', hch'⟩ := updateBi_nodeWF bi hbwf hch k v
      exact ⟨by omega, by omega, hwf', hch'⟩
  termination_by sizeOf n

  private theorem updateBi_nodeWF (b : BiNode (HotNode V)) (hbwf : b.WF)
      (hch : HotNode.NodeWF.childrenWF b) (k : ByteKey) (v : V) :
      (HotNode.updateAt.updateBi k v b).numLeaves = b.numLeaves ∧
      (∀ bound, b.AllGt bound → (HotNode.updateAt.updateBi k v b).AllGt bound) ∧
      (HotNode.updateAt.updateBi k v b).WF ∧
      HotNode.NodeWF.childrenWF (HotNode.updateAt.updateBi k v b) := by
    match b with
    | .leaf c =>
      exact ⟨rfl, fun _ _ => trivial, trivial, HotNode.updateAt_nodeWF c hch k v⟩
    | .branch p l r =>
      obtain ⟨hlgt, hrgt, hlwf, hrwf⟩ := hbwf
      obtain ⟨hlch, hrch⟩ := hch
      unfold HotNode.updateAt.updateBi
      split
      · obtain ⟨hrcnt, hrall, hrwf', hrch'⟩ := updateBi_nodeWF r hrwf hrch k v
        refine ⟨by simp [BiNode.numLeaves, hrcnt], ?_, ⟨hlgt, hrall p hrgt, hlwf, hrwf'⟩, ⟨hlch, hrch'⟩⟩
        intro bound ⟨hp, hbl, hbr⟩
        exact ⟨hp, hbl, hrall bound hbr⟩
      · obtain ⟨hlcnt, hlall, hlwf', hlch'⟩ := updateBi_nodeWF l hlwf hlch k v
        refine ⟨by simp [BiNode.numLeaves, hlcnt], ?_, ⟨hlall p hlgt, hrgt, hlwf', hrwf⟩, ⟨hlch', hrch⟩⟩
        intro bound ⟨hp, hbl, hbr⟩
        exact ⟨hp, hlall bound hbl, hbr⟩
  termination_by sizeOf b
end

/-! #### `insertAt` Simulation & Invariants -/

/-- Specification predicate for `InsertResult`: preserves `NodeWF`, `flatten`, and lower bound on split bit. -/
def InsertResult.Spec (orig : HotNode V) (mBit : Nat) (k : ByteKey) (v : V)
    (res : InsertResult V) : Prop :=
  match res with
  | .absorbed n' =>
    n'.NodeWF ∧ n'.flatten = orig.flatten.insertAt mBit k v
  | .split sBit l r =>
    (∀ bound, orig.flatten.BitsGt bound → bound < mBit → bound < sBit) ∧
    l.NodeWF ∧ r.NodeWF ∧
    Patricia.branch sBit l.flatten r.flatten = orig.flatten.insertAt mBit k v

mutual
  theorem HotNode.insertAt_spec (n : HotNode V) (mBit : Nat) (k : ByteKey) (v : V)
      (hn : n.NodeWF) (hval : n.flatten.Valid)
      (hdiff : firstDiffBit (n.flatten.lookupLeaf k).1 k = some mBit) :
      (n.insertAt mBit k v).Spec n mBit k v := by
    match n with
    | .leaf ek ev =>
      unfold HotNode.insertAt
      cases hkm : bitAt k mBit <;>
        exact ⟨fun _ _ hm => hm, trivial, trivial, by simp [HotNode.flatten, Patricia.insertAt, hkm]⟩
    | .compound bi =>
      obtain ⟨hmin, hmax, hbwf, hch⟩ := hn
      cases hbi : bi with
      | leaf c =>
        rw [hbi] at hmin
        simp [BiNode.numLeaves] at hmin
      | branch rootBit l r =>
        subst hbi
        obtain ⟨hlgt, hrgt, hlwf, hrwf⟩ := hbwf
        obtain ⟨hlch, hrch⟩ := hch
        unfold HotNode.flatten HotNode.flatten.flattenBi at hval hdiff
        obtain ⟨hfl_gt, hfr_gt, hfl_p, hfr_p, _, hfl_val, hfr_val⟩ := hval
        unfold HotNode.insertAt
        by_cases hall : (BiNode.branch rootBit l r).allGtBool mBit = true
        · simp only [hall, ↓reduceIte]
          have hgt := (BiNode.allGtBool_eq_true mBit _).mp hall
          have hm_lt : mBit < rootBit := hgt.1
          cases hkm : bitAt k mBit
          · simp only [Bool.false_eq_true, ↓reduceIte, InsertResult.Spec]
            exact ⟨fun _ _ hm => hm, trivial,
                   ⟨hmin, hmax, ⟨hlgt, hrgt, hlwf, hrwf⟩, ⟨hlch, hrch⟩⟩,
                   by simp [HotNode.flatten, HotNode.flatten.flattenBi, Patricia.insertAt, hm_lt, hkm]⟩
          · simp only [↓reduceIte, InsertResult.Spec]
            exact ⟨fun _ _ hm => hm,
                   ⟨hmin, hmax, ⟨hlgt, hrgt, hlwf, hrwf⟩, ⟨hlch, hrch⟩⟩, trivial,
                   by simp [HotNode.flatten, HotNode.flatten.flattenBi, Patricia.insertAt, hm_lt, hkm]⟩
        · have hnot_lt : ¬(mBit < rootBit) := by
            intro hlt
            have hgt : (BiNode.branch rootBit l r).AllGt mBit :=
              ⟨hlt, BiNode.allGt_mono (by omega) hlgt, BiNode.allGt_mono (by omega) hrgt⟩
            exact hall ((BiNode.allGtBool_eq_true mBit _).mpr hgt)
          simp only [hall, Bool.false_eq_true, ↓reduceIte]
          have hbi_eq :
              HotNode.insertAt.insertBi mBit k v (BiNode.branch rootBit l r) =
              if bitAt k rootBit then
                BiNode.branch rootBit l (HotNode.insertAt.insertBi mBit k v r)
              else
                BiNode.branch rootBit (HotNode.insertAt.insertBi mBit k v l) r := by
            conv => lhs; unfold HotNode.insertAt.insertBi
            simp [hnot_lt]
          rw [hbi_eq]
          have hl_pos := l.numLeaves_pos
          have hr_pos := r.numLeaves_pos
          simp only [BiNode.numLeaves] at hmin hmax
          unfold Patricia.lookupLeaf at hdiff
          cases hkr : bitAt k rootBit
          · simp only [hkr, Bool.false_eq_true, ↓reduceIte] at hdiff ⊢
            have hroot_lt_m : rootBit < mBit := by
              have hne : mBit ≠ rootBit := by
                intro heq; subst heq
                have h1 := Patricia.lookupLeaf_mem_allKeys hfl_p k
                exact firstDiffBit_neq hdiff (h1.trans hkr.symm)
              omega
            obtain ⟨hl_ge, hl_le, hl'_wf, hl'_ch, hl'_gt, hl'_flat⟩ :=
              insertBi_spec l mBit k v hlwf hlch hfl_val hdiff
            have hl'_allgt : (HotNode.insertAt.insertBi mBit k v l).AllGt rootBit :=
              hl'_gt rootBit hfl_gt hroot_lt_m
            have hl'_max : (HotNode.insertAt.insertBi mBit k v l).numLeaves ≤ MAX_FANOUT := by omega
            have hr_max : r.numLeaves ≤ MAX_FANOUT := by omega
            have hflat_br :
                Patricia.branch rootBit
                  (HotNode.flatten.flattenBi (HotNode.insertAt.insertBi mBit k v l))
                  (HotNode.flatten.flattenBi r) =
                (HotNode.compound (BiNode.branch rootBit l r)).flatten.insertAt mBit k v := by
              simp [HotNode.flatten, HotNode.flatten.flattenBi, Patricia.insertAt, hnot_lt, hkr, hl'_flat]
            by_cases hfit : (BiNode.branch rootBit (HotNode.insertAt.insertBi mBit k v l) r).numLeaves ≤ MAX_FANOUT
            · simp only [hfit, ↓reduceIte, InsertResult.Spec]
              exact ⟨⟨by simp [BiNode.numLeaves]; omega, hfit,
                      ⟨hl'_allgt, hrgt, hl'_wf, hrwf⟩, ⟨hl'_ch, hrch⟩⟩, hflat_br⟩
            · simp only [hfit, ↓reduceIte, InsertResult.Spec]
              refine ⟨?_, wrapBiNode_nodeWF hl'_max hl'_wf hl'_ch, wrapBiNode_nodeWF hr_max hrwf hrch, ?_⟩
              · intro bound hbg _
                exact hbg.1
              · rw [wrapBiNode_flatten, wrapBiNode_flatten]
                exact hflat_br
          · simp only [hkr, ↓reduceIte] at hdiff ⊢
            have hroot_lt_m : rootBit < mBit := by
              have hne : mBit ≠ rootBit := by
                intro heq; subst heq
                have h1 := Patricia.lookupLeaf_mem_allKeys hfr_p k
                exact firstDiffBit_neq hdiff (h1.trans hkr.symm)
              omega
            obtain ⟨hr_ge, hr_le, hr'_wf, hr'_ch, hr'_gt, hr'_flat⟩ :=
              insertBi_spec r mBit k v hrwf hrch hfr_val hdiff
            have hr'_allgt : (HotNode.insertAt.insertBi mBit k v r).AllGt rootBit :=
              hr'_gt rootBit hfr_gt hroot_lt_m
            have hl_max : l.numLeaves ≤ MAX_FANOUT := by omega
            have hr'_max : (HotNode.insertAt.insertBi mBit k v r).numLeaves ≤ MAX_FANOUT := by omega
            have hflat_br :
                Patricia.branch rootBit
                  (HotNode.flatten.flattenBi l)
                  (HotNode.flatten.flattenBi (HotNode.insertAt.insertBi mBit k v r)) =
                (HotNode.compound (BiNode.branch rootBit l r)).flatten.insertAt mBit k v := by
              simp [HotNode.flatten, HotNode.flatten.flattenBi, Patricia.insertAt, hnot_lt, hkr, hr'_flat]
            by_cases hfit : (BiNode.branch rootBit l (HotNode.insertAt.insertBi mBit k v r)).numLeaves ≤ MAX_FANOUT
            · simp only [hfit, ↓reduceIte, InsertResult.Spec]
              exact ⟨⟨by simp [BiNode.numLeaves]; omega, hfit,
                      ⟨hlgt, hr'_allgt, hlwf, hr'_wf⟩, ⟨hlch, hr'_ch⟩⟩, hflat_br⟩
            · simp only [hfit, ↓reduceIte, InsertResult.Spec]
              refine ⟨?_, wrapBiNode_nodeWF hl_max hlwf hlch, wrapBiNode_nodeWF hr'_max hr'_wf hr'_ch, ?_⟩
              · intro bound hbg _
                exact hbg.1
              · rw [wrapBiNode_flatten, wrapBiNode_flatten]
                exact hflat_br
  termination_by sizeOf n

  private theorem insertBi_spec (b : BiNode (HotNode V)) (mBit : Nat) (k : ByteKey) (v : V)
      (hbwf_b : b.WF) (hch_b : HotNode.NodeWF.childrenWF b)
      (hval_b : (HotNode.flatten.flattenBi b).Valid)
      (hdiff_b : firstDiffBit ((HotNode.flatten.flattenBi b).lookupLeaf k).1 k = some mBit) :
      let b' := HotNode.insertAt.insertBi mBit k v b
      b.numLeaves ≤ b'.numLeaves ∧
      b'.numLeaves ≤ b.numLeaves + 1 ∧
      b'.WF ∧
      HotNode.NodeWF.childrenWF b' ∧
      (∀ bound, (HotNode.flatten.flattenBi b).BitsGt bound → bound < mBit → b'.AllGt bound) ∧
      HotNode.flatten.flattenBi b' = (HotNode.flatten.flattenBi b).insertAt mBit k v := by
    match b with
    | .leaf c =>
      unfold HotNode.insertAt.insertBi
      have hrec := HotNode.insertAt_spec c mBit k v hch_b hval_b hdiff_b
      cases hres : c.insertAt mBit k v with
      | absorbed c' =>
        rw [hres] at hrec
        obtain ⟨hc'_wf, hc'_flat⟩ := hrec
        exact ⟨Nat.le_refl _, by simp [BiNode.numLeaves], trivial, hc'_wf,
               fun _ _ _ => trivial, hc'_flat⟩
      | split sBit sl sr =>
        rw [hres] at hrec
        obtain ⟨hs_gt, hsl_wf, hsr_wf, hs_flat⟩ := hrec
        refine ⟨by simp [BiNode.numLeaves], by simp [BiNode.numLeaves],
                ⟨trivial, trivial, trivial, trivial⟩, ⟨hsl_wf, hsr_wf⟩, ?_, hs_flat⟩
        intro bound hbg hbm
        exact ⟨hs_gt bound hbg hbm, trivial, trivial⟩
    | .branch p bl br =>
      obtain ⟨hbl_gt, hbr_gt, hbl_wf, hbr_wf⟩ := hbwf_b
      obtain ⟨hbl_ch, hbr_ch⟩ := hch_b
      unfold HotNode.flatten.flattenBi at hval_b hdiff_b
      obtain ⟨hfl_gt, hfr_gt, hfl_p, hfr_p, _, hfl_val, hfr_val⟩ := hval_b
      unfold HotNode.insertAt.insertBi
      by_cases hmp : mBit < p
      · simp only [hmp, ↓reduceIte]
        have hgt_b : (BiNode.branch p bl br).AllGt mBit :=
          ⟨hmp, BiNode.allGt_mono (by omega) hbl_gt, BiNode.allGt_mono (by omega) hbr_gt⟩
        cases hkm : bitAt k mBit
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨by simp [BiNode.numLeaves], by simp [BiNode.numLeaves]; omega,
                  ⟨trivial, hgt_b, trivial, ⟨hbl_gt, hbr_gt, hbl_wf, hbr_wf⟩⟩,
                  ⟨trivial, ⟨hbl_ch, hbr_ch⟩⟩, ?_, ?_⟩
          · intro bound hbg hbm
            exact ⟨hbm, trivial, BiNode.allGt_mono (by omega) hgt_b⟩
          · simp [HotNode.flatten.flattenBi, HotNode.flatten, Patricia.insertAt, hmp, hkm]
        · simp only [↓reduceIte]
          refine ⟨by simp [BiNode.numLeaves], by simp [BiNode.numLeaves],
                  ⟨hgt_b, trivial, ⟨hbl_gt, hbr_gt, hbl_wf, hbr_wf⟩, trivial⟩,
                  ⟨⟨hbl_ch, hbr_ch⟩, trivial⟩, ?_, ?_⟩
          · intro bound hbg hbm
            exact ⟨hbm, BiNode.allGt_mono (by omega) hgt_b, trivial⟩
          · simp [HotNode.flatten.flattenBi, HotNode.flatten, Patricia.insertAt, hmp, hkm]
      · simp only [hmp, ↓reduceIte]
        unfold Patricia.lookupLeaf at hdiff_b
        cases hkp : bitAt k p
        · simp only [hkp, Bool.false_eq_true, ↓reduceIte] at hdiff_b ⊢
          have hp_lt_m : p < mBit := by
            have hne : mBit ≠ p := by
              intro heq; subst heq
              have h1 := Patricia.lookupLeaf_mem_allKeys hfl_p k
              exact firstDiffBit_neq hdiff_b (h1.trans hkp.symm)
            omega
          obtain ⟨hge, hle, hwf', hch', hgt', hflat'⟩ :=
            insertBi_spec bl mBit k v hbl_wf hbl_ch hfl_val hdiff_b
          refine ⟨by simp [BiNode.numLeaves]; omega, by simp [BiNode.numLeaves]; omega,
                  ⟨hgt' p hfl_gt hp_lt_m, hbr_gt, hwf', hbr_wf⟩,
                  ⟨hch', hbr_ch⟩, ?_, ?_⟩
          · intro bound hbg hbm
            have hbp : bound < p := hbg.1
            exact ⟨hbp, hgt' bound hbg.2.1 hbm, BiNode.allGt_mono (by omega) hbr_gt⟩
          · simp [HotNode.flatten.flattenBi, Patricia.insertAt, hmp, hkp, hflat']
        · simp only [hkp, ↓reduceIte] at hdiff_b ⊢
          have hp_lt_m : p < mBit := by
            have hne : mBit ≠ p := by
              intro heq; subst heq
              have h1 := Patricia.lookupLeaf_mem_allKeys hfr_p k
              exact firstDiffBit_neq hdiff_b (h1.trans hkp.symm)
            omega
          obtain ⟨hge, hle, hwf', hch', hgt', hflat'⟩ :=
            insertBi_spec br mBit k v hbr_wf hbr_ch hfr_val hdiff_b
          refine ⟨by simp [BiNode.numLeaves]; omega, by simp [BiNode.numLeaves]; omega,
                  ⟨hbl_gt, hgt' p hfr_gt hp_lt_m, hbl_wf, hwf'⟩,
                  ⟨hbl_ch, hch'⟩, ?_, ?_⟩
          · intro bound hbg hbm
            have hbp : bound < p := hbg.1
            exact ⟨hbp, BiNode.allGt_mono (by omega) hbl_gt, hgt' bound hbg.2.2 hbm⟩
          · simp [HotNode.flatten.flattenBi, Patricia.insertAt, hmp, hkp, hflat']
  termination_by sizeOf b
end

/-! #### `inlineCompounds` & `delete` Simulation & Invariants -/

theorem inlineCompounds_spec (bound : Option Nat) (budget : Nat) (b : BiNode (HotNode V))
    (hbwf : b.WF) (hch : HotNode.NodeWF.childrenWF b) :
    let res := inlineCompounds bound budget b
    res.2 ≤ budget ∧
    res.1.numLeaves + res.2 = b.numLeaves + budget ∧
    res.1.WF ∧
    HotNode.NodeWF.childrenWF res.1 ∧
    (∀ p, bound = some p → b.AllGt p → res.1.AllGt p) ∧
    HotNode.flatten.flattenBi res.1 = HotNode.flatten.flattenBi b := by
  induction b generalizing bound budget with
  | leaf c =>
    cases c with
    | leaf k v =>
      exact ⟨Nat.le_refl _, rfl, trivial, trivial, fun _ _ _ => trivial, rfl⟩
    | compound cb =>
      unfold inlineCompounds
      by_cases hc : ((cb.numLeaves - 1 ≤ budget) &&
                     (match bound with | none => true | some p => cb.allGtBool p)) = true
      · simp only [hc, ↓reduceIte]
        rw [Bool.and_eq_true] at hc
        have hextra : cb.numLeaves - 1 ≤ budget := of_decide_eq_true hc.1
        obtain ⟨hmin, _, hcbwf, hcbch⟩ := hch
        refine ⟨by omega, ?_, hcbwf, hcbch, ?_, rfl⟩
        · simp only [BiNode.numLeaves]; omega
        · intro p hbp _
          rw [hbp] at hc
          exact (BiNode.allGtBool_eq_true p cb).mp hc.2
      · simp only [hc]
        exact ⟨Nat.le_refl _, rfl, trivial, hch, fun _ _ _ => trivial, rfl⟩
  | branch p l r ihl ihr =>
    obtain ⟨hlgt, hrgt, hlwf, hrwf⟩ := hbwf
    obtain ⟨hlch, hrch⟩ := hch
    obtain ⟨hrem1, hcnt1, hwf1, hch1, hgt1, hflat1⟩ := ihl (some p) budget hlwf hlch
    obtain ⟨hrem2, hcnt2, hwf2, hch2, hgt2, hflat2⟩ :=
      ihr (some p) (inlineCompounds (some p) budget l).2 hrwf hrch
    unfold inlineCompounds
    dsimp only
    refine ⟨by omega, ?_, ⟨hgt1 p rfl hlgt, hgt2 p rfl hrgt, hwf1, hwf2⟩, ⟨hch1, hch2⟩, ?_, ?_⟩
    · simp only [BiNode.numLeaves]; omega
    · intro q hbq ⟨hqp, _, _⟩
      exact ⟨hqp, BiNode.allGt_mono (by omega) (hgt1 p rfl hlgt),
                  BiNode.allGt_mono (by omega) (hgt2 p rfl hrgt)⟩
    · simp only [HotNode.flatten.flattenBi, hflat1, hflat2]

mutual
  theorem HotNode.delete_spec (n : HotNode V) (k : ByteKey) (hn : n.NodeWF) :
      (n.delete k).map HotNode.flatten = n.flatten.delete k ∧
      ∀ n', n.delete k = some n' → n'.NodeWF := by
    match n with
    | .leaf ek ev =>
      unfold HotNode.delete HotNode.flatten Patricia.delete
      by_cases heq : (ek == k) = true
      · simp [heq]
      · simp [heq, HotNode.NodeWF, HotNode.flatten]
    | .compound bi =>
      obtain ⟨_, hmax, hbwf, hch⟩ := hn
      obtain ⟨hflat, hsub⟩ := deleteBi_spec bi k hbwf hch
      unfold HotNode.delete HotNode.flatten
      constructor
      · cases hd : HotNode.delete.deleteBi k bi with
        | none =>
          rw [hd] at hflat
          simpa using hflat
        | some bi' =>
          rw [hd] at hflat
          obtain ⟨_, _, hwf', hch'⟩ := hsub bi' hd
          have hmflat := (inlineCompounds_spec none (MAX_FANOUT - bi'.numLeaves) bi' hwf' hch').2.2.2.2.2
          simp only [Option.map_some, wrapBiNode_flatten, hmflat]
          simpa using hflat
      · intro n' hn'
        cases hd : HotNode.delete.deleteBi k bi with
        | none => rw [hd] at hn'; simp at hn'
        | some bi' =>
          rw [hd] at hn'
          simp only [Option.map_some, Option.some.injEq] at hn'
          subst hn'
          obtain ⟨hle, _, hwf', hch'⟩ := hsub bi' hd
          obtain ⟨_, hcnt, hmwf, hmch, _, _⟩ :=
            inlineCompounds_spec none (MAX_FANOUT - bi'.numLeaves) bi' hwf' hch'
          exact wrapBiNode_nodeWF (by omega) hmwf hmch
  termination_by sizeOf n

  private theorem deleteBi_spec (b : BiNode (HotNode V)) (k : ByteKey)
      (hbwf : b.WF) (hch : HotNode.NodeWF.childrenWF b) :
      (HotNode.delete.deleteBi k b).map HotNode.flatten.flattenBi =
        (HotNode.flatten.flattenBi b).delete k ∧
      ∀ b', HotNode.delete.deleteBi k b = some b' →
        b'.numLeaves ≤ b.numLeaves ∧
        (∀ bound, b.AllGt bound → b'.AllGt bound) ∧
        b'.WF ∧
        HotNode.NodeWF.childrenWF b' := by
    match b with
    | .leaf c =>
      obtain ⟨hflat, hwf⟩ := HotNode.delete_spec c k hch
      unfold HotNode.delete.deleteBi HotNode.flatten.flattenBi
      constructor
      · cases hd : c.delete k with
        | none => rw [hd] at hflat; simpa using hflat
        | some c' => rw [hd] at hflat; simpa [HotNode.flatten.flattenBi] using hflat
      · intro b' hb'
        cases hd : c.delete k with
        | none => rw [hd] at hb'; simp at hb'
        | some c' =>
          rw [hd] at hb'
          simp only [Option.map_some, Option.some.injEq] at hb'
          subst hb'
          exact ⟨Nat.le_refl _, fun _ _ => trivial, trivial, hwf c' hd⟩
    | .branch p l r =>
      obtain ⟨hlgt, hrgt, hlwf, hrwf⟩ := hbwf
      obtain ⟨hlch, hrch⟩ := hch
      unfold HotNode.delete.deleteBi HotNode.flatten.flattenBi Patricia.delete
      cases hkp : bitAt k p
      · simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hflat_l, hsub_l⟩ := deleteBi_spec l k hlwf hlch
        cases hdl : HotNode.delete.deleteBi k l with
        | none =>
          rw [hdl] at hflat_l
          have hdel_none : (HotNode.flatten.flattenBi l).delete k = none := by simpa using hflat_l.symm
          rw [hdel_none]
          refine ⟨rfl, ?_⟩
          intro b' hb'; injection hb' with heq; subst heq
          exact ⟨by simp [BiNode.numLeaves], fun bound h => h.2.2, hrwf, hrch⟩
        | some l' =>
          rw [hdl] at hflat_l
          have hdel_some : (HotNode.flatten.flattenBi l).delete k = some (HotNode.flatten.flattenBi l') := by
            simpa using hflat_l.symm
          rw [hdel_some]
          obtain ⟨hle, hall, hwf', hch'⟩ := hsub_l l' hdl
          refine ⟨rfl, ?_⟩
          intro b' hb'; injection hb' with heq; subst heq
          refine ⟨by simp [BiNode.numLeaves]; omega, ?_, ⟨hall p hlgt, hrgt, hwf', hrwf⟩, ⟨hch', hrch⟩⟩
          intro bound ⟨hp, hbl, hbr⟩
          exact ⟨hp, hall bound hbl, hbr⟩
      · simp only [↓reduceIte]
        obtain ⟨hflat_r, hsub_r⟩ := deleteBi_spec r k hrwf hrch
        cases hdr : HotNode.delete.deleteBi k r with
        | none =>
          rw [hdr] at hflat_r
          have hdel_none : (HotNode.flatten.flattenBi r).delete k = none := by simpa using hflat_r.symm
          rw [hdel_none]
          refine ⟨rfl, ?_⟩
          intro b' hb'; injection hb' with heq; subst heq
          exact ⟨by simp [BiNode.numLeaves], fun bound h => h.2.1, hlwf, hlch⟩
        | some r' =>
          rw [hdr] at hflat_r
          have hdel_some : (HotNode.flatten.flattenBi r).delete k = some (HotNode.flatten.flattenBi r') := by
            simpa using hflat_r.symm
          rw [hdel_some]
          obtain ⟨hle, hall, hwf', hch'⟩ := hsub_r r' hdr
          refine ⟨rfl, ?_⟩
          intro b' hb'; injection hb' with heq; subst heq
          refine ⟨by simp [BiNode.numLeaves]; omega, ?_, ⟨hlgt, hall p hrgt, hlwf, hwf'⟩, ⟨hlch, hch'⟩⟩
          intro bound ⟨hp, hbl, hbr⟩
          exact ⟨hp, hbl, hall bound hbr⟩
  termination_by sizeOf b
end

/-! ### Part 6: End-to-End Top-Level HOT Correctness & Invariant Theorems -/

def HotTree.flatten : HotTree V → Option (Patricia V)
  | .empty => none
  | .nonEmpty r => some r.flatten

theorem HotTree.lookup_eq_flatten (t : HotTree V) (k : ByteKey) :
    t.lookup k = (t.flatten.bind fun p => p.lookup k) := by
  cases t with
  | empty => rfl
  | nonEmpty r => exact r.lookup_eq_flatten k

/-- **Insert Simulation & Invariant Preservation Theorem**:
    1. `HotTree.insert` preserves all HOT invariants (`2 ≤ fanout ≤ 32`, `discBits.length ≤ 31`, `Valid`).
    2. Flattening commutes identically with `Patricia.insert`. -/
theorem HotTree.insert_spec {t : HotTree V} (hwf : t.WF) (k : ByteKey) (v : V) :
    (t.insert k v).WF ∧
    (t.insert k v).flatten = some (match t.flatten with
      | none => .leaf k v
      | some p => p.insert k v) := by
  cases t with
  | empty =>
    exact ⟨⟨trivial, trivial⟩, rfl⟩
  | nonEmpty root =>
    obtain ⟨hnwf, hval⟩ := hwf
    simp only [HotTree.insert, HotTree.flatten, Patricia.insert]
    rw [root.lookupLeaf_eq_flatten k]
    cases hdiff : firstDiffBit (root.flatten.lookupLeaf k).1 k with
    | none =>
      have hflat := root.updateAt_flatten k v
      have hn' := HotNode.updateAt_nodeWF root hnwf k v
      have hv' : (root.updateAt k v).flatten.Valid := by
        rw [hflat]
        exact Patricia.updateAt_valid hval ((firstDiffBit_none_iff _ _).mp hdiff)
      exact ⟨⟨hn', hv'⟩, by simp [hflat]⟩
    | some mBit =>
      have hspec := HotNode.insertAt_spec root mBit k v hnwf hval hdiff
      cases hres : root.insertAt mBit k v with
      | absorbed root' =>
        rw [hres] at hspec
        obtain ⟨hn', hflat⟩ := hspec
        have hv' : root'.flatten.Valid := by
          rw [hflat]; exact Patricia.insertAt_valid hval hdiff
        simp only [HotTree.WF, hres]
        exact ⟨⟨hn', hv'⟩, by simp [hflat]⟩
      | split sBit l r =>
        rw [hres] at hspec
        obtain ⟨_, hl_wf, hr_wf, hflat⟩ := hspec
        have hcomb_flat : (combineRootSplit sBit l r).flatten = root.flatten.insertAt mBit k v := by
          rw [combineRootSplit_flatten]; exact hflat
        have hcomb_nwf : (combineRootSplit sBit l r).NodeWF := combineRootSplit_nodeWF hl_wf hr_wf
        have hv' : (combineRootSplit sBit l r).flatten.Valid := by
          rw [hcomb_flat]; exact Patricia.insertAt_valid hval hdiff
        simp only [HotTree.WF, hres]
        exact ⟨⟨hcomb_nwf, hv'⟩, by simp [hcomb_flat]⟩

theorem HotTree.insert_preserves_wf {t : HotTree V} (hwf : t.WF) (k : ByteKey) (v : V) :
    (t.insert k v).WF :=
  (HotTree.insert_spec hwf k v).1

/-- **Delete Simulation & Invariant Preservation Theorem**:
    1. `HotTree.delete` preserves all HOT invariants (`2 ≤ fanout ≤ 32`, `discBits.length ≤ 31`, `Valid`).
    2. Flattening commutes identically with `Patricia.delete`. -/
theorem HotTree.delete_spec {t : HotTree V} (hwf : t.WF) (k : ByteKey) :
    (t.delete k).WF ∧
    (t.delete k).flatten = t.flatten.bind (fun p => p.delete k) := by
  cases t with
  | empty => exact ⟨trivial, rfl⟩
  | nonEmpty root =>
    obtain ⟨hnwf, hval⟩ := hwf
    obtain ⟨hflat, hn'⟩ := HotNode.delete_spec root k hnwf
    simp only [HotTree.delete, HotTree.flatten, Option.bind_some]
    cases hd : root.delete k with
    | none =>
      rw [hd] at hflat
      exact ⟨trivial, by simpa [HotTree.flatten] using hflat⟩
    | some root' =>
      rw [hd] at hflat
      have hdel_eq : root.flatten.delete k = some root'.flatten := by simpa using hflat.symm
      have hv' : root'.flatten.Valid := Patricia.delete_valid hval hdel_eq
      exact ⟨⟨hn' root' hd, hv'⟩, by simpa [HotTree.flatten] using hdel_eq.symm⟩

theorem HotTree.delete_preserves_wf {t : HotTree V} (hwf : t.WF) (k : ByteKey) :
    (t.delete k).WF :=
  (HotTree.delete_spec hwf k).1

/-! ### Final End-to-End Map Semantics Theorems (for Compiled SPK Bitmask Lookup!) -/

/-- Empty HOT returns `none` for every key. -/
theorem HotTree.lookupCompiled_empty (k : ByteKey) :
    (HotTree.empty : HotTree V).lookupCompiled k = none := rfl

/-- **Lookup-After-Insert (Same Key)**:
    Compiled SPK bitmask lookup after `insert t k v` always returns `some v`. -/
theorem HotTree.lookupCompiled_insert_self {t : HotTree V} (hwf : t.WF) (k : ByteKey) (v : V) :
    (t.insert k v).lookupCompiled k = some v := by
  rw [HotTree.lookupCompiled_eq_lookup, HotTree.lookup_eq_flatten]
  rw [(HotTree.insert_spec hwf k v).2]
  cases t with
  | empty => simp [HotTree.flatten, Patricia.lookup, Patricia.lookupLeaf]
  | nonEmpty root => exact Patricia.insert_lookup_self k v

/-- **Lookup-After-Insert (Distinct Key)**:
    Compiled SPK bitmask lookup of any bit-distinct key `k2` is unchanged by `insert t k1 v`. -/
theorem HotTree.lookupCompiled_insert_other {t : HotTree V} (hwf : t.WF)
    {k1 k2 : ByteKey} (hne : ¬ BitEq k1 k2) (v : V) :
    (t.insert k1 v).lookupCompiled k2 = t.lookupCompiled k2 := by
  rw [HotTree.lookupCompiled_eq_lookup, HotTree.lookupCompiled_eq_lookup,
      HotTree.lookup_eq_flatten, HotTree.lookup_eq_flatten]
  rw [(HotTree.insert_spec hwf k1 v).2]
  cases t with
  | empty =>
    have hneq : k1 ≠ k2 := fun h => hne (by subst h; intro _; rfl)
    simp [HotTree.flatten, Patricia.lookup, Patricia.lookupLeaf, hneq]
  | nonEmpty root =>
    exact Patricia.insert_lookup_other hwf.2 hne

/-- Corollary for any bit-injective key space (fixed-length `Int32`/`Int64` or NUL-terminated `String`). -/
theorem HotTree.lookupCompiled_insert_other_of_injective {S : ByteKey → Prop}
    (hinj : BitInjective S) {t : HotTree V} (hwf : t.WF)
    {k1 k2 : ByteKey} (hk1 : S k1) (hk2 : S k2) (hne : k1 ≠ k2) (v : V) :
    (t.insert k1 v).lookupCompiled k2 = t.lookupCompiled k2 :=
  HotTree.lookupCompiled_insert_other hwf (fun hbit => hne (hinj k1 k2 hk1 hk2 hbit)) v

/-- **Lookup-After-Delete (Same Key)**:
    Compiled SPK bitmask lookup after `delete t k` always returns `none`. -/
theorem HotTree.lookupCompiled_delete_self {t : HotTree V} (hwf : t.WF) (k : ByteKey) :
    (t.delete k).lookupCompiled k = none := by
  rw [HotTree.lookupCompiled_eq_lookup, HotTree.lookup_eq_flatten]
  rw [(HotTree.delete_spec hwf k).2]
  cases t with
  | empty => rfl
  | nonEmpty root =>
    simp only [HotTree.flatten, Option.bind_some]
    have h := Patricia.delete_lookup_self (k := k) hwf.2
    cases hd : root.flatten.delete k with
    | none => rfl
    | some p' => rw [hd] at h; exact h

/-- **Lookup-After-Delete (Distinct Key)**:
    Compiled SPK bitmask lookup of any distinct key `k2 ≠ k1` is unchanged by `delete t k1`. -/
theorem HotTree.lookupCompiled_delete_other {t : HotTree V} (hwf : t.WF)
    {k1 k2 : ByteKey} (hne : k1 ≠ k2) :
    (t.delete k1).lookupCompiled k2 = t.lookupCompiled k2 := by
  rw [HotTree.lookupCompiled_eq_lookup, HotTree.lookupCompiled_eq_lookup,
      HotTree.lookup_eq_flatten, HotTree.lookup_eq_flatten]
  rw [(HotTree.delete_spec hwf k1).2]
  cases t with
  | empty => rfl
  | nonEmpty root =>
    simp only [HotTree.flatten, Option.bind_some]
    have h := Patricia.delete_lookup_other (k1 := k1) (k2 := k2) hwf.2 hne
    cases hd : root.flatten.delete k1 with
    | none => rw [hd] at h; exact h
    | some p' => rw [hd] at h; exact h

end HOT

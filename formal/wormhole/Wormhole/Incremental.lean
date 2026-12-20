/-
  Wormhole/Incremental.lean

  Machine-checked proofs of Wormhole optimizations (Wu et al., EuroSys 2019 §3.1–3.3):
  1. `longestPrefixLen_capped`: caps prefix binary search to `[0, min(k.length, maxAnchorLen)]`
     (reduces probes to 1–2 for 4-byte `Integer` keys).
  2. `leftmost_prefix_bytes`: proves `anchors[u.leftmost].take p.length = p`, certifying
     zero per-`MetaNode` prefix `byte[]` allocation (reads `u.leftmost.anchorBytes[0..len)` directly!).
  3. `Bitmap256.testBit_clearBit`: exact specification of `clearBit` for delete-time merge.
  4. O(L) Incremental `MetaTrie` Split Update (`metaTrieInsertAnchor_matches`):
     proves that inserting a new leaf `R` with `newAnchor` between `L` (`idx`) and `oldNext` (`idx + 1`)
     ONLY modifies prefixes of `newAnchor`, updating `u.rightmost = R` iff `u.rightmost == L` and
     `u.leftmost = R` iff `u.leftmost == oldNext`!
  5. O(L) Incremental `MetaTrie` Merge Update (`metaTrieDeleteAnchor_matches`):
     proves that deleting leaf `R` (`idx > 0`, merging into `L = idx - 1`) ONLY modifies prefixes
     of `oldAnchor`, deleting singleton nodes (`leftmost == R ∧ rightmost == R`) and clearing parent
     bitmap bits, and updating `leftmost = oldNext` / `rightmost = L` on shared prefixes!
-/

import Wormhole.Tree

namespace Wormhole

/-! ### Part 1: Capped Binary Search (`hi = min(k.length, maxAnchorLen)`) -/

/-- Capped longest-prefix binary search: searches `[0, min(k.length, maxAnchorLen)]`. -/
def longestPrefixLenCapped (mt : MetaTrie) (k : Bytes) (maxAnchorLen : Nat) : Nat :=
  binarySearchPrefixAux mt k 0 (min k.length maxAnchorLen)

private theorem binarySearchPrefixAux_capped_spec {anchors : List Bytes} {mt : MetaTrie}
    (hm : MetaTrieMatches anchors mt) (k : Bytes)
    (lo hi : Nat) (hle : lo ≤ hi) (hhi : hi ≤ k.length)
    (hlo_in : (mt.get (k.take lo)).isSome = true)
    (hhi_out : ∀ j, hi < j → j ≤ k.length → (mt.get (k.take j)).isSome = false) :
    let l := binarySearchPrefixAux mt k lo hi
    l ≤ k.length ∧ (mt.get (k.take l)).isSome = true ∧
    ∀ j, l < j → j ≤ k.length → (mt.get (k.take j)).isSome = false := by
  unfold binarySearchPrefixAux
  by_cases hlt : lo < hi
  · simp only [hlt, ↓reduceDIte]
    by_cases hmid : (mt.get (k.take ((lo + hi + 1) / 2))).isSome = true
    · simp only [hmid, ↓reduceIte]
      exact binarySearchPrefixAux_capped_spec hm k ((lo + hi + 1) / 2) hi (by omega) hhi hmid hhi_out
    · simp only [hmid]
      have hmid_false : (mt.get (k.take ((lo + hi + 1) / 2))).isSome = false := by
        cases hx : (mt.get (k.take ((lo + hi + 1) / 2))).isSome
        · rfl
        · exact absurd hx hmid
      refine binarySearchPrefixAux_capped_spec hm k lo ((lo + hi + 1) / 2 - 1) (by omega) (by omega) hlo_in ?_
      intro j hj1 hj2
      cases hx : (mt.get (k.take j)).isSome
      · rfl
      · exfalso
        obtain ⟨i, hi', hpref⟩ := (hm.mem_iff _).mp hx
        have hsub : IsPrefix (k.take ((lo + hi + 1) / 2)) (k.take j) := by
          have ht : (k.take j).take ((lo + hi + 1) / 2) = k.take ((lo + hi + 1) / 2) := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [← ht]
          exact isPrefix_take (k.take j) _
        have hin : (mt.get (k.take ((lo + hi + 1) / 2))).isSome = true :=
          (hm.mem_iff _).mpr ⟨i, hi', isPrefix_trans hsub hpref⟩
        rw [hmid_false] at hin; contradiction
  · simp only [hlt, ↓reduceDIte]
    have heq : lo = hi := by omega
    subst heq
    exact ⟨hhi, hlo_in, hhi_out⟩
termination_by hi - lo

/-- **Capped Binary Search Equivalence Theorem**:
    Whenever every anchor has length `≤ maxAnchorLen`, capping `hi = min(k.length, maxAnchorLen)`
    computes the EXACT same longest matching prefix length as full `[0, k.length]` binary search! -/
theorem longestPrefixLenCapped_eq {anchors : List Bytes} {mt : MetaTrie}
    (hwf : AnchorsWF anchors) (hm : MetaTrieMatches anchors mt)
    (k : Bytes) (maxAnchorLen : Nat)
    (hmax : ∀ i (hi : i < anchors.length), anchors[i].length ≤ maxAnchorLen) :
    longestPrefixLenCapped mt k maxAnchorLen = longestPrefixLen mt k := by
  have h0 : (mt.get (k.take 0)).isSome = true := by
    rw [List.take_zero, hm.mem_iff]
    exact ⟨0, hwf.nonempty, isPrefix_nil _⟩
  have hout : ∀ j, min k.length maxAnchorLen < j → j ≤ k.length →
      (mt.get (k.take j)).isSome = false := by
    intro j hj1 hj2
    cases hx : (mt.get (k.take j)).isSome
    · rfl
    · exfalso
      obtain ⟨i, hi, hpref⟩ := (hm.mem_iff _).mp hx
      have hlen_le := isPrefix_length_le hpref
      have htake_len : (k.take j).length = j := by simp; omega
      have ha_le := hmax i hi
      omega
  have hspec_cap :
      let l := longestPrefixLenCapped mt k maxAnchorLen
      l ≤ k.length ∧ (mt.get (k.take l)).isSome = true ∧
      ∀ j, l < j → j ≤ k.length → (mt.get (k.take j)).isSome = false :=
    binarySearchPrefixAux_capped_spec hm k 0 (min k.length maxAnchorLen) (Nat.zero_le _) (Nat.min_le_left _ _) h0 hout
  obtain ⟨hc1, hc2, hc3⟩ := hspec_cap
  obtain ⟨hf1, hf2, hf3⟩ := longestPrefixLen_spec hwf hm k
  rcases Nat.lt_trichotomy (longestPrefixLenCapped mt k maxAnchorLen) (longestPrefixLen mt k) with h1 | h2 | h3
  · exfalso
    have := hc3 (longestPrefixLen mt k) h1 hf1
    rw [hf2] at this; contradiction
  · exact h2
  · exfalso
    have hlt_f : longestPrefixLen mt k < k.length := by omega
    have hfalse := hf3 hlt_f
    obtain ⟨i, hi, hpref⟩ := (hm.mem_iff _).mp hc2
    have hsub : IsPrefix (k.take (longestPrefixLen mt k + 1)) (k.take (longestPrefixLenCapped mt k maxAnchorLen)) := by
      have ht : (k.take (longestPrefixLenCapped mt k maxAnchorLen)).take (longestPrefixLen mt k + 1) =
          k.take (longestPrefixLen mt k + 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [← ht]
      exact isPrefix_take _ _
    have hin : (mt.get (k.take (longestPrefixLen mt k + 1))).isSome = true :=
      (hm.mem_iff _).mpr ⟨i, hi, isPrefix_trans hsub hpref⟩
    rw [hfalse] at hin; contradiction

/-! ### Part 2: Zero-Allocation Prefix-Sharing Theorem (`u.leftmost.anchorBytes[0..len)`) -/

/-- **Shared Anchor-Slice Theorem**:
    For EVERY `MetaNode u` indexing prefix `p` in a well-formed `MetaTrie`:
    `anchors[u.leftmost]` has length `≥ p.length` and its first `p.length` bytes equal `p`!
    Certifies omitting `byte[] prefix` from Java `MetaNode` (saving 24 B + 4 B ref per node!). -/
theorem leftmost_prefix_bytes {anchors : List Bytes} {mt : MetaTrie}
    (hm : MetaTrieMatches anchors mt) {p : Bytes} {u : MetaNode}
    (hu : mt.get p = some u) :
    ∃ hlm : u.leftmost < anchors.length,
      p.length ≤ (anchors[u.leftmost]'hlm).length ∧
      (anchors[u.leftmost]'hlm).take p.length = p := by
  obtain ⟨hlu, hrm, hrange, _, _⟩ := hm.node_spec p u hu
  have hlm : u.leftmost < anchors.length := by omega
  have hpref : IsPrefix p (anchors[u.leftmost]'hlm) :=
    (hrange u.leftmost hlm).mpr ⟨Nat.le_refl _, hlu⟩
  exact ⟨hlm, (isPrefix_iff_take.mp hpref).1, (isPrefix_iff_take.mp hpref).2⟩

/-! ### Part 3: `Bitmap256.clearBit` Specification (Needed for O(L) Merge) -/

private theorem testBit_not_one_shiftLeft64 (k j : Nat) (hk : k < 64) (hj : j < 64) :
    Nat.testBit (~~~((1 : UInt64) <<< (UInt64.ofNat k))).toNat j = decide (j ≠ k) := by
  have htb : ∀ u : UInt64, u.toBitVec.getLsbD j = Nat.testBit u.toNat j :=
    fun u => (BitVec.testBit_toNat (x := u.toBitVec) (i := j)).symm
  rw [← htb, UInt64.toBitVec_not, BitVec.getLsbD_not, decide_eq_true hj, Bool.true_and, htb]
  have hk64 : (UInt64.ofNat k).toNat = k := by
    change k % 2 ^ 64 = k; exact Nat.mod_eq_of_lt (by omega)
  have hsh : ((1 : UInt64) <<< (UInt64.ofNat k)).toNat = 2 ^ k := by
    rw [UInt64.toNat_shiftLeft, hk64, Nat.mod_eq_of_lt hk]
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [h1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)]
  rw [hsh, Nat.testBit_two_pow]
  by_cases h : j = k
  · subst h; simp
  · have hne : k ≠ j := fun heq => h heq.symm
    simp [h, hne]

theorem Bitmap256.testBit_clearBit (bm : Bitmap256) (b c : UInt8) :
    (bm.clearBit b).testBit c = (bm.testBit c && !(c == b)) := by
  unfold Bitmap256.clearBit Bitmap256.testBit
  have hb : b.toNat < 256 := UInt8.toNat_lt b
  have hc : c.toNat < 256 := UInt8.toNat_lt c
  have hbw : b.toNat / 64 = 0 ∨ b.toNat / 64 = 1 ∨ b.toNat / 64 = 2 ∨ b.toNat / 64 = 3 := by omega
  have hcw : c.toNat / 64 = 0 ∨ c.toNat / 64 = 1 ∨ c.toNat / 64 = 2 ∨ c.toNat / 64 = 3 := by omega
  have heq_iff : (c == b) = decide (c.toNat / 64 = b.toNat / 64 ∧ c.toNat % 64 = b.toNat % 64) := by
    by_cases h : c = b
    · subst h; simp
    · have hne : c.toNat ≠ b.toNat := fun heq => h (UInt8.toNat_inj.mp heq)
      have h1 : (c == b) = false := beq_false_of_ne h
      rw [h1]; symm; apply decide_eq_false; omega
  rw [heq_iff]
  rcases hbw with h1 | h1 | h1 | h1 <;> rcases hcw with h2 | h2 | h2 | h2 <;>
    simp only [h1, h2, Bitmap256.wordAt, UInt64.toNat_and, Nat.testBit_and,
               testBit_not_one_shiftLeft64 _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))] <;>
    simp

/-! ### Part 4: O(L) Incremental `MetaTrie` Split Update (`metaTrieInsertAnchor`) -/

/-- Anchor list after splitting leaf `idx` and inserting `newAnchor` at `idx + 1`. -/
def insertAnchorAt (anchors : List Bytes) (idx : Nat) (newAnchor : Bytes) : List Bytes :=
  anchors.take (idx + 1) ++ [newAnchor] ++ anchors.drop (idx + 1)

/--
  Functional specification of O(L) incremental `MetaTrie` split update (exact mirror of Java's
  pointer-based `MetaTrieHT.insertAnchor(L, R, newAnchor)`):
  - For prefixes NOT dividing `newAnchor`: pointer identity is UNCHANGED (`shiftIdx` accounts only
    for list-index numbering; in Java with `Leaf` object references, these nodes are NOT TOUCHED!).
  - For prefixes `p` of `newAnchor` (`len ≤ newAnchor.length`):
    * If `p ∉ mt`: insert `⟨bm, len == newAnchor.length, R, R⟩` (`R = idx + 1`).
    * If `p ∈ mt` (`u`):
      - `leftmost := if u.leftmost == oldNext then R else u.leftmost`
      - `rightmost := if u.rightmost == L then R else u.rightmost`
      - `isAnchor := u.isAnchor || (len == newAnchor.length)`
      - `bitmap := if len < newAnchor.length then u.bitmap.setBit newAnchor[len] else u.bitmap`
-/
def shiftUpIdx (idx i : Nat) : Nat :=
  if i ≤ idx then i else i + 1

def metaTrieInsertGet (mt : MetaTrie) (idx : Nat) (newAnchor : Bytes) (p : Bytes) : Option MetaNode :=
  if isPrefixBool p newAnchor then
    let isExact := p == newAnchor
    let nextByte : Option UInt8 := newAnchor[p.length]?
    match mt.get p with
    | none =>
      let bm := match nextByte with
        | some b => Bitmap256.empty.setBit b
        | none => Bitmap256.empty
      some { bitmap := bm, isAnchor := isExact, leftmost := idx + 1, rightmost := idx + 1 }
    | some u =>
      let bm := match nextByte with
        | some b => u.bitmap.setBit b
        | none => u.bitmap
      let newLm := if u.leftmost == idx + 1 then idx + 1 else shiftUpIdx idx u.leftmost
      let newRm := if u.rightmost == idx then idx + 1 else shiftUpIdx idx u.rightmost
      some { bitmap := bm, isAnchor := u.isAnchor || isExact, leftmost := newLm, rightmost := newRm }
  else
    match mt.get p with
    | none => none
    | some u =>
      some { u with leftmost := shiftUpIdx idx u.leftmost, rightmost := shiftUpIdx idx u.rightmost }

/-- **O(L) Incremental Split-Update Correctness Theorem**:
    If `anchors` is well-formed, `mt` matches `anchors`, and `newAnchor` satisfies
    `anchors[idx] < newAnchor < anchors[idx + 1]`, then `metaTrieInsertGet mt idx newAnchor`
    satisfies EVERY invariant of `MetaTrieMatches` for `insertAnchorAt anchors idx newAnchor`! -/
theorem metaTrieInsertGet_matches {anchors : List Bytes} {mt : MetaTrie}
    (hwf : AnchorsWF anchors) (hm : MetaTrieMatches anchors mt)
    {idx : Nat} (hidx : idx < anchors.length) (newAnchor : Bytes)
    (hgt : lexLt anchors[idx] newAnchor = true)
    (hlt : ∀ hnext : idx + 1 < anchors.length, lexLt newAnchor anchors[idx + 1] = true) :
    let anchors' := insertAnchorAt anchors idx newAnchor
    (∀ p, (metaTrieInsertGet mt idx newAnchor p).isSome = true ↔
      ∃ (i : Nat) (hi : i < anchors'.length), IsPrefix p anchors'[i]) ∧
    (∀ p u, metaTrieInsertGet mt idx newAnchor p = some u →
      ∃ (hlu : u.leftmost ≤ u.rightmost) (hrm : u.rightmost < anchors'.length),
        (∀ i (hi : i < anchors'.length), IsPrefix p anchors'[i] ↔ (u.leftmost ≤ i ∧ i ≤ u.rightmost)) ∧
        (u.isAnchor = true ↔ anchors'[u.leftmost]'(by omega) = p) ∧
        (∀ c : UInt8, u.bitmap.testBit c = true ↔
          (metaTrieInsertGet mt idx newAnchor (p ++ [c])).isSome = true)) := by
  intro anchors'
  have hlen' : anchors'.length = anchors.length + 1 := by
    show (anchors.take (idx + 1) ++ [newAnchor] ++ anchors.drop (idx + 1)).length = anchors.length + 1
    simp; omega
  have hget' : ∀ i (hi : i < anchors.length + 1),
      anchors'[i]'(by omega) =
        if h1 : i ≤ idx then anchors[i]'(by omega)
        else if i = idx + 1 then newAnchor
        else anchors[i - 1]'(by omega) := by
    intro i hi
    show (anchors.take (idx + 1) ++ [newAnchor] ++ anchors.drop (idx + 1))[i]'(by simp; omega) = _
    have htk : (anchors.take (idx + 1)).length = idx + 1 := by simp; omega
    by_cases h1 : i ≤ idx
    · simp only [h1, ↓reduceDIte]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega), List.getElem_take]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : i = idx + 1
      · subst h2; simp only [↓reduceIte]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        simp [htk]
      · simp only [h2, ↓reduceIte]
        have hlen12 : (anchors.take (idx + 1) ++ [newAnchor]).length = idx + 2 := by simp; omega
        rw [List.getElem_append_right (by omega), List.getElem_drop]
        congr 1; omega
  have hmem_iff : ∀ p, (metaTrieInsertGet mt idx newAnchor p).isSome = true ↔
      ∃ (i : Nat) (hi : i < anchors'.length), IsPrefix p anchors'[i] := by
    intro p
    unfold metaTrieInsertGet
    by_cases hp : isPrefixBool p newAnchor = true
    · have hpref : IsPrefix p newAnchor := (isPrefixBool_eq_true_iff _ _).mp hp
      simp only [hp, ↓reduceIte]
      constructor
      · intro _
        refine ⟨idx + 1, by omega, ?_⟩
        rw [hget' (idx + 1) (by omega)]
        have hn : ¬(idx + 1 ≤ idx) := by omega
        simp only [hn, ↓reduceDIte, ↓reduceIte]
        exact hpref
      · intro _; cases mt.get p <;> rfl
    · have hnp : ¬IsPrefix p newAnchor := fun h => hp ((isPrefixBool_eq_true_iff _ _).mpr h)
      simp only [hp, Bool.false_eq_true, ↓reduceIte]
      have hmt_iff : (match mt.get p with | none => none | some u => some { u with leftmost := shiftUpIdx idx u.leftmost, rightmost := shiftUpIdx idx u.rightmost }).isSome =
          (mt.get p).isSome := by cases mt.get p <;> rfl
      rw [hmt_iff, hm.mem_iff]
      constructor
      · rintro ⟨i, hi, hpi⟩
        by_cases hle : i ≤ idx
        · refine ⟨i, by omega, ?_⟩
          rw [hget' i (by omega)]; simp only [hle, ↓reduceDIte]; exact hpi
        · refine ⟨i + 1, by omega, ?_⟩
          rw [hget' (i + 1) (by omega)]
          have hn1 : ¬(i + 1 ≤ idx) := by omega
          have hn2 : i + 1 ≠ idx + 1 := by omega
          simp only [hn1, hn2, ↓reduceDIte, ↓reduceIte]
          simpa using hpi
      · rintro ⟨i, hi, hpi⟩
        rw [hget' i (by omega)] at hpi
        by_cases hle : i ≤ idx
        · simp only [hle, ↓reduceDIte] at hpi
          exact ⟨i, by omega, hpi⟩
        · simp only [hle, ↓reduceDIte] at hpi
          by_cases heq : i = idx + 1
          · simp only [heq, ↓reduceIte] at hpi
            exact absurd hpi hnp
          · simp only [heq, ↓reduceIte] at hpi
            exact ⟨i - 1, by omega, hpi⟩
  refine ⟨hmem_iff, ?_⟩
  intro p u hu
  unfold metaTrieInsertGet at hu
  by_cases hp : isPrefixBool p newAnchor = true
  · have hpref : IsPrefix p newAnchor := (isPrefixBool_eq_true_iff _ _).mp hp
    simp only [hp, ↓reduceIte] at hu
    cases hget_old : mt.get p with
    | none =>
      -- Brand new prefix `p` (ONLY `newAnchor` at `idx + 1` has prefix `p`!)
      rw [hget_old] at hu
      cases hu
      dsimp only
      have hno_old : ∀ j (hj : j < anchors.length), ¬IsPrefix p anchors[j] := by
        intro j hj hpj
        have := (hm.mem_iff p).mpr ⟨j, hj, hpj⟩
        rw [hget_old] at this; simp at this
      refine ⟨Nat.le_refl _, by omega, ?_, ?_, ?_⟩
      · intro i hi
        rw [hget' i (by omega)]
        by_cases hle : i ≤ idx
        · simp only [hle, ↓reduceDIte]
          constructor
          · intro hpi; exact absurd hpi (hno_old i (by omega))
          · omega
        · by_cases heq : i = idx + 1
          · subst heq
            simp only [hle, ↓reduceDIte, ↓reduceIte]
            exact ⟨fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩, fun _ => hpref⟩
          · simp only [hle, heq, ↓reduceDIte, ↓reduceIte]
            constructor
            · intro hpi; exact absurd hpi (hno_old (i - 1) (by omega))
            · omega
      · rw [hget' (idx + 1) (by omega)]
        have hn : ¬(idx + 1 ≤ idx) := by omega
        simp only [hn, ↓reduceDIte, ↓reduceIte, beq_iff_eq]
        exact ⟨Eq.symm, Eq.symm⟩
      · intro c
        rw [hmem_iff (p ++ [c])]
        have hpc_only : (∃ (i : Nat) (hi : i < anchors'.length), IsPrefix (p ++ [c]) anchors'[i]) ↔
            IsPrefix (p ++ [c]) newAnchor := by
          constructor
          · rintro ⟨i, hi, hpic⟩
            have hpi : IsPrefix p anchors'[i] := isPrefix_trans ⟨[c], rfl⟩ hpic
            rw [hget' i (by omega)] at hpi hpic
            by_cases hle : i ≤ idx
            · simp only [hle, ↓reduceDIte] at hpi; exact absurd hpi (hno_old i (by omega))
            · by_cases heq : i = idx + 1
              · subst heq; simp only [hle, ↓reduceDIte, ↓reduceIte] at hpic; exact hpic
              · simp only [hle, heq, ↓reduceDIte, ↓reduceIte] at hpi; exact absurd hpi (hno_old (i - 1) (by omega))
          · intro hpc
            refine ⟨idx + 1, by omega, ?_⟩
            rw [hget' (idx + 1) (by omega)]
            have hn : ¬(idx + 1 ≤ idx) := by omega
            simp only [hn, ↓reduceDIte, ↓reduceIte]; exact hpc
        rw [hpc_only]
        cases hnb : newAnchor[p.length]? with
        | none =>
          simp only [Bitmap256.testBit_empty, Bool.false_eq_true, false_iff]
          intro hpc
          have hlen_pc := isPrefix_length_le hpc
          simp only [List.length_append, List.length_singleton] at hlen_pc
          have hge : newAnchor.length ≤ p.length := List.getElem?_eq_none_iff.mp hnb
          omega
        | some b =>
          simp only [Bitmap256.testBit_setBit, Bitmap256.testBit_empty, Bool.false_or, beq_iff_eq]
          have hpl_lt : p.length < newAnchor.length := by
            by_cases h : p.length < newAnchor.length
            · exact h
            · rw [List.getElem?_eq_none (by omega)] at hnb; simp at hnb
          have hb_eq : newAnchor[p.length]'hpl_lt = b := by
            rw [List.getElem?_eq_getElem hpl_lt] at hnb; exact Option.some.inj hnb
          have htake_p : newAnchor.take p.length = p := (isPrefix_iff_take.mp hpref).2
          have htake_pb : newAnchor.take (p.length + 1) = p ++ [b] := by
            rw [List.take_add_one, hnb, htake_p]; simp
          constructor
          · rintro rfl
            rw [← htake_pb]; exact isPrefix_take newAnchor _
          · intro hpc
            have htk := (isPrefix_iff_take.mp hpc).2
            simp only [List.length_append, List.length_singleton] at htk
            rw [htake_pb] at htk
            have hlist : [b] = [c] := List.append_cancel_left htk
            exact (List.cons.inj hlist).1.symm
    | some u0 =>
      -- Existing prefix `p` that ALSO divides `newAnchor`!
      rw [hget_old] at hu
      cases hu
      obtain ⟨hlu0, hrm0, hrange0, hanc0, hbm0⟩ := hm.node_spec p u0 hget_old
      -- Key convexity fact: since `newAnchor` lies between `anchors[idx]` and `anchors[idx+1]`
      -- and has prefix `p`, `idx` MUST be adjacent to `[u0.leftmost, u0.rightmost]`!
      have hadj : u0.leftmost ≤ idx + 1 ∧ idx ≤ u0.rightmost := by
        constructor
        · by_cases h : u0.leftmost ≤ idx + 1
          · exact h
          · exfalso
            -- `anchors[idx] < newAnchor < anchors[idx+1] < anchors[u0.leftmost]`
            -- Since `newAnchor` has prefix `p` and `anchors[u0.leftmost]` has prefix `p`,
            -- by convexity `anchors[idx+1]` must have prefix `p`, contradicting `idx+1 < u0.leftmost`!
            have hnext : idx + 1 < anchors.length := by omega
            have h1 : lexLe newAnchor anchors[idx + 1] = true := lexLe_of_lexLt (hlt hnext)
            have h2 : lexLe anchors[idx + 1] (anchors[u0.leftmost]'(by omega)) = true :=
              lexLe_of_lexLt (hwf.sorted (idx + 1) u0.leftmost hnext (by omega) (by omega))
            have hp_lm : IsPrefix p (anchors[u0.leftmost]'(by omega)) :=
              (hrange0 u0.leftmost (by omega)).mpr ⟨Nat.le_refl _, hlu0⟩
            have hp_next : IsPrefix p anchors[idx + 1] := prefix_convexity h1 h2 hpref hp_lm
            have := (hrange0 (idx + 1) hnext).mp hp_next
            omega
        · by_cases h : idx ≤ u0.rightmost
          · exact h
          · exfalso
            have h1 : lexLe (anchors[u0.rightmost]'hrm0) anchors[idx] = true :=
              lexLe_of_lexLt (hwf.sorted u0.rightmost idx hrm0 hidx (by omega))
            have h2 : lexLe anchors[idx] newAnchor = true := lexLe_of_lexLt hgt
            have hp_rm : IsPrefix p (anchors[u0.rightmost]'hrm0) :=
              (hrange0 u0.rightmost hrm0).mpr ⟨hlu0, Nat.le_refl _⟩
            have hp_idx : IsPrefix p anchors[idx] := prefix_convexity h1 h2 hp_rm hpref
            have := (hrange0 idx hidx).mp hp_idx
            omega
      have hnewLm_eq : (if u0.leftmost == idx + 1 then idx + 1 else shiftUpIdx idx u0.leftmost) = u0.leftmost := by
        unfold shiftUpIdx
        by_cases hl : u0.leftmost = idx + 1
        · simp [hl]
        · have hle : u0.leftmost ≤ idx := by omega
          simp [hl, hle]
      have hnewRm_eq : (if u0.rightmost == idx then idx + 1 else shiftUpIdx idx u0.rightmost) = u0.rightmost + 1 := by
        unfold shiftUpIdx
        by_cases hr : u0.rightmost = idx
        · simp [hr]
        · have hgt_r : ¬(u0.rightmost ≤ idx) := by omega
          simp [hr, hgt_r]
      have hnewLm_le : (if u0.leftmost == idx + 1 then idx + 1 else shiftUpIdx idx u0.leftmost) ≤
          (if u0.rightmost == idx then idx + 1 else shiftUpIdx idx u0.rightmost) := by
        rw [hnewLm_eq, hnewRm_eq]; omega
      have hnewRm_lt : (if u0.rightmost == idx then idx + 1 else shiftUpIdx idx u0.rightmost) < anchors'.length := by
        rw [hnewRm_eq]; omega
      dsimp only
      refine ⟨hnewLm_le, hnewRm_lt, ?_, ?_, ?_⟩
      · intro i hi
        rw [hnewLm_eq, hnewRm_eq, hget' i (by omega)]
        by_cases h1 : i ≤ idx
        · simp only [h1, ↓reduceDIte]
          rw [hrange0 i (by omega)]
          omega
        · by_cases h2 : i = idx + 1
          · subst h2
            simp only [h1, ↓reduceDIte, ↓reduceIte]
            exact ⟨fun _ => by omega, fun _ => hpref⟩
          · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
            rw [hrange0 (i - 1) (by omega)]
            omega
      · -- `isAnchor` equivalence: `u0.isAnchor || (p == newAnchor) ↔ anchors'[newLm] = p`
        have hnewLm_lt : (if u0.leftmost == idx + 1 then idx + 1 else shiftUpIdx idx u0.leftmost) < anchors.length + 1 := by
          omega
        rw [hget' _ hnewLm_lt]
        by_cases hl : u0.leftmost = idx + 1
        · -- `newLm = idx + 1`, so `anchors'[newLm] = newAnchor`!
          -- Note: `u0.isAnchor` MUST be `false`, because `p ≤ newAnchor < anchors[idx+1] = anchors[u0.leftmost]`!
          have hanc0_false : u0.isAnchor = false := by
            cases hx : u0.isAnchor
            · rfl
            · exfalso
              have heq : anchors[u0.leftmost]'(by omega) = p := hanc0.mp hx
              have hlt_na : lexLt newAnchor (anchors[u0.leftmost]'(by omega)) = true := by
                have := hlt (by omega)
                simpa [hl] using this
              rw [heq] at hlt_na
              have hcontra := lexLt_of_lexLe_of_lexLt (isPrefix_le hpref) hlt_na
              rw [lexLt_irrefl] at hcontra; contradiction
          have hbeq : (u0.leftmost == idx + 1) = true := beq_iff_eq.mpr hl
          have hn1 : ¬(idx + 1 ≤ idx) := by omega
          simp only [hbeq, ↓reduceIte, hn1, ↓reduceDIte, hanc0_false, Bool.false_or, beq_iff_eq]
          exact ⟨Eq.symm, Eq.symm⟩
        · -- `u0.leftmost ≤ idx` (since `u0.leftmost ≤ idx + 1` and `≠ idx + 1`), so `newLm = u0.leftmost`!
          -- And `p ≠ newAnchor` because `anchors[u0.leftmost] ≤ anchors[idx] < newAnchor`, yet `p ≤ anchors[u0.leftmost]`!
          have hlm_le_idx : u0.leftmost ≤ idx := by omega
          have hpeq_false : (p == newAnchor) = false := by
            apply beq_false_of_ne
            intro heq
            subst heq
            have hp_lm : IsPrefix p (anchors[u0.leftmost]'(by omega)) :=
              (hrange0 u0.leftmost (by omega)).mpr ⟨Nat.le_refl _, hlu0⟩
            have hle1 : lexLe p (anchors[u0.leftmost]'(by omega)) = true := isPrefix_le hp_lm
            have hle2 : lexLe (anchors[u0.leftmost]'(by omega)) anchors[idx] = true := by
              by_cases h : u0.leftmost = idx
              · subst h; exact lexLe_refl _
              · exact lexLe_of_lexLt (hwf.sorted u0.leftmost idx (by omega) hidx (by omega))
            have hcontra := lexLt_of_lexLe_of_lexLt (lexLe_trans hle1 hle2) hgt
            rw [lexLt_irrefl] at hcontra; contradiction
          have hbeq : (u0.leftmost == idx + 1) = false := beq_false_of_ne hl
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, shiftUpIdx, hlm_le_idx, ↓reduceDIte,
                     hpeq_false, Bool.or_false]
          exact hanc0
      · -- `bitmap` equivalence
        intro c
        rw [hmem_iff (p ++ [c])]
        have hpc_iff : (∃ (i : Nat) (hi : i < anchors'.length), IsPrefix (p ++ [c]) anchors'[i]) ↔
            ((mt.get (p ++ [c])).isSome = true ∨ IsPrefix (p ++ [c]) newAnchor) := by
          rw [hm.mem_iff]
          constructor
          · rintro ⟨i, hi, hpic⟩
            rw [hget' i (by omega)] at hpic
            by_cases h1 : i ≤ idx
            · simp only [h1, ↓reduceDIte] at hpic; exact Or.inl ⟨i, by omega, hpic⟩
            · by_cases h2 : i = idx + 1
              · subst h2; simp only [h1, ↓reduceDIte, ↓reduceIte] at hpic; exact Or.inr hpic
              · simp only [h1, h2, ↓reduceDIte, ↓reduceIte] at hpic; exact Or.inl ⟨i - 1, by omega, hpic⟩
          · rintro (⟨i, hi, hpic⟩ | hpic)
            · by_cases h1 : i ≤ idx
              · refine ⟨i, by omega, ?_⟩
                rw [hget' i (by omega)]; simp only [h1, ↓reduceDIte]; exact hpic
              · refine ⟨i + 1, by omega, ?_⟩
                rw [hget' (i + 1) (by omega)]
                have hn1 : ¬(i + 1 ≤ idx) := by omega
                have hn2 : i + 1 ≠ idx + 1 := by omega
                simp only [hn1, hn2, ↓reduceDIte, ↓reduceIte]; simpa using hpic
            · refine ⟨idx + 1, by omega, ?_⟩
              rw [hget' (idx + 1) (by omega)]
              have hn1 : ¬(idx + 1 ≤ idx) := by omega
              simp only [hn1, ↓reduceDIte, ↓reduceIte]; exact hpic
        rw [hpc_iff, ← hbm0 c]
        cases hnb : newAnchor[p.length]? with
        | none =>
          have hno_ext : ¬IsPrefix (p ++ [c]) newAnchor := by
            intro hpc
            have hlen_pc := isPrefix_length_le hpc
            simp only [List.length_append, List.length_singleton] at hlen_pc
            have hge : newAnchor.length ≤ p.length := List.getElem?_eq_none_iff.mp hnb
            omega
          simp [hno_ext]
        | some b =>
          simp only [Bitmap256.testBit_setBit, Bool.or_eq_true, beq_iff_eq]
          have hpl_lt : p.length < newAnchor.length := by
            by_cases h : p.length < newAnchor.length
            · exact h
            · rw [List.getElem?_eq_none (by omega)] at hnb; simp at hnb
          have htake_p : newAnchor.take p.length = p := (isPrefix_iff_take.mp hpref).2
          have htake_pb : newAnchor.take (p.length + 1) = p ++ [b] := by
            rw [List.take_add_one, hnb, htake_p]; simp
          have hcb : c = b ↔ IsPrefix (p ++ [c]) newAnchor := by
            constructor
            · rintro rfl; rw [← htake_pb]; exact isPrefix_take newAnchor _
            · intro hpc
              have htk := (isPrefix_iff_take.mp hpc).2
              simp only [List.length_append, List.length_singleton] at htk
              rw [htake_pb] at htk
              exact (List.cons.inj (List.append_cancel_left htk)).1.symm
          rw [hcb]
  · -- Prefix `p` does NOT divide `newAnchor`: UNTOUCHED in Java!
    have hnp : ¬IsPrefix p newAnchor := fun h => hp ((isPrefixBool_eq_true_iff _ _).mpr h)
    simp only [hp, Bool.false_eq_true, ↓reduceIte] at hu
    cases hget_old : mt.get p with
    | none => rw [hget_old] at hu; simp at hu
    | some u0 =>
      rw [hget_old] at hu
      cases hu
      obtain ⟨hlu0, hrm0, hrange0, hanc0, hbm0⟩ := hm.node_spec p u0 hget_old
      -- Since `newAnchor` does NOT have prefix `p`, `[u0.leftmost, u0.rightmost]` cannot straddle `idx` and `idx+1`!
      have hno_straddle : u0.rightmost ≤ idx ∨ idx + 1 ≤ u0.leftmost := by
        by_cases h1 : u0.rightmost ≤ idx
        · exact Or.inl h1
        · by_cases h2 : idx + 1 ≤ u0.leftmost
          · exact Or.inr h2
          · exfalso
            -- `u0.leftmost ≤ idx` and `idx + 1 ≤ u0.rightmost`, so `anchors[idx] < newAnchor < anchors[idx+1]`
            -- both have prefix `p` -> by convexity `newAnchor` has prefix `p`, contradiction!
            have hp_idx : IsPrefix p anchors[idx] := (hrange0 idx hidx).mpr (by omega)
            have hp_next : IsPrefix p (anchors[idx + 1]'(by omega)) :=
              (hrange0 (idx + 1) (by omega)).mpr (by omega)
            exact hnp (prefix_convexity (lexLe_of_lexLt hgt) (lexLe_of_lexLt (hlt (by omega))) hp_idx hp_next)
      have hsh_le : shiftUpIdx idx u0.leftmost ≤ shiftUpIdx idx u0.rightmost := by
        unfold shiftUpIdx
        rcases hno_straddle with h1 | h2
        · have hl : u0.leftmost ≤ idx := by omega
          simp only [hl, h1, ↓reduceIte]; omega
        · have hl : ¬(u0.leftmost ≤ idx) := by omega
          have hr : ¬(u0.rightmost ≤ idx) := by omega
          simp only [hl, hr, ↓reduceIte]; omega
      have hsh_lt : shiftUpIdx idx u0.rightmost < anchors'.length := by
        unfold shiftUpIdx; by_cases hr : u0.rightmost ≤ idx <;> simp only [hr, ↓reduceIte] <;> omega
      dsimp only
      refine ⟨hsh_le, hsh_lt, ?_, ?_, ?_⟩
      · intro i hi
        rw [hget' i (by omega)]
        by_cases h1 : i ≤ idx
        · simp only [h1, ↓reduceDIte]
          rw [hrange0 i (by omega)]
          unfold shiftUpIdx
          rcases hno_straddle with hs1 | hs2
          · have hl : u0.leftmost ≤ idx := by omega
            simp only [hl, hs1, ↓reduceIte]
          · have hl : ¬(u0.leftmost ≤ idx) := by omega
            have hr : ¬(u0.rightmost ≤ idx) := by omega
            simp only [hl, hr, ↓reduceIte]; omega
        · by_cases h2 : i = idx + 1
          · subst h2
            simp only [h1, ↓reduceDIte, ↓reduceIte]
            constructor
            · intro hpi; exact absurd hpi hnp
            · unfold shiftUpIdx
              rcases hno_straddle with hs1 | hs2
              · have hl : u0.leftmost ≤ idx := by omega
                simp only [hl, hs1, ↓reduceIte]; omega
              · have hl : ¬(u0.leftmost ≤ idx) := by omega
                have hr : ¬(u0.rightmost ≤ idx) := by omega
                simp only [hl, hr, ↓reduceIte]; omega
          · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
            rw [hrange0 (i - 1) (by omega)]
            unfold shiftUpIdx
            rcases hno_straddle with hs1 | hs2
            · have hl : u0.leftmost ≤ idx := by omega
              simp only [hl, hs1, ↓reduceIte]; omega
            · have hl : ¬(u0.leftmost ≤ idx) := by omega
              have hr : ¬(u0.rightmost ≤ idx) := by omega
              simp only [hl, hr, ↓reduceIte]; omega
      · rw [hget' (shiftUpIdx idx u0.leftmost) (by omega)]
        unfold shiftUpIdx
        by_cases h1 : u0.leftmost ≤ idx
        · simp only [h1, ↓reduceIte, ↓reduceDIte]; exact hanc0
        · have hn1 : ¬(u0.leftmost + 1 ≤ idx) := by omega
          have hn2 : u0.leftmost + 1 ≠ idx + 1 := by omega
          simp only [h1, ↓reduceIte, hn1, hn2, ↓reduceDIte]
          simpa using hanc0
      · intro c
        rw [hbm0 c, hmem_iff (p ++ [c]), hm.mem_iff]
        have hnp_c : ¬IsPrefix (p ++ [c]) newAnchor := fun h => hnp (isPrefix_trans ⟨[c], rfl⟩ h)
        constructor
        · rintro ⟨i, hi, hpic⟩
          by_cases h1 : i ≤ idx
          · refine ⟨i, by omega, ?_⟩
            rw [hget' i (by omega)]; simp only [h1, ↓reduceDIte]; exact hpic
          · refine ⟨i + 1, by omega, ?_⟩
            rw [hget' (i + 1) (by omega)]
            have hn1 : ¬(i + 1 ≤ idx) := by omega
            have hn2 : i + 1 ≠ idx + 1 := by omega
            simp only [hn1, hn2, ↓reduceDIte, ↓reduceIte]; simpa using hpic
        · rintro ⟨i, hi, hpic⟩
          rw [hget' i (by omega)] at hpic
          by_cases h1 : i ≤ idx
          · simp only [h1, ↓reduceDIte] at hpic; exact ⟨i, by omega, hpic⟩
          · by_cases h2 : i = idx + 1
            · subst h2; simp only [h1, ↓reduceDIte, ↓reduceIte] at hpic; exact absurd hpic hnp_c
            · simp only [h1, h2, ↓reduceDIte, ↓reduceIte] at hpic; exact ⟨i - 1, by omega, hpic⟩

/-! ### Part 5: O(L) Incremental `MetaTrie` Merge Update (`metaTrieDeleteGet`) -/

/-- Anchor list after deleting leaf `idx > 0` (merging leaf `idx` into `idx - 1`). -/
def deleteAnchorAt (anchors : List Bytes) (idx : Nat) : List Bytes :=
  anchors.take idx ++ anchors.drop (idx + 1)

/-- Index adjustment corresponding to deleting leaf `idx` (in Java, leaf object pointers are unchanged!). -/
def shiftDownIdx (idx i : Nat) : Nat :=
  if i < idx then i else i - 1

/--
  Functional specification of O(L) incremental `MetaTrie` merge update (exact mirror of Java's
  pointer-based `MetaTrieHT.deleteAnchor(L, R, oldAnchor)`):
  - For prefixes NOT dividing `oldAnchor`: UNTOUCHED in Java!
  - For prefixes `p` of `oldAnchor`:
    * If `u.leftmost == R ∧ u.rightmost == R` (`idx == u.leftmost ∧ idx == u.rightmost`):
      **DELETE `p` from `MetaTrieHT`**!
    * Else (`p` still has remaining anchors):
      - `leftmost := if u.leftmost == R then oldNext else u.leftmost`
      - `rightmost := if u.rightmost == R then L else u.rightmost`
      - `isAnchor := if p == oldAnchor then false else u.isAnchor`
      - `bitmap`: clear bit `oldAnchor[p.length]` iff child `p ++ [oldAnchor[p.length]]` was deleted!
-/
def metaTrieDeleteGet (mt : MetaTrie) (idx : Nat) (oldAnchor : Bytes) (p : Bytes) : Option MetaNode :=
  match mt.get p with
  | none => none
  | some u =>
    if isPrefixBool p oldAnchor then
      if u.leftmost == idx && u.rightmost == idx then
        none -- Singleton prefix node deleted!
      else
        let newLm := if u.leftmost == idx then idx else shiftDownIdx idx u.leftmost
        let newRm := if u.rightmost == idx then idx - 1 else shiftDownIdx idx u.rightmost
        let newAnc := if p == oldAnchor then false else u.isAnchor
        let newBm :=
          match oldAnchor[p.length]? with
          | some b =>
            match mt.get (p ++ [b]) with
            | some child =>
              if child.leftmost == idx && child.rightmost == idx then
                u.bitmap.clearBit b
              else u.bitmap
            | none => u.bitmap
          | none => u.bitmap
        some { bitmap := newBm, isAnchor := newAnc, leftmost := newLm, rightmost := newRm }
    else
      some { u with leftmost := shiftDownIdx idx u.leftmost, rightmost := shiftDownIdx idx u.rightmost }

/-- **O(L) Incremental Merge-Update Correctness Theorem**:
    If `anchors` is well-formed, `mt` matches `anchors`, and `0 < idx < anchors.length`,
    then `metaTrieDeleteGet mt idx anchors[idx]` satisfies EVERY invariant of `MetaTrieMatches`
    for `deleteAnchorAt anchors idx`! -/
theorem metaTrieDeleteGet_matches {anchors : List Bytes} {mt : MetaTrie}
    (hwf : AnchorsWF anchors) (hm : MetaTrieMatches anchors mt)
    {idx : Nat} (hpos : 0 < idx) (hidx : idx < anchors.length) :
    let oldAnchor := anchors[idx]
    let anchors' := deleteAnchorAt anchors idx
    (∀ p, (metaTrieDeleteGet mt idx oldAnchor p).isSome = true ↔
      ∃ (i : Nat) (hi : i < anchors'.length), IsPrefix p anchors'[i]) ∧
    (∀ p u, metaTrieDeleteGet mt idx oldAnchor p = some u →
      ∃ (hlu : u.leftmost ≤ u.rightmost) (hrm : u.rightmost < anchors'.length),
        (∀ i (hi : i < anchors'.length), IsPrefix p anchors'[i] ↔ (u.leftmost ≤ i ∧ i ≤ u.rightmost)) ∧
        (u.isAnchor = true ↔ anchors'[u.leftmost]'(by omega) = p) ∧
        (∀ c : UInt8, u.bitmap.testBit c = true ↔
          (metaTrieDeleteGet mt idx oldAnchor (p ++ [c])).isSome = true)) := by
  intro oldAnchor anchors'
  have hlen' : anchors'.length = anchors.length - 1 := by
    show (anchors.take idx ++ anchors.drop (idx + 1)).length = anchors.length - 1
    simp; omega
  have hget' : ∀ i (hi : i < anchors.length - 1),
      anchors'[i]'(by omega) =
        if h1 : i < idx then anchors[i]'(by omega) else anchors[i + 1]'(by omega) := by
    intro i hi
    show (anchors.take idx ++ anchors.drop (idx + 1))[i]'(by simp; omega) = _
    have htk : (anchors.take idx).length = idx := by simp; omega
    by_cases h1 : i < idx
    · simp only [h1, ↓reduceDIte]
      rw [List.getElem_append_left (by omega), List.getElem_take]
    · simp only [h1, ↓reduceDIte]
      rw [List.getElem_append_right (by omega), List.getElem_drop]
      congr 1; omega
  have hmem_iff : ∀ p, (metaTrieDeleteGet mt idx oldAnchor p).isSome = true ↔
      ∃ (i : Nat) (hi : i < anchors'.length), IsPrefix p anchors'[i] := by
    intro p
    unfold metaTrieDeleteGet
    cases hget_old : mt.get p with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨i, hi, hpi⟩
      rw [hget' i (by omega)] at hpi
      have hin : (mt.get p).isSome = true := by
        rw [hm.mem_iff]
        by_cases h1 : i < idx
        · simp only [h1, ↓reduceDIte] at hpi; exact ⟨i, by omega, hpi⟩
        · simp only [h1, ↓reduceDIte] at hpi; exact ⟨i + 1, by omega, hpi⟩
      rw [hget_old] at hin; simp at hin
    | some u0 =>
      obtain ⟨hlu0, hrm0, hrange0, _, _⟩ := hm.node_spec p u0 hget_old
      by_cases hp : isPrefixBool p oldAnchor = true
      · have hpref : IsPrefix p oldAnchor := (isPrefixBool_eq_true_iff _ _).mp hp
        have hidx_in : u0.leftmost ≤ idx ∧ idx ≤ u0.rightmost := (hrange0 idx hidx).mp hpref
        simp only [hp, ↓reduceIte]
        by_cases hsing : (u0.leftmost == idx && u0.rightmost == idx) = true
        · simp only [hsing, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
          have hl_eq : u0.leftmost = idx := eq_of_beq (Bool.and_eq_true _ _ |>.mp hsing |>.1)
          have hr_eq : u0.rightmost = idx := eq_of_beq (Bool.and_eq_true _ _ |>.mp hsing |>.2)
          rintro ⟨i, hi, hpi⟩
          rw [hget' i (by omega)] at hpi
          by_cases h1 : i < idx
          · simp only [h1, ↓reduceDIte] at hpi
            have := (hrange0 i (by omega)).mp hpi; omega
          · simp only [h1, ↓reduceDIte] at hpi
            have := (hrange0 (i + 1) (by omega)).mp hpi; omega
        · simp only [hsing, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, true_iff]
          have hnot_both : u0.leftmost < idx ∨ idx < u0.rightmost := by
            by_cases h1 : u0.leftmost = idx
            · by_cases h2 : u0.rightmost = idx
              · exfalso; exact hsing (by simp [h1, h2])
              · exact Or.inr (by omega)
            · exact Or.inl (by omega)
          rcases hnot_both with hl_lt | hr_gt
          · refine ⟨u0.leftmost, by omega, ?_⟩
            rw [hget' u0.leftmost (by omega)]; simp only [hl_lt, ↓reduceDIte]
            exact (hrange0 u0.leftmost (by omega)).mpr ⟨Nat.le_refl _, hlu0⟩
          · refine ⟨u0.rightmost - 1, by omega, ?_⟩
            rw [hget' (u0.rightmost - 1) (by omega)]
            have hn : ¬(u0.rightmost - 1 < idx) := by omega
            simp only [hn, ↓reduceDIte]
            have heq : u0.rightmost - 1 + 1 = u0.rightmost := by omega
            simp only [heq]
            exact (hrange0 u0.rightmost hrm0).mpr ⟨hlu0, Nat.le_refl _⟩
      · have hnp : ¬IsPrefix p oldAnchor := fun h => hp ((isPrefixBool_eq_true_iff _ _).mpr h)
        simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, true_iff]
        have hlm_ne : u0.leftmost ≠ idx := by
          intro heq
          have := (hrange0 idx hidx).mpr ⟨by omega, by omega⟩
          exact hnp this
        by_cases h1 : u0.leftmost < idx
        · refine ⟨u0.leftmost, by omega, ?_⟩
          rw [hget' u0.leftmost (by omega)]; simp only [h1, ↓reduceDIte]
          exact (hrange0 u0.leftmost (by omega)).mpr ⟨Nat.le_refl _, hlu0⟩
        · refine ⟨u0.leftmost - 1, by omega, ?_⟩
          rw [hget' (u0.leftmost - 1) (by omega)]
          have hn : ¬(u0.leftmost - 1 < idx) := by omega
          simp only [hn, ↓reduceDIte]
          have heq : u0.leftmost - 1 + 1 = u0.leftmost := by omega
          simp only [heq]
          exact (hrange0 u0.leftmost (by omega)).mpr ⟨Nat.le_refl _, hlu0⟩
  refine ⟨hmem_iff, ?_⟩
  intro p u hu
  unfold metaTrieDeleteGet at hu
  cases hget_old : mt.get p with
  | none => rw [hget_old] at hu; simp at hu
  | some u0 =>
    rw [hget_old] at hu
    obtain ⟨hlu0, hrm0, hrange0, hanc0, hbm0⟩ := hm.node_spec p u0 hget_old
    by_cases hp : isPrefixBool p oldAnchor = true
    · have hpref : IsPrefix p oldAnchor := (isPrefixBool_eq_true_iff _ _).mp hp
      have hidx_in : u0.leftmost ≤ idx ∧ idx ≤ u0.rightmost := (hrange0 idx hidx).mp hpref
      simp only [hp, ↓reduceIte] at hu
      by_cases hsing : (u0.leftmost == idx && u0.rightmost == idx) = true
      · simp [hsing] at hu
      · simp only [hsing, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hu
        subst hu
        have hlt_span : u0.leftmost < u0.rightmost := by
          by_cases h1 : u0.leftmost = idx
          · by_cases h2 : u0.rightmost = idx
            · exfalso; exact hsing (by simp [h1, h2])
            · omega
          · omega
        have hnewLm_eq : (if u0.leftmost == idx then idx else shiftDownIdx idx u0.leftmost) = u0.leftmost := by
          unfold shiftDownIdx
          by_cases hl : u0.leftmost = idx
          · simp [hl]
          · have hlt_l : u0.leftmost < idx := by omega
            simp [hl, hlt_l]
        have hnewRm_eq : (if u0.rightmost == idx then idx - 1 else shiftDownIdx idx u0.rightmost) = u0.rightmost - 1 := by
          unfold shiftDownIdx
          by_cases hr : u0.rightmost = idx
          · simp [hr]
          · have hge_r : ¬(u0.rightmost < idx) := by omega
            simp [hr, hge_r]
        have hnewLm_le : (if u0.leftmost == idx then idx else shiftDownIdx idx u0.leftmost) ≤
            (if u0.rightmost == idx then idx - 1 else shiftDownIdx idx u0.rightmost) := by
          rw [hnewLm_eq, hnewRm_eq]; omega
        have hnewRm_lt : (if u0.rightmost == idx then idx - 1 else shiftDownIdx idx u0.rightmost) < anchors'.length := by
          rw [hnewRm_eq]; omega
        dsimp only
        refine ⟨hnewLm_le, hnewRm_lt, ?_, ?_, ?_⟩
        · intro i hi
          rw [hnewLm_eq, hnewRm_eq, hget' i (by omega)]
          by_cases h1 : i < idx
          · simp only [h1, ↓reduceDIte]
            rw [hrange0 i (by omega)]
            omega
          · simp only [h1, ↓reduceDIte]
            rw [hrange0 (i + 1) (by omega)]
            omega
        · -- `isAnchor` equivalence
          have hnewLm_lt : (if u0.leftmost == idx then idx else shiftDownIdx idx u0.leftmost) < anchors.length - 1 := by
            omega
          rw [hget' _ hnewLm_lt]
          by_cases hpeq : p = oldAnchor
          · subst hpeq
            -- Since `oldAnchor = anchors[idx]` is the smallest key with prefix `oldAnchor`, `u0.leftmost = idx`!
            have hlm_eq : u0.leftmost = idx := by
              by_cases h : u0.leftmost = idx
              · exact h
              · exfalso
                have hp_lm : IsPrefix oldAnchor (anchors[u0.leftmost]'(by omega)) :=
                  (hrange0 u0.leftmost (by omega)).mpr ⟨Nat.le_refl _, hlu0⟩
                have hlt1 := hwf.sorted u0.leftmost idx (by omega) hidx (by omega)
                have hcontra := lexLt_of_lexLe_of_lexLt (isPrefix_le hp_lm) hlt1
                rw [lexLt_irrefl] at hcontra; contradiction
            have hbeq : (u0.leftmost == idx) = true := beq_iff_eq.mpr hlm_eq
            have hn : ¬(idx < idx) := by omega
            simp only [beq_self_eq_true, ↓reduceIte, hbeq, hn, ↓reduceDIte, Bool.false_eq_true, false_iff]
            have hlt_next := hwf.sorted idx (idx + 1) hidx (by omega) (Nat.lt_succ_self _)
            exact (lexLt_ne hlt_next).symm
          · have hpeq_b : (p == oldAnchor) = false := beq_false_of_ne hpeq
            simp only [hpeq_b, Bool.false_eq_true, ↓reduceIte]
            by_cases hl : u0.leftmost = idx
            · -- `u0.leftmost = idx` and `p ≠ anchors[idx]` -> `u0.isAnchor = false` AND `anchors[idx+1] ≠ p`!
              have hanc_f : u0.isAnchor = false := by
                cases hx : u0.isAnchor
                · rfl
                · exfalso
                  have := hanc0.mp hx
                  simp only [hl] at this
                  exact hpeq this.symm
              have hbeq : (u0.leftmost == idx) = true := beq_iff_eq.mpr hl
              have hn : ¬(idx < idx) := by omega
              simp only [hanc_f, hbeq, ↓reduceIte, hn, ↓reduceDIte, Bool.false_eq_true, false_iff]
              intro heq
              have hlt1 := hwf.sorted idx (idx + 1) hidx (by omega) (Nat.lt_succ_self _)
              rw [heq] at hlt1
              have hcontra := lexLt_of_lexLe_of_lexLt (isPrefix_le hpref) hlt1
              rw [lexLt_irrefl] at hcontra; contradiction
            · have hlm_lt : u0.leftmost < idx := by omega
              have hbeq : (u0.leftmost == idx) = false := beq_false_of_ne hl
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte, shiftDownIdx, hlm_lt, ↓reduceDIte]
              exact hanc0
        · -- `bitmap` equivalence
          intro c
          rw [hmem_iff (p ++ [c])]
          -- Relate `(mt.get (p ++ [c]))` under deletion
          have hchild_iff : (∃ (i : Nat) (hi : i < anchors'.length), IsPrefix (p ++ [c]) anchors'[i]) ↔
              (match mt.get (p ++ [c]) with
               | none => False
               | some ch => !(ch.leftmost == idx && ch.rightmost == idx) = true) := by
            rw [← hmem_iff (p ++ [c])]
            unfold metaTrieDeleteGet
            cases hch : mt.get (p ++ [c]) with
            | none => simp
            | some ch =>
              by_cases hpc : isPrefixBool (p ++ [c]) oldAnchor = true
              · simp only [hpc, ↓reduceIte]
                cases hcs : (ch.leftmost == idx && ch.rightmost == idx) <;> simp
              · simp only [hpc, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, true_iff]
                have hnp_c : ¬IsPrefix (p ++ [c]) oldAnchor :=
                  fun h => hpc ((isPrefixBool_eq_true_iff _ _).mpr h)
                obtain ⟨_, _, hcr, _, _⟩ := hm.node_spec (p ++ [c]) ch hch
                cases hcs : (ch.leftmost == idx && ch.rightmost == idx)
                · rfl
                · exfalso
                  have hl_eq : ch.leftmost = idx := eq_of_beq (Bool.and_eq_true _ _ |>.mp hcs |>.1)
                  have hr_eq : ch.rightmost = idx := eq_of_beq (Bool.and_eq_true _ _ |>.mp hcs |>.2)
                  exact hnp_c ((hcr idx hidx).mpr ⟨by omega, by omega⟩)
          rw [hchild_iff]
          cases hnb : oldAnchor[p.length]? with
          | none =>
            -- `p = oldAnchor`, so NO `p ++ [c]` can be a prefix of `oldAnchor` (hence no child is singleton at `idx`)
            have hbit := hbm0 c
            cases hch : mt.get (p ++ [c]) with
            | none =>
              rw [hch] at hbit
              simp only [Option.isSome_none, Bool.false_eq_true, iff_false] at hbit
              simp [hbit]
            | some ch =>
              rw [hch] at hbit
              simp only [Option.isSome_some, iff_true] at hbit
              obtain ⟨_, _, hcr, _, _⟩ := hm.node_spec (p ++ [c]) ch hch
              have hnot_sing : (ch.leftmost == idx && ch.rightmost == idx) = false := by
                cases hcs : (ch.leftmost == idx && ch.rightmost == idx)
                · rfl
                · exfalso
                  have hl_eq : ch.leftmost = idx := eq_of_beq (Bool.and_eq_true _ _ |>.mp hcs |>.1)
                  have hr_eq : ch.rightmost = idx := eq_of_beq (Bool.and_eq_true _ _ |>.mp hcs |>.2)
                  have hpc := (hcr idx hidx).mpr ⟨by omega, by omega⟩
                  have hlen_pc := isPrefix_length_le hpc
                  simp only [List.length_append, List.length_singleton] at hlen_pc
                  have hge : oldAnchor.length ≤ p.length := List.getElem?_eq_none_iff.mp hnb
                  have hoa : oldAnchor = anchors[idx] := rfl
                  rw [hoa] at hge
                  omega
              simp [hbit, hnot_sing]
          | some b =>
            have hpl_lt : p.length < oldAnchor.length := by
              by_cases h : p.length < oldAnchor.length
              · exact h
              · rw [List.getElem?_eq_none (by omega)] at hnb; simp at hnb
            have htake_p : oldAnchor.take p.length = p := (isPrefix_iff_take.mp hpref).2
            have htake_pb : oldAnchor.take (p.length + 1) = p ++ [b] := by
              rw [List.take_add_one, hnb, htake_p]; simp
            have hpb_pref : IsPrefix (p ++ [b]) oldAnchor := by
              rw [← htake_pb]; exact isPrefix_take oldAnchor _
            have hpb_in : (mt.get (p ++ [b])).isSome = true :=
              (hm.mem_iff _).mpr ⟨idx, hidx, hpb_pref⟩
            cases hchb : mt.get (p ++ [b]) with
            | none => rw [hchb] at hpb_in; simp at hpb_in
            | some chb =>
              by_cases hcb : c = b
              · subst hcb
                have hbit_b : u0.bitmap.testBit c = true := (hbm0 c).mpr (by rw [hchb]; rfl)
                cases hcs : (chb.leftmost == idx && chb.rightmost == idx)
                · simp [hchb, hcs, hbit_b]
                · simp [hchb, hcs, Bitmap256.testBit_clearBit]
              · have hne_cb : (c == b) = false := beq_false_of_ne hcb
                have hbit := hbm0 c
                cases hchc : mt.get (p ++ [c]) with
                | none =>
                  rw [hchc] at hbit
                  simp only [Option.isSome_none, Bool.false_eq_true, iff_false] at hbit
                  cases hcs : (chb.leftmost == idx && chb.rightmost == idx) <;>
                    simp [hchb, hcs, Bitmap256.testBit_clearBit, hbit, hne_cb]
                | some chc =>
                  rw [hchc] at hbit
                  simp only [Option.isSome_some, iff_true] at hbit
                  obtain ⟨_, _, hcrc, _, _⟩ := hm.node_spec (p ++ [c]) chc hchc
                  have hnot_sing_c : (chc.leftmost == idx && chc.rightmost == idx) = false := by
                    cases hcs : (chc.leftmost == idx && chc.rightmost == idx)
                    · rfl
                    · exfalso
                      have hl_eq : chc.leftmost = idx := eq_of_beq (Bool.and_eq_true _ _ |>.mp hcs |>.1)
                      have hr_eq : chc.rightmost = idx := eq_of_beq (Bool.and_eq_true _ _ |>.mp hcs |>.2)
                      have hpc := (hcrc idx hidx).mpr ⟨by omega, by omega⟩
                      have htk := (isPrefix_iff_take.mp hpc).2
                      simp only [List.length_append, List.length_singleton] at htk
                      rw [htake_pb] at htk
                      exact hcb (List.cons.inj (List.append_cancel_left htk)).1.symm
                  cases hcs : (chb.leftmost == idx && chb.rightmost == idx) <;>
                    simp [hchb, hcs, Bitmap256.testBit_clearBit, hbit, hne_cb, hnot_sing_c]
    · -- Prefix `p` does NOT divide `oldAnchor`: UNTOUCHED in Java!
      have hnp : ¬IsPrefix p oldAnchor := fun h => hp ((isPrefixBool_eq_true_iff _ _).mpr h)
      simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hu
      subst hu
      have hno_straddle : u0.rightmost < idx ∨ idx < u0.leftmost := by
        by_cases h1 : u0.rightmost < idx
        · exact Or.inl h1
        · by_cases h2 : idx < u0.leftmost
          · exact Or.inr h2
          · exfalso
            exact hnp ((hrange0 idx hidx).mpr (by omega))
      have hsh_le : shiftDownIdx idx u0.leftmost ≤ shiftDownIdx idx u0.rightmost := by
        unfold shiftDownIdx
        rcases hno_straddle with h1 | h2
        · have hl : u0.leftmost < idx := by omega
          simp only [hl, h1, ↓reduceIte]; omega
        · have hl : ¬(u0.leftmost < idx) := by omega
          have hr : ¬(u0.rightmost < idx) := by omega
          simp only [hl, hr, ↓reduceIte]; omega
      have hsh_lt : shiftDownIdx idx u0.rightmost < anchors'.length := by
        unfold shiftDownIdx
        rcases hno_straddle with h1 | h2
        · simp only [h1, ↓reduceIte]; omega
        · have hr : ¬(u0.rightmost < idx) := by omega
          simp only [hr, ↓reduceIte]; omega
      dsimp only
      refine ⟨hsh_le, hsh_lt, ?_, ?_, ?_⟩
      · intro i hi
        rw [hget' i (by omega)]
        by_cases h1 : i < idx
        · simp only [h1, ↓reduceDIte]
          rw [hrange0 i (by omega)]
          unfold shiftDownIdx
          rcases hno_straddle with hs1 | hs2
          · have hl : u0.leftmost < idx := by omega
            simp only [hl, hs1, ↓reduceIte]
          · have hl : ¬(u0.leftmost < idx) := by omega
            have hr : ¬(u0.rightmost < idx) := by omega
            simp only [hl, hr, ↓reduceIte]; omega
        · simp only [h1, ↓reduceDIte]
          rw [hrange0 (i + 1) (by omega)]
          unfold shiftDownIdx
          rcases hno_straddle with hs1 | hs2
          · have hl : u0.leftmost < idx := by omega
            simp only [hl, hs1, ↓reduceIte]; omega
          · have hl : ¬(u0.leftmost < idx) := by omega
            have hr : ¬(u0.rightmost < idx) := by omega
            simp only [hl, hr, ↓reduceIte]; omega
      · rw [hget' (shiftDownIdx idx u0.leftmost) (by omega)]
        unfold shiftDownIdx
        rcases hno_straddle with hs1 | hs2
        · have hl : u0.leftmost < idx := by omega
          simp only [hl, ↓reduceIte, ↓reduceDIte]; exact hanc0
        · have hl1 : ¬(u0.leftmost < idx) := by omega
          have hl2 : ¬(u0.leftmost - 1 < idx) := by omega
          simp only [hl1, ↓reduceIte, hl2, ↓reduceDIte]
          have heq : u0.leftmost - 1 + 1 = u0.leftmost := by omega
          simp only [heq]; exact hanc0
      · intro c
        rw [hbm0 c, hmem_iff (p ++ [c]), hm.mem_iff]
        have hnp_c : ¬IsPrefix (p ++ [c]) oldAnchor := fun h => hnp (isPrefix_trans ⟨[c], rfl⟩ h)
        constructor
        · rintro ⟨i, hi, hpic⟩
          have hine : i ≠ idx := fun heq => by subst heq; exact hnp_c hpic
          by_cases h1 : i < idx
          · refine ⟨i, by omega, ?_⟩
            rw [hget' i (by omega)]; simp only [h1, ↓reduceDIte]; exact hpic
          · refine ⟨i - 1, by omega, ?_⟩
            rw [hget' (i - 1) (by omega)]
            have hn : ¬(i - 1 < idx) := by omega
            simp only [hn, ↓reduceDIte]
            have heq : i - 1 + 1 = i := by omega
            simp only [heq]; exact hpic
        · rintro ⟨i, hi, hpic⟩
          rw [hget' i (by omega)] at hpic
          by_cases h1 : i < idx
          · simp only [h1, ↓reduceDIte] at hpic; exact ⟨i, by omega, hpic⟩
          · simp only [h1, ↓reduceDIte] at hpic; exact ⟨i + 1, by omega, hpic⟩

end Wormhole

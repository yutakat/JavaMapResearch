/-
  Wormhole/MetaTrie.lean

  Core Wormhole MetaTrie routing model & proofs (Wu et al., EuroSys 2019 §3.1):
  - `MetaNode`: 256-bit `childBitmap`, `isAnchor` flag, and `[leftmost, rightmost]` leaf bounds.
  - `MetaTrieMatches anchors mt`: abstract specification of ANY hash table storing all prefixes
    of `anchors` with exact `MetaNode` metadata.
  - `longestPrefixLen`: upper-midpoint binary search on prefix length `l ∈ [0, k.length]`
    (`O(log L)` probes, independent of `N`).
  - `metaTrieRoute`: longest-prefix binary search + `Bitmap256.prevSetBit` sibling jump.
  - Main theorem `metaTrieRoute_eq_targetLeafIdx`: proves `metaTrieRoute mt k = targetLeafIdx anchors k`
    for ALL valid anchor sets and ALL keys `k`.
  - Concrete executable builder `buildMetaTrie` + proof `buildMetaTrie_matches`.
-/

import Wormhole.LeafList
import Wormhole.Bitmap256

namespace Wormhole

/-- A node in Wormhole's `MetaTrie` hash table (for one anchor prefix `p`). -/
structure MetaNode where
  bitmap : Bitmap256
  isAnchor : Bool
  leftmost : Nat
  rightmost : Nat
  deriving Repr, DecidableEq

/-- Functional representation of `MetaTrieHT` (`Bytes → Option MetaNode`). -/
abbrev MetaTrie := List (Bytes × MetaNode)

def MetaTrie.get : MetaTrie → Bytes → Option MetaNode
  | [], _ => none
  | (p', node) :: rest, p => if p' == p then some node else MetaTrie.get rest p

/--
  Abstract correctness specification of ANY `MetaTrieHT` implementation (hash table or assoc list)
  indexing anchor list `anchors`:
  1. `mt.get p` is present iff `p` is a prefix of at least one anchor.
  2. `u.leftmost ≤ u.rightmost < anchors.length` and `[u.leftmost, u.rightmost]` is the EXACT
     interval of anchors having prefix `p`.
  3. `u.isAnchor = true` iff `anchors[u.leftmost] = p`.
  4. `u.bitmap.testBit c = true` iff `p ++ [c]` is present in `mt`.
-/
structure MetaTrieMatches (anchors : List Bytes) (mt : MetaTrie) : Prop where
  mem_iff : ∀ p : Bytes,
    (mt.get p).isSome = true ↔ ∃ (i : Nat) (hi : i < anchors.length), IsPrefix p anchors[i]
  node_spec : ∀ p u, mt.get p = some u →
    ∃ (hlu : u.leftmost ≤ u.rightmost) (hrm : u.rightmost < anchors.length),
      (∀ i (hi : i < anchors.length), IsPrefix p anchors[i] ↔ (u.leftmost ≤ i ∧ i ≤ u.rightmost)) ∧
      (u.isAnchor = true ↔ anchors[u.leftmost]'(by omega) = p) ∧
      (∀ c : UInt8, u.bitmap.testBit c = true ↔ (mt.get (p ++ [c])).isSome = true)

/-! ### Part 1: O(log L) Binary Search for Longest Matching Prefix -/

/-- Upper-midpoint binary search on prefix length `[lo, hi]`. -/
def binarySearchPrefixAux (mt : MetaTrie) (k : Bytes) (lo hi : Nat) : Nat :=
  if h : lo < hi then
    let mid := (lo + hi + 1) / 2
    if (mt.get (k.take mid)).isSome then
      binarySearchPrefixAux mt k mid hi
    else
      binarySearchPrefixAux mt k lo (mid - 1)
  else
    lo
termination_by hi - lo

/-- Finds the longest prefix length `l ≤ k.length` such that `k.take l` is in `MetaTrie`. -/
def longestPrefixLen (mt : MetaTrie) (k : Bytes) : Nat :=
  binarySearchPrefixAux mt k 0 k.length

private theorem prefix_closed_take {anchors : List Bytes} {mt : MetaTrie}
    (hm : MetaTrieMatches anchors mt) (k : Bytes) {a b : Nat}
    (hab : a ≤ b) (hb : (mt.get (k.take b)).isSome = true) :
    (mt.get (k.take a)).isSome = true := by
  rw [hm.mem_iff] at hb ⊢
  obtain ⟨i, hi, hpref⟩ := hb
  refine ⟨i, hi, isPrefix_trans ?_ hpref⟩
  have htake : (k.take b).take a = k.take a := by
    rw [List.take_take, Nat.min_eq_left hab]
  rw [← htake]
  exact isPrefix_take (k.take b) a

private theorem binarySearchPrefixAux_spec {anchors : List Bytes} {mt : MetaTrie}
    (hm : MetaTrieMatches anchors mt) (k : Bytes) (lo hi : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ k.length)
    (hlo_in : (mt.get (k.take lo)).isSome = true)
    (hhi_out : ∀ j, hi < j → j ≤ k.length → (mt.get (k.take j)).isSome = false) :
    let l := binarySearchPrefixAux mt k lo hi
    l ≤ k.length ∧
    (mt.get (k.take l)).isSome = true ∧
    ∀ j, l < j → j ≤ k.length → (mt.get (k.take j)).isSome = false := by
  unfold binarySearchPrefixAux
  by_cases hlt : lo < hi
  · simp only [hlt, ↓reduceDIte]
    by_cases hmid : (mt.get (k.take ((lo + hi + 1) / 2))).isSome = true
    · simp only [hmid, ↓reduceIte]
      exact binarySearchPrefixAux_spec hm k ((lo + hi + 1) / 2) hi (by omega) hhi hmid hhi_out
    · simp only [hmid]
      have hmid_false : (mt.get (k.take ((lo + hi + 1) / 2))).isSome = false := by
        cases hx : (mt.get (k.take ((lo + hi + 1) / 2))).isSome
        · rfl
        · exact absurd hx hmid
      refine binarySearchPrefixAux_spec hm k lo ((lo + hi + 1) / 2 - 1) (by omega) (by omega) hlo_in ?_
      intro j hj1 hj2
      cases hx : (mt.get (k.take j)).isSome
      · rfl
      · exfalso
        have := prefix_closed_take hm k (show (lo + hi + 1) / 2 ≤ j by omega) hx
        rw [hmid_false] at this; contradiction
  · simp only [hlt, ↓reduceDIte]
    have heq : lo = hi := by omega
    subst heq
    exact ⟨hhi, hlo_in, hhi_out⟩
termination_by hi - lo

/-- **Longest-Prefix Binary Search Theorem**:
    `l = longestPrefixLen mt k` satisfies `l ≤ k.length`, `k.take l ∈ mt`, and
    if `l < k.length` then `k.take (l + 1) ∉ mt`. -/
theorem longestPrefixLen_spec {anchors : List Bytes} {mt : MetaTrie}
    (hwf : AnchorsWF anchors) (hm : MetaTrieMatches anchors mt) (k : Bytes) :
    let l := longestPrefixLen mt k
    l ≤ k.length ∧
    (mt.get (k.take l)).isSome = true ∧
    ∀ (_ : l < k.length), (mt.get (k.take (l + 1))).isSome = false := by
  have h0 : (mt.get (k.take 0)).isSome = true := by
    rw [List.take_zero, hm.mem_iff]
    exact ⟨0, hwf.nonempty, isPrefix_nil _⟩
  obtain ⟨h1, h2, h3⟩ := binarySearchPrefixAux_spec hm k 0 k.length (Nat.zero_le _) (Nat.le_refl _) h0
    (fun j hj1 hj2 => by omega)
  refine ⟨h1, h2, fun hlt => h3 (longestPrefixLen mt k + 1) ?_ ?_⟩
  · unfold longestPrefixLen; omega
  · unfold longestPrefixLen at hlt ⊢; omega

/-! ### Part 2: Wormhole Sibling-Jump Leaf Routing & Master Correctness Theorem -/

/--
  Wormhole leaf routing algorithm:
  1. Binary search for longest matching prefix `p = k.take l` (`O(log L)` probes).
  2. If `l < k.length` and `u.bitmap.prevSetBit k[l] = some c`, jump to `(mt.get (p ++ [c])).rightmost`.
  3. Otherwise return `u.leftmost` (if `u.isAnchor`) or `u.leftmost - 1` (`u.leftmost.prev`).
-/
def metaTrieRoute (mt : MetaTrie) (k : Bytes) : Nat :=
  let l := longestPrefixLen mt k
  let p := k.take l
  match mt.get p with
  | none => 0
  | some u =>
    if hlt : l < k.length then
      let b := k[l]
      match u.bitmap.prevSetBit b with
      | some c =>
        match mt.get (p ++ [c]) with
        | some v => v.rightmost
        | none => 0
      | none =>
        if u.isAnchor then u.leftmost else u.leftmost - 1
    else
      if u.isAnchor then u.leftmost else u.leftmost - 1

/-- Helper: `k.take (l + 1) = k.take l ++ [k[l]]` when `l < k.length`. -/
private theorem take_succ_eq_append {k : Bytes} {l : Nat} (hlt : l < k.length) :
    k.take (l + 1) = k.take l ++ [k[l]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hlt]
  simp

/-- Helper: if `IsPrefix p a` and `a ≠ p`, then `∃ c, IsPrefix (p ++ [c]) a`. -/
private theorem exists_next_byte_of_prefix_ne {p a : Bytes} (hpref : IsPrefix p a) (hne : a ≠ p) :
    ∃ c : UInt8, IsPrefix (p ++ [c]) a := by
  obtain ⟨s, rfl⟩ := hpref
  cases s with
  | nil => simp at hne
  | cons c cs => exact ⟨c, cs, by simp⟩

/-- Helper: if `u.isAnchor = false` for a node `u` in a well-formed `MetaTrie`, then `0 < u.leftmost`! -/
private theorem leftmost_pos_of_not_anchor {anchors : List Bytes} {mt : MetaTrie}
    (hwf : AnchorsWF anchors) (hm : MetaTrieMatches anchors mt)
    {p : Bytes} {u : MetaNode} (hu : mt.get p = some u) (hna : u.isAnchor = false) :
    0 < u.leftmost := by
  obtain ⟨hlu, hrm, hrange, hanc, _⟩ := hm.node_spec p u hu
  by_cases h0 : u.leftmost = 0
  · exfalso
    have hp0 : IsPrefix p (anchors[0]'hwf.nonempty) := (hrange 0 hwf.nonempty).mpr (by omega)
    rw [hwf.head_nil] at hp0
    obtain ⟨s, hs⟩ := hp0
    have hpnil : p = [] := by
      cases p with
      | nil => rfl
      | cons _ _ => simp at hs
    have hanc_eq : anchors[u.leftmost]'(by omega) = p := by
      simp only [h0, hwf.head_nil, hpnil]
    have hat : u.isAnchor = true := hanc.mpr hanc_eq
    rw [hna] at hat; contradiction
  · omega

/--
  **MASTER WORMHOLE ROUTING THEOREM**:
  For EVERY well-formed anchor list `anchors`, EVERY `MetaTrie` satisfying `MetaTrieMatches`,
  and EVERY lookup key `k : Bytes`:
  `metaTrieRoute mt k = targetLeafIdx anchors k`!
-/
theorem metaTrieRoute_eq_targetLeafIdx {anchors : List Bytes} {mt : MetaTrie}
    (hwf : AnchorsWF anchors) (hm : MetaTrieMatches anchors mt) (k : Bytes) :
    metaTrieRoute mt k = targetLeafIdx anchors k := by
  obtain ⟨hl_le, hl_in, hl_out⟩ := longestPrefixLen_spec hwf hm k
  unfold metaTrieRoute
  dsimp only
  generalize hl : longestPrefixLen mt k = l at hl_le hl_in hl_out ⊢
  cases hu : mt.get (k.take l) with
  | none => rw [hu] at hl_in; simp at hl_in
  | some u =>
    simp only
    obtain ⟨hlu, hrm, hrange, hanc, hbm⟩ := hm.node_spec (k.take l) u hu
    have hk_pref_p : IsPrefix (k.take l) k := isPrefix_take k l
    by_cases hlt : l < k.length
    · -- Case 2: `l < k.length`, let `b = k[l]` and `(p ++ [b]) ∉ mt`
      simp only [hlt, ↓reduceDIte]
      have hpb_out : (mt.get (k.take l ++ [k[l]])).isSome = false := by
        rw [← take_succ_eq_append hlt]
        exact hl_out hlt
      have hk_pref_pb : IsPrefix (k.take l ++ [k[l]]) k := by
        rw [← take_succ_eq_append hlt]
        exact isPrefix_take k (l + 1)
      cases hprev : u.bitmap.prevSetBit k[l] with
      | some c =>
        -- Subcase 2a: largest child byte `c < k[l]` exists -> jump to `v.rightmost`!
        obtain ⟨hc_lt, hc_bit, hc_max⟩ := Bitmap256.prevSetBit_some hprev
        have hpc_in : (mt.get (k.take l ++ [c])).isSome = true := (hbm c).mp hc_bit
        cases hv : mt.get (k.take l ++ [c]) with
        | none => rw [hv] at hpc_in; simp at hpc_in
        | some v =>
          simp only [hv]
          obtain ⟨hvl, hvrm, hvrange, _, _⟩ := hm.node_spec (k.take l ++ [c]) v hv
          apply targetLeafIdx_unique hwf k hvrm
          · -- `anchors[v.rightmost] ≤ k` (in fact strictly `<` since `c < k[l]`)
            have hpc_rm : IsPrefix (k.take l ++ [c]) (anchors[v.rightmost]'hvrm) :=
              (hvrange v.rightmost hvrm).mpr ⟨hvl, Nat.le_refl _⟩
            exact lexLe_of_lexLt (lexLt_of_prefix_byte_lt hpc_rm hk_pref_pb hc_lt)
          · -- `v.rightmost + 1 < len → k < anchors[v.rightmost + 1]`
            intro hnext
            have hpc_rm : IsPrefix (k.take l ++ [c]) (anchors[v.rightmost]'hvrm) :=
              (hvrange v.rightmost hvrm).mpr ⟨hvl, Nat.le_refl _⟩
            have hp_rm : IsPrefix (k.take l) (anchors[v.rightmost]'hvrm) :=
              isPrefix_trans ⟨[c], rfl⟩ hpc_rm
            have hlt_rm_next : lexLt (anchors[v.rightmost]'hvrm) (anchors[v.rightmost + 1]'hnext) = true :=
              hwf.sorted v.rightmost (v.rightmost + 1) hvrm hnext (Nat.lt_succ_self _)
            by_cases hp_next : IsPrefix (k.take l) (anchors[v.rightmost + 1]'hnext)
            · -- Next anchor also starts with `p = k.take l`
              have hne_p : anchors[v.rightmost + 1]'hnext ≠ k.take l := by
                intro heq
                have hle_p := isPrefix_le hp_rm
                rw [← heq] at hle_p
                have hcontra := lexLt_of_lexLt_of_lexLe hlt_rm_next hle_p
                rw [lexLt_irrefl] at hcontra; contradiction
              obtain ⟨c', hc'_pref⟩ := exists_next_byte_of_prefix_ne hp_next hne_p
              have hc'_in : (mt.get (k.take l ++ [c'])).isSome = true := by
                rw [hm.mem_iff]; exact ⟨v.rightmost + 1, hnext, hc'_pref⟩
              have hc'_bit : u.bitmap.testBit c' = true := (hbm c').mpr hc'_in
              have hc'_gt_c : c < c' := by
                rcases Nat.lt_trichotomy c.toNat c'.toNat with h1 | h2 | h3
                · exact UInt8.lt_iff_toNat_lt.mpr h1
                · exfalso
                  have hcc' : c = c' := UInt8.toNat_inj.mp h2
                  subst hcc'
                  have := (hvrange (v.rightmost + 1) hnext).mp hc'_pref
                  omega
                · exfalso
                  have hlt_back := lexLt_of_prefix_byte_lt hc'_pref hpc_rm (UInt8.lt_iff_toNat_lt.mpr h3)
                  rw [lexLt_asymm hlt_rm_next] at hlt_back; contradiction
              have hc'_ne_b : c' ≠ k[l] := by
                intro heq; subst heq; rw [hpb_out] at hc'_in; contradiction
              have hb_lt_c' : k[l] < c' := by
                rcases Nat.lt_trichotomy (k[l]).toNat c'.toNat with h1 | h2 | h3
                · exact UInt8.lt_iff_toNat_lt.mpr h1
                · exact absurd (UInt8.toNat_inj.mp h2).symm hc'_ne_b
                · exfalso
                  have hzero := hc_max c' hc'_gt_c (UInt8.lt_iff_toNat_lt.mpr h3)
                  rw [hc'_bit] at hzero; contradiction
              exact lexLt_of_prefix_byte_lt hk_pref_pb hc'_pref hb_lt_c'
            · -- Next anchor does NOT start with `p = k.take l`
              exact lexLt_of_prefix_lt_not_prefix hlt_rm_next hp_rm hk_pref_p hp_next
      | none =>
        -- Subcase 2b: NO child byte `< k[l]` in `u.bitmap`
        have hno_lt := Bitmap256.prevSetBit_none hprev
        cases hanc_val : u.isAnchor with
        | true =>
          simp only [↓reduceIte]
          -- `anchors[u.leftmost] = p < k`, and every other child in `u` has byte `> k[l]`!
          have hlm_lt : u.leftmost < anchors.length := by omega
          have hlm_eq : anchors[u.leftmost]'hlm_lt = k.take l := hanc.mp hanc_val
          apply targetLeafIdx_unique hwf k hlm_lt
          · rw [hlm_eq]; exact isPrefix_le hk_pref_p
          · intro hnext
            have hlt_lm_next : lexLt (anchors[u.leftmost]'hlm_lt) (anchors[u.leftmost + 1]'hnext) = true :=
              hwf.sorted u.leftmost (u.leftmost + 1) hlm_lt hnext (Nat.lt_succ_self _)
            by_cases hp_next : IsPrefix (k.take l) (anchors[u.leftmost + 1]'hnext)
            · have hne_p : anchors[u.leftmost + 1]'hnext ≠ k.take l := by
                rw [← hlm_eq]; exact (lexLt_ne hlt_lm_next).symm
              obtain ⟨c', hc'_pref⟩ := exists_next_byte_of_prefix_ne hp_next hne_p
              have hc'_in : (mt.get (k.take l ++ [c'])).isSome = true := by
                rw [hm.mem_iff]; exact ⟨u.leftmost + 1, hnext, hc'_pref⟩
              have hc'_bit : u.bitmap.testBit c' = true := (hbm c').mpr hc'_in
              have hc'_ne_b : c' ≠ k[l] := by
                intro heq; subst heq; rw [hpb_out] at hc'_in; contradiction
              have hb_lt_c' : k[l] < c' := by
                rcases Nat.lt_trichotomy (k[l]).toNat c'.toNat with h1 | h2 | h3
                · exact UInt8.lt_iff_toNat_lt.mpr h1
                · exact absurd (UInt8.toNat_inj.mp h2).symm hc'_ne_b
                · exfalso
                  have hzero := hno_lt c' (UInt8.lt_iff_toNat_lt.mpr h3)
                  rw [hc'_bit] at hzero; contradiction
              exact lexLt_of_prefix_byte_lt hk_pref_pb hc'_pref hb_lt_c'
            · have hp_lm : IsPrefix (k.take l) (anchors[u.leftmost]'hlm_lt) := by
                rw [hlm_eq]; exact isPrefix_refl _
              exact lexLt_of_prefix_lt_not_prefix hlt_lm_next hp_lm hk_pref_p hp_next
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          -- `u.isAnchor = false`: `k < anchors[u.leftmost]`, target leaf is `u.leftmost - 1`!
          have hlm_pos : 0 < u.leftmost := leftmost_pos_of_not_anchor hwf hm hu hanc_val
          have hlm_lt : u.leftmost < anchors.length := by omega
          have hpred_lt : u.leftmost - 1 < anchors.length := by omega
          have hp_lm : IsPrefix (k.take l) (anchors[u.leftmost]'hlm_lt) :=
            (hrange u.leftmost hlm_lt).mpr ⟨Nat.le_refl _, hlu⟩
          have hlm_ne_p : anchors[u.leftmost]'hlm_lt ≠ k.take l := by
            intro heq
            have := hanc.mpr heq
            rw [hanc_val] at this; contradiction
          obtain ⟨c', hc'_pref⟩ := exists_next_byte_of_prefix_ne hp_lm hlm_ne_p
          have hc'_in : (mt.get (k.take l ++ [c'])).isSome = true := by
            rw [hm.mem_iff]; exact ⟨u.leftmost, hlm_lt, hc'_pref⟩
          have hc'_bit : u.bitmap.testBit c' = true := (hbm c').mpr hc'_in
          have hc'_ne_b : c' ≠ k[l] := by
            intro heq; subst heq; rw [hpb_out] at hc'_in; contradiction
          have hb_lt_c' : k[l] < c' := by
            rcases Nat.lt_trichotomy (k[l]).toNat c'.toNat with h1 | h2 | h3
            · exact UInt8.lt_iff_toNat_lt.mpr h1
            · exact absurd (UInt8.toNat_inj.mp h2).symm hc'_ne_b
            · exfalso
              have hzero := hno_lt c' (UInt8.lt_iff_toNat_lt.mpr h3)
              rw [hc'_bit] at hzero; contradiction
          apply targetLeafIdx_unique hwf k hpred_lt
          · have hlt_pred_lm : lexLt (anchors[u.leftmost - 1]'hpred_lt) (anchors[u.leftmost]'hlm_lt) = true :=
              hwf.sorted (u.leftmost - 1) u.leftmost hpred_lt hlm_lt (by omega)
            have hnp_pred : ¬IsPrefix (k.take l) (anchors[u.leftmost - 1]'hpred_lt) := by
              intro hp
              have := (hrange (u.leftmost - 1) hpred_lt).mp hp
              omega
            exact lexLe_of_lexLt (lexLt_of_lt_prefix_not_prefix hlt_pred_lm hp_lm hk_pref_p hnp_pred)
          · intro hnext
            have heq_idx : u.leftmost - 1 + 1 = u.leftmost := by omega
            simp only [heq_idx]
            exact lexLt_of_prefix_byte_lt hk_pref_pb hc'_pref hb_lt_c'
    · -- Case 1: `l = k.length`, so `k.take l = k ∈ mt`!
      simp only [hlt, ↓reduceDIte]
      have hl_eq : l = k.length := by omega
      have htake_k : k.take l = k := by rw [hl_eq, List.take_length]
      rw [htake_k] at hrange hanc hu
      cases hanc_val : u.isAnchor with
      | true =>
        simp only [↓reduceIte]
        -- Subcase 1a: `anchors[u.leftmost] = k` -> target is `u.leftmost`!
        have hlm_lt : u.leftmost < anchors.length := by omega
        have hlm_eq : anchors[u.leftmost]'hlm_lt = k := hanc.mp hanc_val
        apply targetLeafIdx_unique hwf k hlm_lt
        · rw [hlm_eq]; exact lexLe_refl k
        · intro hnext
          have := hwf.sorted u.leftmost (u.leftmost + 1) hlm_lt hnext (Nat.lt_succ_self _)
          rwa [hlm_eq] at this
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        -- Subcase 1b: `k` is a strict prefix of `anchors[u.leftmost]` -> target is `u.leftmost - 1`!
        have hlm_pos : 0 < u.leftmost := leftmost_pos_of_not_anchor hwf hm hu hanc_val
        have hlm_lt : u.leftmost < anchors.length := by omega
        have hpred_lt : u.leftmost - 1 < anchors.length := by omega
        have hp_lm : IsPrefix k (anchors[u.leftmost]'hlm_lt) :=
          (hrange u.leftmost hlm_lt).mpr ⟨Nat.le_refl _, hlu⟩
        have hlm_ne_k : anchors[u.leftmost]'hlm_lt ≠ k := by
          intro heq
          have := hanc.mpr heq
          rw [hanc_val] at this; contradiction
        apply targetLeafIdx_unique hwf k hpred_lt
        · have hlt_pred_lm : lexLt (anchors[u.leftmost - 1]'hpred_lt) (anchors[u.leftmost]'hlm_lt) = true :=
            hwf.sorted (u.leftmost - 1) u.leftmost hpred_lt hlm_lt (by omega)
          have hnp_pred : ¬IsPrefix k (anchors[u.leftmost - 1]'hpred_lt) := by
            intro hp
            have := (hrange (u.leftmost - 1) hpred_lt).mp hp
            omega
          exact lexLe_of_lexLt (lexLt_of_lt_prefix_not_prefix hlt_pred_lm hp_lm (isPrefix_refl k) hnp_pred)
        · intro hnext
          have heq_idx : u.leftmost - 1 + 1 = u.leftmost := by omega
          simp only [heq_idx]
          exact isPrefix_lt_of_ne hp_lm hlm_ne_k.symm

/-! ### Part 3: Executable `MetaTrie` Builder & Soundness Proof -/

/-- Decidable prefix test `p.length ≤ k.length && k.take p.length == p`. -/
def isPrefixBool (p k : Bytes) : Bool :=
  decide (p.length ≤ k.length) && (k.take p.length == p)

theorem isPrefixBool_eq_true_iff (p k : Bytes) :
    isPrefixBool p k = true ↔ IsPrefix p k := by
  unfold isPrefixBool
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, isPrefix_iff_take]

/-- All prefixes of `k`: `[[], k.take 1, ..., k]`. -/
def allPrefixes (k : Bytes) : List Bytes :=
  (List.range (k.length + 1)).map (fun len => k.take len)

theorem mem_allPrefixes_iff (p k : Bytes) : p ∈ allPrefixes k ↔ IsPrefix p k := by
  unfold allPrefixes
  rw [List.mem_map]
  constructor
  · rintro ⟨len, hlen, rfl⟩
    exact isPrefix_take k len
  · intro hp
    rw [isPrefix_iff_take] at hp
    exact ⟨p.length, List.mem_range.mpr (by omega), hp.2⟩

/-- Deduplicated list of all prefixes of all anchors. -/
def allAnchorPrefixes (anchors : List Bytes) : List Bytes :=
  (anchors.flatMap allPrefixes).eraseDups

theorem mem_allAnchorPrefixes_iff (anchors : List Bytes) (p : Bytes) :
    p ∈ allAnchorPrefixes anchors ↔ ∃ (i : Nat) (hi : i < anchors.length), IsPrefix p anchors[i] := by
  unfold allAnchorPrefixes
  rw [List.mem_eraseDups, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha_mem, hp_a⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha_mem
    exact ⟨i, hi, (mem_allPrefixes_iff p _).mp hp_a⟩
  · rintro ⟨i, hi, hp⟩
    exact ⟨anchors[i], List.getElem_mem hi, (mem_allPrefixes_iff p _).mpr hp⟩

/-- Computes the exact `MetaNode` for prefix `p` directly from `anchors`. -/
def computeMetaNode (anchors : List Bytes) (p : Bytes) : MetaNode :=
  let indices := (List.range anchors.length).filter (fun i =>
    if h : i < anchors.length then isPrefixBool p anchors[i] else false)
  let lm := indices.headD 0
  let rm := indices.getLastD 0
  let isAnc := match anchors[lm]? with
    | some a => a == p
    | none => false
  let bm := (List.range 256).foldl (fun acc n =>
    let c := UInt8.ofNat n
    let pc := p ++ [c]
    if anchors.any (fun a => isPrefixBool pc a) then acc.setBit c else acc) Bitmap256.empty
  { bitmap := bm, isAnchor := isAnc, leftmost := lm, rightmost := rm }

/-- Executable `MetaTrie` constructor matching Java's `MetaTrieHT` build. -/
def buildMetaTrie (anchors : List Bytes) : MetaTrie :=
  (allAnchorPrefixes anchors).map (fun p => (p, computeMetaNode anchors p))

private theorem metaTrie_get_map (ps : List Bytes) (f : Bytes → MetaNode) (p : Bytes) :
    MetaTrie.get (ps.map (fun q => (q, f q))) p =
      if p ∈ ps then some (f p) else none := by
  induction ps with
  | nil => simp [MetaTrie.get]
  | cons q qs ih =>
    simp only [List.map_cons, MetaTrie.get, List.mem_cons]
    by_cases heq : (q == p) = true
    · have hqp : q = p := eq_of_beq heq
      subst hqp
      simp
    · have hne : p ≠ q := fun h => heq (beq_iff_eq.mpr h.symm)
      simp [heq, hne, ih]

private theorem foldl_bitmap_testBit (anchors : List Bytes) (p : Bytes) (n : Nat) (hn : n ≤ 256)
    (c : UInt8) :
    let bm := (List.range n).foldl (fun acc m =>
      let b := UInt8.ofNat m
      if anchors.any (fun a => isPrefixBool (p ++ [b]) a) then acc.setBit b else acc) Bitmap256.empty
    bm.testBit c = (decide (c.toNat < n) && anchors.any (fun a => isPrefixBool (p ++ [c]) a)) := by
  induction n with
  | zero => simp [Bitmap256.testBit_empty]
  | succ n' ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hih := ih (by omega)
    have hbn : (UInt8.ofNat n').toNat = n' := by
      change n' % 256 = n'; exact Nat.mod_eq_of_lt (by omega)
    by_cases hany : anchors.any (fun a => isPrefixBool (p ++ [UInt8.ofNat n']) a) = true
    · simp only [hany, ↓reduceIte, Bitmap256.testBit_setBit, hih]
      by_cases hcn : c.toNat < n'
      · have hne : (c == UInt8.ofNat n') = false :=
          beq_false_of_ne (fun h => by have := congrArg UInt8.toNat h; rw [hbn] at this; omega)
        simp [hcn, show c.toNat < n' + 1 by omega, hne]
      · by_cases hceq : c.toNat = n'
        · have hc_eq : c = UInt8.ofNat n' := UInt8.toNat_inj.mp (hceq.trans hbn.symm)
          subst hc_eq
          rw [hbn]
          simp [hany, show n' < n' + 1 by omega]
        · have hne : (c == UInt8.ofNat n') = false :=
            beq_false_of_ne (fun h => by have := congrArg UInt8.toNat h; rw [hbn] at this; omega)
          have hnot1 : ¬(c.toNat < n') := by omega
          have hnot2 : ¬(c.toNat < n' + 1) := by omega
          simp [hnot1, hnot2, hne]
    · simp only [hany, Bool.false_eq_true, ↓reduceIte, hih]
      by_cases hcn : c.toNat < n'
      · simp [hcn, show c.toNat < n' + 1 by omega]
      · by_cases hceq : c.toNat = n'
        · have hc_eq : c = UInt8.ofNat n' := UInt8.toNat_inj.mp (hceq.trans hbn.symm)
          subst hc_eq
          have hfalse : anchors.any (fun a => isPrefixBool (p ++ [UInt8.ofNat n']) a) = false := by
            cases hx : anchors.any (fun a => isPrefixBool (p ++ [UInt8.ofNat n']) a)
            · rfl
            · exact absurd hx hany
          simp [hfalse]
        · have hnot2 : ¬(c.toNat < n' + 1) := by omega
          simp [hcn, hnot2]

/-- Helper: sortedness of `List.filter` on `List.range`. -/
private theorem range_filter_mem_iff (n : Nat) (pred : Nat → Bool) (i : Nat) :
    i ∈ (List.range n).filter pred ↔ i < n ∧ pred i = true := by
  simp [List.mem_filter, List.mem_range]

private theorem list_sorted_head_le_all {l : List Nat}
    (hs : List.Pairwise (· < ·) l) (hne : l ≠ []) :
    ∀ x ∈ l, l.headD 0 ≤ x := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a rest =>
    intro x hx
    simp only [List.headD_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (List.rel_of_pairwise_cons hs hmem)

private theorem list_sorted_all_le_last {l : List Nat}
    (hs : List.Pairwise (· < ·) l) (hne : l ≠ []) :
    ∀ x ∈ l, x ≤ l.getLastD 0 := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx; simp [List.getLastD]
    | cons b bs =>
      intro x hx
      have hlast : (a :: b :: bs).getLastD 0 = (b :: bs).getLastD 0 := rfl
      rw [hlast]
      rcases List.mem_cons.mp hx with rfl | hmem
      · have hxb : x < b := List.rel_of_pairwise_cons hs (by simp)
        have hbl : b ≤ (b :: bs).getLastD 0 := ih (List.pairwise_cons.mp hs).2 (by simp) b (by simp)
        omega
      · exact ih (List.pairwise_cons.mp hs).2 (by simp) x hmem

private theorem list_headD_mem {l : List Nat} (hne : l ≠ []) : l.headD 0 ∈ l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a _ => simp [List.headD]

private theorem list_getLastD_mem {l : List Nat} (hne : l ≠ []) : l.getLastD 0 ∈ l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => simp [List.getLastD]
    | cons b bs =>
      have hlast : (a :: b :: bs).getLastD 0 = (b :: bs).getLastD 0 := rfl
      rw [hlast]
      exact List.mem_cons_of_mem a (ih (by simp))

/-- **Builder Correctness Theorem**: `buildMetaTrie anchors` satisfies `MetaTrieMatches anchors`! -/
theorem buildMetaTrie_matches {anchors : List Bytes} (hwf : AnchorsWF anchors) :
    MetaTrieMatches anchors (buildMetaTrie anchors) := by
  constructor
  · intro p
    unfold buildMetaTrie
    rw [metaTrie_get_map]
    by_cases hmem : p ∈ allAnchorPrefixes anchors
    · simp only [hmem, ↓reduceIte, Option.isSome_some, true_iff]
      exact (mem_allAnchorPrefixes_iff anchors p).mp hmem
    · simp only [hmem, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
      intro hex
      exact hmem ((mem_allAnchorPrefixes_iff anchors p).mpr hex)
  · intro p u hu
    unfold buildMetaTrie at hu
    rw [metaTrie_get_map] at hu
    by_cases hmem : p ∈ allAnchorPrefixes anchors
    · simp only [hmem, ↓reduceIte, Option.some.injEq] at hu
      subst hu
      obtain ⟨i0, hi0, hp_i0⟩ := (mem_allAnchorPrefixes_iff anchors p).mp hmem
      unfold computeMetaNode
      dsimp only
      let pred : Nat → Bool := fun i =>
        if h : i < anchors.length then isPrefixBool p anchors[i] else false
      let indices := (List.range anchors.length).filter pred
      have hpw : List.Pairwise (· < ·) indices :=
        List.Pairwise.filter pred List.pairwise_lt_range
      have hi0_mem : i0 ∈ indices := by
        rw [range_filter_mem_iff]
        exact ⟨hi0, by simp [pred, hi0, (isPrefixBool_eq_true_iff _ _).mpr hp_i0]⟩
      have hne : indices ≠ [] := fun h => by rw [h] at hi0_mem; simp at hi0_mem
      have hlm_mem : indices.headD 0 ∈ indices := list_headD_mem hne
      have hrm_mem : indices.getLastD 0 ∈ indices := list_getLastD_mem hne
      have hlm_le_rm : indices.headD 0 ≤ indices.getLastD 0 :=
        list_sorted_head_le_all hpw hne _ hrm_mem
      have hlm_lt : indices.headD 0 < anchors.length := ((range_filter_mem_iff _ _ _).mp hlm_mem).1
      have hrm_lt : indices.getLastD 0 < anchors.length := ((range_filter_mem_iff _ _ _).mp hrm_mem).1
      have hp_lm : IsPrefix p (anchors[indices.headD 0]'hlm_lt) := by
        have hpred := ((range_filter_mem_iff _ _ _).mp hlm_mem).2
        simp only [pred, hlm_lt, ↓reduceDIte] at hpred
        exact (isPrefixBool_eq_true_iff _ _).mp hpred
      have hp_rm : IsPrefix p (anchors[indices.getLastD 0]'hrm_lt) := by
        have hpred := ((range_filter_mem_iff _ _ _).mp hrm_mem).2
        simp only [pred, hrm_lt, ↓reduceDIte] at hpred
        exact (isPrefixBool_eq_true_iff _ _).mp hpred
      refine ⟨hlm_le_rm, hrm_lt, ?_, ?_, ?_⟩
      · intro i hi
        change IsPrefix p anchors[i] ↔ (indices.headD 0 ≤ i ∧ i ≤ indices.getLastD 0)
        constructor
        · intro hpi
          have himem : i ∈ indices := by
            rw [range_filter_mem_iff]
            exact ⟨hi, by simp [pred, hi, (isPrefixBool_eq_true_iff _ _).mpr hpi]⟩
          exact ⟨list_sorted_head_le_all hpw hne i himem, list_sorted_all_le_last hpw hne i himem⟩
        · rintro ⟨h1, h2⟩
          have hle1 : lexLe (anchors[indices.headD 0]'hlm_lt) (anchors[i]'hi) = true := by
            by_cases heq : indices.headD 0 = i
            · subst heq; exact lexLe_refl _
            · exact lexLe_of_lexLt (hwf.sorted _ _ hlm_lt hi (by omega))
          have hle2 : lexLe (anchors[i]'hi) (anchors[indices.getLastD 0]'hrm_lt) = true := by
            by_cases heq : i = indices.getLastD 0
            · subst heq; exact lexLe_refl _
            · exact lexLe_of_lexLt (hwf.sorted _ _ hi hrm_lt (by omega))
          exact prefix_convexity hle1 hle2 hp_lm hp_rm
      · change ((match anchors[indices.headD 0]? with | some a => a == p | none => false) = true) ↔
          anchors[indices.headD 0]'hlm_lt = p
        rw [List.getElem?_eq_getElem hlm_lt]
        simp [beq_iff_eq]
      · intro c
        have hfold := foldl_bitmap_testBit anchors p 256 (Nat.le_refl 256) c
        simp only [UInt8.toNat_lt c, decide_true, Bool.true_and] at hfold
        rw [hfold, List.any_eq_true]
        unfold buildMetaTrie
        rw [metaTrie_get_map]
        constructor
        · rintro ⟨a, ha_mem, hpref_b⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha_mem
          have hpc_mem : p ++ [c] ∈ allAnchorPrefixes anchors :=
            (mem_allAnchorPrefixes_iff anchors _).mpr ⟨j, hj, (isPrefixBool_eq_true_iff _ _).mp hpref_b⟩
          simp [hpc_mem]
        · intro hsome
          by_cases hpc_mem : p ++ [c] ∈ allAnchorPrefixes anchors
          · obtain ⟨j, hj, hpref⟩ := (mem_allAnchorPrefixes_iff anchors _).mp hpc_mem
            exact ⟨anchors[j], List.getElem_mem hj, (isPrefixBool_eq_true_iff _ _).mpr hpref⟩
          · simp [hpc_mem] at hsome
    · simp [hmem] at hu

end Wormhole

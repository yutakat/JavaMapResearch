/-
  Wormhole/Tree.lean

  Complete dynamic Wormhole ordered map model & end-to-end verification (Wu et al., EuroSys 2019):
  - `WormholeTree V`: leaf partition + compiled `MetaTrie` + `maxLeafSize`.
  - `lookup`: O(log L) `metaTrieRoute` + intra-leaf lookup.
  - `insert`: `metaTrieRoute` + intra-leaf insert + B+-style leaf split using `shortestAnchor`
    + `MetaTrie` update.
  - `delete`: `metaTrieRoute` + intra-leaf delete + sibling leaf merge when combined size ≤ `maxLeafSize`
    + `MetaTrie` update.
  - End-to-end proofs:
    * `empty_wf`, `lookup_eq_flatLookup`
    * `insert_preserves_wf`, `lookup_insert_self`, `lookup_insert_other`
    * `delete_preserves_wf`, `lookup_delete_self`, `lookup_delete_other`
-/

import Wormhole.MetaTrie

namespace Wormhole

/-- Full dynamic Wormhole index structure. -/
structure WormholeTree (V : Type) where
  maxLeafSize : Nat
  leaves : List (Leaf V)
  metaTrie : MetaTrie
  deriving Repr

/-- Well-formedness invariant of a Wormhole index. -/
structure WormholeTree.WF {V : Type} (wh : WormholeTree V) : Prop where
  maxLeafGe2 : 2 ≤ wh.maxLeafSize
  leavesWF : LeavesWF wh.leaves
  metaMatches : MetaTrieMatches (leafAnchors wh.leaves) wh.metaTrie

/-- Empty Wormhole index (single sentinel leaf anchored at `[]`). -/
def WormholeTree.empty (V : Type) (maxLeafSize : Nat := 64) : WormholeTree V :=
  let leaves : List (Leaf V) := [⟨[], []⟩]
  { maxLeafSize := maxLeafSize
    leaves := leaves
    metaTrie := buildMetaTrie (leafAnchors leaves) }

/-- Point lookup using Wormhole's O(log L) `MetaTrie` binary search + `prevSetBit` sibling jump. -/
def WormholeTree.lookup {V : Type} (wh : WormholeTree V) (k : Bytes) : Option V :=
  let idx := metaTrieRoute wh.metaTrie k
  match wh.leaves[idx]? with
  | some lf => entriesLookup lf.entries k
  | none => none

/-- Helper: replaces `leaves[idx]` with `replacement` list of leaves (`[lf]` or `[left, right]`). -/
def replaceLeafAt {V : Type} (leaves : List (Leaf V)) (idx : Nat) (rep : List (Leaf V)) :
    List (Leaf V) :=
  leaves.take idx ++ rep ++ leaves.drop (idx + 1)

/-- Splits an overflowing sorted entry list (`es.length ≥ 2`) into `(left, newAnchor, right)`
    using Wormhole's `shortestAnchor` separator! -/
def splitEntries {V : Type} (es : List (Bytes × V)) :
    List (Bytes × V) × Bytes × List (Bytes × V) :=
  let mid := es.length / 2
  let left := es.take mid
  let right := es.drop mid
  match left.getLast?, right.head? with
  | some lMax, some rMin => (left, shortestAnchor lMax.1 rMin.1, right)
  | _, _ => (left, [], right)

/-- Dynamic Wormhole insert with leaf split (`shortestAnchor`) and `MetaTrie` maintenance. -/
def WormholeTree.insert {V : Type} (wh : WormholeTree V) (k : Bytes) (v : V) : WormholeTree V :=
  let idx := metaTrieRoute wh.metaTrie k
  match wh.leaves[idx]? with
  | none => wh
  | some lf =>
    let newEntries := entriesInsert lf.entries k v
    if newEntries.length > wh.maxLeafSize then
      let (leftEs, newAnchor, rightEs) := splitEntries newEntries
      let newLeaves := replaceLeafAt wh.leaves idx [⟨lf.anchor, leftEs⟩, ⟨newAnchor, rightEs⟩]
      { wh with
        leaves := newLeaves
        metaTrie := buildMetaTrie (leafAnchors newLeaves) }
    else
      let newLeaves := replaceLeafAt wh.leaves idx [⟨lf.anchor, newEntries⟩]
      { wh with leaves := newLeaves }

/-- Dynamic Wormhole delete with sibling leaf merge and `MetaTrie` maintenance. -/
def WormholeTree.delete {V : Type} (wh : WormholeTree V) (k : Bytes) : WormholeTree V :=
  let idx := metaTrieRoute wh.metaTrie k
  match wh.leaves[idx]? with
  | none => wh
  | some lf =>
    let newEntries := entriesDelete lf.entries k
    if 0 < idx then
      match wh.leaves[idx - 1]? with
      | some prevLf =>
        if prevLf.entries.length + newEntries.length ≤ wh.maxLeafSize then
          let merged : Leaf V := ⟨prevLf.anchor, prevLf.entries ++ newEntries⟩
          let newLeaves := wh.leaves.take (idx - 1) ++ [merged] ++ wh.leaves.drop (idx + 1)
          { wh with
            leaves := newLeaves
            metaTrie := buildMetaTrie (leafAnchors newLeaves) }
        else
          let newLeaves := replaceLeafAt wh.leaves idx [⟨lf.anchor, newEntries⟩]
          { wh with leaves := newLeaves }
      | none => wh
    else
      let newLeaves := replaceLeafAt wh.leaves idx [⟨lf.anchor, newEntries⟩]
      { wh with leaves := newLeaves }

/-! ### Part 1: Empty & Lookup Soundness -/

theorem WormholeTree.empty_wf (V : Type) (maxLeafSize : Nat) (hge : 2 ≤ maxLeafSize) :
    (WormholeTree.empty V maxLeafSize).WF := by
  have hanc : AnchorsWF (leafAnchors ([⟨[], []⟩] : List (Leaf V))) := by
    refine ⟨by simp [leafAnchors], by simp [leafAnchors], ?_⟩
    intro i j hi hj hlt
    simp [leafAnchors] at hi hj
    omega
  have hlwf : LeavesWF ([⟨[], []⟩] : List (Leaf V)) := by
    refine ⟨hanc, ?_, ?_, ?_⟩
    · intro i hi; simp at hi; subst hi; trivial
    · intro i hi p hp; simp at hi; subst hi; simp at hp
    · intro i hi; simp at hi
  exact ⟨hge, hlwf, buildMetaTrie_matches hanc⟩

private theorem targetLeafIdx_lt_leaves {V : Type} {leaves : List (Leaf V)}
    (hwf : LeavesWF leaves) (k : Bytes) :
    targetLeafIdx (leafAnchors leaves) k < leaves.length := by
  have h := targetLeafIdx_lt hwf.anchorsWF k
  have hlen : (leafAnchors leaves).length = leaves.length := List.length_map _
  omega

/-- **Lookup Soundness**: Wormhole's `MetaTrie` binary-search + sibling-jump lookup
    returns the EXACT same result as flat-map lookup across all leaves! -/
theorem WormholeTree.lookup_eq_flatLookup {V : Type} {wh : WormholeTree V}
    (hwf : wh.WF) (k : Bytes) :
    wh.lookup k = flatLookup wh.leaves k := by
  unfold WormholeTree.lookup
  dsimp only
  rw [metaTrieRoute_eq_targetLeafIdx hwf.leavesWF.anchorsWF hwf.metaMatches k]
  have hidx := targetLeafIdx_lt_leaves hwf.leavesWF k
  rw [List.getElem?_eq_getElem hidx]
  exact entriesLookup_targetLeaf_eq_flatLookup hwf.leavesWF k

/-! ### Part 2: Sortedness & Split Lemmas -/

private theorem entriesSorted_getLast_gt_init {V : Type} {es : List (Bytes × V)}
    (hs : EntriesSorted es) {last : Bytes × V} (hlast : es.getLast? = some last) :
    ∀ p ∈ es, lexLe p.1 last.1 = true := by
  induction es with
  | nil => simp at hlast
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp; exact lexLe_refl _
    | cons b bs =>
      have hlast' : (b :: bs).getLast? = some last := by
        simpa [List.getLast?_cons_cons] using hlast
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · have hmem_last : last ∈ b :: bs := List.mem_of_getLast? hlast'
        exact lexLe_of_lexLt (entriesSorted_head_lt_mem hs last hmem_last)
      · exact ih hs.2 hlast' p hmem

private theorem entriesSorted_head_le_all {V : Type} {es : List (Bytes × V)}
    (hs : EntriesSorted es) {hd : Bytes × V} (hhd : es.head? = some hd) :
    ∀ p ∈ es, lexLe hd.1 p.1 = true := by
  cases es with
  | nil => simp at hhd
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact lexLe_refl _
    · exact lexLe_of_lexLt (entriesSorted_head_lt_mem hs p hmem)

private theorem entriesSorted_cross_split {V : Type} {es : List (Bytes × V)}
    (hs : EntriesSorted es) (n : Nat) :
    ∀ p ∈ es.take n, ∀ q ∈ es.drop n, lexLt p.1 q.1 = true := by
  induction es generalizing n with
  | nil => intro _ hp; simp at hp
  | cons a rest ih =>
    cases n with
    | zero => intro _ hp; simp at hp
    | succ n' =>
      intro p hp q hq
      simp only [List.take_succ_cons, List.mem_cons] at hp
      simp only [List.drop_succ_cons] at hq
      rcases hp with rfl | hp'
      · exact entriesSorted_head_lt_mem hs q (List.mem_of_mem_drop hq)
      · exact ih (entriesSorted_tail hs) n' p hp' q hq

private theorem splitEntries_spec {V : Type} {es : List (Bytes × V)}
    (hs : EntriesSorted es) (hlen : 2 ≤ es.length) :
    let (leftEs, newAnchor, rightEs) := splitEntries es
    leftEs ++ rightEs = es ∧
    EntriesSorted leftEs ∧
    EntriesSorted rightEs ∧
    (∀ p ∈ leftEs, lexLt p.1 newAnchor = true) ∧
    (∀ q ∈ rightEs, lexLe newAnchor q.1 = true) ∧
    (∃ p ∈ leftEs, lexLt p.1 newAnchor = true) ∧
    (∃ q ∈ rightEs, lexLe newAnchor q.1 = true) := by
  unfold splitEntries
  dsimp only
  have hmid_pos : 0 < es.length / 2 := by omega
  have hmid_lt : es.length / 2 < es.length := by omega
  have hl_ne : es.take (es.length / 2) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_take, List.length_nil] at this
    omega
  have hr_ne : es.drop (es.length / 2) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_drop, List.length_nil] at this
    omega
  cases hlast : (es.take (es.length / 2)).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hl_ne
  | some lMax =>
    cases hhd : (es.drop (es.length / 2)).head? with
    | none => exact absurd (List.head?_eq_none_iff.mp hhd) hr_ne
    | some rMin =>
      simp only
      have hsL : EntriesSorted (es.take (es.length / 2)) := entriesSorted_take hs _
      have hsR : EntriesSorted (es.drop (es.length / 2)) := entriesSorted_drop hs _
      have hlMax_mem : lMax ∈ es.take (es.length / 2) := List.mem_of_getLast? hlast
      have hrMin_mem : rMin ∈ es.drop (es.length / 2) := List.mem_of_head? hhd
      have hlt_lr : lexLt lMax.1 rMin.1 = true :=
        entriesSorted_cross_split hs (es.length / 2) lMax hlMax_mem rMin hrMin_mem
      have hlt_l_anc : lexLt lMax.1 (shortestAnchor lMax.1 rMin.1) = true :=
        lexLt_shortestAnchor hlt_lr
      have hle_anc_r : lexLe (shortestAnchor lMax.1 rMin.1) rMin.1 = true :=
        shortestAnchor_lexLe hlt_lr
      refine ⟨List.take_append_drop _ _, hsL, hsR, ?_, ?_, ⟨lMax, hlMax_mem, hlt_l_anc⟩,
              ⟨rMin, hrMin_mem, hle_anc_r⟩⟩
      · intro p hp
        exact lexLt_of_lexLe_of_lexLt (entriesSorted_getLast_gt_init hsL hlast p hp) hlt_l_anc
      · intro q hq
        exact lexLe_trans hle_anc_r (entriesSorted_head_le_all hsR hhd q hq)

/-! ### Part 3: Helper Lemmas for Leaf List Replacements & FlatMap Equivalence -/

private theorem replaceLeafAt_single_anchors {V : Type} (leaves : List (Leaf V))
    {idx : Nat} (hidx : idx < leaves.length) (es : List (Bytes × V)) :
    leafAnchors (replaceLeafAt leaves idx [⟨leaves[idx].anchor, es⟩]) = leafAnchors leaves := by
  have h1 := List.take_append_drop idx leaves
  have h2 : leaves.drop idx = leaves[idx] :: leaves.drop (idx + 1) := List.drop_eq_getElem_cons hidx
  rw [h2] at h1
  have hmap := congrArg (List.map (·.anchor)) h1
  unfold leafAnchors replaceLeafAt
  simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append] using hmap

private theorem replaceLeafAt_flatMap {V : Type} (leaves : List (Leaf V))
    (idx : Nat) (rep : List (Leaf V)) :
    (replaceLeafAt leaves idx rep).flatMap (·.entries) =
      (leaves.take idx).flatMap (·.entries) ++ rep.flatMap (·.entries) ++
        (leaves.drop (idx + 1)).flatMap (·.entries) := by
  unfold replaceLeafAt
  simp [List.flatMap_append]

private theorem leaves_flatMap_split {V : Type} (leaves : List (Leaf V))
    {idx : Nat} (hidx : idx < leaves.length) :
    leaves.flatMap (·.entries) =
      (leaves.take idx).flatMap (·.entries) ++ leaves[idx].entries ++
        (leaves.drop (idx + 1)).flatMap (·.entries) := by
  have h1 := List.take_append_drop idx leaves
  have h2 : leaves.drop idx = leaves[idx] :: leaves.drop (idx + 1) := List.drop_eq_getElem_cons hidx
  rw [h2] at h1
  have hfm := congrArg (List.flatMap (·.entries)) h1
  simpa only [List.flatMap_append, List.flatMap_cons, List.append_assoc] using hfm.symm

/-- Helper: updating leaf `idx`'s entries (keeping same anchor) preserves `LeavesWF`
    whenever `newEntries` is sorted and bounded in `[leaves[idx].anchor, leaves[idx+1].anchor)`. -/
private theorem leavesWF_replace_single {V : Type} {leaves : List (Leaf V)}
    (hwf : LeavesWF leaves) {idx : Nat} (hidx : idx < leaves.length)
    (newEntries : List (Bytes × V))
    (hsorted : EntriesSorted newEntries)
    (hge : ∀ p ∈ newEntries, lexLe leaves[idx].anchor p.1 = true)
    (hlt : ∀ hnext : idx + 1 < leaves.length,
      ∀ p ∈ newEntries, lexLt p.1 leaves[idx + 1].anchor = true) :
    LeavesWF (replaceLeafAt leaves idx [⟨leaves[idx].anchor, newEntries⟩]) := by
  have hanc_eq := replaceLeafAt_single_anchors leaves hidx newEntries
  have hlen : (replaceLeafAt leaves idx [⟨leaves[idx].anchor, newEntries⟩]).length = leaves.length := by
    unfold replaceLeafAt; simp; omega
  have hget : ∀ i (hi : i < leaves.length),
      (replaceLeafAt leaves idx [⟨leaves[idx].anchor, newEntries⟩])[i]'(by omega) =
        if i = idx then ⟨leaves[idx].anchor, newEntries⟩ else leaves[i] := by
    intro i hi
    unfold replaceLeafAt
    by_cases hlt_i : i < idx
    · have hne : i ≠ idx := by omega
      simp only [hne, ↓reduceIte]
      have hlen1 : (leaves.take idx).length = idx := by simp; omega
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega), List.getElem_take]
    · by_cases heq : i = idx
      · subst heq
        simp only [↓reduceIte]
        have hlen1 : (leaves.take i).length = i := by simp; omega
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        simp [hlen1]
      · have hgt : idx < i := by omega
        simp only [heq, ↓reduceIte]
        have hlen1 : (leaves.take idx ++ [Leaf.mk leaves[idx].anchor newEntries]).length = idx + 1 := by
          simp; omega
        rw [List.getElem_append_right (by omega), List.getElem_drop]
        congr 1; omega
  refine ⟨by rw [hanc_eq]; exact hwf.anchorsWF, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < leaves.length := by omega
    rw [hget i hi']
    split
    · exact hsorted
    · exact hwf.entriesSorted i hi'
  · intro i hi p hp
    have hi' : i < leaves.length := by omega
    rw [hget i hi'] at hp ⊢
    split at hp
    · next h => subst h; simp only [↓reduceIte]; exact hge p hp
    · next h => simp only [h, ↓reduceIte]; exact hwf.geAnchor i hi' p hp
  · intro i hi p hp
    have hi1 : i + 1 < leaves.length := by omega
    have hi0 : i < leaves.length := by omega
    have hnext_anc : (replaceLeafAt leaves idx [⟨leaves[idx].anchor, newEntries⟩])[i + 1].anchor =
        leaves[i + 1].anchor := by
      have := hget (i + 1) hi1
      rw [this]
      split
      · next h => subst h; rfl
      · rfl
    rw [hnext_anc]
    rw [hget i hi0] at hp
    split at hp
    · next h => subst h; exact hlt hi1 p hp
    · exact hwf.ltNextAnchor i hi1 p hp

/-- Helper: splitting leaf `idx` into `⟨leaves[idx].anchor, leftEs⟩` and `⟨newAnchor, rightEs⟩`
    preserves `LeavesWF`! -/
private theorem leavesWF_split_leaf {V : Type} {leaves : List (Leaf V)}
    (hwf : LeavesWF leaves) {idx : Nat} (hidx : idx < leaves.length)
    (leftEs rightEs : List (Bytes × V)) (newAnchor : Bytes)
    (hsL : EntriesSorted leftEs) (hsR : EntriesSorted rightEs)
    (hgeL : ∀ p ∈ leftEs, lexLe leaves[idx].anchor p.1 = true)
    (hltL : ∀ p ∈ leftEs, lexLt p.1 newAnchor = true)
    (hgeR : ∀ q ∈ rightEs, lexLe newAnchor q.1 = true)
    (hltR : ∀ hnext : idx + 1 < leaves.length,
      ∀ q ∈ rightEs, lexLt q.1 leaves[idx + 1].anchor = true)
    (hanc_gt : lexLt leaves[idx].anchor newAnchor = true)
    (hanc_lt : ∀ hnext : idx + 1 < leaves.length,
      lexLt newAnchor leaves[idx + 1].anchor = true) :
    LeavesWF (replaceLeafAt leaves idx [⟨leaves[idx].anchor, leftEs⟩, ⟨newAnchor, rightEs⟩]) := by
  have hlen : (replaceLeafAt leaves idx [⟨leaves[idx].anchor, leftEs⟩, ⟨newAnchor, rightEs⟩]).length = leaves.length + 1 := by
    unfold replaceLeafAt; simp; omega
  have hget : ∀ i (hi : i < leaves.length + 1),
      (replaceLeafAt leaves idx [⟨leaves[idx].anchor, leftEs⟩, ⟨newAnchor, rightEs⟩])[i]'(by omega) =
        if h1 : i < idx then leaves[i]'(by omega)
        else if i = idx then ⟨leaves[idx].anchor, leftEs⟩
        else if i = idx + 1 then ⟨newAnchor, rightEs⟩
        else leaves[i - 1]'(by omega) := by
    intro i hi
    unfold replaceLeafAt
    have hlt_take : (leaves.take idx).length = idx := by simp; omega
    by_cases h1 : i < idx
    · simp only [h1, ↓reduceDIte]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega), List.getElem_take]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : i = idx
      · subst h2; simp only [↓reduceIte]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        simp [hlt_take]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : i = idx + 1
        · subst h3; simp only [↓reduceIte]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
          have : idx + 1 - idx = 1 := by omega
          simp [hlt_take, this]
        · simp only [h3, ↓reduceIte]
          have hlen12 : (leaves.take idx ++ [Leaf.mk leaves[idx].anchor leftEs, Leaf.mk newAnchor rightEs]).length = idx + 2 := by
            simp; omega
          rw [List.getElem_append_right (by omega), List.getElem_drop]
          congr 1; omega
  have hanc_step : ∀ i (hi : i + 1 < leaves.length + 1),
      lexLt ((replaceLeafAt leaves idx [⟨leaves[idx].anchor, leftEs⟩, ⟨newAnchor, rightEs⟩])[i]'(by omega)).anchor
            ((replaceLeafAt leaves idx [⟨leaves[idx].anchor, leftEs⟩, ⟨newAnchor, rightEs⟩])[i + 1]'(by omega)).anchor = true := by
    intro i hi
    rw [hget i (by omega), hget (i + 1) hi]
    by_cases h1 : i + 1 < idx
    · have h1' : i < idx := by omega
      simp only [h1, h1', ↓reduceDIte]
      have hs := hwf.anchorsWF.sorted i (i + 1) (by simp [leafAnchors]; omega) (by simp [leafAnchors]; omega) (by omega)
      simpa [leafAnchors] using hs
    · by_cases h2 : i + 1 = idx
      · have h1' : i < idx := by omega
        simp only [h1', h2, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
        have hs := hwf.anchorsWF.sorted i idx (by simp [leafAnchors]; omega) (by simp [leafAnchors]; omega) (by omega)
        simpa [leafAnchors] using hs
      · by_cases h3 : i = idx
        · subst h3
          have hn1 : ¬(i < i) := by omega
          have hn2 : ¬(i + 1 < i) := by omega
          have hn3 : ¬(i + 1 = i) := by omega
          simp only [hn1, hn2, hn3, ↓reduceDIte, ↓reduceIte]
          exact hanc_gt
        · by_cases h4 : i = idx + 1
          · subst h4
            have hn1 : ¬(idx + 1 < idx) := by omega
            have hn2 : ¬(idx + 1 = idx) := by omega
            have hn3 : ¬(idx + 1 + 1 < idx) := by omega
            have hn4 : ¬(idx + 1 + 1 = idx) := by omega
            have hn5 : ¬(idx + 1 + 1 = idx + 1) := by omega
            simp only [hn1, hn2, hn3, hn4, hn5, ↓reduceDIte, ↓reduceIte]
            have heq : idx + 1 + 1 - 1 = idx + 1 := by omega
            simp only [heq]
            exact hanc_lt (by omega)
          · have hn1 : ¬(i < idx) := by omega
            have hn2 : ¬(i + 1 < idx) := by omega
            have hn3 : ¬(i + 1 = idx) := by omega
            have hn4 : ¬(i + 1 = idx + 1) := by omega
            simp only [hn1, hn2, hn3, hn4, h3, h4, ↓reduceDIte, ↓reduceIte]
            have hs := hwf.anchorsWF.sorted (i - 1) (i + 1 - 1)
              (by simp [leafAnchors]; omega) (by simp [leafAnchors]; omega) (by omega)
            simpa [leafAnchors] using hs
  have hanc_sorted : AnchorsSorted (leafAnchors (replaceLeafAt leaves idx [⟨leaves[idx].anchor, leftEs⟩, ⟨newAnchor, rightEs⟩])) := by
    intro i j hi hj hlt
    simp only [leafAnchors, List.length_map] at hi hj
    simp only [leafAnchors, List.getElem_map]
    suffices h : ∀ d, ∀ a, ∀ (_ : a + d + 1 < leaves.length + 1),
        lexLt ((replaceLeafAt leaves idx [⟨leaves[idx].anchor, leftEs⟩, ⟨newAnchor, rightEs⟩])[a]'(by omega)).anchor
              ((replaceLeafAt leaves idx [⟨leaves[idx].anchor, leftEs⟩, ⟨newAnchor, rightEs⟩])[a + d + 1]'(by omega)).anchor = true by
      have := h (j - i - 1) i (by omega)
      have heq : i + (j - i - 1) + 1 = j := by omega
      simpa only [heq] using this
    intro d
    induction d with
    | zero => intro a ha; exact hanc_step a (by omega)
    | succ d' ih =>
      intro a ha
      exact lexLt_trans (ih a (by omega)) (hanc_step (a + d' + 1) (by omega))
  have hancWF : AnchorsWF (leafAnchors (replaceLeafAt leaves idx [⟨leaves[idx].anchor, leftEs⟩, ⟨newAnchor, rightEs⟩])) := by
    refine ⟨by simp [leafAnchors]; omega, ?_, hanc_sorted⟩
    simp only [leafAnchors, List.getElem_map]
    rw [hget 0 (by omega)]
    have h0 := hwf.anchorsWF.head_nil
    simp only [leafAnchors, List.getElem_map] at h0
    by_cases h0lt : 0 < idx
    · simp only [h0lt, ↓reduceDIte]; exact h0
    · have h0eq : 0 = idx := by omega
      simp only [h0eq, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
      simpa [← h0eq] using h0
  refine ⟨hancWF, ?_, ?_, ?_⟩
  · intro i hi
    rw [hget i (by omega)]
    split
    · exact hwf.entriesSorted i (by omega)
    · split
      · exact hsL
      · split
        · exact hsR
        · exact hwf.entriesSorted (i - 1) (by omega)
  · intro i hi p hp
    rw [hget i (by omega)] at hp ⊢
    split at hp
    · next h => simp only [h, ↓reduceDIte]; exact hwf.geAnchor i (by omega) p hp
    · next h =>
      simp only [h, ↓reduceDIte]
      split at hp
      · next h2 => simp only [h2, ↓reduceIte]; exact hgeL p hp
      · next h2 =>
        simp only [h2, ↓reduceIte]
        split at hp
        · next h3 => simp only [h3, ↓reduceIte]; exact hgeR p hp
        · next h3 => simp only [h3, ↓reduceIte]; exact hwf.geAnchor (i - 1) (by omega) p hp
  · intro i hi p hp
    rw [hget i (by omega)] at hp
    rw [hget (i + 1) (by omega)]
    by_cases h1 : i + 1 < idx
    · have h1' : i < idx := by omega
      simp only [h1', ↓reduceDIte] at hp
      simp only [h1, ↓reduceDIte]
      exact hwf.ltNextAnchor i (by omega) p hp
    · by_cases h2 : i + 1 = idx
      · have h1' : i < idx := by omega
        simp only [h1', ↓reduceDIte] at hp
        simp only [h2, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
        have := hwf.ltNextAnchor i (by omega) p hp
        simpa [h2] using this
      · by_cases h3 : i = idx
        · subst h3
          have hn1 : ¬(i < i) := by omega
          have hn2 : ¬(i + 1 < i) := by omega
          have hn3 : ¬(i + 1 = i) := by omega
          simp only [hn1, ↓reduceDIte, ↓reduceIte] at hp
          simp only [hn2, hn3, ↓reduceDIte, ↓reduceIte]
          exact hltL p hp
        · by_cases h4 : i = idx + 1
          · subst h4
            have hn1 : ¬(idx + 1 < idx) := by omega
            have hn2 : ¬(idx + 1 = idx) := by omega
            have hn3 : ¬(idx + 1 + 1 < idx) := by omega
            have hn4 : ¬(idx + 1 + 1 = idx) := by omega
            have hn5 : ¬(idx + 1 + 1 = idx + 1) := by omega
            simp only [hn1, hn2, ↓reduceDIte, ↓reduceIte] at hp
            simp only [hn3, hn4, hn5, ↓reduceDIte, ↓reduceIte]
            have heq : idx + 1 + 1 - 1 = idx + 1 := by omega
            simp only [heq]
            exact hltR (by omega) p hp
          · have hn1 : ¬(i < idx) := by omega
            have hn2 : ¬(i + 1 < idx) := by omega
            have hn3 : ¬(i + 1 = idx) := by omega
            have hn4 : ¬(i + 1 = idx + 1) := by omega
            simp only [hn1, h3, h4, ↓reduceDIte, ↓reduceIte] at hp
            simp only [hn2, hn3, hn4, ↓reduceDIte, ↓reduceIte]
            have heq : i + 1 - 1 = (i - 1) + 1 := by omega
            simp only [heq]
            exact hwf.ltNextAnchor (i - 1) (by omega) p hp

/-! ### Part 4: Insert Correctness (WF Preservation + Lookup Self / Other) -/

theorem WormholeTree.insert_preserves_wf {V : Type} {wh : WormholeTree V}
    (hwf : wh.WF) (k : Bytes) (v : V) :
    (wh.insert k v).WF := by
  unfold WormholeTree.insert
  dsimp only
  rw [metaTrieRoute_eq_targetLeafIdx hwf.leavesWF.anchorsWF hwf.metaMatches k]
  obtain ⟨htlt, htle, htnext⟩ := targetLeafIdx_spec hwf.leavesWF.anchorsWF k
  generalize hidx_eq : targetLeafIdx (leafAnchors wh.leaves) k = idx at htlt htle htnext ⊢
  have hidx : idx < wh.leaves.length := by
    simpa [leafAnchors] using htlt
  rw [List.getElem?_eq_getElem hidx]
  simp only
  have hsorted_new : EntriesSorted (entriesInsert wh.leaves[idx].entries k v) :=
    entriesInsert_sorted (hwf.leavesWF.entriesSorted idx hidx) k v
  have hge_new : ∀ p ∈ entriesInsert wh.leaves[idx].entries k v,
      lexLe wh.leaves[idx].anchor p.1 = true := by
    intro p hp
    rcases mem_entriesInsert hp with rfl | hmem
    · simpa [leafAnchors] using htle
    · exact hwf.leavesWF.geAnchor idx hidx p hmem
  have hlt_new : ∀ hnext : idx + 1 < wh.leaves.length,
      ∀ p ∈ entriesInsert wh.leaves[idx].entries k v,
        lexLt p.1 wh.leaves[idx + 1].anchor = true := by
    intro hnext p hp
    rcases mem_entriesInsert hp with rfl | hmem
    · have hn := htnext (by simp [leafAnchors]; exact hnext)
      simpa [leafAnchors] using hn
    · exact hwf.leavesWF.ltNextAnchor idx hnext p hmem
  by_cases hsplit : (entriesInsert wh.leaves[idx].entries k v).length > wh.maxLeafSize
  · simp only [hsplit, ↓reduceIte]
    have hlen2 : 2 ≤ (entriesInsert wh.leaves[idx].entries k v).length := by
      have := hwf.maxLeafGe2; omega
    have hsp := splitEntries_spec hsorted_new hlen2
    rcases hse : splitEntries (entriesInsert wh.leaves[idx].entries k v) with ⟨leftEs, newAnchor, rightEs⟩
    rw [hse] at hsp
    obtain ⟨happ, hsL, hsR, hltL, hgeR, ⟨lMax, hlMax_mem, hlMax_lt⟩, ⟨rMin, hrMin_mem, hrMin_ge⟩⟩ := hsp
    have hmemL : ∀ p ∈ leftEs, p ∈ entriesInsert wh.leaves[idx].entries k v := fun p hp => by
      rw [← happ]; exact List.mem_append_left _ hp
    have hmemR : ∀ q ∈ rightEs, q ∈ entriesInsert wh.leaves[idx].entries k v := fun q hq => by
      rw [← happ]; exact List.mem_append_right _ hq
    have hanc_gt : lexLt wh.leaves[idx].anchor newAnchor = true :=
      lexLt_of_lexLe_of_lexLt (hge_new lMax (hmemL lMax hlMax_mem)) hlMax_lt
    have hanc_lt : ∀ hnext : idx + 1 < wh.leaves.length,
        lexLt newAnchor wh.leaves[idx + 1].anchor = true := fun hnext =>
      lexLt_of_lexLe_of_lexLt hrMin_ge (hlt_new hnext rMin (hmemR rMin hrMin_mem))
    have hlwf_new := leavesWF_split_leaf hwf.leavesWF hidx leftEs rightEs newAnchor
      hsL hsR (fun p hp => hge_new p (hmemL p hp)) hltL hgeR
      (fun hnext q hq => hlt_new hnext q (hmemR q hq)) hanc_gt hanc_lt
    exact ⟨hwf.maxLeafGe2, hlwf_new, buildMetaTrie_matches hlwf_new.anchorsWF⟩
  · simp only [hsplit, ↓reduceIte]
    have hlwf_new := leavesWF_replace_single hwf.leavesWF hidx
      (entriesInsert wh.leaves[idx].entries k v) hsorted_new hge_new hlt_new
    have hanc_eq := replaceLeafAt_single_anchors wh.leaves hidx (entriesInsert wh.leaves[idx].entries k v)
    refine ⟨hwf.maxLeafGe2, hlwf_new, ?_⟩
    rw [hanc_eq]
    exact hwf.metaMatches

/-- Helper: flatMap entries after `insert` have exact same `entriesLookup` as replacing leaf `idx`'s entries. -/
private theorem insert_flatMap_eq {V : Type} {wh : WormholeTree V}
    (hwf : wh.WF) (k : Bytes) (v : V) :
    (wh.insert k v).leaves.flatMap (·.entries) =
      (wh.leaves.take (targetLeafIdx (leafAnchors wh.leaves) k)).flatMap (·.entries) ++
      entriesInsert (wh.leaves[targetLeafIdx (leafAnchors wh.leaves) k]'(targetLeafIdx_lt_leaves hwf.leavesWF k)).entries k v ++
      (wh.leaves.drop (targetLeafIdx (leafAnchors wh.leaves) k + 1)).flatMap (·.entries) := by
  have hidx := targetLeafIdx_lt_leaves hwf.leavesWF k
  unfold WormholeTree.insert
  dsimp only
  rw [metaTrieRoute_eq_targetLeafIdx hwf.leavesWF.anchorsWF hwf.metaMatches k]
  rw [List.getElem?_eq_getElem hidx]
  simp only
  by_cases hsplit : (entriesInsert (wh.leaves[targetLeafIdx (leafAnchors wh.leaves) k]'hidx).entries k v).length > wh.maxLeafSize
  · simp only [hsplit, ↓reduceIte]
    have hlen2 : 2 ≤ (entriesInsert (wh.leaves[targetLeafIdx (leafAnchors wh.leaves) k]'hidx).entries k v).length := by
      have := hwf.maxLeafGe2; omega
    have hsp := splitEntries_spec (entriesInsert_sorted (hwf.leavesWF.entriesSorted _ hidx) k v) hlen2
    rcases hse : splitEntries (entriesInsert (wh.leaves[targetLeafIdx (leafAnchors wh.leaves) k]'hidx).entries k v) with ⟨leftEs, newAnchor, rightEs⟩
    rw [hse] at hsp
    simp only
    rw [replaceLeafAt_flatMap]
    simp [hsp.1]
  · simp only [hsplit, ↓reduceIte]
    rw [replaceLeafAt_flatMap]
    simp

/-- **Insert-Self Correctness**: `(wh.insert k v).lookup k = some v`! -/
theorem WormholeTree.lookup_insert_self {V : Type} {wh : WormholeTree V}
    (hwf : wh.WF) (k : Bytes) (v : V) :
    (wh.insert k v).lookup k = some v := by
  rw [WormholeTree.lookup_eq_flatLookup (WormholeTree.insert_preserves_wf hwf k v) k]
  unfold flatLookup
  rw [insert_flatMap_eq hwf k v]
  have hidx := targetLeafIdx_lt_leaves hwf.leavesWF k
  rw [entriesLookup_append, entriesLookup_append]
  have hleft : entriesLookup ((wh.leaves.take (targetLeafIdx (leafAnchors wh.leaves) k)).flatMap (·.entries)) k = none := by
    apply entriesLookup_none_of_all_ne
    intro p hp
    rw [List.mem_flatMap] at hp
    obtain ⟨lf, hlf_mem, hp_lf⟩ := hp
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hlf_mem
    have hj_idx : j < targetLeafIdx (leafAnchors wh.leaves) k := by
      have : (wh.leaves.take (targetLeafIdx (leafAnchors wh.leaves) k)).length =
          min (targetLeafIdx (leafAnchors wh.leaves) k) wh.leaves.length := List.length_take
      omega
    have hget : (wh.leaves.take (targetLeafIdx (leafAnchors wh.leaves) k))[j] = wh.leaves[j]'(by omega) :=
      List.getElem_take
    rw [hget] at hj_eq; rw [← hj_eq] at hp_lf
    exact leaf_entries_ne_of_idx_ne hwf.leavesWF k (by omega) (by omega) p hp_lf
  rw [hleft, entriesLookup_insert_self (hwf.leavesWF.entriesSorted _ hidx) k v]

/-- **Insert-Other Correctness**: `k' ≠ k → (wh.insert k v).lookup k' = wh.lookup k'`! -/
theorem WormholeTree.lookup_insert_other {V : Type} {wh : WormholeTree V}
    (hwf : wh.WF) (k k' : Bytes) (v : V) (hne : k' ≠ k) :
    (wh.insert k v).lookup k' = wh.lookup k' := by
  rw [WormholeTree.lookup_eq_flatLookup (WormholeTree.insert_preserves_wf hwf k v) k',
      WormholeTree.lookup_eq_flatLookup hwf k']
  unfold flatLookup
  have hidx := targetLeafIdx_lt_leaves hwf.leavesWF k
  rw [insert_flatMap_eq hwf k v, leaves_flatMap_split wh.leaves hidx]
  rw [entriesLookup_append, entriesLookup_append, entriesLookup_append, entriesLookup_append]
  rw [entriesLookup_insert_other (hwf.leavesWF.entriesSorted _ hidx) k k' v hne]

/-! ### Part 5: Delete + Sibling Merge Correctness (WF Preservation + Lookup Self / Other) -/

/-- Helper: merging leaf `idx > 0` (with updated `newEntries`) into `leaves[idx - 1]` preserves `LeavesWF`. -/
private theorem leavesWF_merge_prev {V : Type} {leaves : List (Leaf V)}
    (hwf : LeavesWF leaves) {idx : Nat} (hpos : 0 < idx) (hidx : idx < leaves.length)
    (newEntries : List (Bytes × V))
    (hsorted : EntriesSorted newEntries)
    (hge : ∀ p ∈ newEntries, lexLe leaves[idx].anchor p.1 = true)
    (hlt : ∀ hnext : idx + 1 < leaves.length,
      ∀ p ∈ newEntries, lexLt p.1 leaves[idx + 1].anchor = true) :
    let prevLf := leaves[idx - 1]'(by omega)
    let merged : Leaf V := ⟨prevLf.anchor, prevLf.entries ++ newEntries⟩
    LeavesWF (leaves.take (idx - 1) ++ [merged] ++ leaves.drop (idx + 1)) := by
  intro prevLf merged
  have hlen : (leaves.take (idx - 1) ++ [merged] ++ leaves.drop (idx + 1)).length = leaves.length - 1 := by
    simp; omega
  have hget : ∀ i (hi : i < leaves.length - 1),
      (leaves.take (idx - 1) ++ [merged] ++ leaves.drop (idx + 1))[i]'(by omega) =
        if i < idx - 1 then leaves[i]'(by omega)
        else if i = idx - 1 then merged
        else leaves[i + 1]'(by omega) := by
    intro i hi
    have hlt_take : (leaves.take (idx - 1)).length = idx - 1 := by simp; omega
    by_cases h1 : i < idx - 1
    · simp only [h1, ↓reduceIte]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega), List.getElem_take]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i = idx - 1
      · subst h2; simp only [↓reduceIte]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        simp [hlt_take]
      · simp only [h2, ↓reduceIte]
        have hlen12 : (leaves.take (idx - 1) ++ [merged]).length = idx := by simp; omega
        rw [List.getElem_append_right (by omega), List.getElem_drop]
        congr 1; omega
  have hget_anc : ∀ i (hi : i < leaves.length - 1),
      ((leaves.take (idx - 1) ++ [merged] ++ leaves.drop (idx + 1))[i]'(by omega)).anchor =
        if i ≤ idx - 1 then (leaves[i]'(by omega)).anchor else (leaves[i + 1]'(by omega)).anchor := by
    intro i hi
    rw [hget i hi]
    by_cases h1 : i < idx - 1
    · simp [h1, show i ≤ idx - 1 by omega]
    · by_cases h2 : i = idx - 1
      · subst h2; simp [merged, prevLf]
      · simp [h1, h2, show ¬(i ≤ idx - 1) by omega]
  have hancWF : AnchorsWF (leafAnchors (leaves.take (idx - 1) ++ [merged] ++ leaves.drop (idx + 1))) := by
    refine ⟨by simp [leafAnchors]; omega, ?_, ?_⟩
    · simp only [leafAnchors, List.getElem_map]
      rw [hget_anc 0 (by omega)]
      simp only [Nat.zero_le, ↓reduceIte]
      simpa [leafAnchors] using hwf.anchorsWF.head_nil
    · intro i j hi hj hlt_ij
      simp only [leafAnchors, List.length_map] at hi hj
      simp only [leafAnchors, List.getElem_map]
      rw [hget_anc i (by omega), hget_anc j (by omega)]
      split <;> split
      · have hs := hwf.anchorsWF.sorted i j (by simp [leafAnchors]; omega) (by simp [leafAnchors]; omega) hlt_ij
        simpa [leafAnchors] using hs
      · have hs := hwf.anchorsWF.sorted i (j + 1) (by simp [leafAnchors]; omega) (by simp [leafAnchors]; omega) (by omega)
        simpa [leafAnchors] using hs
      · omega
      · have hs := hwf.anchorsWF.sorted (i + 1) (j + 1) (by simp [leafAnchors]; omega) (by simp [leafAnchors]; omega) (by omega)
        simpa [leafAnchors] using hs
  have hmerged_sorted : EntriesSorted merged.entries := by
    apply entriesSorted_append (hwf.entriesSorted (idx - 1) (by omega)) hsorted
    intro p hp q hq
    have hlt_p : lexLt p.1 leaves[idx].anchor = true := by
      have := hwf.ltNextAnchor (idx - 1) (by omega) p hp
      have heq : idx - 1 + 1 = idx := by omega
      simpa only [heq] using this
    exact lexLt_of_lexLt_of_lexLe hlt_p (hge q hq)
  have hanc_prev_lt : lexLt prevLf.anchor leaves[idx].anchor = true := by
    have hs := hwf.anchorsWF.sorted (idx - 1) idx (by simp [leafAnchors]; omega) (by simp [leafAnchors]; omega) (by omega)
    simpa [leafAnchors, prevLf] using hs
  refine ⟨hancWF, ?_, ?_, ?_⟩
  · intro i hi
    rw [hget i (by omega)]
    split
    · exact hwf.entriesSorted i (by omega)
    · split
      · exact hmerged_sorted
      · exact hwf.entriesSorted (i + 1) (by omega)
  · intro i hi p hp
    rw [hget i (by omega)] at hp ⊢
    split at hp
    · next h => simp only [h, ↓reduceIte]; exact hwf.geAnchor i (by omega) p hp
    · next h =>
      simp only [h, ↓reduceIte]
      split at hp
      · next h2 =>
        simp only [h2, ↓reduceIte]
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hwf.geAnchor (idx - 1) (by omega) p hp1
        · exact lexLe_of_lexLt (lexLt_of_lexLt_of_lexLe hanc_prev_lt (hge p hp2))
      · next h2 =>
        simp only [h2, ↓reduceIte]; exact hwf.geAnchor (i + 1) (by omega) p hp
  · intro i hi p hp
    rw [hget i (by omega)] at hp
    rw [hget_anc (i + 1) (by omega)]
    by_cases h1 : i < idx - 1
    · simp only [h1, ↓reduceIte] at hp
      have hle : i + 1 ≤ idx - 1 := by omega
      simp only [hle, ↓reduceIte]
      exact hwf.ltNextAnchor i (by omega) p hp
    · by_cases h2 : i = idx - 1
      · subst h2
        have hn1 : ¬(idx - 1 < idx - 1) := by omega
        have hn2 : ¬(idx - 1 + 1 ≤ idx - 1) := by omega
        simp only [hn1, ↓reduceIte] at hp
        simp only [hn2, ↓reduceIte]
        have heq : idx - 1 + 1 + 1 = idx + 1 := by omega
        simp only [heq]
        rcases List.mem_append.mp hp with hp1 | hp2
        · have hlt1 : lexLt p.1 leaves[idx].anchor = true := by
            have := hwf.ltNextAnchor (idx - 1) (by omega) p hp1
            have heq' : idx - 1 + 1 = idx := by omega
            simpa only [heq'] using this
          have hlt2 : lexLt leaves[idx].anchor (leaves[idx + 1]'(by omega)).anchor = true := by
            have hs := hwf.anchorsWF.sorted idx (idx + 1) (by simp [leafAnchors]; omega) (by simp [leafAnchors]; omega) (by omega)
            simpa [leafAnchors] using hs
          exact lexLt_trans hlt1 hlt2
        · exact hlt (by omega) p hp2
      · have hn2 : ¬(i + 1 ≤ idx - 1) := by omega
        simp only [h1, h2, ↓reduceIte] at hp
        simp only [hn2, ↓reduceIte]
        exact hwf.ltNextAnchor (i + 1) (by omega) p hp

theorem WormholeTree.delete_preserves_wf {V : Type} {wh : WormholeTree V}
    (hwf : wh.WF) (k : Bytes) :
    (wh.delete k).WF := by
  unfold WormholeTree.delete
  dsimp only
  rw [metaTrieRoute_eq_targetLeafIdx hwf.leavesWF.anchorsWF hwf.metaMatches k]
  generalize hidx_eq : targetLeafIdx (leafAnchors wh.leaves) k = idx
  have hidx : idx < wh.leaves.length := by
    have h := targetLeafIdx_lt_leaves hwf.leavesWF k
    rwa [hidx_eq] at h
  rw [List.getElem?_eq_getElem hidx]
  simp only
  have hsorted_new : EntriesSorted (entriesDelete wh.leaves[idx].entries k) :=
    entriesDelete_sorted (hwf.leavesWF.entriesSorted idx hidx) k
  have hge_new : ∀ p ∈ entriesDelete wh.leaves[idx].entries k,
      lexLe wh.leaves[idx].anchor p.1 = true := fun p hp =>
    hwf.leavesWF.geAnchor idx hidx p (mem_entriesDelete (hwf.leavesWF.entriesSorted idx hidx) hp).1
  have hlt_new : ∀ hnext : idx + 1 < wh.leaves.length,
      ∀ p ∈ entriesDelete wh.leaves[idx].entries k,
        lexLt p.1 wh.leaves[idx + 1].anchor = true := fun hnext p hp =>
    hwf.leavesWF.ltNextAnchor idx hnext p (mem_entriesDelete (hwf.leavesWF.entriesSorted idx hidx) hp).1
  by_cases hpos : 0 < idx
  · simp only [hpos, ↓reduceIte]
    have hprev_lt : idx - 1 < wh.leaves.length := by omega
    rw [List.getElem?_eq_getElem hprev_lt]
    simp only
    by_cases hmerge : wh.leaves[idx - 1].entries.length + (entriesDelete wh.leaves[idx].entries k).length ≤ wh.maxLeafSize
    · simp only [hmerge, ↓reduceIte]
      have hlwf_new := leavesWF_merge_prev hwf.leavesWF hpos hidx
        (entriesDelete wh.leaves[idx].entries k) hsorted_new hge_new hlt_new
      exact ⟨hwf.maxLeafGe2, hlwf_new, buildMetaTrie_matches hlwf_new.anchorsWF⟩
    · simp only [hmerge, ↓reduceIte]
      have hlwf_new := leavesWF_replace_single hwf.leavesWF hidx
        (entriesDelete wh.leaves[idx].entries k) hsorted_new hge_new hlt_new
      have hanc_eq := replaceLeafAt_single_anchors wh.leaves hidx (entriesDelete wh.leaves[idx].entries k)
      refine ⟨hwf.maxLeafGe2, hlwf_new, ?_⟩
      rw [hanc_eq]; exact hwf.metaMatches
  · simp only [hpos, ↓reduceIte]
    have hlwf_new := leavesWF_replace_single hwf.leavesWF hidx
      (entriesDelete wh.leaves[idx].entries k) hsorted_new hge_new hlt_new
    have hanc_eq := replaceLeafAt_single_anchors wh.leaves hidx (entriesDelete wh.leaves[idx].entries k)
    refine ⟨hwf.maxLeafGe2, hlwf_new, ?_⟩
    rw [hanc_eq]; exact hwf.metaMatches

private theorem delete_flatMap_eq {V : Type} {wh : WormholeTree V}
    (hwf : wh.WF) (k : Bytes) :
    (wh.delete k).leaves.flatMap (·.entries) =
      (wh.leaves.take (targetLeafIdx (leafAnchors wh.leaves) k)).flatMap (·.entries) ++
      entriesDelete (wh.leaves[targetLeafIdx (leafAnchors wh.leaves) k]'(targetLeafIdx_lt_leaves hwf.leavesWF k)).entries k ++
      (wh.leaves.drop (targetLeafIdx (leafAnchors wh.leaves) k + 1)).flatMap (·.entries) := by
  have hidx := targetLeafIdx_lt_leaves hwf.leavesWF k
  unfold WormholeTree.delete
  dsimp only
  rw [metaTrieRoute_eq_targetLeafIdx hwf.leavesWF.anchorsWF hwf.metaMatches k]
  rw [List.getElem?_eq_getElem hidx]
  simp only
  by_cases hpos : 0 < targetLeafIdx (leafAnchors wh.leaves) k
  · simp only [hpos, ↓reduceIte]
    have hprev_lt : targetLeafIdx (leafAnchors wh.leaves) k - 1 < wh.leaves.length := by omega
    rw [List.getElem?_eq_getElem hprev_lt]
    simp only
    by_cases hmerge : (wh.leaves[targetLeafIdx (leafAnchors wh.leaves) k - 1]'hprev_lt).entries.length +
        (entriesDelete (wh.leaves[targetLeafIdx (leafAnchors wh.leaves) k]'hidx).entries k).length ≤ wh.maxLeafSize
    · simp only [hmerge, ↓reduceIte]
      have h1 : targetLeafIdx (leafAnchors wh.leaves) k = (targetLeafIdx (leafAnchors wh.leaves) k - 1) + 1 := by omega
      have htake_eq : wh.leaves.take (targetLeafIdx (leafAnchors wh.leaves) k - 1 + 1) =
          wh.leaves.take (targetLeafIdx (leafAnchors wh.leaves) k - 1) ++ [wh.leaves[targetLeafIdx (leafAnchors wh.leaves) k - 1]'hprev_lt] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hprev_lt]
        simp
      have htake_split : wh.leaves.take (targetLeafIdx (leafAnchors wh.leaves) k) =
          wh.leaves.take (targetLeafIdx (leafAnchors wh.leaves) k - 1) ++ [wh.leaves[targetLeafIdx (leafAnchors wh.leaves) k - 1]'hprev_lt] := by
        conv => lhs; rw [h1]
        exact htake_eq
      rw [htake_split]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    · simp only [hmerge, ↓reduceIte]
      rw [replaceLeafAt_flatMap]; simp
  · simp only [hpos, ↓reduceIte]
    rw [replaceLeafAt_flatMap]; simp

/-- **Delete-Self Correctness**: `(wh.delete k).lookup k = none`! -/
theorem WormholeTree.lookup_delete_self {V : Type} {wh : WormholeTree V}
    (hwf : wh.WF) (k : Bytes) :
    (wh.delete k).lookup k = none := by
  rw [WormholeTree.lookup_eq_flatLookup (WormholeTree.delete_preserves_wf hwf k) k]
  unfold flatLookup
  have hidx := targetLeafIdx_lt_leaves hwf.leavesWF k
  rw [delete_flatMap_eq hwf k, entriesLookup_append, entriesLookup_append]
  have hleft : entriesLookup ((wh.leaves.take (targetLeafIdx (leafAnchors wh.leaves) k)).flatMap (·.entries)) k = none := by
    apply entriesLookup_none_of_all_ne
    intro p hp
    rw [List.mem_flatMap] at hp
    obtain ⟨lf, hlf_mem, hp_lf⟩ := hp
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hlf_mem
    have hj_idx : j < targetLeafIdx (leafAnchors wh.leaves) k := by
      have : (wh.leaves.take (targetLeafIdx (leafAnchors wh.leaves) k)).length =
          min (targetLeafIdx (leafAnchors wh.leaves) k) wh.leaves.length := List.length_take
      omega
    have hget : (wh.leaves.take (targetLeafIdx (leafAnchors wh.leaves) k))[j] = wh.leaves[j]'(by omega) :=
      List.getElem_take
    rw [hget] at hj_eq; rw [← hj_eq] at hp_lf
    exact leaf_entries_ne_of_idx_ne hwf.leavesWF k (by omega) (by omega) p hp_lf
  have hright : entriesLookup ((wh.leaves.drop (targetLeafIdx (leafAnchors wh.leaves) k + 1)).flatMap (·.entries)) k = none := by
    apply entriesLookup_none_of_all_ne
    intro p hp
    rw [List.mem_flatMap] at hp
    obtain ⟨lf, hlf_mem, hp_lf⟩ := hp
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hlf_mem
    have hget : (wh.leaves.drop (targetLeafIdx (leafAnchors wh.leaves) k + 1))[j] =
        wh.leaves[targetLeafIdx (leafAnchors wh.leaves) k + 1 + j]'(by
          have : (wh.leaves.drop (targetLeafIdx (leafAnchors wh.leaves) k + 1)).length =
              wh.leaves.length - (targetLeafIdx (leafAnchors wh.leaves) k + 1) := List.length_drop
          omega) := List.getElem_drop
    rw [hget] at hj_eq; rw [← hj_eq] at hp_lf
    exact leaf_entries_ne_of_idx_ne hwf.leavesWF k (by
      have : (wh.leaves.drop (targetLeafIdx (leafAnchors wh.leaves) k + 1)).length =
          wh.leaves.length - (targetLeafIdx (leafAnchors wh.leaves) k + 1) := List.length_drop
      omega) (by omega) p hp_lf
  rw [hleft, hright, entriesLookup_delete_self (hwf.leavesWF.entriesSorted _ hidx) k]

/-- **Delete-Other Correctness**: `k' ≠ k → (wh.delete k).lookup k' = wh.lookup k'`! -/
theorem WormholeTree.lookup_delete_other {V : Type} {wh : WormholeTree V}
    (hwf : wh.WF) (k k' : Bytes) (hne : k' ≠ k) :
    (wh.delete k).lookup k' = wh.lookup k' := by
  rw [WormholeTree.lookup_eq_flatLookup (WormholeTree.delete_preserves_wf hwf k) k',
      WormholeTree.lookup_eq_flatLookup hwf k']
  unfold flatLookup
  have hidx := targetLeafIdx_lt_leaves hwf.leavesWF k
  rw [delete_flatMap_eq hwf k, leaves_flatMap_split wh.leaves hidx]
  rw [entriesLookup_append, entriesLookup_append, entriesLookup_append, entriesLookup_append]
  rw [entriesLookup_delete_other (hwf.leavesWF.entriesSorted _ hidx) k k' hne]

end Wormhole

/-
  OpenAddr/Elastic.lean

  Machine-checked formalization of **Elastic Hashing** (Section 2 of Farach-Colton, Krapivin,
  Kuszmaul, arXiv:2501.02305, "Optimal Bounds for Open Addressing Without Reordering"):

  - Geometrically halving disjoint subarrays `A_0, A_1, ..., A_{m-1}` (`LevelLayout`)
  - Exact Section 2 non-greedy 3-case batch insertion rule with load-dependent probe budget
    `f(ε₁) = c · min(⌈log₂(ε₁⁻¹)⌉², ⌈log₂(δ⁻¹)⌉)` and thresholds `ε₁ > δ/2`, `ε₂ > 1/4`
  - Per-level probe horizon `maxProbe[lvl]` enabling O(1) amortized lookup without stopping
    prematurely at skipped empty slots or tombstones
  - Machine-checked proofs of:
    1. `elastic_empty_wf`: empty table is well-formed
    2. `elastic_lookup_eq_flatLookup`: bounded-horizon lookup equals ground-truth `flatLookup`
    3. `elastic_insert_noReordering`: **No-Reordering Theorem** (existing keys never move!)
    4. `elastic_insert_preserves_wf`, `elastic_lookup_insert_self`, `elastic_lookup_insert_other`
    5. `elastic_delete_preserves_wf`, `elastic_delete_noReordering`,
       `elastic_lookup_delete_self`, `elastic_lookup_delete_other`
-/

import OpenAddr.Table
import OpenAddr.Phi

namespace OpenAddr

/-- Integer ceiling of `log₂(n)` for `n ≥ 1` (0 for `n ≤ 1`). -/
def log2Ceil (n : Nat) : Nat :=
  if n ≤ 1 then 0 else 1 + log2Ceil ((n + 1) / 2)
termination_by n

/-- Section 2 load-dependent probe budget:
    `f(ε₁) = c * min(⌈log₂(size / max 1 free)⌉², ⌈log₂(δ⁻¹)⌉)` (clamped to `≥ 1`). -/
def elasticProbeBudget (c deltaInv size free : Nat) : Nat :=
  let invEps := if free == 0 then deltaInv else (size + free - 1) / free
  let lgEps := log2Ceil invEps
  let lgDelta := log2Ceil deltaInv
  max 1 (c * min (lgEps * lgEps) lgDelta)

/-- Geometrically halving subarray layout for capacity `cap` (paper Section 2: `|A_{i+1}| ≈ |A_i| / 2`). -/
def makeElasticSizes (cap : Nat) : List Nat :=
  if cap ≤ 4 then
    if cap == 0 then [] else [cap]
  else
    let half := cap / 2
    half :: makeElasticSizes (cap - half)
termination_by cap

/-- Full Elastic Hash Table state. -/
structure ElasticTable (K V : Type) where
  layout : LevelLayout
  probe : Nat → K → Nat → Nat
  slots : Table K V
  maxProbe : List Nat
  used : List Nat
  batchIdx : Nat
  deltaInv : Nat
  probeConst : Nat

/-- Well-formedness invariant of an Elastic Hash Table. -/
structure ElasticWF {K V : Type} (t : ElasticTable K V) : Prop where
  sizes_pos : ∀ lvl (hl : lvl < t.layout.sizes.length), 0 < t.layout.sizes[lvl]
  slots_len : t.slots.length = t.layout.totalCap
  maxProbe_len : t.maxProbe.length = t.layout.sizes.length
  used_len : t.used.length = t.layout.sizes.length
  probe_bounds : ∀ lvl (hl : lvl < t.layout.sizes.length) (k : K) (p : Nat),
    t.probe lvl k p < t.layout.sizes[lvl]
  noDup : NoDupKeys t.slots
  /-- Every occupied key in `slots` is reachable within its level's `maxProbe` horizon! -/
  reachable : ∀ idx (hi : idx < t.slots.length) k v,
    t.slots[idx] = .occupied k v →
    ∃ (lvl : Nat) (hl : lvl < t.layout.sizes.length) (p : Nat),
      p < t.maxProbe[lvl]'(by rw [maxProbe_len]; exact hl) ∧
      idx = t.layout.offset lvl + t.probe lvl k p

/-- Constructs an empty Elastic Hash Table with the given layout and probe family. -/
def ElasticTable.empty (layout : LevelLayout) (probe : Nat → K → Nat → Nat)
    (deltaInv : Nat := 20) (probeConst : Nat := 2) : ElasticTable K V :=
  { layout := layout
    probe := probe
    slots := List.replicate layout.totalCap .empty
    maxProbe := List.replicate layout.sizes.length 0
    used := List.replicate layout.sizes.length 0
    batchIdx := 0
    deltaInv := deltaInv
    probeConst := probeConst }

theorem elastic_empty_wf {K V : Type} (layout : LevelLayout) (probe : Nat → K → Nat → Nat)
    (deltaInv probeConst : Nat)
    (hpos : ∀ lvl (hl : lvl < layout.sizes.length), 0 < layout.sizes[lvl])
    (hpb : ∀ lvl (hl : lvl < layout.sizes.length) k p, probe lvl k p < layout.sizes[lvl]) :
    ElasticWF (ElasticTable.empty (V := V) layout probe deltaInv probeConst) where
  sizes_pos := hpos
  slots_len := by simp [ElasticTable.empty]
  maxProbe_len := by simp [ElasticTable.empty]
  used_len := by simp [ElasticTable.empty]
  probe_bounds := hpb
  noDup := by
    intro i j hi _ k v1 _ h1 _
    simp only [ElasticTable.empty, List.getElem_replicate] at h1
    cases h1
  reachable := by
    intro idx hi k v hslot
    simp only [ElasticTable.empty, List.getElem_replicate] at hslot
    cases hslot

/-! ### Lookup & Key Search Within Bounded Horizons -/

/-- Searches probes `p, p+1, ..., limit-1` in level `lvl` for key `k`, returning global slot index. -/
def searchLevelAux [DecidableEq K] (t : ElasticTable K V) (lvl : Nat) (k : K)
    (p limit : Nat) : Option Nat :=
  if p < limit then
    let gIdx := t.layout.offset lvl + t.probe lvl k p
    match t.slots[gIdx]? with
    | some (.occupied k' _) => if k' == k then some gIdx else searchLevelAux t lvl k (p + 1) limit
    | _ => searchLevelAux t lvl k (p + 1) limit
  else
    none
termination_by limit - p

/-- Searches levels `lvl, lvl+1, ..., numLevels-1` up to `maxProbe[lvl]`. -/
def searchLevelsAux [DecidableEq K] (t : ElasticTable K V) (k : K) (lvl : Nat) : Option Nat :=
  if lvl < t.layout.sizes.length then
    let limit := t.maxProbe[lvl]?.getD 0
    match searchLevelAux t lvl k 0 limit with
    | some idx => some idx
    | none => searchLevelsAux t k (lvl + 1)
  else
    none
termination_by t.layout.sizes.length - lvl

def ElasticTable.findSlot [DecidableEq K] (t : ElasticTable K V) (k : K) : Option Nat :=
  searchLevelsAux t k 0

def ElasticTable.lookup [DecidableEq K] (t : ElasticTable K V) (k : K) : Option V :=
  match t.findSlot k with
  | none => none
  | some idx =>
    match t.slots[idx]? with
    | some (.occupied _ v) => some v
    | _ => none

private theorem searchLevelAux_some [DecidableEq K] {t : ElasticTable K V}
    {lvl : Nat} {k : K} {p limit idx : Nat}
    (h : searchLevelAux t lvl k p limit = some idx) :
    ∃ (hi : idx < t.slots.length) (v : V), t.slots[idx] = .occupied k v := by
  unfold searchLevelAux at h
  by_cases hlt : p < limit
  · simp only [hlt, ↓reduceIte] at h
    cases hget : t.slots[t.layout.offset lvl + t.probe lvl k p]? with
    | none =>
      rw [hget] at h; exact searchLevelAux_some h
    | some s =>
      rw [hget] at h
      cases s with
      | empty => exact searchLevelAux_some h
      | tombstone => exact searchLevelAux_some h
      | occupied k' v' =>
        by_cases heq : k' = k
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          have hbound : t.layout.offset lvl + t.probe lvl k' p < t.slots.length := by
            by_cases hb : t.layout.offset lvl + t.probe lvl k' p < t.slots.length
            · exact hb
            · rw [List.getElem?_eq_none (by omega)] at hget; simp at hget
          rw [List.getElem?_eq_getElem hbound] at hget
          exact ⟨hbound, v', Option.some.inj hget⟩
        · have hbe : (k' == k) = false := beq_false_of_ne heq
          simp only [hbe, Bool.false_eq_true, ↓reduceIte] at h
          exact searchLevelAux_some h
  · simp only [hlt, ↓reduceIte] at h; cases h
termination_by limit - p

private theorem searchLevelAux_complete [DecidableEq K] {t : ElasticTable K V}
    (hwf : ElasticWF t) {lvl : Nat} (hl : lvl < t.layout.sizes.length)
    {k : K} {v : V} {pStart pTarget limit : Nat}
    (hp1 : pStart ≤ pTarget) (hp2 : pTarget < limit)
    (hslot : t.slots[t.layout.offset lvl + t.probe lvl k pTarget]'(by
      rw [hwf.slots_len]; exact t.layout.globalIdx_lt_totalCap hl (hwf.probe_bounds lvl hl k pTarget))
      = .occupied k v) :
    (searchLevelAux t lvl k pStart limit).isSome = true := by
  unfold searchLevelAux
  have hlt : pStart < limit := by omega
  simp only [hlt, ↓reduceIte]
  have hbound : t.layout.offset lvl + t.probe lvl k pStart < t.slots.length := by
    rw [hwf.slots_len]; exact t.layout.globalIdx_lt_totalCap hl (hwf.probe_bounds lvl hl k pStart)
  rw [List.getElem?_eq_getElem hbound]
  by_cases heqp : pStart = pTarget
  · subst heqp
    rw [hslot]
    simp
  · cases hcur : t.slots[t.layout.offset lvl + t.probe lvl k pStart]'hbound with
    | empty => exact searchLevelAux_complete hwf hl (by omega) hp2 hslot
    | tombstone => exact searchLevelAux_complete hwf hl (by omega) hp2 hslot
    | occupied k' v' =>
      by_cases heqk : k' = k
      · subst heqk; simp
      · have hbe : (k' == k) = false := beq_false_of_ne heqk
        simp only [hbe, Bool.false_eq_true, ↓reduceIte]
        exact searchLevelAux_complete hwf hl (by omega) hp2 hslot
termination_by limit - pStart

private theorem searchLevelsAux_some [DecidableEq K] {t : ElasticTable K V}
    {k : K} {lvl idx : Nat}
    (h : searchLevelsAux t k lvl = some idx) :
    ∃ (hi : idx < t.slots.length) (v : V), t.slots[idx] = .occupied k v := by
  unfold searchLevelsAux at h
  by_cases hlt : lvl < t.layout.sizes.length
  · simp only [hlt, ↓reduceIte] at h
    cases hs : searchLevelAux t lvl k 0 (t.maxProbe[lvl]?.getD 0) with
    | some i =>
      rw [hs] at h; cases h; exact searchLevelAux_some hs
    | none =>
      rw [hs] at h; exact searchLevelsAux_some h
  · simp only [hlt, ↓reduceIte] at h; cases h
termination_by t.layout.sizes.length - lvl

private theorem searchLevelsAux_complete [DecidableEq K] {t : ElasticTable K V}
    (hwf : ElasticWF t) {k : K} {v : V} {lvlStart lvlTarget pTarget : Nat}
    (hl1 : lvlStart ≤ lvlTarget) (hl2 : lvlTarget < t.layout.sizes.length)
    (hp : pTarget < t.maxProbe[lvlTarget]'(by rw [hwf.maxProbe_len]; exact hl2))
    (hslot : t.slots[t.layout.offset lvlTarget + t.probe lvlTarget k pTarget]'(by
      rw [hwf.slots_len]; exact t.layout.globalIdx_lt_totalCap hl2 (hwf.probe_bounds lvlTarget hl2 k pTarget))
      = .occupied k v) :
    (searchLevelsAux t k lvlStart).isSome = true := by
  unfold searchLevelsAux
  have hlt : lvlStart < t.layout.sizes.length := by omega
  simp only [hlt, ↓reduceIte]
  by_cases heql : lvlStart = lvlTarget
  · subst heql
    have hmp : t.maxProbe[lvlStart]?.getD 0 = t.maxProbe[lvlStart]'(by rw [hwf.maxProbe_len]; exact hl2) := by
      rw [List.getElem?_eq_getElem (by rw [hwf.maxProbe_len]; exact hl2)]; rfl
    rw [hmp]
    have hsome := searchLevelAux_complete hwf hl2 (Nat.zero_le _) hp hslot
    cases hs : searchLevelAux t lvlStart k 0 _ with
    | none => rw [hs] at hsome; simp at hsome
    | some _ => rfl
  · cases searchLevelAux t lvlStart k 0 (t.maxProbe[lvlStart]?.getD 0) with
    | some _ => rfl
    | none => exact searchLevelsAux_complete hwf (by omega) hl2 hp hslot
termination_by t.layout.sizes.length - lvlStart

/-- **Exact Elastic Lookup Completeness & Soundness Theorem**:
    `t.lookup k` equals ground-truth `flatLookup t.slots k` for EVERY key `k`! -/
theorem elastic_lookup_eq_flatLookup [DecidableEq K] {t : ElasticTable K V}
    (hwf : ElasticWF t) (k : K) :
    t.lookup k = flatLookup t.slots k := by
  unfold ElasticTable.lookup ElasticTable.findSlot
  cases hf : searchLevelsAux t k 0 with
  | some idx =>
    dsimp only
    obtain ⟨hi, v, hslot⟩ := searchLevelsAux_some hf
    rw [List.getElem?_eq_getElem hi, hslot]
    exact (flatLookup_eq_some_of_getElem hwf.noDup hi hslot).symm
  | none =>
    symm
    rw [flatLookup_eq_none_iff]
    intro idx hi v hslot
    obtain ⟨lvl, hl, p, hp, hidx_eq⟩ := hwf.reachable idx hi k v hslot
    have hslot' : t.slots[t.layout.offset lvl + t.probe lvl k p]'(by
        rw [hwf.slots_len]; exact t.layout.globalIdx_lt_totalCap hl (hwf.probe_bounds lvl hl k p))
        = .occupied k v := by
      simpa [← hidx_eq] using hslot
    have hsome := searchLevelsAux_complete hwf (Nat.zero_le _) hl hp hslot'
    rw [hf] at hsome; simp at hsome

/-! ### Section 2 Non-Greedy 3-Case Batch Insertion & Tombstone Deletion -/

/-- Finds the first available (non-occupied) slot in level `lvl` within `budget` probe attempts,
    returning `some (lvl, p, globalIdx)`. -/
def findAvailInLevelAux (t : ElasticTable K V) (lvl : Nat) (k : K) (p budget : Nat) :
    Option (Nat × Nat × Nat) :=
  if p < budget then
    let gIdx := t.layout.offset lvl + t.probe lvl k p
    match t.slots[gIdx]? with
    | some s =>
      if s.isAvailable then some (lvl, p, gIdx)
      else findAvailInLevelAux t lvl k (p + 1) budget
    | none => none
  else
    none
termination_by budget - p

/-- Fallback linear level sweep when the active batch pair is full (e.g. after deletions or last level). -/
def findAvailAnyLevelAux (t : ElasticTable K V) (k : K) (lvl : Nat) :
    Option (Nat × Nat × Nat) :=
  if lvl < t.layout.sizes.length then
    let sz := t.layout.sizes[lvl]?.getD 0
    match findAvailInLevelAux t lvl k 0 sz with
    | some res => some res
    | none => findAvailAnyLevelAux t k (lvl + 1)
  else
    none
termination_by t.layout.sizes.length - lvl

/-- Advances `batchIdx` while both `A_i` has `ε₁ ≤ δ/2` AND `A_{i+1}` has `ε₂ ≤ 1/4`. -/
def advanceBatchAux (t : ElasticTable K V) (i : Nat) : Nat :=
  if i + 1 < t.layout.sizes.length then
    let sz1 := t.layout.sizes[i]?.getD 0
    let u1 := t.used[i]?.getD 0
    let free1 := sz1 - u1
    let sz2 := t.layout.sizes[i + 1]?.getD 0
    let u2 := t.used[i + 1]?.getD 0
    let free2 := sz2 - u2
    if 2 * t.deltaInv * free1 ≤ sz1 && 4 * free2 ≤ sz2 then
      advanceBatchAux t (i + 1)
    else
      i
  else
    i
termination_by t.layout.sizes.length - i

/-- Exact Section 2 3-case non-greedy Elastic Hashing placement selector.
    Returns `(newBatchIdx, Option (lvl, p, globalIdx))`. -/
def elasticSelectPlacement (t : ElasticTable K V) (k : K) : Nat × Option (Nat × Nat × Nat) :=
  let i := advanceBatchAux t t.batchIdx
  if i + 1 < t.layout.sizes.length then
    let sz1 := t.layout.sizes[i]?.getD 0
    let u1 := t.used[i]?.getD 0
    let free1 := sz1 - u1
    let sz2 := t.layout.sizes[i + 1]?.getD 0
    let u2 := t.used[i + 1]?.getD 0
    let free2 := sz2 - u2
    let c1 := decide (2 * t.deltaInv * free1 > sz1) -- ε₁ > δ/2
    let c2 := decide (4 * free2 > sz2)              -- ε₂ > 1/4
    let placed :=
      if c1 && c2 then
        -- Case 1: probe up to `f(ε₁)` slots in `A_i`; if full, overflow to `A_{i+1}`
        let budget := elasticProbeBudget t.probeConst t.deltaInv sz1 free1
        match findAvailInLevelAux t i k 0 budget with
        | some res => some res
        | none => findAvailInLevelAux t (i + 1) k 0 sz2
      else if !c1 && c2 then
        -- Case 2: `A_i` already at target density; skip straight to `A_{i+1}`
        findAvailInLevelAux t (i + 1) k 0 sz2
      else if c1 && !c2 then
        -- Case 3: `A_{i+1}` reached 75%; fill `A_i` directly
        findAvailInLevelAux t i k 0 sz1
      else
        none
    match placed with
    | some res => (i, some res)
    | none => (i, findAvailAnyLevelAux t k 0)
  else
    (i, findAvailAnyLevelAux t k 0)

/-- Places a fresh key `(k, v)` at `(lvl, p, gIdx)`, updating `slots`, `maxProbe`, and `used`. -/
def placeFresh (t : ElasticTable K V) (newBatch lvl p gIdx : Nat) (k : K) (v : V) :
    ElasticTable K V :=
  let oldMp := t.maxProbe[lvl]?.getD 0
  let oldUsed := t.used[lvl]?.getD 0
  { t with
    slots := t.slots.set gIdx (.occupied k v)
    maxProbe := t.maxProbe.set lvl (max oldMp (p + 1))
    used := t.used.set lvl (oldUsed + 1)
    batchIdx := newBatch }

/-- Full Elastic Hashing `insert` (in-place update if present; 3-case non-greedy placement if fresh). -/
def ElasticTable.insert [DecidableEq K] (t : ElasticTable K V) (k : K) (v : V) :
    ElasticTable K V :=
  match t.findSlot k with
  | some idx =>
    { t with slots := t.slots.set idx (.occupied k v) }
  | none =>
    let (newBatch, placed) := elasticSelectPlacement t k
    match placed with
    | some (lvl, p, gIdx) => placeFresh t newBatch lvl p gIdx k v
    | none => { t with batchIdx := newBatch }

/-- Elastic Hashing `delete`: writes `.tombstone` without moving any other live key. -/
def ElasticTable.delete [DecidableEq K] (t : ElasticTable K V) (k : K) :
    ElasticTable K V :=
  match t.findSlot k with
  | some idx => { t with slots := t.slots.set idx .tombstone }
  | none => t

/-! ### Correctness & No-Reordering Proofs for Insert and Delete -/

private theorem findAvailInLevelAux_spec {t : ElasticTable K V} (hwf : ElasticWF t)
    {lvl : Nat} (hl : lvl < t.layout.sizes.length) {k : K} {p budget lvl' p' gIdx : Nat}
    (h : findAvailInLevelAux t lvl k p budget = some (lvl', p', gIdx)) :
    lvl' = lvl ∧
    gIdx = t.layout.offset lvl + t.probe lvl k p' ∧
    ∃ (hg : gIdx < t.slots.length), ¬(t.slots[gIdx].isOccupied = true) := by
  unfold findAvailInLevelAux at h
  by_cases hlt : p < budget
  · simp only [hlt, ↓reduceIte] at h
    have hg : t.layout.offset lvl + t.probe lvl k p < t.slots.length := by
      rw [hwf.slots_len]; exact t.layout.globalIdx_lt_totalCap hl (hwf.probe_bounds lvl hl k p)
    rw [List.getElem?_eq_getElem hg] at h
    cases hs : t.slots[t.layout.offset lvl + t.probe lvl k p]'hg with
    | empty =>
      rw [hs] at h; simp only [Slot.isAvailable, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, hg, by rw [hs]; simp [Slot.isOccupied]⟩
    | tombstone =>
      rw [hs] at h; simp only [Slot.isAvailable, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, hg, by rw [hs]; simp [Slot.isOccupied]⟩
    | occupied _ _ =>
      rw [hs] at h; simp only [Slot.isAvailable, Bool.false_eq_true, ↓reduceIte] at h
      exact findAvailInLevelAux_spec hwf hl h
  · simp only [hlt, ↓reduceIte] at h; cases h
termination_by budget - p

private theorem findAvailAnyLevelAux_spec {t : ElasticTable K V} (hwf : ElasticWF t)
    {k : K} {lvl lvl' p' gIdx : Nat}
    (h : findAvailAnyLevelAux t k lvl = some (lvl', p', gIdx)) :
    ∃ (_hl' : lvl' < t.layout.sizes.length) (_hg : gIdx < t.slots.length),
      gIdx = t.layout.offset lvl' + t.probe lvl' k p' ∧ ¬(t.slots[gIdx].isOccupied = true) := by
  unfold findAvailAnyLevelAux at h
  by_cases hlt : lvl < t.layout.sizes.length
  · simp only [hlt, ↓reduceIte] at h
    cases hf : findAvailInLevelAux t lvl k 0 (t.layout.sizes[lvl]?.getD 0) with
    | some res =>
      rw [hf] at h; cases h
      obtain ⟨rfl, hgx, hg, hfree⟩ := findAvailInLevelAux_spec hwf hlt hf
      exact ⟨hlt, hg, hgx, hfree⟩
    | none =>
      rw [hf] at h; exact findAvailAnyLevelAux_spec hwf h
  · simp only [hlt, ↓reduceIte] at h; cases h
termination_by t.layout.sizes.length - lvl

private theorem elasticSelectPlacement_spec {t : ElasticTable K V} (hwf : ElasticWF t)
    {k : K} {newBatch lvl p gIdx : Nat}
    (h : elasticSelectPlacement t k = (newBatch, some (lvl, p, gIdx))) :
    ∃ (_hl : lvl < t.layout.sizes.length) (_hg : gIdx < t.slots.length),
      gIdx = t.layout.offset lvl + t.probe lvl k p ∧ ¬(t.slots[gIdx].isOccupied = true) := by
  unfold elasticSelectPlacement at h
  dsimp only at h
  by_cases hlt : advanceBatchAux t t.batchIdx + 1 < t.layout.sizes.length
  · simp only [hlt, ↓reduceIte] at h
    have hi1 : advanceBatchAux t t.batchIdx < t.layout.sizes.length := by omega
    have hi2 : advanceBatchAux t t.batchIdx + 1 < t.layout.sizes.length := hlt
    split at h
    · rename_i res hplaced
      injection h with _ hres
      injection hres with hres_eq
      subst hres_eq
      -- `hplaced` came from one of the 3 branches (each calling `findAvailInLevelAux` on `i` or `i+1`)
      split at hplaced
      · cases hf1 : findAvailInLevelAux t (advanceBatchAux t t.batchIdx) k 0 _ with
        | some r1 =>
          rw [hf1] at hplaced; cases hplaced
          obtain ⟨rfl, hgx, hg, hfree⟩ := findAvailInLevelAux_spec hwf hi1 hf1
          exact ⟨hi1, hg, hgx, hfree⟩
        | none =>
          rw [hf1] at hplaced
          obtain ⟨rfl, hgx, hg, hfree⟩ := findAvailInLevelAux_spec hwf hi2 hplaced
          exact ⟨hi2, hg, hgx, hfree⟩
      · split at hplaced
        · obtain ⟨rfl, hgx, hg, hfree⟩ := findAvailInLevelAux_spec hwf hi2 hplaced
          exact ⟨hi2, hg, hgx, hfree⟩
        · split at hplaced
          · obtain ⟨rfl, hgx, hg, hfree⟩ := findAvailInLevelAux_spec hwf hi1 hplaced
            exact ⟨hi1, hg, hgx, hfree⟩
          · cases hplaced
    · injection h with _ hfb
      exact findAvailAnyLevelAux_spec hwf hfb
  · simp only [hlt, ↓reduceIte] at h
    injection h with _ hfb
    exact findAvailAnyLevelAux_spec hwf hfb

/-- **Elastic Hashing No-Reordering Theorem**:
    Inserting or updating key `k` NEVER moves or alters any existing occupied slot for any `k' ≠ k`! -/
theorem elastic_insert_noReordering [DecidableEq K] {t : ElasticTable K V}
    (hwf : ElasticWF t) (k : K) (v : V) :
    PreservesOtherLiveSlots t.slots (t.insert k v).slots k := by
  unfold ElasticTable.insert
  cases hf : t.findSlot k with
  | some idx =>
    obtain ⟨hi, vOld, hslot⟩ := searchLevelsAux_some hf
    exact (set_update_preserves_noDup hwf.noDup hi hslot).2
  | none =>
    cases hsel : elasticSelectPlacement t k with
    | mk newBatch placed =>
      cases placed with
      | none =>
        exact ⟨rfl, fun _ _ _ _ hs _ => hs⟩
      | some res =>
        rcases res with ⟨lvl, p, gIdx⟩
        obtain ⟨_, hg, _, hfree⟩ := elasticSelectPlacement_spec hwf hsel
        have hfresh : ∀ j (hj : j < t.slots.length) v', t.slots[j] ≠ .occupied k v' := by
          have hl := elastic_lookup_eq_flatLookup hwf k
          unfold ElasticTable.lookup at hl
          rw [hf] at hl
          exact flatLookup_eq_none_iff.mp hl.symm
        exact (set_occupied_preserves_noDup hwf.noDup hg hfree hfresh).2

/-- **Elastic Hashing Insert Well-Formedness Preservation Theorem**. -/
theorem elastic_insert_preserves_wf [DecidableEq K] {t : ElasticTable K V}
    (hwf : ElasticWF t) (k : K) (v : V) :
    ElasticWF (t.insert k v) := by
  unfold ElasticTable.insert
  cases hf : t.findSlot k with
  | some idx =>
    obtain ⟨hi, vOld, hslot⟩ := searchLevelsAux_some hf
    exact {
      sizes_pos := hwf.sizes_pos
      slots_len := by simp [hwf.slots_len]
      maxProbe_len := hwf.maxProbe_len
      used_len := hwf.used_len
      probe_bounds := hwf.probe_bounds
      noDup := (set_update_preserves_noDup hwf.noDup hi hslot).1
      reachable := by
        intro j hj k' v' hcur
        simp only [List.length_set] at hj
        by_cases hje : j = idx
        · subst hje
          rw [List.getElem_set_self] at hcur; cases hcur
          exact hwf.reachable j hi k vOld hslot
        · rw [List.getElem_set_ne (by omega)] at hcur
          exact hwf.reachable j hj k' v' hcur
    }
  | none =>
    cases hsel : elasticSelectPlacement t k with
    | mk newBatch placed =>
      cases placed with
      | none =>
        exact {
          sizes_pos := hwf.sizes_pos
          slots_len := hwf.slots_len
          maxProbe_len := hwf.maxProbe_len
          used_len := hwf.used_len
          probe_bounds := hwf.probe_bounds
          noDup := hwf.noDup
          reachable := hwf.reachable
        }
      | some res =>
        rcases res with ⟨lvl, p, gIdx⟩
        obtain ⟨hl, hg, hgx, hfree⟩ := elasticSelectPlacement_spec hwf hsel
        have hfresh : ∀ j (hj : j < t.slots.length) v', t.slots[j] ≠ .occupied k v' := by
          have hlup := elastic_lookup_eq_flatLookup hwf k
          unfold ElasticTable.lookup at hlup
          rw [hf] at hlup
          exact flatLookup_eq_none_iff.mp hlup.symm
        unfold placeFresh
        exact {
          sizes_pos := hwf.sizes_pos
          slots_len := by simp [hwf.slots_len]
          maxProbe_len := by simp [hwf.maxProbe_len]
          used_len := by simp [hwf.used_len]
          probe_bounds := hwf.probe_bounds
          noDup := (set_occupied_preserves_noDup hwf.noDup hg hfree hfresh).1
          reachable := by
            intro j hj k' v' hcur
            simp only [List.length_set] at hj
            by_cases hje : j = gIdx
            · subst hje
              rw [List.getElem_set_self] at hcur; cases hcur
              refine ⟨lvl, hl, p, ?_, hgx⟩
              rw [List.getElem_set_self]
              omega
            · rw [List.getElem_set_ne (by omega)] at hcur
              obtain ⟨lvl0, hl0, p0, hp0, hidx0⟩ := hwf.reachable j hj k' v' hcur
              refine ⟨lvl0, hl0, p0, ?_, hidx0⟩
              by_cases hlvl : lvl0 = lvl
              · subst hlvl
                rw [List.getElem_set_self]
                have hold : t.maxProbe[lvl0]?.getD 0 = t.maxProbe[lvl0]'(by rw [hwf.maxProbe_len]; exact hl0) := by
                  rw [List.getElem?_eq_getElem (by rw [hwf.maxProbe_len]; exact hl0)]; rfl
                rw [hold]; omega
              · rw [List.getElem_set_ne (by omega)]
                exact hp0
        }

/-- **Elastic Hashing Lookup-After-Insert (Self)**:
    Whenever the table was not full (i.e. key already existed or placement succeeded),
    looking up `k` immediately returns `some v`! -/
theorem elastic_lookup_insert_self [DecidableEq K] {t : ElasticTable K V}
    (hwf : ElasticWF t) {k : K} {v : V}
    (hnotFull : (t.findSlot k).isSome = true ∨ (elasticSelectPlacement t k).2.isSome = true) :
    (t.insert k v).lookup k = some v := by
  have hwf' := elastic_insert_preserves_wf hwf k v
  rw [elastic_lookup_eq_flatLookup hwf']
  unfold ElasticTable.insert
  cases hf : t.findSlot k with
  | some idx =>
    obtain ⟨hi, vOld, hslot⟩ := searchLevelsAux_some hf
    have hnd' := (set_update_preserves_noDup (vNew := v) hwf.noDup hi hslot).1
    exact flatLookup_eq_some_of_getElem (idx := idx) hnd' (by simp [hi]) (List.getElem_set_self (by simp [hi]))
  | none =>
    cases hsel : elasticSelectPlacement t k with
    | mk newBatch placed =>
      cases placed with
      | none =>
        rw [hf, hsel] at hnotFull; simp at hnotFull
      | some res =>
        rcases res with ⟨lvl, p, gIdx⟩
        obtain ⟨_, hg, _, hfree⟩ := elasticSelectPlacement_spec hwf hsel
        have hfresh : ∀ j (hj : j < t.slots.length) v', t.slots[j] ≠ .occupied k v' := by
          have hlup := elastic_lookup_eq_flatLookup hwf k
          unfold ElasticTable.lookup at hlup; rw [hf] at hlup
          exact flatLookup_eq_none_iff.mp hlup.symm
        have hnd' := (set_occupied_preserves_noDup (v := v) hwf.noDup hg hfree hfresh).1
        exact flatLookup_eq_some_of_getElem (idx := gIdx) hnd' (by simp [hg]) (List.getElem_set_self (by simp [hg]))

/-- **Elastic Hashing Lookup-After-Insert (Other)**:
    Inserting/updating `k` never affects `lookup k'` for any `k' ≠ k`! -/
theorem elastic_lookup_insert_other [DecidableEq K] {t : ElasticTable K V}
    (hwf : ElasticWF t) {k k' : K} (hne : k' ≠ k) (v : V) :
    (t.insert k v).lookup k' = t.lookup k' := by
  have hwf' := elastic_insert_preserves_wf hwf k v
  rw [elastic_lookup_eq_flatLookup hwf', elastic_lookup_eq_flatLookup hwf]
  obtain ⟨hlen, hpres⟩ := elastic_insert_noReordering hwf k v
  cases hflat : flatLookup t.slots k' with
  | some v' =>
    have hex : ∃ (idx : Nat) (hi : idx < t.slots.length), t.slots[idx] = .occupied k' v' := by
      by_cases h : ∃ (idx : Nat) (hi : idx < t.slots.length), t.slots[idx] = .occupied k' v'
      · exact h
      · exfalso
        have hnone : flatLookup t.slots k' = none := by
          rw [flatLookup_eq_none_iff]
          intro idx hi v2 hs
          have heq := flatLookup_eq_some_of_getElem hwf.noDup hi hs
          rw [hflat] at heq; cases heq
          exact h ⟨idx, hi, hs⟩
        rw [hflat] at hnone; cases hnone
    obtain ⟨idx, hi, hslot⟩ := hex
    exact flatLookup_eq_some_of_getElem hwf'.noDup (by omega) (hpres idx hi k' v' hslot hne)
  | none =>
    rw [flatLookup_eq_none_iff] at hflat
    unfold ElasticTable.insert
    cases hf : t.findSlot k with
    | some p =>
      rw [flatLookup_eq_none_iff]
      intro idx hi v' hslot
      simp only [List.length_set] at hi
      by_cases hidx : idx = p
      · subst hidx; rw [List.getElem_set_self] at hslot; cases hslot; exact hne rfl
      · rw [List.getElem_set_ne (by omega)] at hslot; exact hflat idx hi v' hslot
    | none =>
      cases hsel : elasticSelectPlacement t k with
      | mk nb pl =>
        cases pl with
        | none =>
          rw [flatLookup_eq_none_iff]; exact hflat
        | some res =>
          rcases res with ⟨lvl, p, gIdx⟩
          unfold placeFresh
          rw [flatLookup_eq_none_iff]
          intro idx hi v' hslot
          simp only [List.length_set] at hi
          by_cases hidx : idx = gIdx
          · subst hidx; rw [List.getElem_set_self] at hslot; cases hslot; exact hne rfl
          · rw [List.getElem_set_ne (by omega)] at hslot; exact hflat idx hi v' hslot

/-- **Elastic Hashing Delete Well-Formedness & No-Reordering Theorems**. -/
theorem elastic_delete_preserves_wf [DecidableEq K] {t : ElasticTable K V}
    (hwf : ElasticWF t) (k : K) :
    ElasticWF (t.delete k) ∧ PreservesOtherLiveSlots t.slots (t.delete k).slots k := by
  unfold ElasticTable.delete
  cases hf : t.findSlot k with
  | none =>
    exact ⟨hwf, ⟨rfl, fun _ _ _ _ hs _ => hs⟩⟩
  | some idx =>
    obtain ⟨hi, vOld, hslot⟩ := searchLevelsAux_some hf
    obtain ⟨hnd', hpres⟩ := set_tombstone_preserves_noDup hwf.noDup hi hslot
    refine ⟨{
      sizes_pos := hwf.sizes_pos
      slots_len := by simp [hwf.slots_len]
      maxProbe_len := hwf.maxProbe_len
      used_len := hwf.used_len
      probe_bounds := hwf.probe_bounds
      noDup := hnd'
      reachable := by
        intro j hj k' v' hcur
        simp only [List.length_set] at hj
        by_cases hje : j = idx
        · subst hje; rw [List.getElem_set_self] at hcur; cases hcur
        · rw [List.getElem_set_ne (by omega)] at hcur
          exact hwf.reachable j hj k' v' hcur
    }, hpres⟩

theorem elastic_lookup_delete_self [DecidableEq K] {t : ElasticTable K V}
    (hwf : ElasticWF t) (k : K) :
    (t.delete k).lookup k = none := by
  have hwf' := (elastic_delete_preserves_wf hwf k).1
  rw [elastic_lookup_eq_flatLookup hwf', flatLookup_eq_none_iff]
  unfold ElasticTable.delete
  cases hf : t.findSlot k with
  | none =>
    have hlup := elastic_lookup_eq_flatLookup hwf k
    unfold ElasticTable.lookup at hlup; rw [hf] at hlup
    exact flatLookup_eq_none_iff.mp hlup.symm
  | some idx =>
    obtain ⟨hi, vOld, hslot⟩ := searchLevelsAux_some hf
    intro j hj v' hcur
    simp only [List.length_set] at hj
    by_cases hje : j = idx
    · subst hje; rw [List.getElem_set_self] at hcur; cases hcur
    · rw [List.getElem_set_ne (by omega)] at hcur
      exact hje (hwf.noDup j idx hj hi k v' vOld hcur hslot)

theorem elastic_lookup_delete_other [DecidableEq K] {t : ElasticTable K V}
    (hwf : ElasticWF t) {k k' : K} (hne : k' ≠ k) :
    (t.delete k).lookup k' = t.lookup k' := by
  obtain ⟨hwf', hlen, hpres⟩ := elastic_delete_preserves_wf hwf k
  rw [elastic_lookup_eq_flatLookup hwf', elastic_lookup_eq_flatLookup hwf]
  cases hflat : flatLookup t.slots k' with
  | some v' =>
    have hex : ∃ (idx : Nat) (hi : idx < t.slots.length), t.slots[idx] = .occupied k' v' := by
      by_cases h : ∃ (idx : Nat) (hi : idx < t.slots.length), t.slots[idx] = .occupied k' v'
      · exact h
      · exfalso
        have hnone : flatLookup t.slots k' = none := by
          rw [flatLookup_eq_none_iff]
          intro idx hi v2 hs
          have heq := flatLookup_eq_some_of_getElem hwf.noDup hi hs
          rw [hflat] at heq; cases heq
          exact h ⟨idx, hi, hs⟩
        rw [hflat] at hnone; cases hnone
    obtain ⟨idx, hi, hslot⟩ := hex
    exact flatLookup_eq_some_of_getElem hwf'.noDup (by omega) (hpres idx hi k' v' hslot hne)
  | none =>
    rw [flatLookup_eq_none_iff] at hflat
    unfold ElasticTable.delete
    cases hf : t.findSlot k with
    | none =>
      rw [flatLookup_eq_none_iff]; exact hflat
    | some p =>
      rw [flatLookup_eq_none_iff]
      intro idx hi v' hslot
      simp only [List.length_set] at hi
      by_cases hidx : idx = p
      · subst hidx; rw [List.getElem_set_self] at hslot; cases hslot
      · rw [List.getElem_set_ne (by omega)] at hslot; exact hflat idx hi v' hslot

end OpenAddr

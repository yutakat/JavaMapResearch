/-
  OpenAddr/Funnel.lean

  Machine-checked formalization of **Funnel Hashing** (Section 3 of Farach-Colton, Krapivin,
  Kuszmaul, arXiv:2501.02305, "Optimal Bounds for Open Addressing Without Reordering"):

  - Geometrically shrinking bucketed levels `A_0, ..., A_{α-1}` with bucket size `β = ⌈2 log₂(δ⁻¹)⌉`
    and bucket counts `a_{i+1} ≈ 3/4 · a_i` (`|A_i| = β · a_i`), plus special overflow array `A_α`
  - Contiguous `β`-slot bucket scan at each level (`offset[i] + bucketHash(i, k) * β + j`)
    cascading greedily down levels `0 .. α-1` into the special overflow array `A_α`
  - **Greedy Prefix Invariant**: if key `k` resides at funnel step `s`, EVERY earlier step `s' < s`
    is non-empty (`occupied` or `tombstone`), certifying **immediate early-exit on first `.empty` slot**!
  - Machine-checked proofs of:
    1. `funnel_empty_wf`: empty funnel table is well-formed
    2. `funnel_lookup_eq_flatLookup`: early-exit-on-`.empty` lookup equals ground-truth `flatLookup`
    3. `funnel_insert_noReordering`: **No-Reordering Theorem** (existing keys never move!)
    4. `funnel_insert_preserves_wf`, `funnel_lookup_insert_self`, `funnel_lookup_insert_other`
    5. `funnel_delete_preserves_wf`, `funnel_delete_noReordering`,
       `funnel_lookup_delete_self`, `funnel_lookup_delete_other`
-/

import OpenAddr.Table

namespace OpenAddr

/-- Funnel Hashing geometric layout: `α` bucketed levels (each bucket of `β` contiguous slots)
    plus a special overflow array `A_α` of size `specialCap`. -/
structure FunnelLayout where
  beta : Nat
  bucketCounts : List Nat
  specialCap : Nat
  deriving Repr

def FunnelLayout.alpha (L : FunnelLayout) : Nat := L.bucketCounts.length

def FunnelLayout.toLevelLayout (L : FunnelLayout) : LevelLayout :=
  { sizes := L.bucketCounts.map (· * L.beta) ++ [L.specialCap] }

def FunnelLayout.totalCap (L : FunnelLayout) : Nat := L.toLevelLayout.totalCap

def FunnelLayout.levelOffset (L : FunnelLayout) (lvl : Nat) : Nat :=
  L.toLevelLayout.offset lvl

def FunnelLayout.specialOffset (L : FunnelLayout) : Nat :=
  L.toLevelLayout.offset L.alpha

def FunnelLayout.totalSteps (L : FunnelLayout) : Nat :=
  L.alpha * L.beta + L.specialCap

/-- Builds geometrically shrinking funnel bucket counts (`a_{i+1} ≈ 3/4 · a_i`) fitting inside `mainBuckets`. -/
def makeFunnelBucketsAux (rem cur fuel : Nat) : List Nat :=
  match fuel with
  | 0 => if rem == 0 then [] else [rem]
  | fuel' + 1 =>
    if rem == 0 then []
    else if rem ≤ cur || cur ≤ 1 then [rem]
    else cur :: makeFunnelBucketsAux (rem - cur) (max 1 ((3 * cur) / 4)) fuel'

def makeFunnelLayout (totalCap beta alphaMax specialCap : Nat) : FunnelLayout :=
  let sp := min specialCap totalCap
  let mainSlots := totalCap - sp
  let mainBuckets := if beta == 0 then 0 else mainSlots / beta
  let usedMain := mainBuckets * beta
  let leftover := mainSlots - usedMain
  let firstBuckets := max 1 ((mainBuckets + 3) / 4)
  let buckets := makeFunnelBucketsAux mainBuckets firstBuckets alphaMax
  { beta := max 1 beta
    bucketCounts := buckets
    specialCap := sp + leftover }

/-- Full Funnel Hash Table state. -/
structure FunnelTable (K V : Type) where
  layout : FunnelLayout
  bucketHash : Nat → K → Nat
  specialProbe : K → Nat → Nat
  slots : Table K V

/-- Maps funnel probe step `s < totalSteps` to its exact global slot index in `[0, totalCap)`. -/
def FunnelTable.stepSlot (t : FunnelTable K V) (k : K) (step : Nat) : Nat :=
  let mainSteps := t.layout.alpha * t.layout.beta
  if step < mainSteps then
    let lvl := step / t.layout.beta
    let j := step % t.layout.beta
    t.layout.levelOffset lvl + t.bucketHash lvl k * t.layout.beta + j
  else
    let p := step - mainSteps
    t.layout.specialOffset + t.specialProbe k p

/-- Well-formedness invariant of a Funnel Hash Table, including the **Greedy Prefix Invariant**. -/
structure FunnelWF {K V : Type} (t : FunnelTable K V) : Prop where
  beta_pos : 0 < t.layout.beta
  buckets_pos : ∀ lvl (hl : lvl < t.layout.bucketCounts.length), 0 < t.layout.bucketCounts[lvl]
  special_pos : 0 < t.layout.specialCap
  slots_len : t.slots.length = t.layout.totalCap
  bucketHash_bounds : ∀ lvl (hl : lvl < t.layout.bucketCounts.length) (k : K),
    t.bucketHash lvl k < t.layout.bucketCounts[lvl]
  specialProbe_bounds : ∀ (k : K) (p : Nat),
    t.specialProbe k p < t.layout.specialCap
  noDup : NoDupKeys t.slots
  /-- **Greedy Prefix Invariant**: every occupied key `k` lies at some funnel step `s < totalSteps`
      such that EVERY earlier step `s' < s` is non-empty (`occupied` or `tombstone`). -/
  greedyPrefix : ∀ idx (hi : idx < t.slots.length) k v,
    t.slots[idx] = .occupied k v →
    ∃ (s : Nat), s < t.layout.totalSteps ∧
      idx = t.stepSlot k s ∧
      ∀ s', s' < s →
        ∃ (h' : t.stepSlot k s' < t.slots.length), t.slots[t.stepSlot k s']'h' ≠ .empty

theorem FunnelTable.stepSlot_lt_slots {K V : Type} {t : FunnelTable K V} (hwf : FunnelWF t)
    (k : K) (step : Nat) :
    t.stepSlot k step < t.slots.length := by
  rw [hwf.slots_len]
  unfold FunnelTable.stepSlot FunnelLayout.totalCap FunnelLayout.levelOffset FunnelLayout.specialOffset
  dsimp only
  by_cases hmain : step < t.layout.alpha * t.layout.beta
  · simp only [hmain, ↓reduceIte]
    have hbp := hwf.beta_pos
    have hlvl : step / t.layout.beta < t.layout.bucketCounts.length := by
      unfold FunnelLayout.alpha at hmain
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hmain)
    have hlvl_ll : step / t.layout.beta < t.layout.toLevelLayout.sizes.length := by
      unfold FunnelLayout.toLevelLayout; simp; omega
    have hsz : t.layout.toLevelLayout.sizes[step / t.layout.beta]'hlvl_ll =
        t.layout.bucketCounts[step / t.layout.beta]'hlvl * t.layout.beta := by
      show (t.layout.bucketCounts.map (· * t.layout.beta) ++ [t.layout.specialCap])[step / t.layout.beta]'(by simp; omega) = _
      rw [List.getElem_append_left (by simp; exact hlvl), List.getElem_map]
    have hbh : t.bucketHash (step / t.layout.beta) k < t.layout.bucketCounts[step / t.layout.beta]'hlvl :=
      hwf.bucketHash_bounds (step / t.layout.beta) hlvl k
    have hmod : step % t.layout.beta < t.layout.beta := Nat.mod_lt step hbp
    have hloc : t.bucketHash (step / t.layout.beta) k * t.layout.beta + step % t.layout.beta <
        t.layout.toLevelLayout.sizes[step / t.layout.beta]'hlvl_ll := by
      rw [hsz]
      have hle : t.bucketHash (step / t.layout.beta) k + 1 ≤ t.layout.bucketCounts[step / t.layout.beta]'hlvl := hbh
      have hmul : (t.bucketHash (step / t.layout.beta) k + 1) * t.layout.beta ≤
          t.layout.bucketCounts[step / t.layout.beta]'hlvl * t.layout.beta :=
        Nat.mul_le_mul_right t.layout.beta hle
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    have hgl := t.layout.toLevelLayout.globalIdx_lt_totalCap hlvl_ll hloc
    omega
  · simp only [hmain, ↓reduceIte]
    have hlvl_sp : t.layout.alpha < t.layout.toLevelLayout.sizes.length := by
      unfold FunnelLayout.toLevelLayout FunnelLayout.alpha; simp
    have hsz : t.layout.toLevelLayout.sizes[t.layout.alpha]'hlvl_sp = t.layout.specialCap := by
      show (t.layout.bucketCounts.map (· * t.layout.beta) ++ [t.layout.specialCap])[t.layout.bucketCounts.length]'(by simp) = _
      rw [List.getElem_append_right (by simp)]
      simp
    have hloc : t.specialProbe k (step - t.layout.alpha * t.layout.beta) <
        t.layout.toLevelLayout.sizes[t.layout.alpha]'hlvl_sp := by
      rw [hsz]; exact hwf.specialProbe_bounds k _
    exact t.layout.toLevelLayout.globalIdx_lt_totalCap hlvl_sp hloc

def FunnelTable.empty (layout : FunnelLayout)
    (bucketHash : Nat → K → Nat) (specialProbe : K → Nat → Nat) : FunnelTable K V :=
  { layout := layout
    bucketHash := bucketHash
    specialProbe := specialProbe
    slots := List.replicate layout.totalCap .empty }

theorem funnel_empty_wf {K V : Type} (layout : FunnelLayout)
    (bucketHash : Nat → K → Nat) (specialProbe : K → Nat → Nat)
    (hbp : 0 < layout.beta)
    (hbk : ∀ lvl (hl : lvl < layout.bucketCounts.length), 0 < layout.bucketCounts[lvl])
    (hsp : 0 < layout.specialCap)
    (hbh : ∀ lvl (hl : lvl < layout.bucketCounts.length) k, bucketHash lvl k < layout.bucketCounts[lvl])
    (hsb : ∀ k p, specialProbe k p < layout.specialCap) :
    FunnelWF (FunnelTable.empty (V := V) layout bucketHash specialProbe) where
  beta_pos := hbp
  buckets_pos := hbk
  special_pos := hsp
  slots_len := by simp [FunnelTable.empty]
  bucketHash_bounds := hbh
  specialProbe_bounds := hsb
  noDup := by
    intro i _ hi _ k v1 _ h1 _
    simp only [FunnelTable.empty, List.getElem_replicate] at h1
    cases h1
  greedyPrefix := by
    intro idx hi k v hslot
    simp only [FunnelTable.empty, List.getElem_replicate] at hslot
    cases hslot

/-! ### Greedy Early-Exit Lookup & Single-Pass Insert/Update/Delete -/

/-- Greedy funnel search starting at `step`, stopping IMMEDIATELY at the first `.empty` slot!
    Returns `(foundSlot?, firstAvailableStepAndSlot?)` so `insert` can update in-place OR
    place greedily at the earliest `.tombstone`/`.empty` slot without moving any existing key! -/
def funnelScanAux [DecidableEq K] (t : FunnelTable K V) (k : K)
    (step : Nat) (firstTomb : Option (Nat × Nat)) : Option Nat × Option (Nat × Nat) :=
  if step < t.layout.totalSteps then
    let gIdx := t.stepSlot k step
    match t.slots[gIdx]? with
    | some (.occupied k' _) =>
      if k' == k then (some gIdx, firstTomb)
      else funnelScanAux t k (step + 1) firstTomb
    | some .tombstone =>
      let tomb := match firstTomb with | some _ => firstTomb | none => some (step, gIdx)
      funnelScanAux t k (step + 1) tomb
    | some .empty =>
      -- **Early exit**: by `greedyPrefix`, `k` CANNOT appear at any `s > step`!
      let avail := match firstTomb with | some _ => firstTomb | none => some (step, gIdx)
      (none, avail)
    | none => (none, firstTomb)
  else
    (none, firstTomb)
termination_by t.layout.totalSteps - step

def FunnelTable.findSlot [DecidableEq K] (t : FunnelTable K V) (k : K) : Option Nat :=
  (funnelScanAux t k 0 none).1

def FunnelTable.lookup [DecidableEq K] (t : FunnelTable K V) (k : K) : Option V :=
  match t.findSlot k with
  | none => none
  | some idx =>
    match t.slots[idx]? with
    | some (.occupied _ v) => some v
    | _ => none

def FunnelTable.insert [DecidableEq K] (t : FunnelTable K V) (k : K) (v : V) :
    FunnelTable K V :=
  match funnelScanAux t k 0 none with
  | (some idx, _) => { t with slots := t.slots.set idx (.occupied k v) }
  | (none, some (_, gIdx)) => { t with slots := t.slots.set gIdx (.occupied k v) }
  | (none, none) => t

def FunnelTable.delete [DecidableEq K] (t : FunnelTable K V) (k : K) :
    FunnelTable K V :=
  match t.findSlot k with
  | some idx => { t with slots := t.slots.set idx .tombstone }
  | none => t

/-! ### Correctness, Early-Exit Soundness, and No-Reordering Proofs -/

private theorem funnelScanAux_found [DecidableEq K] {t : FunnelTable K V}
    {k : K} {step : Nat} {firstTomb avail : Option (Nat × Nat)} {idx : Nat}
    (h : funnelScanAux t k step firstTomb = (some idx, avail)) :
    ∃ (hi : idx < t.slots.length) (v : V), t.slots[idx] = .occupied k v := by
  unfold funnelScanAux at h
  by_cases hlt : step < t.layout.totalSteps
  · simp only [hlt, ↓reduceIte] at h
    cases hget : t.slots[t.stepSlot k step]? with
    | none => rw [hget] at h; cases h
    | some s =>
      rw [hget] at h
      cases s with
      | empty => cases h
      | tombstone => exact funnelScanAux_found h
      | occupied k' v' =>
        by_cases heq : k' = k
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h
          rcases h with ⟨rfl, _⟩
          have hbound : t.stepSlot k' step < t.slots.length := by
            by_cases hb : t.stepSlot k' step < t.slots.length
            · exact hb
            · rw [List.getElem?_eq_none (by omega)] at hget; simp at hget
          rw [List.getElem?_eq_getElem hbound] at hget
          exact ⟨hbound, v', Option.some.inj hget⟩
        · have hbe : (k' == k) = false := beq_false_of_ne heq
          simp only [hbe, Bool.false_eq_true, ↓reduceIte] at h
          exact funnelScanAux_found h
  · simp only [hlt, ↓reduceIte] at h; cases h
termination_by t.layout.totalSteps - step

/-- If key `k` sits at step `sTarget ≥ step` with all `s' < sTarget` non-empty,
    early-exit `funnelScanAux` ALWAYS finds `k` (NEVER stops prematurely at an `.empty` slot!). -/
private theorem funnelScanAux_complete [DecidableEq K] {t : FunnelTable K V} (hwf : FunnelWF t)
    {k : K} {v : V} {step sTarget : Nat} {firstTomb : Option (Nat × Nat)}
    (hs1 : step ≤ sTarget) (hs2 : sTarget < t.layout.totalSteps)
    (hslot : t.slots[t.stepSlot k sTarget]'(t.stepSlot_lt_slots hwf k sTarget) = .occupied k v)
    (hpref : ∀ s', s' < sTarget → t.slots[t.stepSlot k s']'(t.stepSlot_lt_slots hwf k s') ≠ .empty) :
    (funnelScanAux t k step firstTomb).1.isSome = true := by
  unfold funnelScanAux
  have hlt : step < t.layout.totalSteps := by omega
  simp only [hlt, ↓reduceIte]
  have hg := t.stepSlot_lt_slots hwf k step
  rw [List.getElem?_eq_getElem hg]
  by_cases heqs : step = sTarget
  · subst heqs
    rw [hslot]; simp
  · cases hcur : t.slots[t.stepSlot k step]'hg with
    | empty =>
      exact absurd hcur (hpref step (by omega))
    | tombstone =>
      exact funnelScanAux_complete hwf (by omega) hs2 hslot hpref
    | occupied k' v' =>
      by_cases heqk : k' = k
      · subst heqk; simp
      · have hbe : (k' == k) = false := beq_false_of_ne heqk
        simp only [hbe, Bool.false_eq_true, ↓reduceIte]
        exact funnelScanAux_complete hwf (by omega) hs2 hslot hpref
termination_by t.layout.totalSteps - step

/-- Characterization of the placement slot returned by `funnelScanAux`:
    every step `s' < sPlace` is GUARANTEED non-empty (preserving `greedyPrefix` on insert!). -/
private theorem funnelScanAux_avail_spec [DecidableEq K] {t : FunnelTable K V} (hwf : FunnelWF t)
    {k : K} {step sPlace gIdx : Nat} {firstTomb : Option (Nat × Nat)}
    (hstep : step ≤ t.layout.totalSteps)
    (htomb : ∀ s0 g0, firstTomb = some (s0, g0) →
      s0 < step ∧ g0 = t.stepSlot k s0 ∧
      (∃ hg : g0 < t.slots.length, ¬(t.slots[g0].isOccupied = true)) ∧
      (∀ s', s' < s0 → t.slots[t.stepSlot k s']'(t.stepSlot_lt_slots hwf k s') ≠ .empty))
    (hpre : ∀ s', s' < step → t.slots[t.stepSlot k s']'(t.stepSlot_lt_slots hwf k s') ≠ .empty)
    (h : funnelScanAux t k step firstTomb = (none, some (sPlace, gIdx))) :
    sPlace < t.layout.totalSteps ∧
    gIdx = t.stepSlot k sPlace ∧
    (∃ hg : gIdx < t.slots.length, ¬(t.slots[gIdx].isOccupied = true)) ∧
    (∀ s', s' < sPlace → t.slots[t.stepSlot k s']'(t.stepSlot_lt_slots hwf k s') ≠ .empty) := by
  unfold funnelScanAux at h
  by_cases hlt : step < t.layout.totalSteps
  · simp only [hlt, ↓reduceIte] at h
    have hg := t.stepSlot_lt_slots hwf k step
    rw [List.getElem?_eq_getElem hg] at h
    cases hcur : t.slots[t.stepSlot k step]'hg with
    | empty =>
      rw [hcur] at h
      cases hft : firstTomb with
      | some p =>
        rw [hft] at h
        injection h with _ hopt
        injection hopt with hp
        rcases p with ⟨s0, g0⟩
        injection hp with hs hg0
        subst hs; subst hg0
        obtain ⟨hs0_lt, hgx, hfree, hp0⟩ := htomb s0 g0 hft
        exact ⟨by omega, hgx, hfree, hp0⟩
      | none =>
        rw [hft] at h
        injection h with _ hopt
        injection hopt with hp
        injection hp with hs hg0
        subst hs; subst hg0
        exact ⟨hlt, rfl, ⟨hg, by rw [hcur]; simp [Slot.isOccupied]⟩, hpre⟩
    | tombstone =>
      rw [hcur] at h
      have hpre' : ∀ s', s' < step + 1 → t.slots[t.stepSlot k s']'(t.stepSlot_lt_slots hwf k s') ≠ .empty := by
        intro s' hs'
        by_cases heq : s' = step
        · subst heq; rw [hcur]; intro hc; cases hc
        · exact hpre s' (by omega)
      cases hft : firstTomb with
      | some p =>
        rw [hft] at h
        dsimp only at h
        refine funnelScanAux_avail_spec hwf (by omega) ?_ hpre' h
        intro s0 g0 heq
        obtain ⟨hs0_lt, hgx, hfree, hp0⟩ := htomb s0 g0 (by rw [hft, heq])
        exact ⟨by omega, hgx, hfree, hp0⟩
      | none =>
        rw [hft] at h
        dsimp only at h
        refine funnelScanAux_avail_spec hwf (by omega) ?_ hpre' h
        intro s0 g0 heq
        injection heq with hp
        injection hp with hs hg0
        subst hs; subst hg0
        exact ⟨by omega, rfl, ⟨hg, by rw [hcur]; simp [Slot.isOccupied]⟩, hpre⟩
    | occupied k' v' =>
      rw [hcur] at h
      by_cases heq : k' = k
      · subst heq; simp at h
      · have hbe : (k' == k) = false := beq_false_of_ne heq
        simp only [hbe, Bool.false_eq_true, ↓reduceIte] at h
        have hpre' : ∀ s', s' < step + 1 → t.slots[t.stepSlot k s']'(t.stepSlot_lt_slots hwf k s') ≠ .empty := by
          intro s' hs'
          by_cases hse : s' = step
          · subst hse; rw [hcur]; intro hc; cases hc
          · exact hpre s' (by omega)
        refine funnelScanAux_avail_spec hwf (by omega) ?_ hpre' h
        intro s0 g0 hft
        obtain ⟨hs0_lt, hgx, hfree, hp0⟩ := htomb s0 g0 hft
        exact ⟨by omega, hgx, hfree, hp0⟩
  · simp only [hlt, ↓reduceIte] at h
    injection h with _ hft
    obtain ⟨hs0_lt, hgx, hfree, hp0⟩ := htomb sPlace gIdx hft
    exact ⟨by omega, hgx, hfree, hp0⟩
termination_by t.layout.totalSteps - step

/-- **Exact Funnel Early-Exit Lookup Theorem**:
    `t.lookup k` (stopping immediately at first `.empty`) equals ground-truth `flatLookup t.slots k`! -/
theorem funnel_lookup_eq_flatLookup [DecidableEq K] {t : FunnelTable K V}
    (hwf : FunnelWF t) (k : K) :
    t.lookup k = flatLookup t.slots k := by
  unfold FunnelTable.lookup FunnelTable.findSlot
  cases hsc : funnelScanAux t k 0 none with
  | mk found avail =>
    dsimp only
    cases found with
    | some idx =>
      dsimp only
      obtain ⟨hi, v, hslot⟩ := funnelScanAux_found hsc
      rw [List.getElem?_eq_getElem hi, hslot]
      exact (flatLookup_eq_some_of_getElem hwf.noDup hi hslot).symm
    | none =>
      symm
      rw [flatLookup_eq_none_iff]
      intro idx hi v hslot
      obtain ⟨s, hs, hidx_eq, hpref⟩ := hwf.greedyPrefix idx hi k v hslot
      have hslot' : t.slots[t.stepSlot k s]'(t.stepSlot_lt_slots hwf k s) = .occupied k v := by
        simpa [← hidx_eq] using hslot
      have hpref' : ∀ s', s' < s → t.slots[t.stepSlot k s']'(t.stepSlot_lt_slots hwf k s') ≠ .empty := by
        intro s' hs'
        obtain ⟨_, hne⟩ := hpref s' hs'
        exact hne
      have hsome := funnelScanAux_complete (firstTomb := none) hwf (Nat.zero_le _) hs hslot' hpref'
      rw [hsc] at hsome; simp at hsome

/-- **Funnel Hashing No-Reordering Theorem**:
    Inserting or updating key `k` NEVER moves or alters any existing occupied slot for any `k' ≠ k`! -/
theorem funnel_insert_noReordering [DecidableEq K] {t : FunnelTable K V}
    (hwf : FunnelWF t) (k : K) (v : V) :
    PreservesOtherLiveSlots t.slots (t.insert k v).slots k := by
  unfold FunnelTable.insert
  cases hsc : funnelScanAux t k 0 none with
  | mk found avail =>
    cases found with
    | some idx =>
      obtain ⟨hi, vOld, hslot⟩ := funnelScanAux_found hsc
      exact (set_update_preserves_noDup hwf.noDup hi hslot).2
    | none =>
      cases avail with
      | none => exact ⟨rfl, fun _ _ _ _ hs _ => hs⟩
      | some pair =>
        rcases pair with ⟨sPlace, gIdx⟩
        obtain ⟨_, _, ⟨hg, hfree⟩, _⟩ :=
          funnelScanAux_avail_spec hwf (Nat.zero_le _) (fun _ _ h => by cases h) (fun _ h => by omega) hsc
        have hfresh : ∀ j (hj : j < t.slots.length) v', t.slots[j] ≠ .occupied k v' := by
          have hlup := funnel_lookup_eq_flatLookup hwf k
          unfold FunnelTable.lookup FunnelTable.findSlot at hlup
          rw [hsc] at hlup
          exact flatLookup_eq_none_iff.mp hlup.symm
        exact (set_occupied_preserves_noDup hwf.noDup hg hfree hfresh).2

/-- Helper: replacing any slot with `.occupied` or `.tombstone` NEVER turns a non-empty slot into `.empty`! -/
private theorem set_nonEmpty_preserves_nonEmpty {t : Table K V} {pos idx : Nat}
    {s : Slot K V} (hs : s ≠ .empty)
    (hi : idx < t.length) (hne : t[idx] ≠ .empty) :
    (t.set pos s)[idx]'(by simp [hi]) ≠ .empty := by
  by_cases h : idx = pos
  · subst h; rw [List.getElem_set_self]; exact hs
  · rw [List.getElem_set_ne (by omega)]; exact hne

/-- **Funnel Hashing Insert Well-Formedness & Greedy Prefix Preservation Theorem**. -/
theorem funnel_insert_preserves_wf [DecidableEq K] {t : FunnelTable K V}
    (hwf : FunnelWF t) (k : K) (v : V) :
    FunnelWF (t.insert k v) := by
  unfold FunnelTable.insert
  cases hsc : funnelScanAux t k 0 none with
  | mk found avail =>
    cases found with
    | some idx =>
      obtain ⟨hi, vOld, hslot⟩ := funnelScanAux_found hsc
      exact {
        beta_pos := hwf.beta_pos
        buckets_pos := hwf.buckets_pos
        special_pos := hwf.special_pos
        slots_len := by simp [hwf.slots_len]
        bucketHash_bounds := hwf.bucketHash_bounds
        specialProbe_bounds := hwf.specialProbe_bounds
        noDup := (set_update_preserves_noDup (vNew := v) hwf.noDup hi hslot).1
        greedyPrefix := by
          intro j hj k' v' hcur
          simp only [List.length_set] at hj
          by_cases hje : j = idx
          · subst hje
            rw [List.getElem_set_self] at hcur; cases hcur
            obtain ⟨s, hs, hidx_eq, hpref⟩ := hwf.greedyPrefix j hi k vOld hslot
            refine ⟨s, hs, hidx_eq, ?_⟩
            intro s' hs'
            obtain ⟨h', hne⟩ := hpref s' hs'
            exact ⟨by simp only [List.length_set]; exact h', set_nonEmpty_preserves_nonEmpty (by intro h; cases h) h' hne⟩
          · rw [List.getElem_set_ne (by omega)] at hcur
            obtain ⟨s, hs, hidx_eq, hpref⟩ := hwf.greedyPrefix j hj k' v' hcur
            refine ⟨s, hs, hidx_eq, ?_⟩
            intro s' hs'
            obtain ⟨h', hne⟩ := hpref s' hs'
            exact ⟨by simp only [List.length_set]; exact h', set_nonEmpty_preserves_nonEmpty (by intro h; cases h) h' hne⟩
      }
    | none =>
      cases avail with
      | none => exact hwf
      | some pair =>
        rcases pair with ⟨sPlace, gIdx⟩
        obtain ⟨hsPlace, hgx, ⟨hg, hfree⟩, hprefNew⟩ :=
          funnelScanAux_avail_spec hwf (Nat.zero_le _) (fun _ _ h => by cases h) (fun _ h => by omega) hsc
        have hfresh : ∀ j (hj : j < t.slots.length) v', t.slots[j] ≠ .occupied k v' := by
          have hlup := funnel_lookup_eq_flatLookup hwf k
          unfold FunnelTable.lookup FunnelTable.findSlot at hlup
          rw [hsc] at hlup
          exact flatLookup_eq_none_iff.mp hlup.symm
        exact {
          beta_pos := hwf.beta_pos
          buckets_pos := hwf.buckets_pos
          special_pos := hwf.special_pos
          slots_len := by simp [hwf.slots_len]
          bucketHash_bounds := hwf.bucketHash_bounds
          specialProbe_bounds := hwf.specialProbe_bounds
          noDup := (set_occupied_preserves_noDup (v := v) hwf.noDup hg hfree hfresh).1
          greedyPrefix := by
            intro j hj k' v' hcur
            simp only [List.length_set] at hj
            by_cases hje : j = gIdx
            · subst hje
              rw [List.getElem_set_self] at hcur; cases hcur
              refine ⟨sPlace, hsPlace, hgx, ?_⟩
              intro s' hs'
              have h' := t.stepSlot_lt_slots hwf k s'
              exact ⟨by simp only [List.length_set]; exact h', set_nonEmpty_preserves_nonEmpty (by intro h; cases h) h' (hprefNew s' hs')⟩
            · rw [List.getElem_set_ne (by omega)] at hcur
              obtain ⟨s, hs, hidx_eq, hpref⟩ := hwf.greedyPrefix j hj k' v' hcur
              refine ⟨s, hs, hidx_eq, ?_⟩
              intro s' hs'
              obtain ⟨h', hne⟩ := hpref s' hs'
              exact ⟨by simp only [List.length_set]; exact h', set_nonEmpty_preserves_nonEmpty (by intro h; cases h) h' hne⟩
        }

theorem funnel_lookup_insert_self [DecidableEq K] {t : FunnelTable K V}
    (hwf : FunnelWF t) {k : K} {v : V}
    (hnotFull : (funnelScanAux t k 0 none).1.isSome = true ∨ (funnelScanAux t k 0 none).2.isSome = true) :
    (t.insert k v).lookup k = some v := by
  have hwf' := funnel_insert_preserves_wf hwf k v
  rw [funnel_lookup_eq_flatLookup hwf']
  unfold FunnelTable.insert
  cases hsc : funnelScanAux t k 0 none with
  | mk found avail =>
    cases found with
    | some idx =>
      obtain ⟨hi, vOld, hslot⟩ := funnelScanAux_found hsc
      have hnd' := (set_update_preserves_noDup (vNew := v) hwf.noDup hi hslot).1
      exact flatLookup_eq_some_of_getElem (idx := idx) hnd' (by simp [hi]) (List.getElem_set_self (by simp [hi]))
    | none =>
      cases avail with
      | none =>
        rw [hsc] at hnotFull; simp at hnotFull
      | some pair =>
        rcases pair with ⟨sPlace, gIdx⟩
        obtain ⟨_, _, ⟨hg, hfree⟩, _⟩ :=
          funnelScanAux_avail_spec hwf (Nat.zero_le _) (fun _ _ h => by cases h) (fun _ h => by omega) hsc
        have hfresh : ∀ j (hj : j < t.slots.length) v', t.slots[j] ≠ .occupied k v' := by
          have hlup := funnel_lookup_eq_flatLookup hwf k
          unfold FunnelTable.lookup FunnelTable.findSlot at hlup; rw [hsc] at hlup
          exact flatLookup_eq_none_iff.mp hlup.symm
        have hnd' := (set_occupied_preserves_noDup (v := v) hwf.noDup hg hfree hfresh).1
        exact flatLookup_eq_some_of_getElem (idx := gIdx) hnd' (by simp [hg]) (List.getElem_set_self (by simp [hg]))

theorem funnel_lookup_insert_other [DecidableEq K] {t : FunnelTable K V}
    (hwf : FunnelWF t) {k k' : K} (hne : k' ≠ k) (v : V) :
    (t.insert k v).lookup k' = t.lookup k' := by
  have hwf' := funnel_insert_preserves_wf hwf k v
  rw [funnel_lookup_eq_flatLookup hwf', funnel_lookup_eq_flatLookup hwf]
  obtain ⟨hlen, hpres⟩ := funnel_insert_noReordering hwf k v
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
    unfold FunnelTable.insert
    cases hsc : funnelScanAux t k 0 none with
    | mk found avail =>
      cases found with
      | some p =>
        rw [flatLookup_eq_none_iff]
        intro idx hi v' hslot
        simp only [List.length_set] at hi
        by_cases hidx : idx = p
        · subst hidx; rw [List.getElem_set_self] at hslot; cases hslot; exact hne rfl
        · rw [List.getElem_set_ne (by omega)] at hslot; exact hflat idx hi v' hslot
      | none =>
        cases avail with
        | none => rw [flatLookup_eq_none_iff]; exact hflat
        | some pair =>
          rcases pair with ⟨_, gIdx⟩
          rw [flatLookup_eq_none_iff]
          intro idx hi v' hslot
          simp only [List.length_set] at hi
          by_cases hidx : idx = gIdx
          · subst hidx; rw [List.getElem_set_self] at hslot; cases hslot; exact hne rfl
          · rw [List.getElem_set_ne (by omega)] at hslot; exact hflat idx hi v' hslot

/-- **Funnel Hashing Delete Well-Formedness (Tombstone Preserves Greedy Prefix!) & No-Reordering**. -/
theorem funnel_delete_preserves_wf [DecidableEq K] {t : FunnelTable K V}
    (hwf : FunnelWF t) (k : K) :
    FunnelWF (t.delete k) ∧ PreservesOtherLiveSlots t.slots (t.delete k).slots k := by
  unfold FunnelTable.delete FunnelTable.findSlot
  cases hsc : funnelScanAux t k 0 none with
  | mk found avail =>
    dsimp only
    cases found with
    | none =>
      exact ⟨hwf, ⟨rfl, fun _ _ _ _ hs _ => hs⟩⟩
    | some idx =>
      obtain ⟨hi, vOld, hslot⟩ := funnelScanAux_found hsc
      obtain ⟨hnd', hpres⟩ := set_tombstone_preserves_noDup hwf.noDup hi hslot
      refine ⟨{
        beta_pos := hwf.beta_pos
        buckets_pos := hwf.buckets_pos
        special_pos := hwf.special_pos
        slots_len := by simp [hwf.slots_len]
        bucketHash_bounds := hwf.bucketHash_bounds
        specialProbe_bounds := hwf.specialProbe_bounds
        noDup := hnd'
        greedyPrefix := by
          intro j hj k' v' hcur
          simp only [List.length_set] at hj
          by_cases hje : j = idx
          · subst hje; rw [List.getElem_set_self] at hcur; cases hcur
          · rw [List.getElem_set_ne (by omega)] at hcur
            obtain ⟨s, hs, hidx_eq, hpref⟩ := hwf.greedyPrefix j hj k' v' hcur
            refine ⟨s, hs, hidx_eq, ?_⟩
            intro s' hs'
            obtain ⟨h', hne⟩ := hpref s' hs'
            exact ⟨by simp only [List.length_set]; exact h', set_nonEmpty_preserves_nonEmpty (by intro h; cases h) h' hne⟩
      }, hpres⟩

theorem funnel_lookup_delete_self [DecidableEq K] {t : FunnelTable K V}
    (hwf : FunnelWF t) (k : K) :
    (t.delete k).lookup k = none := by
  have hwf' := (funnel_delete_preserves_wf hwf k).1
  rw [funnel_lookup_eq_flatLookup hwf', flatLookup_eq_none_iff]
  unfold FunnelTable.delete FunnelTable.findSlot
  cases hsc : funnelScanAux t k 0 none with
  | mk found avail =>
    dsimp only
    cases found with
    | none =>
      have hlup := funnel_lookup_eq_flatLookup hwf k
      unfold FunnelTable.lookup FunnelTable.findSlot at hlup; rw [hsc] at hlup
      exact flatLookup_eq_none_iff.mp hlup.symm
    | some idx =>
      obtain ⟨hi, vOld, hslot⟩ := funnelScanAux_found hsc
      intro j hj v' hcur
      simp only [List.length_set] at hj
      by_cases hje : j = idx
      · subst hje; rw [List.getElem_set_self] at hcur; cases hcur
      · rw [List.getElem_set_ne (by omega)] at hcur
        exact hje (hwf.noDup j idx hj hi k v' vOld hcur hslot)

theorem funnel_lookup_delete_other [DecidableEq K] {t : FunnelTable K V}
    (hwf : FunnelWF t) {k k' : K} (hne : k' ≠ k) :
    (t.delete k).lookup k' = t.lookup k' := by
  obtain ⟨hwf', hlen, hpres⟩ := funnel_delete_preserves_wf hwf k
  rw [funnel_lookup_eq_flatLookup hwf', funnel_lookup_eq_flatLookup hwf]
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
    unfold FunnelTable.delete FunnelTable.findSlot
    cases hsc : funnelScanAux t k 0 none with
    | mk found avail =>
      dsimp only
      cases found with
      | none => rw [flatLookup_eq_none_iff]; exact hflat
      | some p =>
        rw [flatLookup_eq_none_iff]
        intro idx hi v' hslot
        simp only [List.length_set] at hi
        by_cases hidx : idx = p
        · subst hidx; rw [List.getElem_set_self] at hslot; cases hslot
        · rw [List.getElem_set_ne (by omega)] at hslot; exact hflat idx hi v' hslot

end OpenAddr

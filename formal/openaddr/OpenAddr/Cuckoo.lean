/-
  OpenAddr/Cuckoo.lean

  Machine-checked Lean 4 formal model of 8-slot Bucketed 2-Choice Cuckoo Hashing
  (`CuckooHashMap`) with tombstone-free deletion and lazy overflow stash, contrasting
  **Reordering** open addressing (strictly <= 2 bucket probes worst-case even at 90%+ load)
  against the No-Reordering Elastic and Funnel models (`Elastic.lean`, `Funnel.lean`).

  Main theorems (0 `sorry`s, standard Lean 4 axioms only):
  1. `cuckoo_h2_disjoint_empty`: 8-bit H2 tags `1..255` never collide with `CTRL_EMPTY = 0`.
  2. `cuckooOtherBucket_involutive`: alternating between `b1` and `b2` is an involution.
  3. `cuckoo_empty_wf`: empty table + empty stash satisfies `CuckooWF`.
  4. `cuckoo_lookup_eq_model`: 2-bucket lookup (`scan b1`, `scan b2`, `stash`) matches
     the full ground-truth model (strictly <= 2 bucket probes worst-case, zero tombstones).
  5. `cuckoo_kick_sound`: multi-step cuckoo eviction/reordering loop preserves `CuckooWF`,
     binds the newly inserted key, and preserves every other key's lookup!
  6. `cuckoo_insert_preserves_wf`, `cuckoo_lookup_insert_self`, `cuckoo_lookup_insert_other`.
  7. `cuckoo_delete_preserves_wf`, `cuckoo_lookup_delete_self`, `cuckoo_lookup_delete_other`
     (tombstone-free deletion clearing directly to `Slot.empty`).
-/

import OpenAddr.Table
import OpenAddr.Optimized

namespace OpenAddr

/-! ### 0. Helper on `flatLookup` -/

private theorem exists_getElem_of_flatLookup_eq_some [DecidableEq K] {t : Table K V} {k : K} {v : V}
    (hf : flatLookup t k = some v) :
    ∃ idx, ∃ hi : idx < t.length, t[idx] = .occupied k v := by
  induction t with
  | nil => simp [flatLookup] at hf
  | cons s rest ih =>
    cases s with
    | empty =>
      obtain ⟨idx, hi, hslot⟩ := ih hf
      exact ⟨idx + 1, Nat.succ_lt_succ hi, hslot⟩
    | tombstone =>
      obtain ⟨idx, hi, hslot⟩ := ih hf
      exact ⟨idx + 1, Nat.succ_lt_succ hi, hslot⟩
    | occupied k0 v0 =>
      simp only [flatLookup] at hf
      by_cases heq : k0 = k
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hf
        subst hf
        exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      · have hbe : (k0 == k) = false := beq_false_of_ne heq
        simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hf
        obtain ⟨idx, hi, hslot⟩ := ih hf
        exact ⟨idx + 1, Nat.succ_lt_succ hi, hslot⟩

private theorem lt_length_of_getElem?_eq_some {α : Type} {l : List α} {i : Nat} {a : α}
    (h : l[i]? = some a) : i < l.length := by
  cases Nat.lt_or_ge i l.length with
  | inl hlt => exact hlt
  | inr hge =>
    rw [List.getElem?_eq_none hge] at h
    cases h

/-! ### 1. Bit-Level Tag & Alternate-Bucket Lemmas -/

def CUCKOO_CTRL_EMPTY : Nat := 0

theorem cuckoo_h2_disjoint_empty {tag : Nat} (h1 : 1 ≤ tag) (h2 : tag ≤ 255) :
    tag ≠ CUCKOO_CTRL_EMPTY := by
  unfold CUCKOO_CTRL_EMPTY
  omega

/-- Switches a key from its current bucket `cur ∈ {b1, b2}` to the alternate bucket. -/
def cuckooOtherBucket (b1 b2 cur : Nat) : Nat :=
  if cur == b1 then b2 else b1

theorem cuckooOtherBucket_mem {b1 b2 cur : Nat} :
    cuckooOtherBucket b1 b2 cur = b1 ∨ cuckooOtherBucket b1 b2 cur = b2 := by
  unfold cuckooOtherBucket
  by_cases h : cur = b1
  · simp [h]
  · simp [h]

theorem cuckooOtherBucket_involutive {b1 b2 cur : Nat}
    (hne : b1 ≠ b2) (hmem : cur = b1 ∨ cur = b2) :
    cuckooOtherBucket b1 b2 (cuckooOtherBucket b1 b2 cur) = cur := by
  unfold cuckooOtherBucket
  rcases hmem with rfl | rfl
  · simp [Ne.symm hne]
  · simp [Ne.symm hne]

/-! ### 2. Bucketed Cuckoo Configuration, Stash & Well-Formedness -/

structure CuckooConfig where
  numBuckets : Nat
  bucketSize : Nat
  hBucketsPos : 0 < numBuckets
  hBucketPos : 0 < bucketSize

def CuckooConfig.cap (cfg : CuckooConfig) : Nat :=
  cfg.numBuckets * cfg.bucketSize

theorem CuckooConfig.cap_pos (cfg : CuckooConfig) : 0 < cfg.cap :=
  Nat.mul_pos cfg.hBucketsPos cfg.hBucketPos

def cuckooSlot (cfg : CuckooConfig) (b lane : Nat) : Nat :=
  b * cfg.bucketSize + lane

theorem cuckooSlot_lt_cap (cfg : CuckooConfig) {b lane : Nat}
    (hb : b < cfg.numBuckets) (hl : lane < cfg.bucketSize) :
    cuckooSlot cfg b lane < cfg.cap := by
  unfold cuckooSlot CuckooConfig.cap
  have h1 : (b + 1) * cfg.bucketSize ≤ cfg.numBuckets * cfg.bucketSize :=
    Nat.mul_le_mul_right cfg.bucketSize (Nat.succ_le_of_lt hb)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem cuckooSlot_div (cfg : CuckooConfig) {b lane : Nat} (hl : lane < cfg.bucketSize) :
    cuckooSlot cfg b lane / cfg.bucketSize = b := by
  unfold cuckooSlot
  rw [Nat.mul_comm, Nat.mul_add_div cfg.hBucketPos, Nat.div_eq_of_lt hl, Nat.add_zero]

theorem cuckooSlot_mod (cfg : CuckooConfig) {b lane : Nat} (hl : lane < cfg.bucketSize) :
    cuckooSlot cfg b lane % cfg.bucketSize = lane := by
  unfold cuckooSlot
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]

theorem cuckooSlot_inj (cfg : CuckooConfig) {b1 b2 l1 l2 : Nat}
    (hl1 : l1 < cfg.bucketSize) (hl2 : l2 < cfg.bucketSize)
    (heq : cuckooSlot cfg b1 l1 = cuckooSlot cfg b2 l2) :
    b1 = b2 ∧ l1 = l2 := by
  have hd : cuckooSlot cfg b1 l1 / cfg.bucketSize = cuckooSlot cfg b2 l2 / cfg.bucketSize :=
    congrArg (· / cfg.bucketSize) heq
  have hm : cuckooSlot cfg b1 l1 % cfg.bucketSize = cuckooSlot cfg b2 l2 % cfg.bucketSize :=
    congrArg (· % cfg.bucketSize) heq
  rw [cuckooSlot_div cfg hl1, cuckooSlot_div cfg hl2] at hd
  rw [cuckooSlot_mod cfg hl1, cuckooSlot_mod cfg hl2] at hm
  exact ⟨hd, hm⟩

/-! #### Stash Operations & Lemmas -/

def stashLookup [DecidableEq K] (stash : List (K × V)) (k : K) : Option V :=
  match stash with
  | [] => none
  | (k', v') :: rest => if k' == k then some v' else stashLookup rest k

def stashDelete [DecidableEq K] (stash : List (K × V)) (k : K) : List (K × V) :=
  match stash with
  | [] => []
  | (k', v') :: rest => if k' == k then stashDelete rest k else (k', v') :: stashDelete rest k

def stashUpdate [DecidableEq K] (stash : List (K × V)) (k : K) (v : V) : List (K × V) :=
  match stash with
  | [] => [(k, v)]
  | (k', v') :: rest => if k' == k then (k, v) :: rest else (k', v') :: stashUpdate rest k v

def StashNoDup (stash : List (K × V)) : Prop :=
  match stash with
  | [] => True
  | (k, _) :: rest => (∀ p ∈ rest, p.1 ≠ k) ∧ StashNoDup rest

theorem stashLookup_eq_none_of_forall [DecidableEq K] {stash : List (K × V)} {k : K}
    (h : ∀ p ∈ stash, p.1 ≠ k) : stashLookup stash k = none := by
  induction stash with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k0, v0⟩
    have hne : k0 ≠ k := h (k0, v0) (List.mem_cons_self ..)
    have hbe : (k0 == k) = false := beq_false_of_ne hne
    simp only [stashLookup, hbe, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem mem_of_stashLookup_eq_some [DecidableEq K] {stash : List (K × V)} {k : K} {v : V}
    (h : stashLookup stash k = some v) : (k, v) ∈ stash := by
  induction stash with
  | nil => simp [stashLookup] at h
  | cons hd rest ih =>
    rcases hd with ⟨k0, v0⟩
    simp only [stashLookup] at h
    by_cases heq : k0 = k
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    · have hbe : (k0 == k) = false := beq_false_of_ne heq
      simp only [hbe, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem stashLookup_update_self [DecidableEq K] (stash : List (K × V)) (k : K) (v : V) :
    stashLookup (stashUpdate stash k v) k = some v := by
  induction stash with
  | nil => simp [stashUpdate, stashLookup]
  | cons hd rest ih =>
    rcases hd with ⟨k0, v0⟩
    by_cases heq : k0 = k
    · subst heq
      simp [stashUpdate, stashLookup]
    · have hbe : (k0 == k) = false := beq_false_of_ne heq
      simp [stashUpdate, stashLookup, hbe, ih]

theorem stashLookup_update_other [DecidableEq K] (stash : List (K × V)) {k k' : K} (v : V)
    (hne : k' ≠ k) :
    stashLookup (stashUpdate stash k v) k' = stashLookup stash k' := by
  induction stash with
  | nil =>
    have hbe : (k == k') = false := beq_false_of_ne (Ne.symm hne)
    simp [stashUpdate, stashLookup, hbe]
  | cons hd rest ih =>
    rcases hd with ⟨k0, v0⟩
    by_cases h0 : k0 = k
    · subst h0
      have hbe : (k0 == k') = false := beq_false_of_ne (Ne.symm hne)
      simp [stashUpdate, stashLookup, hbe]
    · have hbe0 : (k0 == k) = false := beq_false_of_ne h0
      by_cases h1 : k0 = k'
      · subst h1
        simp [stashUpdate, stashLookup, hbe0]
      · have hbe1 : (k0 == k') = false := beq_false_of_ne h1
        simp [stashUpdate, stashLookup, hbe0, hbe1, ih]

theorem mem_stashUpdate_iff [DecidableEq K] {stash : List (K × V)} {k : K} {v : V} {p : K × V} :
    p ∈ stashUpdate stash k v → p.1 = k ∨ p ∈ stash := by
  induction stash with
  | nil =>
    simp only [stashUpdate, List.mem_singleton]
    intro hp
    left
    exact congrArg Prod.fst hp
  | cons hd rest ih =>
    rcases hd with ⟨k0, v0⟩
    by_cases h0 : k0 = k
    · subst h0
      simp only [stashUpdate, beq_self_eq_true, ↓reduceIte, List.mem_cons]
      intro hp
      rcases hp with rfl | hmem
      · left; rfl
      · right; exact Or.inr hmem
    · have hbe0 : (k0 == k) = false := beq_false_of_ne h0
      simp only [stashUpdate, hbe0, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      intro hp
      rcases hp with rfl | hmem
      · right; exact Or.inl rfl
      · rcases ih hmem with h1 | h2
        · left; exact h1
        · right; exact Or.inr h2

theorem stashUpdate_preserves_noDup [DecidableEq K] {stash : List (K × V)}
    (hnd : StashNoDup stash) (k : K) (v : V) :
    StashNoDup (stashUpdate stash k v) := by
  induction stash with
  | nil =>
    simp [stashUpdate, StashNoDup]
  | cons hd rest ih =>
    rcases hd with ⟨k0, v0⟩
    rcases hnd with ⟨hnot, hnd_rest⟩
    by_cases h0 : k0 = k
    · subst h0
      simp only [stashUpdate, beq_self_eq_true, ↓reduceIte, StashNoDup]
      exact ⟨hnot, hnd_rest⟩
    · have hbe0 : (k0 == k) = false := beq_false_of_ne h0
      simp only [stashUpdate, hbe0, Bool.false_eq_true, ↓reduceIte, StashNoDup]
      refine ⟨?_, ih hnd_rest⟩
      intro p hp
      rcases mem_stashUpdate_iff hp with heq | hmem
      · rw [heq]; exact Ne.symm h0
      · exact hnot p hmem

theorem stashLookup_delete_self [DecidableEq K] (stash : List (K × V)) (k : K) :
    stashLookup (stashDelete stash k) k = none := by
  induction stash with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k0, v0⟩
    by_cases h0 : k0 = k
    · subst h0
      simp [stashDelete, ih]
    · have hbe : (k0 == k) = false := beq_false_of_ne h0
      simp [stashDelete, stashLookup, hbe, ih]

theorem stashLookup_delete_other [DecidableEq K] (stash : List (K × V)) {k k' : K}
    (hne : k' ≠ k) :
    stashLookup (stashDelete stash k) k' = stashLookup stash k' := by
  induction stash with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k0, v0⟩
    by_cases h0 : k0 = k
    · subst h0
      have hbe' : (k0 == k') = false := beq_false_of_ne (Ne.symm hne)
      simp [stashDelete, stashLookup, hbe', ih]
    · have hbe0 : (k0 == k) = false := beq_false_of_ne h0
      by_cases h1 : k0 = k'
      · subst h1
        simp [stashDelete, stashLookup, hbe0]
      · have hbe1 : (k0 == k') = false := beq_false_of_ne h1
        simp [stashDelete, stashLookup, hbe0, hbe1, ih]

theorem mem_of_mem_stashDelete [DecidableEq K] {stash : List (K × V)} {k : K} {p : K × V}
    (hp : p ∈ stashDelete stash k) : p ∈ stash ∧ p.1 ≠ k := by
  induction stash with
  | nil => simp [stashDelete] at hp
  | cons hd rest ih =>
    rcases hd with ⟨k0, v0⟩
    by_cases h0 : k0 = k
    · subst h0
      simp only [stashDelete, beq_self_eq_true, ↓reduceIte] at hp
      obtain ⟨hm, hne⟩ := ih hp
      exact ⟨List.mem_cons_of_mem _ hm, hne⟩
    · have hbe0 : (k0 == k) = false := beq_false_of_ne h0
      simp only [stashDelete, hbe0, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact ⟨List.mem_cons_self .., h0⟩
      · obtain ⟨hm, hne⟩ := ih hmem
        exact ⟨List.mem_cons_of_mem _ hm, hne⟩

theorem stashDelete_preserves_noDup [DecidableEq K] {stash : List (K × V)}
    (hnd : StashNoDup stash) (k : K) :
    StashNoDup (stashDelete stash k) := by
  induction stash with
  | nil => simp [stashDelete, StashNoDup]
  | cons hd rest ih =>
    rcases hd with ⟨k0, v0⟩
    rcases hnd with ⟨hnot, hnd_rest⟩
    by_cases h0 : k0 = k
    · subst h0
      simp only [stashDelete, beq_self_eq_true, ↓reduceIte]
      exact ih hnd_rest
    · have hbe0 : (k0 == k) = false := beq_false_of_ne h0
      simp only [stashDelete, hbe0, Bool.false_eq_true, ↓reduceIte, StashNoDup]
      refine ⟨?_, ih hnd_rest⟩
      intro p hp
      exact hnot p (mem_of_mem_stashDelete hp).1

/-! ### 3. Cuckoo State, Well-Formedness & 2-Bucket Lookup Soundness -/

structure CuckooState (K V : Type) where
  table : Table K V
  stash : List (K × V)

/-- Full ground-truth lookup across the entire table + stash. -/
def cuckooModelLookup [DecidableEq K] (st : CuckooState K V) (k : K) : Option V :=
  match flatLookup st.table k with
  | some v => some v
  | none => stashLookup st.stash k

/-- Well-formedness invariant for 2-choice bucketed Cuckoo hashing (tombstone-free + disjoint stash). -/
structure CuckooWF (cfg : CuckooConfig) (b1 b2 : K → Nat) (st : CuckooState K V) : Prop where
  lenEq : st.table.length = cfg.cap
  noDup : NoDupKeys st.table
  noTombstones : ∀ idx (hi : idx < st.table.length), st.table[idx] ≠ .tombstone
  inTwoBuckets : ∀ idx (hi : idx < st.table.length) k v,
    st.table[idx] = .occupied k v →
      (idx / cfg.bucketSize = b1 k ∨ idx / cfg.bucketSize = b2 k)
  stashNoDup : StashNoDup st.stash
  stashDisjoint : ∀ p ∈ st.stash, ∀ idx (hi : idx < st.table.length) v,
    st.table[idx] ≠ .occupied p.1 v

/-- Valid hash pair: both `b1 k` and `b2 k` lie in `[0, cfg.numBuckets)`. -/
def ValidCuckooHashes (cfg : CuckooConfig) (b1 b2 : K → Nat) : Prop :=
  ∀ k, b1 k < cfg.numBuckets ∧ b2 k < cfg.numBuckets

def cuckooEmpty (cfg : CuckooConfig) : CuckooState K V :=
  ⟨List.replicate cfg.cap .empty, []⟩

theorem cuckoo_empty_wf (cfg : CuckooConfig) (b1 b2 : K → Nat) :
    CuckooWF cfg b1 b2 (cuckooEmpty cfg : CuckooState K V) := by
  refine ⟨List.length_replicate, ?_, ?_, ?_, trivial, ?_⟩
  · intro i j hi _ k v1 _ h1 _
    simp [cuckooEmpty] at h1
  · intro idx hi
    simp [cuckooEmpty]
  · intro idx hi k v hocc
    simp [cuckooEmpty] at hocc
  · intro p hp
    cases hp

/-- Scans lanes `lane .. cfg.bucketSize - 1` inside bucket `b` for key `k`. -/
def bucketFindKey [DecidableEq K] (cfg : CuckooConfig) (t : Table K V)
    (b : Nat) (k : K) (lane : Nat := 0) : Option (Nat × V) :=
  if lane < cfg.bucketSize then
    let s := cuckooSlot cfg b lane
    match t[s]? with
    | some (.occupied k' v') =>
      if k' == k then some (s, v') else bucketFindKey cfg t b k (lane + 1)
    | _ => bucketFindKey cfg t b k (lane + 1)
  else none
termination_by cfg.bucketSize - lane

/-- Finds the first `.empty` lane in bucket `b`. -/
def bucketFindEmpty (cfg : CuckooConfig) (t : Table K V)
    (b : Nat) (lane : Nat := 0) : Option Nat :=
  if lane < cfg.bucketSize then
    let s := cuckooSlot cfg b lane
    match t[s]? with
    | some .empty => some s
    | _ => bucketFindEmpty cfg t b (lane + 1)
  else none
termination_by cfg.bucketSize - lane

theorem bucketFindKey_some_spec [DecidableEq K] {cfg : CuckooConfig} {t : Table K V}
    {b : Nat} {k : K} {lane s : Nat} {v : V}
    (hf : bucketFindKey cfg t b k lane = some (s, v)) :
    ∃ hs : s < t.length, t[s] = .occupied k v ∧ s / cfg.bucketSize = b := by
  unfold bucketFindKey at hf
  split at hf
  · rename_i hl
    dsimp only at hf
    cases hg : t[cuckooSlot cfg b lane]? with
    | none =>
      rw [hg] at hf
      exact bucketFindKey_some_spec hf
    | some sl =>
      rw [hg] at hf
      cases sl with
      | empty => exact bucketFindKey_some_spec hf
      | tombstone => exact bucketFindKey_some_spec hf
      | occupied k' v' =>
        dsimp only at hf
        by_cases heq : k' = k
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf
          rcases hf with ⟨rfl, rfl⟩
          have hs : cuckooSlot cfg b lane < t.length := lt_length_of_getElem?_eq_some hg
          rw [List.getElem?_eq_getElem hs] at hg
          exact ⟨hs, Option.some.inj hg, cuckooSlot_div cfg hl⟩
        · have hbe : (k' == k) = false := beq_false_of_ne heq
          simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hf
          exact bucketFindKey_some_spec hf
  · cases hf
termination_by cfg.bucketSize - lane

theorem bucketFindKey_none_spec [DecidableEq K] {cfg : CuckooConfig} {t : Table K V}
    (hlen : t.length = cfg.cap) {b : Nat} (hb : b < cfg.numBuckets) {k : K} {lane : Nat}
    (hf : bucketFindKey cfg t b k lane = none) :
    ∀ l (_ : lane ≤ l) (hl : l < cfg.bucketSize) v,
      t[cuckooSlot cfg b l]'(by rw [hlen]; exact cuckooSlot_lt_cap cfg hb hl) ≠ .occupied k v := by
  intro l hle hl v
  unfold bucketFindKey at hf
  by_cases hlt : lane < cfg.bucketSize
  · simp only [hlt, ↓reduceIte] at hf
    have hs : cuckooSlot cfg b lane < t.length := by
      rw [hlen]; exact cuckooSlot_lt_cap cfg hb hlt
    rw [List.getElem?_eq_getElem hs] at hf
    by_cases hlEq : l = lane
    · subst hlEq
      cases hslot : t[cuckooSlot cfg b l] with
      | empty => simp
      | tombstone => simp
      | occupied k' v' =>
        rw [hslot] at hf
        dsimp only at hf
        by_cases heq : k' = k
        · subst heq; simp at hf
        · simp [heq]
    · have hlt2 : lane + 1 ≤ l := by omega
      cases hslot : t[cuckooSlot cfg b lane] with
      | empty =>
        rw [hslot] at hf
        exact bucketFindKey_none_spec hlen hb hf l hlt2 hl v
      | tombstone =>
        rw [hslot] at hf
        exact bucketFindKey_none_spec hlen hb hf l hlt2 hl v
      | occupied k' v' =>
        rw [hslot] at hf
        dsimp only at hf
        by_cases heq : k' = k
        · subst heq; simp at hf
        · have hbe : (k' == k) = false := beq_false_of_ne heq
          simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hf
          exact bucketFindKey_none_spec hlen hb hf l hlt2 hl v
  · omega
termination_by cfg.bucketSize - lane

theorem bucketFindEmpty_some_spec {cfg : CuckooConfig} {t : Table K V} {b lane s : Nat}
    (hf : bucketFindEmpty cfg t b lane = some s) :
    ∃ hs : s < t.length, t[s] = .empty ∧ s / cfg.bucketSize = b := by
  unfold bucketFindEmpty at hf
  split at hf
  · rename_i hl
    dsimp only at hf
    cases hg : t[cuckooSlot cfg b lane]? with
    | none =>
      rw [hg] at hf
      exact bucketFindEmpty_some_spec hf
    | some sl =>
      rw [hg] at hf
      cases sl with
      | empty =>
        simp only [Option.some.injEq] at hf
        subst hf
        have hs : cuckooSlot cfg b lane < t.length := lt_length_of_getElem?_eq_some hg
        rw [List.getElem?_eq_getElem hs] at hg
        exact ⟨hs, Option.some.inj hg, cuckooSlot_div cfg hl⟩
      | tombstone => exact bucketFindEmpty_some_spec hf
      | occupied _ _ => exact bucketFindEmpty_some_spec hf
  · cases hf
termination_by cfg.bucketSize - lane

/-- **Strictly ≤ 2-bucket Cuckoo lookup**: checks `b1 k`, then `b2 k`, then `stash`. -/
def cuckooLookup [DecidableEq K] (cfg : CuckooConfig) (b1 b2 : K → Nat)
    (st : CuckooState K V) (k : K) : Option V :=
  match bucketFindKey cfg st.table (b1 k) k with
  | some (_, v) => some v
  | none =>
    match bucketFindKey cfg st.table (b2 k) k with
    | some (_, v) => some v
    | none => stashLookup st.stash k

/-- Helper: if `bucketFindKey` misses in both `b1 k` and `b2 k`, then `k` is absent from `st.table`. -/
private theorem tableFresh_of_both_buckets_none [DecidableEq K] {cfg : CuckooConfig} {b1 b2 : K → Nat}
    (hh : ValidCuckooHashes cfg b1 b2) {st : CuckooState K V} (hwf : CuckooWF cfg b1 b2 st)
    {k : K}
    (h1 : bucketFindKey cfg st.table (b1 k) k = none)
    (h2 : bucketFindKey cfg st.table (b2 k) k = none) :
    ∀ idx (hi : idx < st.table.length) v, st.table[idx] ≠ .occupied k v := by
  intro idx hi v hocc
  have hdiv := hwf.inTwoBuckets idx hi k v hocc
  have hmod : idx % cfg.bucketSize < cfg.bucketSize := Nat.mod_lt idx cfg.hBucketPos
  have hrecon : cuckooSlot cfg (idx / cfg.bucketSize) (idx % cfg.bucketSize) = idx := by
    unfold cuckooSlot
    have := Nat.div_add_mod idx cfg.bucketSize
    rw [Nat.mul_comm]
    omega
  rcases hdiv with hd1 | hd2
  · have hno := bucketFindKey_none_spec hwf.lenEq (hh k).1 h1
      (idx % cfg.bucketSize) (Nat.zero_le _) hmod v
    have hidxEq : cuckooSlot cfg (b1 k) (idx % cfg.bucketSize) = idx := by
      rw [← hd1]; exact hrecon
    simp only [hidxEq] at hno
    exact hno hocc
  · have hno := bucketFindKey_none_spec hwf.lenEq (hh k).2 h2
      (idx % cfg.bucketSize) (Nat.zero_le _) hmod v
    have hidxEq : cuckooSlot cfg (b2 k) (idx % cfg.bucketSize) = idx := by
      rw [← hd2]; exact hrecon
    simp only [hidxEq] at hno
    exact hno hocc

/-- **2-Bucket Lookup Completeness & Soundness**:
    Under `CuckooWF`, scanning ONLY `b1 k` and `b2 k` (plus `stash`) matches `cuckooModelLookup`! -/
theorem cuckoo_lookup_eq_model [DecidableEq K] {cfg : CuckooConfig} {b1 b2 : K → Nat}
    (hh : ValidCuckooHashes cfg b1 b2) {st : CuckooState K V} (hwf : CuckooWF cfg b1 b2 st)
    (k : K) :
    cuckooLookup cfg b1 b2 st k = cuckooModelLookup st k := by
  unfold cuckooLookup cuckooModelLookup
  cases h1 : bucketFindKey cfg st.table (b1 k) k with
  | some p =>
    rcases p with ⟨s, v⟩
    obtain ⟨hs, hslot, _⟩ := bucketFindKey_some_spec h1
    rw [flatLookup_eq_some_of_getElem hwf.noDup hs hslot]
  | none =>
    cases h2 : bucketFindKey cfg st.table (b2 k) k with
    | some p =>
      rcases p with ⟨s, v⟩
      obtain ⟨hs, hslot, _⟩ := bucketFindKey_some_spec h2
      rw [flatLookup_eq_some_of_getElem hwf.noDup hs hslot]
    | none =>
      have hflatNone : flatLookup st.table k = none :=
        flatLookup_eq_none_iff.mpr (tableFresh_of_both_buckets_none hh hwf h1 h2)
      rw [hflatNone]

/-! ### 4. Cuckoo Reordering (Kick Loop) & Insert Soundness -/

/-- Helper: table contains no occupied slot for `k`. -/
def TableFresh (t : Table K V) (k : K) : Prop :=
  ∀ idx (hi : idx < t.length) v, t[idx] ≠ .occupied k v

/-- Helper: stash contains no pair with key `k`. -/
def StashFresh (stash : List (K × V)) (k : K) : Prop :=
  ∀ p ∈ stash, p.1 ≠ k

/-- Places a fresh key `(k, v)` into empty slot `s` (where `s / bucketSize ∈ {b1 k, b2 k}`). -/
private theorem placeEmpty_sound [DecidableEq K] {cfg : CuckooConfig} {b1 b2 : K → Nat}
    {st : CuckooState K V} (hwf : CuckooWF cfg b1 b2 st)
    {s : Nat} (hs : s < st.table.length) (hempty : st.table[s] = .empty)
    {k : K} {v : V}
    (hb : s / cfg.bucketSize = b1 k ∨ s / cfg.bucketSize = b2 k)
    (htf : TableFresh st.table k) (hsf : StashFresh st.stash k) :
    let st' : CuckooState K V := ⟨st.table.set s (.occupied k v), st.stash⟩
    CuckooWF cfg b1 b2 st' ∧
    cuckooModelLookup st' k = some v ∧
    ∀ k', k' ≠ k → cuckooModelLookup st' k' = cuckooModelLookup st k' := by
  intro st'
  have hfree : ¬(st.table[s].isOccupied = true) := by rw [hempty]; simp [Slot.isOccupied]
  obtain ⟨hnd', hpres⟩ := set_occupied_preserves_noDup hwf.noDup hs hfree htf
  have hwf' : CuckooWF cfg b1 b2 st' := by
    refine ⟨by simp [st', hwf.lenEq], hnd', ?_, ?_, hwf.stashNoDup, ?_⟩
    · intro idx hi
      by_cases he : idx = s
      · subst he; rw [List.getElem_set_self]; simp
      · rw [List.getElem_set_ne (Ne.symm he)]
        exact hwf.noTombstones idx (by simpa [st'] using hi)
    · intro idx hi k' v' hocc
      by_cases he : idx = s
      · subst he
        rw [List.getElem_set_self] at hocc
        cases hocc
        exact hb
      · rw [List.getElem_set_ne (Ne.symm he)] at hocc
        exact hwf.inTwoBuckets idx (by simpa [st'] using hi) k' v' hocc
    · intro p hp idx hi v' hocc
      by_cases he : idx = s
      · subst he
        rw [List.getElem_set_self] at hocc
        cases hocc
        exact hsf p hp rfl
      · rw [List.getElem_set_ne (Ne.symm he)] at hocc
        exact hwf.stashDisjoint p hp idx (by simpa [st'] using hi) v' hocc
  refine ⟨hwf', ?_, ?_⟩
  · unfold cuckooModelLookup
    have hs' : s < st'.table.length := by simpa [st'] using hs
    have hslot : st'.table[s] = .occupied k v := List.getElem_set_self hs'
    rw [flatLookup_eq_some_of_getElem hnd' hs' hslot]
  · intro k' hne
    unfold cuckooModelLookup
    have hfl : flatLookup st'.table k' = flatLookup st.table k' := by
      cases hf : flatLookup st.table k' with
      | some v' =>
        obtain ⟨idx, hi, hocc⟩ := exists_getElem_of_flatLookup_eq_some hf
        obtain ⟨hlen', hkeep⟩ := hpres
        have hocc' := hkeep idx hi k' v' hocc hne
        exact flatLookup_eq_some_of_getElem hnd' (by omega) hocc'
      | none =>
        rw [flatLookup_eq_none_iff] at hf ⊢
        intro idx hi v' hocc
        by_cases he : idx = s
        · subst he
          rw [List.getElem_set_self] at hocc
          cases hocc
          exact hne rfl
        · rw [List.getElem_set_ne (Ne.symm he)] at hocc
          exact hf idx (by simpa [st'] using hi) v' hocc
    rw [hfl]

/-- **Multi-step Cuckoo Reordering (Kick) Loop**:
    Inserts fresh `(k, v)` into `curBucket ∈ {b1 k, b2 k}`.
    - If `curBucket` has an empty slot, writes `(k, v)` there and stops.
    - Otherwise, if `fuel > 0`, evicts the occupant `(vk, vv)` from victim lane `pickLane fuel % bucketSize`,
      writes `(k, v)` into that slot, and recurses to re-place `(vk, vv)` in its alternate bucket
      `cuckooOtherBucket (b1 vk) (b2 vk) curBucket`!
    - If `fuel = 0`, parks `(k, v)` in the overflow stash (guaranteed termination!). -/
def cuckooKickLoop [DecidableEq K] (cfg : CuckooConfig) (b1 b2 : K → Nat)
    (pickLane : Nat → Nat) (fuel : Nat) (st : CuckooState K V)
    (curBucket : Nat) (k : K) (v : V) : CuckooState K V :=
  match bucketFindEmpty cfg st.table curBucket with
  | some s => ⟨st.table.set s (.occupied k v), st.stash⟩
  | none =>
    match fuel with
    | 0 => ⟨st.table, stashUpdate st.stash k v⟩
    | fuel' + 1 =>
      let lane := pickLane fuel' % cfg.bucketSize
      let s := cuckooSlot cfg curBucket lane
      match st.table[s]? with
      | some (.occupied vk vv) =>
        let stMid : CuckooState K V := ⟨st.table.set s (.occupied k v), st.stash⟩
        let nextBucket := cuckooOtherBucket (b1 vk) (b2 vk) curBucket
        cuckooKickLoop cfg b1 b2 pickLane fuel' stMid nextBucket vk vv
      | _ => ⟨st.table.set s (.occupied k v), st.stash⟩

/-- **Core Reordering Soundness Theorem (`cuckoo_kick_sound`)**:
    For ANY kick-chain length `fuel` and ANY victim-lane policy `pickLane`,
    `cuckooKickLoop` preserves `CuckooWF`, binds `k ↦ v`, and preserves the lookup
    of EVERY other key `k' ≠ k` (even keys evicted and relocated along the chain!). -/
theorem cuckoo_kick_sound [DecidableEq K] {cfg : CuckooConfig} {b1 b2 : K → Nat}
    (hh : ValidCuckooHashes cfg b1 b2) (pickLane : Nat → Nat)
    (fuel : Nat) (st : CuckooState K V) (curBucket : Nat) (k : K) (v : V)
    (hwf : CuckooWF cfg b1 b2 st)
    (hcur : curBucket = b1 k ∨ curBucket = b2 k)
    (htf : TableFresh st.table k)
    (hsf : StashFresh st.stash k) :
    let st' := cuckooKickLoop cfg b1 b2 pickLane fuel st curBucket k v
    CuckooWF cfg b1 b2 st' ∧
    cuckooModelLookup st' k = some v ∧
    ∀ k', k' ≠ k → cuckooModelLookup st' k' = cuckooModelLookup st k' := by
  induction fuel generalizing st curBucket k v with
  | zero =>
    unfold cuckooKickLoop
    cases hfe : bucketFindEmpty cfg st.table curBucket with
    | some s =>
      obtain ⟨hs, hempty, hdiv⟩ := bucketFindEmpty_some_spec hfe
      exact placeEmpty_sound hwf hs hempty (by rw [hdiv]; exact hcur) htf hsf
    | none =>
      dsimp only
      have hwf' : CuckooWF cfg b1 b2 ⟨st.table, stashUpdate st.stash k v⟩ := by
        refine ⟨hwf.lenEq, hwf.noDup, hwf.noTombstones, hwf.inTwoBuckets,
          stashUpdate_preserves_noDup hwf.stashNoDup k v, ?_⟩
        intro p hp idx hi v' hocc
        rcases mem_stashUpdate_iff hp with heq | hmem
        · rw [heq] at hocc; exact htf idx hi v' hocc
        · exact hwf.stashDisjoint p hmem idx hi v' hocc
      refine ⟨hwf', ?_, ?_⟩
      · unfold cuckooModelLookup
        have hfn : flatLookup st.table k = none := flatLookup_eq_none_iff.mpr htf
        rw [hfn, stashLookup_update_self]
      · intro k' hne
        unfold cuckooModelLookup
        cases flatLookup st.table k' with
        | some v' => rfl
        | none => exact stashLookup_update_other st.stash v hne
  | succ fuel' ih =>
    unfold cuckooKickLoop
    cases hfe : bucketFindEmpty cfg st.table curBucket with
    | some s =>
      obtain ⟨hs, hempty, hdiv⟩ := bucketFindEmpty_some_spec hfe
      exact placeEmpty_sound hwf hs hempty (by rw [hdiv]; exact hcur) htf hsf
    | none =>
      dsimp only
      have hcurLt : curBucket < cfg.numBuckets := by
        rcases hcur with rfl | rfl
        · exact (hh k).1
        · exact (hh k).2
      have hlane : pickLane fuel' % cfg.bucketSize < cfg.bucketSize :=
        Nat.mod_lt _ cfg.hBucketPos
      let s := cuckooSlot cfg curBucket (pickLane fuel' % cfg.bucketSize)
      have hs : s < st.table.length := by
        rw [hwf.lenEq]; exact cuckooSlot_lt_cap cfg hcurLt hlane
      have hdivS : s / cfg.bucketSize = curBucket := cuckooSlot_div cfg hlane
      change CuckooWF cfg b1 b2 (match st.table[s]? with | some (.occupied vk vv) => _ | _ => _) ∧ _
      rw [List.getElem?_eq_getElem hs]
      cases hslot : st.table[s] with
      | empty =>
        exact placeEmpty_sound hwf hs hslot (by rw [hdivS]; exact hcur) htf hsf
      | tombstone =>
        exact absurd hslot (hwf.noTombstones s hs)
      | occupied vk vv =>
        dsimp only
        have hvkNe : vk ≠ k := by
          intro heq
          subst heq
          exact htf s hs vv hslot
        let stMid : CuckooState K V := ⟨st.table.set s (.occupied k v), st.stash⟩
        have hndMid : NoDupKeys stMid.table := by
          intro i j hi hj k0 v1 v2 h1 h2
          simp only [stMid, List.length_set] at hi hj
          by_cases his : i = s <;> by_cases hjs : j = s
          · omega
          · subst his
            rw [List.getElem_set_self] at h1
            rw [List.getElem_set_ne (Ne.symm hjs)] at h2
            cases h1
            exact absurd h2 (htf j hj v2)
          · subst hjs
            rw [List.getElem_set_ne (Ne.symm his)] at h1
            rw [List.getElem_set_self] at h2
            cases h2
            exact absurd h1 (htf i hi v1)
          · rw [List.getElem_set_ne (Ne.symm his)] at h1
            rw [List.getElem_set_ne (Ne.symm hjs)] at h2
            exact hwf.noDup i j hi hj k0 v1 v2 h1 h2
        have hwfMid : CuckooWF cfg b1 b2 stMid := by
          refine ⟨by simp [stMid, hwf.lenEq], hndMid, ?_, ?_, hwf.stashNoDup, ?_⟩
          · intro idx hi
            by_cases he : idx = s
            · subst he; rw [List.getElem_set_self]; simp
            · rw [List.getElem_set_ne (Ne.symm he)]
              exact hwf.noTombstones idx (by simpa [stMid] using hi)
          · intro idx hi k0 v0 hocc
            by_cases he : idx = s
            · subst he
              rw [List.getElem_set_self] at hocc
              cases hocc
              rw [hdivS]; exact hcur
            · rw [List.getElem_set_ne (Ne.symm he)] at hocc
              exact hwf.inTwoBuckets idx (by simpa [stMid] using hi) k0 v0 hocc
          · intro p hp idx hi v0 hocc
            by_cases he : idx = s
            · subst he
              rw [List.getElem_set_self] at hocc
              cases hocc
              exact hsf p hp rfl
            · rw [List.getElem_set_ne (Ne.symm he)] at hocc
              exact hwf.stashDisjoint p hp idx (by simpa [stMid] using hi) v0 hocc
        have htfVk : TableFresh stMid.table vk := by
          intro idx hi v0 hocc
          by_cases he : idx = s
          · subst he
            rw [List.getElem_set_self] at hocc
            cases hocc
            exact hvkNe rfl
          · rw [List.getElem_set_ne (Ne.symm he)] at hocc
            have heq := hwf.noDup idx s (by simpa [stMid] using hi) hs vk v0 vv hocc hslot
            exact he heq
        have hsfVk : StashFresh stMid.stash vk := by
          intro p hp heq
          have := hwf.stashDisjoint p hp s hs vv
          rw [heq] at this
          exact this hslot
        have hnext : cuckooOtherBucket (b1 vk) (b2 vk) curBucket = b1 vk ∨
                     cuckooOtherBucket (b1 vk) (b2 vk) curBucket = b2 vk :=
          cuckooOtherBucket_mem
        obtain ⟨hwfFinal, hvkFinal, hotherFinal⟩ :=
          ih stMid (cuckooOtherBucket (b1 vk) (b2 vk) curBucket) vk vv
            hwfMid hnext htfVk hsfVk
        refine ⟨hwfFinal, ?_, ?_⟩
        · -- Show `cuckooModelLookup stFinal k = some v`
          rw [hotherFinal k (Ne.symm hvkNe)]
          unfold cuckooModelLookup
          have hsMid : s < stMid.table.length := by simpa [stMid] using hs
          have hslotK : stMid.table[s] = .occupied k v := List.getElem_set_self hsMid
          rw [flatLookup_eq_some_of_getElem hndMid hsMid hslotK]
        · -- Show `∀ k' ≠ k, cuckooModelLookup stFinal k' = cuckooModelLookup st k'`
          intro k' hneK
          by_cases hkv : k' = vk
          · subst hkv
            rw [hvkFinal]
            unfold cuckooModelLookup
            rw [flatLookup_eq_some_of_getElem hwf.noDup hs hslot]
          · rw [hotherFinal k' hkv]
            unfold cuckooModelLookup
            have hfl : flatLookup stMid.table k' = flatLookup st.table k' := by
              cases hf : flatLookup st.table k' with
              | some v' =>
                obtain ⟨idx, hi, hocc⟩ := exists_getElem_of_flatLookup_eq_some hf
                have hidxNe : idx ≠ s := by
                  intro heq; subst heq
                  rw [hslot] at hocc; cases hocc
                  exact hkv rfl
                have hoccMid : stMid.table[idx]'(by simpa [stMid] using hi) = .occupied k' v' := by
                  rw [List.getElem_set_ne (Ne.symm hidxNe)]; exact hocc
                exact flatLookup_eq_some_of_getElem hndMid (by simpa [stMid] using hi) hoccMid
              | none =>
                rw [flatLookup_eq_none_iff] at hf ⊢
                intro idx hi v0 hocc
                by_cases he : idx = s
                · subst he
                  rw [List.getElem_set_self] at hocc
                  cases hocc
                  exact hneK rfl
                · rw [List.getElem_set_ne (Ne.symm he)] at hocc
                  exact hf idx (by simpa [stMid] using hi) v0 hocc
            rw [hfl]

/-- Full Cuckoo insert (update in place if present in `b1`/`b2`/`stash`, else primary-preferred
    placement in `b1` / `b2`, else `cuckooKickLoop`). -/
def cuckooInsert [DecidableEq K] (cfg : CuckooConfig) (b1 b2 : K → Nat)
    (pickLane : Nat → Nat) (maxKicks : Nat) (st : CuckooState K V) (k : K) (v : V) :
    CuckooState K V :=
  match bucketFindKey cfg st.table (b1 k) k with
  | some (s, _) => ⟨st.table.set s (.occupied k v), st.stash⟩
  | none =>
    match bucketFindKey cfg st.table (b2 k) k with
    | some (s, _) => ⟨st.table.set s (.occupied k v), st.stash⟩
    | none =>
      match stashLookup st.stash k with
      | some _ => ⟨st.table, stashUpdate st.stash k v⟩
      | none =>
        match bucketFindEmpty cfg st.table (b1 k) with
        | some s => ⟨st.table.set s (.occupied k v), st.stash⟩
        | none =>
          match bucketFindEmpty cfg st.table (b2 k) with
          | some s => ⟨st.table.set s (.occupied k v), st.stash⟩
          | none => cuckooKickLoop cfg b1 b2 pickLane maxKicks st (b1 k) k v

private theorem updateExisting_sound [DecidableEq K] {cfg : CuckooConfig} {b1 b2 : K → Nat}
    {st : CuckooState K V} (hwf : CuckooWF cfg b1 b2 st)
    {s : Nat} (hs : s < st.table.length) {k : K} {oldV newV : V}
    (hslot : st.table[s] = .occupied k oldV) :
    let st' : CuckooState K V := ⟨st.table.set s (.occupied k newV), st.stash⟩
    CuckooWF cfg b1 b2 st' ∧
    cuckooModelLookup st' k = some newV ∧
    ∀ k', k' ≠ k → cuckooModelLookup st' k' = cuckooModelLookup st k' := by
  intro st'
  have hnd' : NoDupKeys st'.table := by
    intro i j hi hj k0 v1 v2 h1 h2
    simp only [st', List.length_set] at hi hj
    by_cases his : i = s <;> by_cases hjs : j = s
    · omega
    · subst his
      rw [List.getElem_set_self] at h1
      rw [List.getElem_set_ne (Ne.symm hjs)] at h2
      cases h1
      have := hwf.noDup i j hs (by simpa [st'] using hj) k oldV v2 hslot h2
      omega
    · subst hjs
      rw [List.getElem_set_ne (Ne.symm his)] at h1
      rw [List.getElem_set_self] at h2
      cases h2
      have := hwf.noDup i j (by simpa [st'] using hi) hs k v1 oldV h1 hslot
      omega
    · rw [List.getElem_set_ne (Ne.symm his)] at h1
      rw [List.getElem_set_ne (Ne.symm hjs)] at h2
      exact hwf.noDup i j hi hj k0 v1 v2 h1 h2
  have hwf' : CuckooWF cfg b1 b2 st' := by
    refine ⟨by simp [st', hwf.lenEq], hnd', ?_, ?_, hwf.stashNoDup, ?_⟩
    · intro idx hi
      by_cases he : idx = s
      · subst he; rw [List.getElem_set_self]; simp
      · rw [List.getElem_set_ne (Ne.symm he)]
        exact hwf.noTombstones idx (by simpa [st'] using hi)
    · intro idx hi k0 v0 hocc
      by_cases he : idx = s
      · subst he
        rw [List.getElem_set_self] at hocc
        cases hocc
        exact hwf.inTwoBuckets idx hs k oldV hslot
      · rw [List.getElem_set_ne (Ne.symm he)] at hocc
        exact hwf.inTwoBuckets idx (by simpa [st'] using hi) k0 v0 hocc
    · intro p hp idx hi v0 hocc
      by_cases he : idx = s
      · subst he
        rw [List.getElem_set_self] at hocc
        cases hocc
        exact hwf.stashDisjoint p hp idx hs oldV hslot
      · rw [List.getElem_set_ne (Ne.symm he)] at hocc
        exact hwf.stashDisjoint p hp idx (by simpa [st'] using hi) v0 hocc
  refine ⟨hwf', ?_, ?_⟩
  · unfold cuckooModelLookup
    have hs' : s < st'.table.length := by simpa [st'] using hs
    have hslot' : st'.table[s] = .occupied k newV := List.getElem_set_self hs'
    rw [flatLookup_eq_some_of_getElem hnd' hs' hslot']
  · intro k' hne
    unfold cuckooModelLookup
    have hfl : flatLookup st'.table k' = flatLookup st.table k' := by
      cases hf : flatLookup st.table k' with
      | some v' =>
        obtain ⟨idx, hi, hocc⟩ := exists_getElem_of_flatLookup_eq_some hf
        have hidxNe : idx ≠ s := by
          intro heq; subst heq; rw [hslot] at hocc; cases hocc; exact hne rfl
        have hocc' : st'.table[idx]'(by simpa [st'] using hi) = .occupied k' v' := by
          rw [List.getElem_set_ne (Ne.symm hidxNe)]; exact hocc
        exact flatLookup_eq_some_of_getElem hnd' (by simpa [st'] using hi) hocc'
      | none =>
        rw [flatLookup_eq_none_iff] at hf ⊢
        intro idx hi v0 hocc
        by_cases he : idx = s
        · subst he; rw [List.getElem_set_self] at hocc; cases hocc; exact hne rfl
        · rw [List.getElem_set_ne (Ne.symm he)] at hocc
          exact hf idx (by simpa [st'] using hi) v0 hocc
    rw [hfl]

private theorem cuckooInsert_sound [DecidableEq K] {cfg : CuckooConfig} {b1 b2 : K → Nat}
    (hh : ValidCuckooHashes cfg b1 b2) (pickLane : Nat → Nat) (maxKicks : Nat)
    {st : CuckooState K V} (hwf : CuckooWF cfg b1 b2 st) (k : K) (v : V) :
    let st' := cuckooInsert cfg b1 b2 pickLane maxKicks st k v
    CuckooWF cfg b1 b2 st' ∧
    cuckooModelLookup st' k = some v ∧
    ∀ k', k' ≠ k → cuckooModelLookup st' k' = cuckooModelLookup st k' := by
  unfold cuckooInsert
  cases h1 : bucketFindKey cfg st.table (b1 k) k with
  | some p =>
    rcases p with ⟨s, oldV⟩
    obtain ⟨hs, hslot, _⟩ := bucketFindKey_some_spec h1
    exact updateExisting_sound hwf hs hslot
  | none =>
    cases h2 : bucketFindKey cfg st.table (b2 k) k with
    | some p =>
      rcases p with ⟨s, oldV⟩
      obtain ⟨hs, hslot, _⟩ := bucketFindKey_some_spec h2
      exact updateExisting_sound hwf hs hslot
    | none =>
      have htf : TableFresh st.table k :=
        tableFresh_of_both_buckets_none hh hwf h1 h2
      cases hst : stashLookup st.stash k with
      | some _ =>
        dsimp only
        have hwf' : CuckooWF cfg b1 b2 ⟨st.table, stashUpdate st.stash k v⟩ := by
          refine ⟨hwf.lenEq, hwf.noDup, hwf.noTombstones, hwf.inTwoBuckets,
            stashUpdate_preserves_noDup hwf.stashNoDup k v, ?_⟩
          intro p hp idx hi v0 hocc
          rcases mem_stashUpdate_iff hp with heq | hmem
          · rw [heq] at hocc; exact htf idx hi v0 hocc
          · exact hwf.stashDisjoint p hmem idx hi v0 hocc
        refine ⟨hwf', ?_, ?_⟩
        · unfold cuckooModelLookup
          rw [flatLookup_eq_none_iff.mpr htf, stashLookup_update_self]
        · intro k' hne
          unfold cuckooModelLookup
          cases flatLookup st.table k' with
          | some _ => rfl
          | none => exact stashLookup_update_other st.stash v hne
      | none =>
        have hsf : StashFresh st.stash k := by
          intro p hp heq
          -- Since stashLookup st.stash k = none, k cannot be in st.stash!
          have hmem_none : ∀ l : List (K × V), stashLookup l k = none → ∀ q ∈ l, q.1 ≠ k := by
            intro l hl q hq
            induction l with
            | nil => cases hq
            | cons hd rest ih =>
              rcases hd with ⟨k0, v0⟩
              simp only [stashLookup] at hl
              by_cases h0 : k0 = k
              · subst h0; simp at hl
              · have hbe : (k0 == k) = false := beq_false_of_ne h0
                simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hl
                rcases List.mem_cons.mp hq with rfl | hmr
                · exact h0
                · exact ih hl hmr
          exact hmem_none st.stash hst p hp heq
        cases he1 : bucketFindEmpty cfg st.table (b1 k) with
        | some s =>
          obtain ⟨hs, hempty, hdiv⟩ := bucketFindEmpty_some_spec he1
          exact placeEmpty_sound hwf hs hempty (Or.inl hdiv) htf hsf
        | none =>
          cases he2 : bucketFindEmpty cfg st.table (b2 k) with
          | some s =>
            obtain ⟨hs, hempty, hdiv⟩ := bucketFindEmpty_some_spec he2
            exact placeEmpty_sound hwf hs hempty (Or.inr hdiv) htf hsf
          | none =>
            exact cuckoo_kick_sound hh pickLane maxKicks st (b1 k) k v hwf (Or.inl rfl) htf hsf

theorem cuckoo_insert_preserves_wf [DecidableEq K] {cfg : CuckooConfig} {b1 b2 : K → Nat}
    (hh : ValidCuckooHashes cfg b1 b2) (pickLane : Nat → Nat) (maxKicks : Nat)
    {st : CuckooState K V} (hwf : CuckooWF cfg b1 b2 st) (k : K) (v : V) :
    CuckooWF cfg b1 b2 (cuckooInsert cfg b1 b2 pickLane maxKicks st k v) :=
  (cuckooInsert_sound hh pickLane maxKicks hwf k v).1

theorem cuckoo_lookup_insert_self [DecidableEq K] {cfg : CuckooConfig} {b1 b2 : K → Nat}
    (hh : ValidCuckooHashes cfg b1 b2) (pickLane : Nat → Nat) (maxKicks : Nat)
    {st : CuckooState K V} (hwf : CuckooWF cfg b1 b2 st) (k : K) (v : V) :
    cuckooLookup cfg b1 b2 (cuckooInsert cfg b1 b2 pickLane maxKicks st k v) k = some v := by
  have hs := cuckooInsert_sound hh pickLane maxKicks hwf k v
  rw [cuckoo_lookup_eq_model hh hs.1]
  exact hs.2.1

theorem cuckoo_lookup_insert_other [DecidableEq K] {cfg : CuckooConfig} {b1 b2 : K → Nat}
    (hh : ValidCuckooHashes cfg b1 b2) (pickLane : Nat → Nat) (maxKicks : Nat)
    {st : CuckooState K V} (hwf : CuckooWF cfg b1 b2 st) {k k' : K} (v : V) (hne : k' ≠ k) :
    cuckooLookup cfg b1 b2 (cuckooInsert cfg b1 b2 pickLane maxKicks st k v) k' =
      cuckooLookup cfg b1 b2 st k' := by
  have hs := cuckooInsert_sound hh pickLane maxKicks hwf k v
  rw [cuckoo_lookup_eq_model hh hs.1, cuckoo_lookup_eq_model hh hwf]
  exact hs.2.2 k' hne

/-! ### 5. Tombstone-Free Deletion Soundness -/

/-- **Tombstone-Free Cuckoo Delete**: clears slot directly to `Slot.empty` (zero tombstones!). -/
def cuckooDelete [DecidableEq K] (cfg : CuckooConfig) (b1 b2 : K → Nat)
    (st : CuckooState K V) (k : K) : CuckooState K V :=
  match bucketFindKey cfg st.table (b1 k) k with
  | some (s, _) => ⟨st.table.set s .empty, st.stash⟩
  | none =>
    match bucketFindKey cfg st.table (b2 k) k with
    | some (s, _) => ⟨st.table.set s .empty, st.stash⟩
    | none => ⟨st.table, stashDelete st.stash k⟩

private theorem clearSlot_sound [DecidableEq K] {cfg : CuckooConfig} {b1 b2 : K → Nat}
    {st : CuckooState K V} (hwf : CuckooWF cfg b1 b2 st)
    {s : Nat} (hs : s < st.table.length) {k : K} {oldV : V}
    (hslot : st.table[s] = .occupied k oldV) :
    let st' : CuckooState K V := ⟨st.table.set s .empty, st.stash⟩
    CuckooWF cfg b1 b2 st' ∧
    cuckooModelLookup st' k = none ∧
    ∀ k', k' ≠ k → cuckooModelLookup st' k' = cuckooModelLookup st k' := by
  intro st'
  have hnd' : NoDupKeys st'.table := by
    intro i j hi hj k0 v1 v2 h1 h2
    simp only [st', List.length_set] at hi hj
    have his : i ≠ s := by intro he; subst he; rw [List.getElem_set_self] at h1; cases h1
    have hjs : j ≠ s := by intro he; subst he; rw [List.getElem_set_self] at h2; cases h2
    rw [List.getElem_set_ne (Ne.symm his)] at h1
    rw [List.getElem_set_ne (Ne.symm hjs)] at h2
    exact hwf.noDup i j hi hj k0 v1 v2 h1 h2
  have hwf' : CuckooWF cfg b1 b2 st' := by
    refine ⟨by simp [st', hwf.lenEq], hnd', ?_, ?_, hwf.stashNoDup, ?_⟩
    · intro idx hi
      by_cases he : idx = s
      · subst he; rw [List.getElem_set_self]; simp
      · rw [List.getElem_set_ne (Ne.symm he)]
        exact hwf.noTombstones idx (by simpa [st'] using hi)
    · intro idx hi k0 v0 hocc
      have he : idx ≠ s := by intro e; subst e; rw [List.getElem_set_self] at hocc; cases hocc
      rw [List.getElem_set_ne (Ne.symm he)] at hocc
      exact hwf.inTwoBuckets idx (by simpa [st'] using hi) k0 v0 hocc
    · intro p hp idx hi v0 hocc
      have he : idx ≠ s := by intro e; subst e; rw [List.getElem_set_self] at hocc; cases hocc
      rw [List.getElem_set_ne (Ne.symm he)] at hocc
      exact hwf.stashDisjoint p hp idx (by simpa [st'] using hi) v0 hocc
  refine ⟨hwf', ?_, ?_⟩
  · unfold cuckooModelLookup
    have hfn : flatLookup st'.table k = none := by
      rw [flatLookup_eq_none_iff]
      intro idx hi v0 hocc
      have he : idx ≠ s := by intro e; subst e; rw [List.getElem_set_self] at hocc; cases hocc
      rw [List.getElem_set_ne (Ne.symm he)] at hocc
      exact he (hwf.noDup idx s (by simpa [st'] using hi) hs k v0 oldV hocc hslot)
    have hsn : stashLookup st.stash k = none := by
      apply stashLookup_eq_none_of_forall
      intro p hp heq
      have := hwf.stashDisjoint p hp s hs oldV
      rw [heq] at this
      exact this hslot
    rw [hfn, hsn]
  · intro k' hne
    unfold cuckooModelLookup
    have hfl : flatLookup st'.table k' = flatLookup st.table k' := by
      cases hf : flatLookup st.table k' with
      | some v' =>
        obtain ⟨idx, hi, hocc⟩ := exists_getElem_of_flatLookup_eq_some hf
        have hidxNe : idx ≠ s := by
          intro e; subst e; rw [hslot] at hocc; cases hocc; exact hne rfl
        have hocc' : st'.table[idx]'(by simpa [st'] using hi) = .occupied k' v' := by
          rw [List.getElem_set_ne (Ne.symm hidxNe)]; exact hocc
        exact flatLookup_eq_some_of_getElem hnd' (by simpa [st'] using hi) hocc'
      | none =>
        rw [flatLookup_eq_none_iff] at hf ⊢
        intro idx hi v0 hocc
        have he : idx ≠ s := by intro e; subst e; rw [List.getElem_set_self] at hocc; cases hocc
        rw [List.getElem_set_ne (Ne.symm he)] at hocc
        exact hf idx (by simpa [st'] using hi) v0 hocc
    rw [hfl]

private theorem cuckooDelete_sound [DecidableEq K] {cfg : CuckooConfig} {b1 b2 : K → Nat}
    (hh : ValidCuckooHashes cfg b1 b2) {st : CuckooState K V} (hwf : CuckooWF cfg b1 b2 st)
    (k : K) :
    let st' := cuckooDelete cfg b1 b2 st k
    CuckooWF cfg b1 b2 st' ∧
    cuckooModelLookup st' k = none ∧
    ∀ k', k' ≠ k → cuckooModelLookup st' k' = cuckooModelLookup st k' := by
  unfold cuckooDelete
  cases h1 : bucketFindKey cfg st.table (b1 k) k with
  | some p =>
    rcases p with ⟨s, oldV⟩
    obtain ⟨hs, hslot, _⟩ := bucketFindKey_some_spec h1
    exact clearSlot_sound hwf hs hslot
  | none =>
    cases h2 : bucketFindKey cfg st.table (b2 k) k with
    | some p =>
      rcases p with ⟨s, oldV⟩
      obtain ⟨hs, hslot, _⟩ := bucketFindKey_some_spec h2
      exact clearSlot_sound hwf hs hslot
    | none =>
      dsimp only
      have htf : TableFresh st.table k :=
        tableFresh_of_both_buckets_none hh hwf h1 h2
      have hwf' : CuckooWF cfg b1 b2 ⟨st.table, stashDelete st.stash k⟩ := by
        refine ⟨hwf.lenEq, hwf.noDup, hwf.noTombstones, hwf.inTwoBuckets,
          stashDelete_preserves_noDup hwf.stashNoDup k, ?_⟩
        intro p hp idx hi v0 hocc
        exact hwf.stashDisjoint p (mem_of_mem_stashDelete hp).1 idx hi v0 hocc
      refine ⟨hwf', ?_, ?_⟩
      · unfold cuckooModelLookup
        rw [flatLookup_eq_none_iff.mpr htf, stashLookup_delete_self]
      · intro k' hne
        unfold cuckooModelLookup
        cases flatLookup st.table k' with
        | some _ => rfl
        | none => exact stashLookup_delete_other st.stash hne

theorem cuckoo_delete_preserves_wf [DecidableEq K] {cfg : CuckooConfig} {b1 b2 : K → Nat}
    (hh : ValidCuckooHashes cfg b1 b2) {st : CuckooState K V} (hwf : CuckooWF cfg b1 b2 st)
    (k : K) :
    CuckooWF cfg b1 b2 (cuckooDelete cfg b1 b2 st k) :=
  (cuckooDelete_sound hh hwf k).1

theorem cuckoo_lookup_delete_self [DecidableEq K] {cfg : CuckooConfig} {b1 b2 : K → Nat}
    (hh : ValidCuckooHashes cfg b1 b2) {st : CuckooState K V} (hwf : CuckooWF cfg b1 b2 st)
    (k : K) :
    cuckooLookup cfg b1 b2 (cuckooDelete cfg b1 b2 st k) k = none := by
  have hs := cuckooDelete_sound hh hwf k
  rw [cuckoo_lookup_eq_model hh hs.1]
  exact hs.2.1

theorem cuckoo_lookup_delete_other [DecidableEq K] {cfg : CuckooConfig} {b1 b2 : K → Nat}
    (hh : ValidCuckooHashes cfg b1 b2) {st : CuckooState K V} (hwf : CuckooWF cfg b1 b2 st)
    {k k' : K} (hne : k' ≠ k) :
    cuckooLookup cfg b1 b2 (cuckooDelete cfg b1 b2 st k) k' = cuckooLookup cfg b1 b2 st k' := by
  have hs := cuckooDelete_sound hh hwf k
  rw [cuckoo_lookup_eq_model hh hs.1, cuckoo_lookup_eq_model hh hwf]
  exact hs.2.2 k' hne

/-! ### 6. Executable `#guard` Sanity Checks (90.6% Load + Kicks + Deletes + Reinserts) -/

private def cuckooTestCfg : CuckooConfig := ⟨8, 8, by decide, by decide⟩
private def cuckooTestB1 (k : Nat) : Nat := ((k * 2654435761) >>> 24) % 8
private def cuckooTestB2 (k : Nat) : Nat :=
  let a := cuckooTestB1 k
  let b := ((k * 2246822519 + 13) >>> 24) % 8
  if b == a then (a + 1) % 8 else b

private def cuckooRunTest : Bool :=
  let st0 : CuckooState Nat Nat := cuckooEmpty cuckooTestCfg
  -- Insert 58 / 64 slots = 90.6% load (forces multi-step cuckoo kicks!)
  let st1 := (List.range 58).foldl (fun acc k =>
    cuckooInsert cuckooTestCfg cuckooTestB1 cuckooTestB2 (fun f => f * 3 + 1) 64 acc k (k * 10 + 7)) st0
  let okNoStash := st1.stash.isEmpty
  let ok1 := (List.range 58).all (fun k =>
    cuckooLookup cuckooTestCfg cuckooTestB1 cuckooTestB2 st1 k == some (k * 10 + 7))
  let okMiss := (List.range 20).all (fun k =>
    cuckooLookup cuckooTestCfg cuckooTestB1 cuckooTestB2 st1 (1000 + k) == none)
  -- Tombstone-free delete of half the keys
  let st2 := (List.range 29).foldl (fun acc k =>
    cuckooDelete cuckooTestCfg cuckooTestB1 cuckooTestB2 acc (k * 2)) st1
  let ok2 := (List.range 58).all (fun k =>
    cuckooLookup cuckooTestCfg cuckooTestB1 cuckooTestB2 st2 k ==
      (if k % 2 == 0 then none else some (k * 10 + 7)))
  -- Reinsert 15 keys with new values
  let st3 := (List.range 15).foldl (fun acc k =>
    cuckooInsert cuckooTestCfg cuckooTestB1 cuckooTestB2 (fun f => f * 5 + 3) 64 acc (k * 2) (k * 100)) st2
  let ok3 := (List.range 58).all (fun k =>
    let expected :=
      if k % 2 == 1 then some (k * 10 + 7)
      else if k < 30 then some ((k / 2) * 100)
      else none
    cuckooLookup cuckooTestCfg cuckooTestB1 cuckooTestB2 st3 k == expected)
  okNoStash && ok1 && okMiss && ok2 && ok3

#guard cuckooRunTest == true

end OpenAddr

/-
  Lsm.Bloom
  ---------
  Formal model of per-SSTable Bloom filter gating for LSM-Tree point lookups:
  proves zero false negatives (`bloom_no_false_negatives`) and exact equivalence
  of Bloom-gated SSTable lookups (`lookupRunWithBloom_eq`).
-/

import Lsm.Levels

namespace Lsm

/-- Abstract Bloom filter over `ByteKey` with hash family `hashes` and bitset `bits`. -/
structure BloomFilter where
  hashes : List (ByteKey → Nat)
  bits   : Nat → Bool

def emptyBloom (hashes : List (ByteKey → Nat)) : BloomFilter :=
  { hashes := hashes, bits := fun _ => false }

def insertKeyBloom (bf : BloomFilter) (k : ByteKey) : BloomFilter :=
  { bf with bits := fun idx => bf.bits idx || bf.hashes.any (fun h => h k == idx) }

def buildBloom {V : Type} (hashes : List (ByteKey → Nat)) (r : Run V) : BloomFilter :=
  r.foldl (fun bf p => insertKeyBloom bf p.1) (emptyBloom hashes)

def bloomMightContain (bf : BloomFilter) (k : ByteKey) : Bool :=
  bf.hashes.all (fun h => bf.bits (h k))

theorem insertKeyBloom_hashes (bf : BloomFilter) (k : ByteKey) :
    (insertKeyBloom bf k).hashes = bf.hashes := rfl

theorem insertKeyBloom_mono (bf : BloomFilter) (k : ByteKey) (idx : Nat)
    (h : bf.bits idx = true) : (insertKeyBloom bf k).bits idx = true := by
  simp [insertKeyBloom, h]

theorem insertKeyBloom_contains_self (bf : BloomFilter) (k : ByteKey) :
    bloomMightContain (insertKeyBloom bf k) k = true := by
  simp only [bloomMightContain, insertKeyBloom, List.all_eq_true, Bool.or_eq_true, List.any_eq_true]
  intro h hh
  exact Or.inr ⟨h, hh, beq_self_eq_true (h k)⟩

theorem bloomMightContain_mono (bf : BloomFilter) (k k' : ByteKey)
    (h : bloomMightContain bf k = true) :
    bloomMightContain (insertKeyBloom bf k') k = true := by
  simp only [bloomMightContain, List.all_eq_true] at h ⊢
  intro fn hfn
  exact insertKeyBloom_mono bf k' (fn k) (h fn hfn)

private theorem foldl_bloom_mono {V : Type} (r : Run V) (bf : BloomFilter) (k : ByteKey)
    (h : bloomMightContain bf k = true) :
    bloomMightContain (r.foldl (fun acc p => insertKeyBloom acc p.1) bf) k = true := by
  induction r generalizing bf with
  | nil => exact h
  | cons p rest ih =>
    simp only [List.foldl_cons]
    exact ih (insertKeyBloom bf p.1) (bloomMightContain_mono bf k p.1 h)

private theorem foldl_bloom_mem {V : Type} (r : Run V) (bf : BloomFilter) (k : ByteKey) (e : Entry V)
    (hmem : (k, e) ∈ r) :
    bloomMightContain (r.foldl (fun acc p => insertKeyBloom acc p.1) bf) k = true := by
  induction r generalizing bf with
  | nil => cases hmem
  | cons p rest ih =>
    simp only [List.foldl_cons, List.mem_cons] at hmem ⊢
    rcases hmem with rfl | htail
    · exact foldl_bloom_mono rest (insertKeyBloom bf k) k (insertKeyBloom_contains_self bf k)
    · exact ih (insertKeyBloom bf p.1) htail

theorem lookupRun_some_mem {V : Type} {r : Run V} {k : ByteKey} {e : Entry V}
    (h : lookupRun r k = some e) : (k, e) ∈ r := by
  induction r with
  | nil => simp [lookupRun] at h
  | cons p rest ih =>
    rcases p with ⟨k', e'⟩
    simp only [lookupRun] at h
    by_cases hk : k' = k
    · subst hk
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      simp
    · simp only [hk, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Zero false negatives: every key present in `r` passes `bloomMightContain`. -/
theorem bloom_no_false_negatives {V : Type} (hashes : List (ByteKey → Nat))
    {r : Run V} {k : ByteKey} {e : Entry V} (h : lookupRun r k = some e) :
    bloomMightContain (buildBloom hashes r) k = true :=
  foldl_bloom_mem r (emptyBloom hashes) k e (lookupRun_some_mem h)

def lookupRunWithBloom {V : Type} (hashes : List (ByteKey → Nat)) (r : Run V) (k : ByteKey) :
    Option (Entry V) :=
  if bloomMightContain (buildBloom hashes r) k then lookupRun r k else none

/-- Gating SSTable lookup behind its Bloom filter preserves exact lookup semantics. -/
theorem lookupRunWithBloom_eq {V : Type} (hashes : List (ByteKey → Nat))
    (r : Run V) (k : ByteKey) :
    lookupRunWithBloom hashes r k = lookupRun r k := by
  unfold lookupRunWithBloom
  cases h : lookupRun r k with
  | none =>
    cases bloomMightContain (buildBloom hashes r) k <;> rfl
  | some e =>
    have hb := bloom_no_false_negatives hashes h
    simp [hb]

end Lsm

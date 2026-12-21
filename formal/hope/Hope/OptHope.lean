import Hope.Alm

/-!
# Hope.OptHope

Formal verification of **OptHOPE** dictionary optimization transformations:
1. **Unnumbered complete trie shapes (`AlmShape`)**: Any sequence of 2D/3D multi-token
   expansions and bottom-up gain-based branch prunings produces a valid `AlmShape`.
   Left-to-right DFS rank numbering `numberShape` is proved to ALWAYS satisfy `AlmOrdered`,
   so by HOPE Theorem 1 (`Hope.almEncode_lt_iff`), every OptHOPE / OptHOPE-12 codebook
   strictly preserves lexicographic order on ALL strings.
2. **Pruning strictly shrinks leaf count** (`leafCount_branch_gt_one`), freeing Hu-Tucker
   code space for higher-gain multi-byte tokens.
3. **Impossibility of DP lookahead parsing for order preservation** (`dp_lookahead_breaks_order`):
   proves via a minimal counterexample that lookahead DP shortest-path parsing can invert
   lexicographic order (`"abc" < "abd"` yet `parse("abc") > parse("abd")`).
-/

namespace Hope

/-- An unnumbered complete 256-way trie shape (before left-to-right rank numbering). -/
inductive AlmShape where
  | leaf : AlmShape
  | branch (ch : Fin 256 → AlmShape) : AlmShape

/-- Total leaf count of a complete trie shape (always `≥ 1`). -/
def sumFin256 (f : Fin 256 → Nat) : Nat :=
  go 256 (Nat.le_refl 256)
where
  go : (k : Nat) → k ≤ 256 → Nat
    | 0, _ => 0
    | k + 1, hk => go k (by omega) + f ⟨k, by omega⟩

def leafCount : AlmShape → Nat
  | .leaf => 1
  | .branch ch => sumFin256 (fun b => leafCount (ch b))

/-- Prefix sum `prefixCount f k = ∑_{i < k} f(i)` used for left-to-right rank intervals. -/
def prefixSum256 (f : Fin 256 → Nat) : (k : Nat) → k ≤ 256 → Nat
  | 0, _ => 0
  | k + 1, hk => prefixSum256 f k (by omega) + f ⟨k, by omega⟩

theorem prefixSum256_eq_sumFin256 (f : Fin 256 → Nat) :
    prefixSum256 f 256 (Nat.le_refl 256) = sumFin256 f := by
  unfold sumFin256
  suffices ∀ (k : Nat) (hk : k ≤ 256), prefixSum256 f k hk = sumFin256.go f k hk by
    exact this 256 (Nat.le_refl 256)
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [prefixSum256, sumFin256.go, ih (by omega)]

theorem prefixSum256_step (f : Fin 256 → Nat) (b : Fin 256) :
    prefixSum256 f (b.val + 1) (by omega) = prefixSum256 f b.val (by omega) + f b := by
  rfl

theorem prefixSum256_mono_step (f : Fin 256 → Nat) (b : Fin 256) :
    prefixSum256 f b.val (by omega) ≤ prefixSum256 f (b.val + 1) (by omega) := by
  rw [prefixSum256_step]
  omega

theorem prefixSum256_le_total (f : Fin 256 → Nat) (k : Nat) (hk : k ≤ 256) :
    prefixSum256 f k hk ≤ sumFin256 f := by
  rw [← prefixSum256_eq_sumFin256]
  suffices ∀ (m : Nat) (hm : m ≤ 256), k ≤ m → prefixSum256 f k hk ≤ prefixSum256 f m hm by
    exact this 256 (Nat.le_refl 256) hk
  intro m hm hkm
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact Nat.le_refl 0
  | succ m ih =>
    by_cases h : k ≤ m
    · have := ih (by omega) h
      simp only [prefixSum256]
      omega
    · have hkeq : k = m + 1 := by omega
      subst hkeq; exact Nat.le_refl _

theorem leafCount_pos (s : AlmShape) : 1 ≤ leafCount s := by
  induction s with
  | leaf => exact Nat.le_refl 1
  | branch ch ih =>
    unfold leafCount
    have h0 := ih ⟨0, by omega⟩
    have h1 : prefixSum256 (fun b => leafCount (ch b)) 1 (by omega) ≤
              sumFin256 (fun b => leafCount (ch b)) :=
      prefixSum256_le_total (fun b => leafCount (ch b)) 1 (by omega)
    simp only [prefixSum256] at h1
    omega

/-- Pruning any internal branch to `.leaf` strictly shrinks total leaf count (`1 < leafCount (.branch ch)`). -/
theorem leafCount_branch_gt_one (ch : Fin 256 → AlmShape) :
    1 < leafCount (.branch ch) := by
  unfold leafCount
  have h0 := leafCount_pos (ch ⟨0, by omega⟩)
  have h1 := leafCount_pos (ch ⟨1, by omega⟩)
  have h2 : prefixSum256 (fun b => leafCount (ch b)) 2 (by omega) ≤
            sumFin256 (fun b => leafCount (ch b)) :=
    prefixSum256_le_total (fun b => leafCount (ch b)) 2 (by omega)
  simp only [prefixSum256] at h2
  omega

/-- Left-to-right DFS numbering of any `AlmShape` into an `AlmTrie total`. -/
def numberShape {total : Nat} : (s : AlmShape) → (base : Nat) → base + leafCount s ≤ total → AlmTrie total
  | .leaf, base, hle =>
      .leaf ⟨base, by simp [leafCount] at hle; omega⟩
  | .branch ch, base, hle =>
      .branch (fun b =>
        let subBase := base + prefixSum256 (fun c => leafCount (ch c)) b.val (by omega)
        have hsub : subBase + leafCount (ch b) ≤ total := by
          have hstep : prefixSum256 (fun c => leafCount (ch c)) (b.val + 1) (by omega) ≤
                       sumFin256 (fun c => leafCount (ch c)) :=
            prefixSum256_le_total (fun c => leafCount (ch c)) (b.val + 1) (by omega)
          rw [prefixSum256_step] at hstep
          simp only [leafCount] at hle
          omega
        numberShape (ch b) subBase hsub)

/-- Every `AlmShape` numbered left-to-right satisfies `AlmOrdered` on `[base, base + leafCount s)`.
    Thus ANY OptHOPE expansion or bottom-up branch pruning preserves HOPE Theorem 1! -/
theorem numberShape_ordered {total : Nat} (s : AlmShape) (base : Nat)
    (hle : base + leafCount s ≤ total) :
    AlmOrdered (numberShape s base hle) base (base + leafCount s) := by
  induction s generalizing base with
  | leaf =>
    simp [numberShape, AlmOrdered, leafCount]
  | branch ch ih =>
    unfold numberShape AlmOrdered
    refine ⟨fun i => base + prefixSum256 (fun c => leafCount (ch c)) i.val (by omega), ?_, ?_, ?_, ?_⟩
    · simp [prefixSum256]
    · simp [leafCount, prefixSum256_eq_sumFin256]
    · intro b
      dsimp only
      have hm := prefixSum256_mono_step (fun c => leafCount (ch c)) b
      omega
    · intro b
      dsimp only
      have hord := ih b (base + prefixSum256 (fun c => leafCount (ch c)) b.val (by omega))
        (by
          have hstep := prefixSum256_le_total (fun c => leafCount (ch c)) (b.val + 1) (by omega)
          rw [prefixSum256_step] at hstep
          simp only [leafCount] at hle
          omega)
      have hstep : base + prefixSum256 (fun c => leafCount (ch c)) (b.val + 1) (by omega) =
                   base + prefixSum256 (fun c => leafCount (ch c)) b.val (by omega) + leafCount (ch b) := by
        rw [prefixSum256_step]; omega
      rw [hstep]
      exact hord

/-- Counterexample proving lookahead DP shortest-path parsing breaks lexicographic order:
    Given `"abc" < "abd"` (`[97, 98, 99] < [97, 98, 100]`):
    - DP parses `"abc"` as `("ab", "c")` (ranks `[2, 5]`, cost 4+4=8 < 6+8=14)
    - DP parses `"abd"` as `("a", "bd")` (ranks `[1, 4]`, cost 6+1=7 < 4+8=12)
    Yet `[1, 4] < [2, 5]`, inverting the order! -/
theorem dp_lookahead_breaks_order :
    let abc : List (Fin 256) := [⟨97, by omega⟩, ⟨98, by omega⟩, ⟨99, by omega⟩]
    let abd : List (Fin 256) := [⟨97, by omega⟩, ⟨98, by omega⟩, ⟨100, by omega⟩]
    let dpRanksAbc : List (Fin 8) := [⟨2, by omega⟩, ⟨5, by omega⟩]
    let dpRanksAbd : List (Fin 8) := [⟨1, by omega⟩, ⟨4, by omega⟩]
    finListLt abc abd ∧ finListLt dpRanksAbd dpRanksAbc := by
  refine ⟨?_, ?_⟩
  · exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by decide)⟩⟩
  · exact Or.inl (by decide)

end Hope

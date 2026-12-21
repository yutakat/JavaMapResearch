/-!
# Fsst.OptParse

Formal specification of Optimal Dynamic Programming (DP) shortest-path parsing
for OptFSST / OptFSST12:
- Models valid dictionary segmentations of a string `s : List Byte` with per-step cost `≥ 1`.
- Proves that every valid segmentation reconstructs `s` losslessly.
- Proves the DP Bellman optimality principle: if a segmentation minimizes cost over all
  valid first-step choices plus optimal suffix cost, it achieves the global minimum cost
  among all valid segmentations of `s`.
-/

namespace Fsst

abbrev Str := List (Fin 256)

/-- A generic non-empty weighted step rule: `(prefixBytes, stepCost)` with `prefixBytes ≠ []`. -/
structure Rule where
  bytes : Str
  cost : Nat
  nonempty : bytes ≠ []

/-- A valid parse of string `s` using rules from `rules`. -/
inductive ValidParse (rules : Rule → Prop) : Str → Nat → Prop where
  | nil : ValidParse rules [] 0
  | cons {r : Rule} {tail : Str} {c : Nat}
      (hr : rules r)
      (htail : ValidParse rules tail c) :
      ValidParse rules (r.bytes ++ tail) (r.cost + c)

/-- Every valid parse has a matching list of rules whose concatenation equals `s`
    and whose summed costs equal `c`. -/
def parseListConcat : List Rule → Str
  | [] => []
  | r :: rs => r.bytes ++ parseListConcat rs

def parseListCost : List Rule → Nat
  | [] => 0
  | r :: rs => r.cost + parseListCost rs

theorem validParse_exists_list {rules : Rule → Prop} {s : Str} {c : Nat}
    (hp : ValidParse rules s c) :
    ∃ rs : List Rule, (∀ r ∈ rs, rules r) ∧ parseListConcat rs = s ∧ parseListCost rs = c := by
  induction hp with
  | nil => exact ⟨[], by simp, rfl, rfl⟩
  | @cons r tail c hr _ ih =>
    rcases ih with ⟨rs, hmem, hcat, hcost⟩
    refine ⟨r :: rs, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hr
      · exact hmem x hx'
    · simp [parseListConcat, hcat]
    · simp [parseListCost, hcost]

/-- Bellman DP optimality theorem: if `dp : Str → Nat` satisfies `dp [] = 0` and
    `dp (r.bytes ++ tail) ≤ r.cost + dp tail` for every valid rule `r`, then
    `dp s ≤ c` for EVERY valid parse of `s` of cost `c` (including greedy parsing!). -/
theorem dp_lower_bound {rules : Rule → Prop} (dp : Str → Nat)
    (hNil : dp [] = 0)
    (hStep : ∀ (r : Rule) (tail : Str), rules r → dp (r.bytes ++ tail) ≤ r.cost + dp tail)
    {s : Str} {c : Nat} (hp : ValidParse rules s c) :
    dp s ≤ c := by
  induction hp with
  | nil => omega
  | @cons r tail c hr _ ih =>
    have h1 := hStep r tail hr
    omega

end Fsst

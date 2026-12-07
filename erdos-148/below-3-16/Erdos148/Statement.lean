/-
Related to Erdős Problem 148 (erdosproblems.com/148). The counting function follows the
Formal Conjectures project (Apache License 2.0, ErdosProblems/148.lean), with repeated
denominators allowed.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
The definitions of `Challenge.lean`, repeated verbatim for the proof development.
Comparator checks that they agree with the Challenge.
-/

open Filter

namespace Erdos148

/-- `f k` is the number of solutions of `1 = 1/a₁ + ⋯ + 1/a_k` in positive integers
`a₁ ≤ ⋯ ≤ a_k`, that is, the number of size-`k` multisets of positive integers whose
reciprocals sum to `1`. -/
noncomputable def f (k : ℕ) : ℕ :=
  {s : Multiset ℕ | Multiset.card s = k ∧ 0 ∉ s ∧ (s.map fun n : ℕ => (1 : ℚ) / n).sum = 1}.ncard

/-- `u 0 = 1`, `u (n+1) = u n * (u n + 1)`: 1, 2, 6, 42, 1806, … (OEIS A007018). -/
def u : ℕ → ℕ
  | 0 => 1
  | n + 1 => u n * (u n + 1)

/-- Internal form of the main claim, used by the proof development. -/
def Target : Prop :=
  ∃ c : ℝ, ∃ n : ℕ, c < 3 * Real.log (u n) / (16 * 2 ^ (n + 1)) ∧
    ∀ᶠ k : ℕ in atTop, Real.log (f k) ≤ c * 2 ^ k

end Erdos148

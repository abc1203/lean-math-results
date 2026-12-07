module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
# Erdős Problem 148: the upper-bound constant 1/6 for unit-fraction representations of 1

Let `f k` be the number of solutions of `1 = 1/a₁ + ⋯ + 1/a_k` in positive integers
`a₁ ≤ ⋯ ≤ a_k`, repetitions allowed. This is the quantity `f_k(1,1)` of Elsholtz and Planitzer.
It is at least the number `F(k)` of such representations with distinct denominators, the count
in Erdős Problem 148 (https://www.erdosproblems.com/148).

Let `u 0 = 1`, `u (n+1) = u n * (u n + 1)`, and let `c₀ = lim (u n)^(1/2^(n+1)) = 1.26408…`
(Vardi's constant). The ratio `log (u n) / 2^(n+1)` increases strictly to `log c₀`. The trivial
bound is `log f(k) ≤ (1 + o(1)) 2^k log c₀`, and the best published bound is
`log f(k) ≤ (1/5 + o(1)) 2^k log c₀` (Elsholtz–Planitzer, Bull. LMS 53 (2021)).

The main theorem, `Erdos148.log_f_le_of_gt_one_sixth`, says `log f(k) ≤ (1/6 + o(1)) 2^k log c₀`:
every constant `c > (1/6) log c₀` has `log f(k) ≤ c · 2^k` for all large `k`. Because the ratio
above increases strictly to `log c₀`, "`c ≥ log (u n) / (6 · 2^(n+1)) + ε` for every `n`, for some
`ε > 0`" says exactly "`c > (1/6) log c₀`".

`Erdos148.finite_solutions_eventually` records that the solution sets counted by `f` are finite
for all large `k`, so `Set.ncard` counts them and the bound is not vacuous.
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

/-- **Main theorem.** `log f(k) ≤ (1/6 + o(1)) 2^k log c₀`: every constant `c` above `(1/6) log c₀`
satisfies `log f(k) ≤ c · 2^k` for all large `k`. -/
theorem log_f_le_of_gt_one_sixth :
    ∀ c : ℝ, (∃ ε > 0, ∀ n : ℕ, Real.log (u n) / (6 * 2 ^ (n + 1)) + ε ≤ c) →
      ∀ᶠ k : ℕ in atTop, Real.log (f k) ≤ c * 2 ^ k := by
  sorry

/-- For all large `k`, the set of size-`k` multisets counted by `f k` is finite. -/
theorem finite_solutions_eventually :
    ∀ᶠ k : ℕ in atTop,
      {s : Multiset ℕ | Multiset.card s = k ∧ 0 ∉ s ∧
        (s.map fun n : ℕ => (1 : ℚ) / n).sum = 1}.Finite := by
  sorry

end Erdos148

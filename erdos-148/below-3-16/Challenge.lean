module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
# Erdős Problem 148: an upper bound below 3/16 for unit-fraction representations of 1

Let `f k` be the number of solutions of `1 = 1/a₁ + ⋯ + 1/a_k` in positive integers
`a₁ ≤ ⋯ ≤ a_k`, repetitions allowed. This is the quantity `f_k(1,1)` of Elsholtz and Planitzer.
It is at least the number `F(k)` of such representations with distinct denominators, the count
in Erdős Problem 148 (https://www.erdosproblems.com/148).

Let `u 0 = 1`, `u (n+1) = u n * (u n + 1)`, and let `c₀ = lim (u n)^(1/2^(n+1)) = 1.26408…`
(Vardi's constant). The ratio `log (u n) / 2^(n+1)` increases to `log c₀`. The trivial bound is
`log f(k) ≤ (1 + o(1)) 2^k log c₀`, and the best published bound is
`log f(k) ≤ (1/5 + o(1)) 2^k log c₀` (Elsholtz–Planitzer, Bull. LMS 53 (2021)).

The main theorem, `Erdos148.log_f_le_of_lt_three_sixteenths`, gives a constant
`c < (3/16) log c₀` with `log f(k) ≤ c · 2^k` for all large `k`. Because the ratio above
increases to `log c₀`, "some `c` below `3 log (u n) / (16 · 2^(n+1))` for some `n`" says exactly
"some `c` below `(3/16) log c₀`". `Erdos148.log_f_le_explicit` gives the constant the proof
produces, `23.3 · log 43 / 2048 ≈ 0.1826 · log c₀`.

`Erdos148.finite_solutions_eventually` records that the solution sets counted by `f` are finite
for all large `k`, so `Set.ncard` counts them and the bounds are not vacuous.

`Erdos148.four_term_count_le` is the new ingredient: for every `ε > 0` the number of
solutions of `m/n = 1/x₁ + 1/x₂ + 1/x₃ + 1/x₄` in positive integers `x₁ ≤ x₂ ≤ x₃ ≤ x₄` is
`≪_ε n^ε (n^(4/3) / (m^(2/3) u*^(1/3)) + 1)`, where `u* = m − (n mod m)`.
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

/-- **Main theorem.** Some constant `c` below `(3/16) log c₀` satisfies `log f(k) ≤ c · 2^k`
for all large `k`. -/
theorem log_f_le_of_lt_three_sixteenths :
    ∃ c : ℝ, ∃ n : ℕ, c < 3 * Real.log (u n) / (16 * 2 ^ (n + 1)) ∧
      ∀ᶠ k : ℕ in atTop, Real.log (f k) ≤ c * 2 ^ k := by
  sorry

/-- The explicit constant produced by the proof: `log f(k) ≤ (23.3 · log 43 / 2048) · 2^k` for all
large `k`. Here `23.3 · log 43 / 2048 ≈ 0.04279`, while `(3/16) log c₀ ≈ 0.04394`. -/
theorem log_f_le_explicit :
    ∀ᶠ k : ℕ in atTop, Real.log (f k) ≤ 23.3 * Real.log 43 / 2048 * 2 ^ k := by
  sorry

/-- For all large `k`, the set of size-`k` multisets counted by `f k` is finite. -/
theorem finite_solutions_eventually :
    ∀ᶠ k : ℕ in atTop,
      {s : Multiset ℕ | Multiset.card s = k ∧ 0 ∉ s ∧
        (s.map fun n : ℕ => (1 : ℚ) / n).sum = 1}.Finite := by
  sorry

/-- **Four-term bound.** For every `ε > 0` there is `K > 0` such that for all positive integers
`m, n`, the solutions of `m/n = 1/x₁ + 1/x₂ + 1/x₃ + 1/x₄` in positive integers
`x₁ ≤ x₂ ≤ x₃ ≤ x₄` form a finite set of size at most
`K n^ε (n^(4/3) / (m^(2/3) (m − n mod m)^(1/3)) + 1)`. -/
theorem four_term_count_le :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, 0 < m → 0 < n →
      let S : Set (ℕ × ℕ × ℕ × ℕ) :=
        {x | 0 < x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
          (1 : ℚ) / x.1 + 1 / x.2.1 + 1 / x.2.2.1 + 1 / x.2.2.2 = (m : ℚ) / n}
      S.Finite ∧
        (S.ncard : ℝ) ≤ K * (n : ℝ) ^ ε *
          ((n : ℝ) ^ (4 / 3 : ℝ) /
            ((m : ℝ) ^ (2 / 3 : ℝ) * ((m - n % m : ℕ) : ℝ) ^ (1 / 3 : ℝ)) + 1) := by
  sorry

end Erdos148

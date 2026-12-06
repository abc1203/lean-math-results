module

public import Erdos148.Statement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Erdos148.Main

@[expose] public section

/-!
# Proofs of the statements in `Challenge.lean`

The definitions `Erdos148.f` and `Erdos148.u` come from `Erdos148.Statement`, which repeats them
verbatim; Comparator checks that they and the theorem statements below agree with the Challenge.
The proofs are assembled in `Erdos148.Main`.
-/

open Filter

namespace Erdos148

/-- **Main theorem.** Some constant `c` below `(3/16) log c₀` satisfies `log f(k) ≤ c · 2^k`
for all large `k`. -/
theorem log_f_le_of_lt_three_sixteenths :
    ∃ c : ℝ, ∃ n : ℕ, c < 3 * Real.log (u n) / (16 * 2 ^ (n + 1)) ∧
      ∀ᶠ k : ℕ in atTop, Real.log (f k) ≤ c * 2 ^ k :=
  E148Main.target

/-- The explicit constant produced by the proof: `log f(k) ≤ (23.3 · log 43 / 2048) · 2^k` for all
large `k`. Here `23.3 · log 43 / 2048 ≈ 0.04279`, while `(3/16) log c₀ ≈ 0.04394`. -/
theorem log_f_le_explicit :
    ∀ᶠ k : ℕ in atTop, Real.log (f k) ≤ 23.3 * Real.log 43 / 2048 * 2 ^ k :=
  E148Main.explicit

/-- For all large `k`, the set of size-`k` multisets counted by `f k` is finite. -/
theorem finite_solutions_eventually :
    ∀ᶠ k : ℕ in atTop,
      {s : Multiset ℕ | Multiset.card s = k ∧ 0 ∉ s ∧
        (s.map fun n : ℕ => (1 : ℚ) / n).sum = 1}.Finite :=
  E148Main.finite_eventually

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
            ((m : ℝ) ^ (2 / 3 : ℝ) * ((m - n % m : ℕ) : ℝ) ^ (1 / 3 : ℝ)) + 1) :=
  E148Main.four_term

end Erdos148

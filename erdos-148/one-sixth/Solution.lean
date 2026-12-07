module

public import Erdos148.Statement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Erdos148.Main
import Erdos148.Sixth.Final

@[expose] public section

/-!
# Proofs of the statements in `Challenge.lean`

The definitions `Erdos148.f` and `Erdos148.u` come from `Erdos148.Statement`, which repeats them
verbatim; Comparator checks that they and the theorem statements below agree with the Challenge.
The proofs are assembled in `Erdos148.Main`.
-/

open Filter

namespace Erdos148

/-- **Main theorem.** `log f(k) ≤ (1/6 + o(1)) 2^k log c₀`: every constant `c` above `(1/6) log c₀`
satisfies `log f(k) ≤ c · 2^k` for all large `k`. -/
theorem log_f_le_of_gt_one_sixth :
    ∀ c : ℝ, (∃ ε > 0, ∀ n : ℕ, Real.log (u n) / (6 * 2 ^ (n + 1)) + ε ≤ c) →
      ∀ᶠ k : ℕ in atTop, Real.log (f k) ≤ c * 2 ^ k :=
  SixthFinal.target_of Sixth1.proved Sixth2.proved Sixth3.proved Sixth4.proved

/-- For all large `k`, the set of size-`k` multisets counted by `f k` is finite. -/
theorem finite_solutions_eventually :
    ∀ᶠ k : ℕ in atTop,
      {s : Multiset ℕ | Multiset.card s = k ∧ 0 ∉ s ∧
        (s.map fun n : ℕ => (1 : ℚ) / n).sum = 1}.Finite :=
  E148Main.finite_eventually

end Erdos148

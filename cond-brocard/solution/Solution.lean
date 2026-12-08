module

public import Brocard.Statement
import Brocard.Main

@[expose] public section

/-!
# Proofs of the statements in `Challenge.lean`

The definitions in namespace `AbcInequalityRationals` come from `Brocard.Statement`, which repeats
them verbatim; Comparator checks that they and the theorem statements below agree with the
Challenge. The proofs are in `Brocard.Rad` and `Brocard.Main`.
-/

namespace Brocard

/-- **Main theorem.** Alpöge's abc inequality implies that `n! + 1 = m²` has only finitely many
solutions `(n, m)` in natural numbers. -/
theorem finite_solutions_of_abcInequality :
    AbcInequalityRationals.Statement →
      {nm : ℕ × ℕ | Nat.factorial nm.1 + 1 = nm.2 ^ 2}.Finite :=
  fun hyp => BrocardDev.brocard_finite_of_abc _ _ (hyp 1) (by norm_num)

/-- The abc inequality with exponent `1 + 1/2` and any constant `K` already implies that
`n! + 1 = m²` has only finitely many solutions `(n, m)`. -/
theorem finite_solutions_of_naturalInequalityAt_half :
    ∀ K : ℝ, AbcInequalityRationals.AbcStatement.NaturalInequalityAt (1 / 2) K →
      {nm : ℕ × ℕ | Nat.factorial nm.1 + 1 = nm.2 ^ 2}.Finite :=
  fun K hK => BrocardDev.brocard_finite_of_abc _ K hK rfl

end Brocard

/-
The definitions in namespace `AbcInequalityRationals` are copied verbatim from
`AbcInequalityRationals.lean` in Levent Alpöge's statements-only Lean release
(alpoge-abc-vojta-statements-only, posted 2026-12-07), where `Statement` is claimed with
`theorem statement : Statement := sorry`. The proof of that statement is not public.
-/
module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

/-!
# Brocard's problem from Alpöge's abc inequality (conditional)

Brocard's problem asks for all `n` with `n! + 1` a perfect square. The known solutions are
`n = 4, 5, 7`, and whether there are finitely many is open. Overholt (1993) showed that
finiteness follows from a weak form of the abc conjecture.

The hypothesis `AbcInequalityRationals.Statement` is Alpöge's explicit abc inequality over `ℚ`:
for every `n : ℕ`, coprime `a, b > 0` with `a + b = c` satisfy
`c ≤ K_n · rad(abc)^(1 + 1/(n+1))` with `K_n = tower 3 (12n + 90)`. It is claimed, and its proof
is not public, so the theorems below are conditional on it.

* `Brocard.finite_solutions_of_abcInequality`: Alpöge's inequality implies that the set of pairs
  `(n, m)` with `n! + 1 = m²` is finite.
* `Brocard.finite_solutions_of_naturalInequalityAt_half`: the same conclusion from the single
  instance `ε = 1/2` of the abc inequality, with any constant `K`. The first theorem is the case
  `n = 1` of Alpöge's statement.
-/

namespace AbcInequalityRationals

namespace AbcStatement

def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

end AbcStatement

def Statement : Prop :=
  AbcStatement.AbcInequality

end AbcInequalityRationals

namespace Brocard

/-- **Main theorem.** Alpöge's abc inequality implies that `n! + 1 = m²` has only finitely many
solutions `(n, m)` in natural numbers. -/
theorem finite_solutions_of_abcInequality :
    AbcInequalityRationals.Statement →
      {nm : ℕ × ℕ | Nat.factorial nm.1 + 1 = nm.2 ^ 2}.Finite := by
  sorry

/-- The abc inequality with exponent `1 + 1/2` and any constant `K` already implies that
`n! + 1 = m²` has only finitely many solutions `(n, m)`. -/
theorem finite_solutions_of_naturalInequalityAt_half :
    ∀ K : ℝ, AbcInequalityRationals.AbcStatement.NaturalInequalityAt (1 / 2) K →
      {nm : ℕ × ℕ | Nat.factorial nm.1 + 1 = nm.2 ^ 2}.Finite := by
  sorry

end Brocard

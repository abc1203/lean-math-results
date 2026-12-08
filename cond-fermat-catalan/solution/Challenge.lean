module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Rat.Defs

@[expose] public section

/-!
# The Fermat–Catalan conjecture from Alpöge's abc inequality (conditional)

The Fermat–Catalan conjecture says that `x^p + y^q = z^r` with `x, y, z` positive coprime integers
and `1/p + 1/q + 1/r < 1` has only finitely many solutions, counting distinct values
`(x^p, y^q, z^r)` (since `1^p` is the same for every `p`). Ten are known, e.g. `1 + 2³ = 3²`,
`2⁵ + 7² = 3⁴`, `7³ + 13² = 2⁹`. It is open, and it follows from the abc conjecture.

## Hypothesis: Alpöge's explicit abc inequality over ℚ

The namespace `AbcInequalityRationals` is copied verbatim from `AbcInequalityRationals.lean` in
Levent Alpöge's statements-only release (2026-12-07). There it is stated as
`theorem statement : Statement := sorry`: claimed, proof not public. It says: for every `n`, coprime
`a, b > 0` with `a + b = c` satisfy `c ≤ K_n · rad(abc)^(1 + 1/(n+1))`, `K_n = tower 3 (12n + 90)`.

## Main theorem

`FermatCatalan.finite_of_abcInequality`: that hypothesis implies that the set of values
`(x^p, y^q, z^r)` is finite. Only `x, y` coprime is assumed; with `x^p + y^q = z^r` this is
equivalent to `x, y, z` pairwise coprime.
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

namespace FermatCatalan

/-- **Main theorem.** Alpöge's abc inequality implies the Fermat–Catalan conjecture: only finitely
many values `(x^p, y^q, z^r)` with `x^p + y^q = z^r`, `x, y, z` positive, `x, y` coprime, `p, q, r`
positive and `1/p + 1/q + 1/r < 1`. -/
theorem finite_of_abcInequality :
    AbcInequalityRationals.Statement →
      {t : ℕ × ℕ × ℕ | ∃ x y z p q r : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧
        x.Coprime y ∧ (1 / (p : ℚ) + 1 / (q : ℚ) + 1 / (r : ℚ) < 1) ∧ x ^ p + y ^ q = z ^ r ∧
        t = (x ^ p, y ^ q, z ^ r)}.Finite := by
  sorry

end FermatCatalan

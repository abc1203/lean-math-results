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
The definitions of `Challenge.lean`, repeated verbatim for the proof development.
Comparator checks that they agree with the Challenge.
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

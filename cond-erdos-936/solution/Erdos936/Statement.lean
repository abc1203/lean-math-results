/-
Erdős Problem 936 (erdosproblems.com/936) from Alpöge's abc inequality (conditional).
The hypothesis `AbcInequalityRationals.Statement` is copied from Levent Alpöge's statements-only Lean
release (alpoge-abc-vojta-statements-only, posted 2026-12-07; statements only, proofs not released).
`Powerful` and `EventuallyNotPowerful` follow the Formal Conjectures project (Apache License 2.0,
ErdosProblems/936.lean).
-/
module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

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

open Filter Nat

namespace Erdos936

/-- `n` is powerful: every prime factor of `n` divides it at least twice (as in Formal Conjectures). -/
def Powerful (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

/-- `a n` is powerful for only finitely many `n` (Formal Conjectures, ErdosProblems/936.lean). -/
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := atTop.Eventually (fun n => ¬ Powerful (a n))

/-- Alpöge's abc inequality implies all four variants of Erdős Problem 936: 2^n+1, 2^n-1, n!+1 and n!-1
are powerful for only finitely many n. -/
def Target : Prop :=
  AbcInequalityRationals.Statement →
    EventuallyNotPowerful (2 ^ · + 1) ∧ EventuallyNotPowerful (2 ^ · - 1) ∧
    EventuallyNotPowerful (fun n => Nat.factorial n + 1) ∧ EventuallyNotPowerful (fun n => Nat.factorial n - 1)

end Erdos936

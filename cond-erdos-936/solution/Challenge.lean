module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
# Erdős Problem 936 from Alpöge's abc inequality (conditional)

Erdős Problem 936 (https://www.erdosproblems.com/936, open) asks whether each of `2^n + 1`, `2^n - 1`,
`n! + 1` and `n! - 1` is powerful (every prime factor divides it at least twice) for only finitely
many `n`. `Erdos936.EventuallyNotPowerful a` says that `a n` is not powerful for all large `n`.

The hypothesis `AbcInequalityRationals.Statement` is copied verbatim from `AbcInequalityRationals.lean`
in Levent Alpöge's statements-only Lean release (2026-12-07), where it is stated as
`theorem statement : Statement := sorry`: claimed, proof not public. It says: for every `n`, all
coprime `a, b > 0` with `a + b = c` satisfy `c ≤ K_n · rad(abc)^(1 + 1/(n+1))`, where
`K_n = tower 3 (12n + 90)` is a tower of three 2's topped by `12n + 90`. (The release's file imports
all of Mathlib, sets `maxSynthPendingDepth 3`, wraps the definitions in sections and opens some
namespaces in one of them; none of this is used by these definitions, and it is omitted here.)

The theorems below prove, without any other assumption, that this hypothesis implies all four
variants. They are conditional results: they become unconditional if Alpöge's claim holds.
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

/-- **Main theorem.** Alpöge's abc inequality implies all four variants of Erdős Problem 936. -/
theorem abc_implies_all_four : Target := by
  sorry

/-- Assuming Alpöge's abc inequality, `2^n + 1` is powerful for only finitely many `n`. -/
theorem two_pow_add_one_of_abc (h : AbcInequalityRationals.Statement) :
    EventuallyNotPowerful (2 ^ · + 1) := by
  sorry

/-- Assuming Alpöge's abc inequality, `2^n - 1` is powerful for only finitely many `n`. -/
theorem two_pow_sub_one_of_abc (h : AbcInequalityRationals.Statement) :
    EventuallyNotPowerful (2 ^ · - 1) := by
  sorry

/-- Assuming Alpöge's abc inequality, `n! + 1` is powerful for only finitely many `n`. -/
theorem factorial_add_one_of_abc (h : AbcInequalityRationals.Statement) :
    EventuallyNotPowerful (fun n => Nat.factorial n + 1) := by
  sorry

/-- Assuming Alpöge's abc inequality, `n! - 1` is powerful for only finitely many `n`. -/
theorem factorial_sub_one_of_abc (h : AbcInequalityRationals.Statement) :
    EventuallyNotPowerful (fun n => Nat.factorial n - 1) := by
  sorry

end Erdos936

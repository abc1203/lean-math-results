/-
Adapted from the Formal Conjectures project (Copyright 2025-2026 The Formal Conjectures Authors,
Apache License 2.0), file ErdosProblems/148.lean. Changes: Mathlib imports in place of
FormalConjecturesUtil; the definition of F is kept; the target is one step of the problem (a better
constant in the doubly exponential upper bound), stated as `Target`.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

open Filter

/-- `F k` is the number of solutions to $1 = \frac{1}{n_1} + \cdots + \frac{1}{n_k}$ with
$1 \leq n_1 < \cdots < n_k$, that is, the number of $k$-element sets of positive integers whose
reciprocals sum to $1$. -/
noncomputable def F (k : ℕ) : ℕ :=
  {S : Finset ℕ | S.card = k ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1}.ncard

/-- `u 0 = 1`, `u (n+1) = u n * (u n + 1)`: 1, 2, 6, 42, 1806, ... (OEIS A007018, a shifted Sylvester
sequence). `u n ^ (1 / 2^(n+1))` increases to Vardi's constant c₀ = 1.26408... -/
def u : ℕ → ℕ
  | 0 => 1
  | n + 1 => u n * (u n + 1)

/-- A constant below 1/5 in the upper bound log F(k) ≤ (1/5 + o(1))·2^k·log c₀ (Elsholtz–Planitzer),
c₀ = 1.26408... Since `Real.log (u n) / 2^(n+1)` increases to log c₀, "c < (1/5)·log c₀" is written as
"c < log (u n) / (5·2^(n+1)) for some n". -/
def Target : Prop :=
  ∃ c : ℝ, ∃ n : ℕ, c < Real.log (u n) / (5 * 2 ^ (n + 1)) ∧
    ∀ᶠ k : ℕ in atTop, Real.log (F k) ≤ c * 2 ^ k

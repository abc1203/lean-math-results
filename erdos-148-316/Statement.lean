/-
Related to Erdős Problem 148 (erdosproblems.com/148). The definition of `u` and the form of `Target`
follow the companion statements for the 1/5 bound, whose `F` is adapted from the Formal Conjectures project
(Apache License 2.0, ErdosProblems/148.lean). Here repeated denominators are allowed.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Filter.AtTopBot.Basic

open Filter

/-- `f k` is the number of solutions to $1 = \frac{1}{a_1} + \cdots + \frac{1}{a_k}$ in positive integers
$a_1 \le \cdots \le a_k$, that is, the number of size-`k` multisets of positive integers whose reciprocals
sum to $1$ (repetitions allowed). -/
noncomputable def f (k : ℕ) : ℕ :=
  {s : Multiset ℕ | Multiset.card s = k ∧ 0 ∉ s ∧ (s.map fun n : ℕ => (1 : ℚ) / n).sum = 1}.ncard

/-- `u 0 = 1`, `u (n+1) = u n * (u n + 1)`: 1, 2, 6, 42, 1806, ... (OEIS A007018, a shifted Sylvester
sequence). `u n ^ (1 / 2^(n+1))` increases to Vardi's constant c₀ = 1.26408... -/
def u : ℕ → ℕ
  | 0 => 1
  | n + 1 => u n * (u n + 1)

/-- A constant below 3/16 in the upper bound log f(k) ≤ c·2^k·log c₀, c₀ = 1.26408... Since
`Real.log (u n) / 2^(n+1)` increases to log c₀, "c < (3/16)·log c₀" is written as
"c < 3·log (u n) / (16·2^(n+1)) for some n". -/
def Target : Prop :=
  ∃ c : ℝ, ∃ n : ℕ, c < 3 * Real.log (u n) / (16 * 2 ^ (n + 1)) ∧
    ∀ᶠ k : ℕ in atTop, Real.log (f k) ≤ c * 2 ^ k

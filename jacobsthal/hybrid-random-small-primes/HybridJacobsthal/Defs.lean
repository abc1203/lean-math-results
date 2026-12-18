module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
Basic definitions for the hybrid Jacobsthal formalization.
Class systems are total functions `a : ℕ → ℕ` (value `a t` = forbidden class mod `t`).
-/

open Classical

namespace HJ

/-- Sifted count: elements of `W` avoiding the class `a t` modulo every `t ∈ T`. -/
noncomputable def sift (T : Finset ℕ) (a : ℕ → ℕ) (W : Finset ℕ) : ℕ :=
  (W.filter fun n => ∀ t ∈ T, n % t ≠ a t).card

/-- The density `∏_{t ∈ T} (1 - 1/t)`. -/
noncomputable def V (T : Finset ℕ) : ℝ := ∏ t ∈ T, (1 - 1 / (t : ℝ))

/-- The arithmetic progression `{h + d j : j < J}`. -/
def ap (h d J : ℕ) : Finset ℕ := (Finset.range J).image fun j => h + d * j

/-- Extend a function on the subtype `T` by `0`. -/
def extend (T : Finset ℕ) (f : T → ℕ) : ℕ → ℕ := fun n => if h : n ∈ T then f ⟨n, h⟩ else 0

/-- Class systems on `T`: `a t < t` for `t ∈ T`, `a n = 0` for `n ∉ T`. -/
noncomputable def sysT (T : Finset ℕ) : Finset (ℕ → ℕ) :=
  (Fintype.piFinset fun p : T => Finset.range p.1).image (extend T)

/-- Primes `≤ y` (same as `smallPrimes y` of the statement). -/
noncomputable def primesLE (y : ℝ) : Finset ℕ := (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime

end HJ

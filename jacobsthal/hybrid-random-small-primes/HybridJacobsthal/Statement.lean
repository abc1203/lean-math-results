module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
The definitions of `Challenge.lean`, repeated verbatim for the proof development.
Comparator checks that they agree with the Challenge.

Hybrid Jacobsthal problem (L64 (a) of the Jacobsthal research program).

Choose one residue class `a p` (`0 ≤ a p < p`) for every prime `p ≤ w = z ^ θ`, uniformly at random, and let an
adversary choose a class `c p` for every prime `p` in `(w, z]` after seeing them. `Target`: for `θ > 1/e` the
adversary can cover `[1, z ^ (1 + δ)]` for only a vanishing proportion of the small-prime class systems.
-/

open Classical

namespace HybridJacobsthal

/-- The primes `p ≤ w`. -/
noncomputable def smallPrimes (w : ℝ) : Finset ℕ :=
  (Finset.range (⌊w⌋₊ + 1)).filter Nat.Prime

/-- Class systems on the small primes: one residue `a p < p` for each prime `p ≤ w`. -/
noncomputable def systems (w : ℝ) : Finset (smallPrimes w → ℕ) :=
  Fintype.piFinset (fun p => Finset.range p.1)

/-- Classes `c p` for the primes `p` in `(w, z]` exist such that every `n` in `[1, Y]` lies in the class of
some prime `p ≤ z`. -/
def Completable (w z Y : ℝ) (a : smallPrimes w → ℕ) : Prop :=
  ∃ c : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Y →
    (∃ p : smallPrimes w, n % p.1 = a p) ∨
    (∃ p : ℕ, p.Prime ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ z ∧ n % p = c p % p)

/-- For `1/e < θ < 1`, every `δ, ε > 0` and all large `z`, at most a proportion `ε` of the class systems on the
primes `≤ z ^ θ` can be completed by classes for the primes in `(z ^ θ, z]` to cover `[1, z ^ (1 + δ)]`. -/
def Target : Prop :=
  ∀ θ : ℝ, Real.exp (-1) < θ → θ < 1 →
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
  ∃ z₀ : ℝ, ∀ z : ℝ, z₀ ≤ z →
    (((systems (z ^ θ)).filter (Completable (z ^ θ) z (z ^ (1 + δ)))).card : ℝ)
      ≤ ε * (systems (z ^ θ)).card

end HybridJacobsthal

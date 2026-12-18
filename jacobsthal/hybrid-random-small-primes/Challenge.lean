module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Hybrid Jacobsthal covering: random small primes, adversarial large primes (θ > 1/e)

Let `z` be large, `1/e < θ < 1` and `w = z ^ θ`. Every prime `p ≤ w` gets a residue class `a p`
(`0 ≤ a p < p`), chosen uniformly and independently. After seeing them, an adversary picks a class
`c p` for every prime `p` in `(w, z]`. The adversary wins if every integer `n` in `[1, Y]` lies in
the chosen class of some prime `p ≤ z`.

If the adversary also chose the small classes, the longest interval it can cover is Jacobsthal's
function of the primorial `P(z)` minus one. The proven upper bounds for it are of order `z²` up to
logarithms (Erdős Problem 687, https://www.erdosproblems.com/687, asks for its true size). This
fully adversarial problem is not addressed here.

The main theorem, `HybridJacobsthal.completable_proportion_small`, says that with random small
classes the adversary almost never covers `[1, z ^ (1 + δ)]`: for every `δ, ε > 0` and all large
`z`, at most a proportion `ε` of the small-prime class systems `a` admit a winning choice `c`.
"Proportion" is counting measure on `systems w`, the finite set of all class systems on the
primes `≤ w`; this is the uniform independent choice.

`Target` is the same proposition as a `def`; the proof development is stated in terms of it.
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

/-- **Main theorem (L64 (a)).** For `1/e < θ < 1` and `δ, ε > 0`, for all large `z`, at most a
proportion `ε` of the class systems on the primes `≤ z ^ θ` let the primes in `(z ^ θ, z]` cover
`[1, z ^ (1 + δ)]`. -/
theorem completable_proportion_small :
    ∀ θ : ℝ, Real.exp (-1) < θ → θ < 1 →
    ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
    ∃ z₀ : ℝ, ∀ z : ℝ, z₀ ≤ z →
      (((systems (z ^ θ)).filter (Completable (z ^ θ) z (z ^ (1 + δ)))).card : ℝ)
        ≤ ε * (systems (z ^ θ)).card := by
  sorry

end HybridJacobsthal

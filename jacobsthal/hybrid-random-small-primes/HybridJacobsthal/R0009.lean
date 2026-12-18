module

public import HybridJacobsthal.Defs

@[expose] public section

open Classical Filter

namespace R0009

/-- Mertens-type inputs, in the notation of `HybridJacobsthal.Defs`. -/
def Claim : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, 2 ≤ y → c / Real.log y ≤ HJ.V (HJ.primesLE y)) ∧
  (∃ C : ℝ, ∀ y : ℝ, 3 ≤ y → ∑ t ∈ HJ.primesLE y, (1 / (t : ℝ)) ≤ Real.log (Real.log y) + C) ∧
  (∀ θ : ℝ, 0 < θ → θ < 1 → ∀ η : ℝ, 0 < η → ∀ᶠ z : ℝ in atTop,
    ∑ p ∈ HJ.primesLE z \ HJ.primesLE (z ^ θ), (1 / (p : ℝ)) ≤ Real.log (1 / θ) + η)

end R0009

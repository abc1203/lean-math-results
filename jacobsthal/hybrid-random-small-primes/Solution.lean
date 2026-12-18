module

public import HybridJacobsthal.Statement
import HybridJacobsthal.R0001
import HybridJacobsthal.R0002
import HybridJacobsthal.R0003
import HybridJacobsthal.R0004
import HybridJacobsthal.R0005
import HybridJacobsthal.R0006
import HybridJacobsthal.R0007
import HybridJacobsthal.R0008
import HybridJacobsthal.R0009P
import HybridJacobsthal.R0010
import HybridJacobsthal.R0011
import HybridJacobsthal.R0012
import HybridJacobsthal.R0013
import HybridJacobsthal.R0014

@[expose] public section

/-!
# Proof of the statement in `Challenge.lean`

The definitions `smallPrimes`, `systems`, `Completable` and `Target` come from
`HybridJacobsthal.Statement`, which repeats them verbatim; Comparator checks that they and the
theorem statement below agree with the Challenge. The proof is assembled in
`HybridJacobsthal.Got.R0014` from the lemmas `R0001`–`R0013`.
-/

open Classical

namespace HybridJacobsthal

/-- **Main theorem (L64 (a)).** For `1/e < θ < 1` and `δ, ε > 0`, for all large `z`, at most a
proportion `ε` of the class systems on the primes `≤ z ^ θ` let the primes in `(z ^ θ, z]` cover
`[1, z ^ (1 + δ)]`. -/
theorem completable_proportion_small :
    ∀ θ : ℝ, Real.exp (-1) < θ → θ < 1 →
    ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
    ∃ z₀ : ℝ, ∀ z : ℝ, z₀ ≤ z →
      (((systems (z ^ θ)).filter (Completable (z ^ θ) z (z ^ (1 + δ)))).card : ℝ)
        ≤ ε * (systems (z ^ θ)).card :=
  R0014.proved R0001.proved R0002.proved R0003.proved R0004.proved R0005.proved R0006.proved
    R0007.proved R0008.proved R0009.proved R0010.proved R0011.proved R0012.proved R0013.proved

end HybridJacobsthal

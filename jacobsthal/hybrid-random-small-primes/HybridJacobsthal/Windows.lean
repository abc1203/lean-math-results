module

public import HybridJacobsthal.Defs

@[expose] public section

open Classical

namespace HJ

/-- All windows used in the Bonferroni step are `η`-good for the system `a` (sieving by primes `≤ w`):
the whole interval `[1, ⌊Y⌋]`, and for every prime `p ∈ (w, z]` and `1 ≤ c ≤ p` the AP
`{c + p j : j ≤ ⌊Y/p⌋}` (which contains `{n ≤ Y : n ≡ c mod p}`). -/
def good (w z Y η : ℝ) (a : ℕ → ℕ) : Prop :=
  |(sift (primesLE w) a (ap 1 1 ⌊Y⌋₊) : ℝ) - ⌊Y⌋₊ * V (primesLE w)| ≤
      η * ⌊Y⌋₊ * V (primesLE w) ∧
  ∀ p ∈ primesLE z \ primesLE w, ∀ c ∈ Finset.Icc 1 p,
    |(sift (primesLE w) a (ap c p (⌊Y / p⌋₊ + 1)) : ℝ) - ((⌊Y / p⌋₊ + 1 : ℕ) : ℝ) * V (primesLE w)| ≤
      η * ((⌊Y / p⌋₊ + 1 : ℕ) : ℝ) * V (primesLE w)

end HJ

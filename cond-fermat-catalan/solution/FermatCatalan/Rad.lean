module

public import FermatCatalan.Statement
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
The radical bound `rad(x^p y^q z^r) ≤ x y z` for positive `x, y, z` and positive exponents.
-/

namespace FCRad

open AbcInequalityRationals.AbcStatement

theorem rad_le (x y z p q r : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    naturalRadical (x ^ p * y ^ q * z ^ r) ≤ x * y * z := by
  have hpf : (x ^ p * y ^ q * z ^ r).primeFactors = (x * y * z).primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_pow _ (by omega), Nat.primeFactors_pow _ (by omega),
      Nat.primeFactors_pow _ (by omega)]
  unfold naturalRadical
  rw [hpf]
  exact Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)

end FCRad

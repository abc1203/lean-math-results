module

public import FermatCatalan.Statement
public import Mathlib.Tactic

@[expose] public section

/-!
The hypothesis at `n = 41` (so `ε = 1/42`), raised to the 42nd power to stay in `ℕ`:
`c^42 ≤ K0^42 · rad(abc)^43` with `K0 = tower 3 (12·41 + 90)`.
-/

namespace FCAbc

open AbcInequalityRationals.AbcStatement

/-- The constant at n = 41. -/
def K0 : ℕ := tower 3 (12 * 41 + 90)

theorem abc42 (hS : AbcInequalityRationals.Statement) (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hc : a + b = c) :
    c ^ 42 ≤ K0 ^ 42 * (naturalRadical (a * b * c)) ^ 43 := by
  have h : (c : ℝ) ≤ (K0 : ℝ) * (naturalRadical (a * b * c) : ℝ) ^ ((43 : ℝ) / 42) := by
    have h0 := hS 41 a b c ha hb hab hc
    have e1 : (1 : ℝ) + 1 / (((41 : ℕ) : ℝ) + 1) = 43 / 42 := by norm_num
    rw [e1] at h0
    exact h0
  have hR0 : (0 : ℝ) ≤ (naturalRadical (a * b * c) : ℝ) := Nat.cast_nonneg _
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 42
  have e2 : ((naturalRadical (a * b * c) : ℝ) ^ ((43 : ℝ) / 42)) ^ (42 : ℕ)
      = (naturalRadical (a * b * c) : ℝ) ^ (43 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0, ← Real.rpow_natCast]
    norm_num
  rw [mul_pow, e2] at h2
  exact_mod_cast h2

end FCAbc

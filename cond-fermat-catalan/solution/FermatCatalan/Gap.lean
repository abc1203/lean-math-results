module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
The exponent gap. With `T = qr + pr + pq` and `M = pqr`, the hypothesis `1/p + 1/q + 1/r < 1`
over `ℚ` gives `T < M`, and `T < M` gives `42 T ≤ 41 M` (that is, `1/p + 1/q + 1/r ≤ 41/42`).
-/

namespace FCGap

/-- The ℚ hypothesis gives T < M. -/
theorem lt_of_rat (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : 1 / (p : ℚ) + 1 / (q : ℚ) + 1 / (r : ℚ) < 1) :
    q * r + p * r + p * q < p * q * r := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  have key : ((q * r + p * r + p * q : ℕ) : ℚ) < ((p * q * r : ℕ) : ℚ) := by
    push_cast
    have e : 1 / (p : ℚ) + 1 / (q : ℚ) + 1 / (r : ℚ)
        = (q * r + p * r + p * q) / (p * q * r) := by
      field_simp
    rw [e, div_lt_one (by positivity)] at h
    exact h
  exact_mod_cast key

/-- Sorted case of the 41/42 bound. -/
theorem gap_sorted (p q r : ℕ) (hpq : p ≤ q) (hqr : q ≤ r) (hp : 0 < p)
    (h : q * r + p * r + p * q < p * q * r) :
    42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r) := by
  have hp2 : 2 ≤ p := by
    by_contra hc
    have : p = 1 := by omega
    subst this
    nlinarith
  rcases Nat.lt_or_ge p 4 with hp4 | hp4
  · interval_cases p
    · rcases Nat.lt_or_ge q 5 with hq5 | hq5
      · interval_cases q <;> omega
      · nlinarith
    · rcases Nat.lt_or_ge q 4 with hq4 | hq4
      · interval_cases q <;> omega
      · nlinarith
  · nlinarith [Nat.mul_le_mul_right (q * r) hp4, Nat.mul_le_mul_right r (le_trans hp4 hpq),
      Nat.mul_le_mul_left p (le_trans hpq hqr)]

/-- The 41/42 bound: T < M implies 42 T ≤ 41 M. -/
theorem gap (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : q * r + p * r + p * q < p * q * r) :
    42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r) := by
  rcases le_total p q with h1 | h1 <;> rcases le_total q r with h2 | h2 <;>
    rcases le_total p r with h3 | h3
  all_goals first
    | (have := gap_sorted p q r h1 h2 hp (by linarith); linarith)
    | (have := gap_sorted p r q h3 h2 hp (by linarith); linarith)
    | (have := gap_sorted q p r h1 h3 hq (by linarith); linarith)
    | (have := gap_sorted q r p h2 h3 hq (by linarith); linarith)
    | (have := gap_sorted r p q h3 h1 hr (by linarith); linarith)
    | (have := gap_sorted r q p h2 h1 hr (by linarith); linarith)

end FCGap

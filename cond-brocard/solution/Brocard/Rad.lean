module

public import Brocard.Statement
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

open scoped Nat
open AbcInequalityRationals.AbcStatement

namespace BrocardDev

/-- rad(n!) ≤ 4^n, via primeFactors(n!) ⊆ primes ≤ n and primorial n ≤ 4^n. -/
theorem rad_factorial_le (n : ℕ) : naturalRadical (n !) ≤ 4 ^ n := by
  unfold naturalRadical
  calc ∏ p ∈ (n !).primeFactors, p
      ≤ ∏ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), p := by
        apply Finset.prod_le_prod_of_subset_of_one_le
        · intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hd := Nat.dvd_of_mem_primeFactors hp
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.lt_succ_of_le ((Nat.Prime.dvd_factorial hpp).mp hd), hpp⟩
        · intro p hp _
          exact (Finset.mem_filter.mp hp).2.one_lt.le
    _ = primorial n := rfl
    _ ≤ 4 ^ n := primorial_le_four_pow n

/-- rad(m) ≤ m for m ≠ 0. -/
theorem rad_le_self (m : ℕ) (hm : m ≠ 0) : naturalRadical m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

/-- rad(ab) ≤ rad(a) rad(b). -/
theorem rad_mul_le (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    naturalRadical (a * b) ≤ naturalRadical a * naturalRadical b := by
  unfold naturalRadical
  rw [Nat.primeFactors_mul ha hb]
  have h := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors) (f := fun p => p)
  have hpos : 0 < ∏ p ∈ a.primeFactors ∩ b.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)
  rw [← h]
  exact Nat.le_mul_of_pos_right _ hpos

/-- rad(m²) = rad(m). -/
theorem rad_sq (m : ℕ) : naturalRadical (m ^ 2) = naturalRadical m := by
  unfold naturalRadical
  rw [Nat.primeFactors_pow m (by norm_num : (2 : ℕ) ≠ 0)]

/-- The radical bound for a Brocard solution: rad(1 · n! · m²) ≤ 4^n · m. -/
theorem rad_brocard_le (n m : ℕ) (h : n ! + 1 = m ^ 2) :
    naturalRadical (1 * n ! * m ^ 2) ≤ 4 ^ n * m := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at h
  rw [one_mul]
  calc naturalRadical (n ! * m ^ 2) ≤ naturalRadical (n !) * naturalRadical (m ^ 2) :=
        rad_mul_le _ _ (Nat.factorial_ne_zero n) (pow_ne_zero 2 hm)
    _ = naturalRadical (n !) * naturalRadical m := by rw [rad_sq]
    _ ≤ 4 ^ n * m := Nat.mul_le_mul (rad_factorial_le n) (rad_le_self m hm)

end BrocardDev

module

public import Brocard.Rad
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Floor

@[expose] public section

open scoped Nat
open AbcInequalityRationals.AbcStatement

namespace BrocardDev

/-- From the abc inequality with ε = 1/2: a Brocard solution has n! < K⁴ · 4096ⁿ. -/
theorem factorial_lt_of_abc (K : ℝ) (hAbc : NaturalInequalityAt (1 / 2) K) (n m : ℕ)
    (h : n ! + 1 = m ^ 2) : (n ! : ℝ) < K ^ 4 * 4096 ^ n := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at h
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hRle : (naturalRadical (1 * n ! * m ^ 2) : ℝ) ≤ 4 ^ n * m := by
    exact_mod_cast rad_brocard_le n m h
  have hR0 : (0 : ℝ) ≤ (naturalRadical (1 * n ! * m ^ 2) : ℝ) := Nat.cast_nonneg _
  have h1 := hAbc 1 (n !) (m ^ 2) one_pos (Nat.factorial_pos n) (Nat.coprime_one_left _)
    (by rw [Nat.add_comm]; exact h)
  generalize (naturalRadical (1 * n ! * m ^ 2) : ℝ) = R at hRle hR0 h1
  push_cast at h1
  -- h1 : (m:ℝ)^2 ≤ K * R^(1 + 1/2)
  have e : (R ^ ((1 : ℝ) + 1 / 2)) ^ (2 : ℕ) = R ^ (3 : ℕ) := by
    rw [← Real.rpow_mul_natCast hR0]
    norm_num
  have h2 : ((m : ℝ) ^ 2) ^ 2 ≤ (K * R ^ ((1 : ℝ) + 1 / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, e] at h2
  have h3 : R ^ 3 ≤ (4 ^ n * (m : ℝ)) ^ 3 := pow_le_pow_left₀ hR0 hRle 3
  have e64 : ((4 : ℝ) ^ n) ^ 3 = 64 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h4 : (m : ℝ) * m ^ 3 ≤ (K ^ 2 * 64 ^ n) * m ^ 3 := by
    calc (m : ℝ) * m ^ 3 = ((m : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ K ^ 2 * R ^ 3 := h2
      _ ≤ K ^ 2 * (4 ^ n * (m : ℝ)) ^ 3 := mul_le_mul_of_nonneg_left h3 (sq_nonneg K)
      _ = (K ^ 2 * 64 ^ n) * m ^ 3 := by rw [mul_pow, e64]; ring
  have h5 : (m : ℝ) ≤ K ^ 2 * 64 ^ n := le_of_mul_le_mul_right h4 (by positivity)
  have h6 : (m : ℝ) ^ 2 ≤ (K ^ 2 * 64 ^ n) ^ 2 := pow_le_pow_left₀ hmpos.le h5 2
  have e2 : ((64 : ℝ) ^ n) ^ 2 = 4096 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have e4096 : (K ^ 2 * (64 : ℝ) ^ n) ^ 2 = K ^ 4 * 4096 ^ n := by
    rw [mul_pow, e2]
    ring
  have h7 : (n ! : ℝ) + 1 = (m : ℝ) ^ 2 := by exact_mod_cast h
  rw [e4096] at h6
  linarith

/-- n! < C · 4096ⁿ holds for only finitely many n. -/
theorem finite_factorial_lt (C : ℝ) : {n : ℕ | (n ! : ℝ) < C * 4096 ^ n}.Finite := by
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (FloorSemiring.eventually_mul_pow_lt_factorial_sub C (4096 : ℝ) 0)
  apply (Set.finite_Iio N).subset
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_Iio]
  by_contra hc
  have := hN n (not_lt.mp hc)
  simp only [Nat.sub_zero] at this
  linarith

/-- The abc inequality with ε = 1/2 (any constant K) gives finitely many Brocard solutions. -/
theorem brocard_finite_of_abc (ε K : ℝ) (hAbc : NaturalInequalityAt ε K) (hε : ε = 1 / 2) :
    {nm : ℕ × ℕ | nm.1 ! + 1 = nm.2 ^ 2}.Finite := by
  subst hε
  obtain ⟨N, hN⟩ := (finite_factorial_lt (K ^ 4)).bddAbove
  apply ((Set.finite_Iic N).prod (Set.finite_Iic (N ! + 1))).subset
  rintro ⟨n, m⟩ h
  simp only [Set.mem_ofPred_eq] at h
  have hn : n ≤ N := hN (factorial_lt_of_abc K hAbc n m h)
  refine ⟨hn, ?_⟩
  show m ≤ N ! + 1
  calc m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
    _ = n ! + 1 := h.symm
    _ ≤ N ! + 1 := Nat.add_le_add_right (Nat.factorial_le hn) 1

end BrocardDev

module

public import Erdos936.Statement
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

/-!
# Alpöge's abc inequality implies the four variants of Erdős Problem 936

The hypothesis is used only at `n = 1`, that is with `ε = 1/2` and `K = tower 3 102`. The constant
is replaced by a variable at once (`exists_K`), since Lean would otherwise try to evaluate it.

- `core`: `c ≤ K · rad(abc)^(3/2)` gives `c^4 ≤ K^4 · rad(abc)^6` in `ℕ`.
- `bound`: if `P · Q = abc` with `P` powerful and `P ≤ c`, then `rad(P)^2 ≤ P ≤ c`, so
  `c ≤ K^4 · rad(Q)^6`.
- `v1`–`v4`: take `b = 1` and `Q = 2^n` (so `rad Q ≤ 2`) or `Q = n!` (so `rad Q ≤ 4^n`, while `n!`
  outgrows `K^4 · 4096^n`).
-/

open AbcInequalityRationals AbcStatement
open Nat

namespace Erdos936.Dev

theorem rad_zero : naturalRadical 0 = 1 := by simp [naturalRadical]

theorem rad_pos (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem rad_mul_le (x y : ℕ) : naturalRadical (x * y) ≤ naturalRadical x * naturalRadical y := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [zero_mul, rad_zero, one_mul]
    exact rad_pos y
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · rw [mul_zero, rad_zero, mul_one]
    exact rad_pos x
  unfold naturalRadical
  rw [Nat.primeFactors_mul hx.ne' hy.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

theorem prod_sq_dvd {P : ℕ} (hP : Powerful P) (s : Finset ℕ) (hs : s ⊆ P.primeFactors) :
    (∏ p ∈ s, p ^ 2) ∣ P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert q t hq ih =>
    rw [Finset.prod_insert hq]
    have hqP : q ∈ P.primeFactors := hs (Finset.mem_insert_self q t)
    have htP : t ⊆ P.primeFactors := fun x hx => hs (Finset.mem_insert_of_mem hx)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_right
      intro p hp
      apply Nat.Coprime.pow
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hqP)
        (Nat.prime_of_mem_primeFactors (htP hp))).2 (fun h => hq (h ▸ hp))
    · exact hP q (Nat.prime_of_mem_primeFactors hqP) (Nat.dvd_of_mem_primeFactors hqP)
    · exact ih htP

theorem rad_sq_dvd {P : ℕ} (hP : Powerful P) : naturalRadical P ^ 2 ∣ P := by
  unfold naturalRadical
  rw [← Finset.prod_pow]
  exact prod_sq_dvd hP _ subset_rfl

theorem rad_two_pow_le (n : ℕ) : naturalRadical (2 ^ n) ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [naturalRadical]
  · unfold naturalRadical
    rw [Nat.primeFactors_prime_pow hn.ne' Nat.prime_two]
    simp

theorem rad_factorial_le (n : ℕ) : naturalRadical (Nat.factorial n) ≤ 4 ^ n := by
  refine le_trans ?_ (primorial_le_four_pow n)
  apply Nat.le_of_dvd (primorial_pos n)
  unfold naturalRadical primorial
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le ((Nat.Prime.dvd_factorial hpp).1 hpd), hpp⟩

theorem fact_growth (C D : ℕ) : ∀ᶠ n in Filter.atTop, C * D ^ n < Nat.factorial n := by
  have h := FloorSemiring.tendsto_pow_div_factorial_atTop (D : ℝ)
  have hpos : (0:ℝ) < 1 / ((C:ℝ) + 1) := by positivity
  filter_upwards [h.eventually (gt_mem_nhds hpos)] with n hn
  have hf : (0:ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [div_lt_div_iff₀ hf (by positivity)] at hn
  have hD : (0:ℝ) ≤ (D:ℝ) ^ n := pow_nonneg (Nat.cast_nonneg D) n
  have : (C:ℝ) * (D:ℝ) ^ n < (Nat.factorial n : ℝ) := by nlinarith
  exact_mod_cast this

/-- The hypothesis at `n = 1` (so `ε = 1/2`), with the tower constant hidden behind a variable. -/
theorem exists_K (h : AbcInequalityRationals.Statement) :
    ∃ K : ℕ, NaturalInequalityAt (1 / (((1:ℕ):ℝ) + 1)) (K : ℝ) := ⟨_, h 1⟩

theorem core {K : ℕ} (hK : NaturalInequalityAt (1 / (((1:ℕ):ℝ) + 1)) (K : ℝ)) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (habc : a + b = c) :
    c ^ 4 ≤ K ^ 4 * naturalRadical (a * b * c) ^ 6 := by
  have h1 := hK a b c ha hb hab habc
  have e : (1:ℝ) + 1 / (((1:ℕ):ℝ) + 1) = 3 / 2 := by norm_num
  rw [e] at h1
  have hr : (0:ℝ) ≤ (naturalRadical (a * b * c) : ℝ) := Nat.cast_nonneg _
  have h2 : ((naturalRadical (a * b * c) : ℝ) ^ ((3:ℝ) / 2)) ^ (4:ℕ)
      = (naturalRadical (a * b * c) : ℝ) ^ (6:ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr, ← Real.rpow_natCast]
    norm_num
  have hc : (0:ℝ) ≤ (c:ℝ) := Nat.cast_nonneg _
  have h3 := pow_le_pow_left₀ hc h1 4
  rw [mul_pow, h2] at h3
  exact_mod_cast h3

theorem bound {K : ℕ} (hK : NaturalInequalityAt (1 / (((1:ℕ):ℝ) + 1)) (K : ℝ)) {a b c P Q : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (habc : a + b = c) (hPQ : P * Q = a * b * c) (hP : Powerful P)
    (hPc : P ≤ c) : c ≤ K ^ 4 * naturalRadical Q ^ 6 := by
  have hcore := core hK ha hb hab habc
  have hc0 : 0 < c := by omega
  have habc0 : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc0
  have hP0 : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h0 | h0
    · rw [h0, zero_mul] at hPQ; omega
    · exact h0
  have hrad : naturalRadical (a * b * c) ≤ naturalRadical P * naturalRadical Q :=
    hPQ ▸ rad_mul_le P Q
  have hsq : naturalRadical P ^ 2 ≤ P := Nat.le_of_dvd hP0 (rad_sq_dvd hP)
  have h6 : naturalRadical (a * b * c) ^ 6 ≤ c ^ 3 * naturalRadical Q ^ 6 := by
    calc naturalRadical (a * b * c) ^ 6 ≤ (naturalRadical P * naturalRadical Q) ^ 6 :=
          Nat.pow_le_pow_left hrad 6
      _ = (naturalRadical P ^ 2) ^ 3 * naturalRadical Q ^ 6 := by ring
      _ ≤ c ^ 3 * naturalRadical Q ^ 6 := by
          gcongr
          exact hsq.trans hPc
  have h7 : c ^ 3 * c ≤ c ^ 3 * (K ^ 4 * naturalRadical Q ^ 6) := by
    calc c ^ 3 * c = c ^ 4 := by ring
      _ ≤ K ^ 4 * naturalRadical (a * b * c) ^ 6 := hcore
      _ ≤ K ^ 4 * (c ^ 3 * naturalRadical Q ^ 6) := Nat.mul_le_mul_left _ h6
      _ = c ^ 3 * (K ^ 4 * naturalRadical Q ^ 6) := by ring
  exact Nat.le_of_mul_le_mul_left h7 (pow_pos hc0 3)

theorem v1 {K : ℕ} (hK : NaturalInequalityAt (1 / (((1:ℕ):ℝ) + 1)) (K : ℝ)) :
    EventuallyNotPowerful (2 ^ · + 1) := by
  refine Filter.eventually_atTop.2 ⟨K ^ 4 * 64, fun n hn hpow => ?_⟩
  have hb := bound hK (a := 2 ^ n) (b := 1) (c := 2 ^ n + 1) (P := 2 ^ n + 1) (Q := 2 ^ n)
    (by positivity) one_pos (Nat.coprime_one_right _) rfl (by ring) hpow le_rfl
  have hr : naturalRadical (2 ^ n) ^ 6 ≤ 2 ^ 6 := Nat.pow_le_pow_left (rad_two_pow_le n) 6
  have h2 : K ^ 4 * naturalRadical (2 ^ n) ^ 6 ≤ K ^ 4 * 64 := Nat.mul_le_mul_left _ hr
  have h3 : n < 2 ^ n := n.lt_two_pow_self
  omega

theorem v2 {K : ℕ} (hK : NaturalInequalityAt (1 / (((1:ℕ):ℝ) + 1)) (K : ℝ)) :
    EventuallyNotPowerful (2 ^ · - 1) := by
  refine Filter.eventually_atTop.2 ⟨K ^ 4 * 64 + 1, fun n hn hpow => ?_⟩
  have h3 : n < 2 ^ n := n.lt_two_pow_self
  have hpos : 0 < 2 ^ n - 1 := by omega
  have hb := bound hK (a := 2 ^ n - 1) (b := 1) (c := 2 ^ n) (P := 2 ^ n - 1) (Q := 2 ^ n)
    hpos one_pos (Nat.coprime_one_right _) (by omega) (by ring) hpow (Nat.sub_le _ _)
  have hr : naturalRadical (2 ^ n) ^ 6 ≤ 2 ^ 6 := Nat.pow_le_pow_left (rad_two_pow_le n) 6
  have h2 : K ^ 4 * naturalRadical (2 ^ n) ^ 6 ≤ K ^ 4 * 64 := Nat.mul_le_mul_left _ hr
  omega

theorem rad_fact_pow_six (n : ℕ) : naturalRadical (Nat.factorial n) ^ 6 ≤ 4096 ^ n := by
  calc naturalRadical (Nat.factorial n) ^ 6 ≤ (4 ^ n) ^ 6 :=
        Nat.pow_le_pow_left (rad_factorial_le n) 6
    _ = 4096 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem v3 {K : ℕ} (hK : NaturalInequalityAt (1 / (((1:ℕ):ℝ) + 1)) (K : ℝ)) :
    EventuallyNotPowerful (fun n => Nat.factorial n + 1) := by
  filter_upwards [fact_growth (K ^ 4) 4096] with n hn hpow
  have hb := bound hK (a := Nat.factorial n) (b := 1) (c := Nat.factorial n + 1)
    (P := Nat.factorial n + 1) (Q := Nat.factorial n)
    (Nat.factorial_pos n) one_pos (Nat.coprime_one_right _) rfl (by ring) hpow le_rfl
  have h2 : K ^ 4 * naturalRadical (Nat.factorial n) ^ 6 ≤ K ^ 4 * 4096 ^ n :=
    Nat.mul_le_mul_left _ (rad_fact_pow_six n)
  omega

theorem v4 {K : ℕ} (hK : NaturalInequalityAt (1 / (((1:ℕ):ℝ) + 1)) (K : ℝ)) :
    EventuallyNotPowerful (fun n => Nat.factorial n - 1) := by
  filter_upwards [fact_growth (K ^ 4) 4096, Filter.eventually_ge_atTop 2] with n hn hn2 hpow
  have hf2 : 2 ≤ Nat.factorial n := by
    calc 2 = Nat.factorial 2 := rfl
      _ ≤ Nat.factorial n := Nat.factorial_le hn2
  have hb := bound hK (a := Nat.factorial n - 1) (b := 1) (c := Nat.factorial n)
    (P := Nat.factorial n - 1) (Q := Nat.factorial n)
    (by omega) one_pos (Nat.coprime_one_right _) (by omega) (by ring) hpow (Nat.sub_le _ _)
  have h2 : K ^ 4 * naturalRadical (Nat.factorial n) ^ 6 ≤ K ^ 4 * 4096 ^ n :=
    Nat.mul_le_mul_left _ (rad_fact_pow_six n)
  omega

theorem main : Target := fun h => by
  obtain ⟨K, hK⟩ := exists_K h
  exact ⟨v1 hK, v2 hK, v3 hK, v4 hK⟩

end Erdos936.Dev

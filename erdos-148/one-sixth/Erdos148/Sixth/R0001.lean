module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


namespace Sixth1

/-- Divisor bound: for every `ε > 0` there is `C > 0` with `d(N) ≤ C N^ε` for all `N ≥ 1`. -/
def Claim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → (N.divisors.card : ℝ) ≤ C * (N : ℝ) ^ ε

end Sixth1

namespace Sixth1Aux

open Finset

/-- per-prime-power factor bound -/
lemma factor_le (ε : ℝ) (hε : 0 < ε) (p a : ℕ) (hp : 2 ≤ p) :
    ((a : ℝ) + 1) ≤ (if (p : ℝ) ^ ε < 2 then 1 + 1 / ((2 : ℝ) ^ ε - 1) else 1)
      * ((p : ℝ) ^ ε) ^ a := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hy : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hxy : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp' hε.le
  split_ifs with h
  · set t : ℝ := (2 : ℝ) ^ ε - 1 with ht
    have tpos : 0 < t := by linarith
    have h1 : 1 + (a : ℝ) * t ≤ ((2 : ℝ) ^ ε) ^ a := by
      have := one_add_mul_le_pow (a := t) (by linarith) a
      simpa [ht] using this
    have h2 : ((2 : ℝ) ^ ε) ^ a ≤ ((p : ℝ) ^ ε) ^ a :=
      pow_le_pow_left₀ (by positivity) hxy a
    have h3 : (a : ℝ) + 1 ≤ (1 + 1 / t) * (1 + (a : ℝ) * t) := by
      have e : (a : ℝ) * t * (1 / t) = a := by field_simp
      have hit : 0 < 1 / t := by positivity
      have hat : 0 ≤ (a : ℝ) * t := by positivity
      nlinarith
    have hK : 0 ≤ 1 + 1 / t := by positivity
    calc ((a : ℝ) + 1) ≤ (1 + 1 / t) * (1 + (a : ℝ) * t) := h3
      _ ≤ (1 + 1 / t) * ((p : ℝ) ^ ε) ^ a :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hK
  · push Not at h
    have h2 : (2 : ℝ) ^ a ≤ ((p : ℝ) ^ ε) ^ a := pow_le_pow_left₀ (by norm_num) h a
    have h3 : ((a : ℝ) + 1) ≤ (2 : ℝ) ^ a := by
      have : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
      exact_mod_cast this
    linarith

lemma prod_rpow' (s : Finset ℕ) (f : ℕ → ℝ) (hs : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hs a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg (fun i hi => hs i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))]

lemma small_prime_lt (ε : ℝ) (hε : 0 < ε) (p : ℕ) (h : (p : ℝ) ^ ε < 2) :
    p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ := by
  by_contra hc
  push Not at hc
  have h1 : (2 : ℝ) ^ (1 / ε) ≤ p :=
    (Nat.le_ceil _).trans (by exact_mod_cast hc)
  have h2 : ((2 : ℝ) ^ (1 / ε)) ^ ε ≤ (p : ℝ) ^ ε :=
    Real.rpow_le_rpow (by positivity) h1 hε.le
  rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at h2
  linarith

end Sixth1Aux

open Sixth1Aux Finset in
theorem Sixth1.proved : Sixth1.Claim := by
  intro ε hε
  set K : ℝ := 1 + 1 / ((2 : ℝ) ^ ε - 1) with hK
  have hy : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have K1 : 1 ≤ K := by
    have : 0 < 1 / ((2 : ℝ) ^ ε - 1) := by
      apply div_pos one_pos; linarith
    linarith
  set B : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  refine ⟨K ^ B, by positivity, ?_⟩
  intro N hN
  have hN0 : N ≠ 0 := hN.ne'
  set g : ℕ → ℝ := fun p => if (p : ℝ) ^ ε < 2 then K else 1 with hg
  -- N as a product
  have hNprod : (N : ℝ) = ∏ p ∈ N.primeFactors, ((p : ℝ) ^ (N.factorization p)) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN0]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast
    rfl
  have hNε : (N : ℝ) ^ ε = ∏ p ∈ N.primeFactors, ((p : ℝ) ^ ε) ^ (N.factorization p) := by
    rw [hNprod, prod_rpow' _ _ (fun i _ => by positivity)]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), mul_comm]
  have hd : (N.divisors.card : ℝ) = ∏ p ∈ N.primeFactors, ((N.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hN0]
    push_cast
    rfl
  have hstep : (N.divisors.card : ℝ) ≤
      ∏ p ∈ N.primeFactors, (g p * ((p : ℝ) ^ ε) ^ (N.factorization p)) := by
    rw [hd]
    apply Finset.prod_le_prod₀
    · intro p _; positivity
    · intro p hp
      exact factor_le ε hε p _ (Nat.prime_of_mem_primeFactors hp).two_le
  have hg_le : ∏ p ∈ N.primeFactors, g p ≤ K ^ B := by
    rw [hg, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hsub : (N.primeFactors.filter (fun p : ℕ => (p : ℝ) ^ ε < 2)) ⊆ Finset.range B := by
      intro p hp
      rw [Finset.mem_filter] at hp
      exact Finset.mem_range.mpr (small_prime_lt ε hε p hp.2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    exact pow_le_pow_right₀ K1 hc
  calc (N.divisors.card : ℝ)
      ≤ ∏ p ∈ N.primeFactors, (g p * ((p : ℝ) ^ ε) ^ (N.factorization p)) := hstep
    _ = (∏ p ∈ N.primeFactors, g p) * (N : ℝ) ^ ε := by
        rw [Finset.prod_mul_distrib, hNε]
    _ ≤ K ^ B * (N : ℝ) ^ ε := by
        apply mul_le_mul_of_nonneg_right hg_le
        positivity

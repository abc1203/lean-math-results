module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace R0001

/-- Divisor bound: the number of divisors of `N` is `O_ε(N^ε)`. -/
def Claim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
    (N.divisors.card : ℝ) ≤ C * (N : ℝ) ^ ε

end R0001

namespace R0001

lemma key (ε : ℝ) (hε : 0 < ε) (p a : ℕ) (hp : 2 ≤ p) :
    ((a : ℝ) + 1) ≤ (if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then 1 + 1 / (ε * Real.log 2) else 1) *
      (((p : ℝ) ^ a) ^ ε) := by
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  rw [← Real.rpow_natCast_mul hp0]
  split_ifs with h
  · have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set t := ε * Real.log 2 with ht
    have htpos : 0 < t := mul_pos hε hl
    have h1 : (2 : ℝ) ^ ((a : ℝ) * ε) ≤ (p : ℝ) ^ ((a : ℝ) * ε) :=
      Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
    have h2 : (2 : ℝ) ^ ((a : ℝ) * ε) = Real.exp (Real.log 2 * ((a : ℝ) * ε)) :=
      Real.rpow_def_of_pos (by norm_num) _
    have h3 : Real.log 2 * ((a : ℝ) * ε) + 1 ≤ Real.exp (Real.log 2 * ((a : ℝ) * ε)) :=
      Real.add_one_le_exp _
    have h4 : Real.log 2 * ((a : ℝ) * ε) = t * a := by rw [ht]; ring
    have h5 : (1 / t) * (t * a) = a := by field_simp
    have h6 : 0 ≤ 1 / t := by positivity
    have ha : (0 : ℝ) ≤ a := by positivity
    have hX : 1 + t * a ≤ (p : ℝ) ^ ((a : ℝ) * ε) := by
      rw [← h4]; linarith
    have hK : (0 : ℝ) ≤ 1 + 1 / t := by linarith
    calc ((a : ℝ) + 1) = (1 + 1 / t) * (1 + t * a) - t * a - 1 / t := by
          rw [add_mul, mul_add (1 / t), h5]; ring
      _ ≤ (1 + 1 / t) * (1 + t * a) := by nlinarith [mul_nonneg htpos.le ha]
      _ ≤ (1 + 1 / t) * (p : ℝ) ^ ((a : ℝ) * ε) := mul_le_mul_of_nonneg_left hX hK
  · replace h := not_lt.mp h
    have hM : (2 : ℝ) ^ (1 / ε) ≤ p :=
      (Nat.le_ceil _).trans (by exact_mod_cast h)
    have hpe : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      have : ((2 : ℝ) ^ (1 / ε)) ^ ε = 2 := by
        rw [← Real.rpow_mul (by norm_num)]
        rw [one_div, inv_mul_cancel₀ hε.ne', Real.rpow_one]
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := this.symm
        _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hM hε.le
    rw [one_mul, mul_comm, Real.rpow_mul_natCast hp0]
    have hn : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
    have hn' : (a : ℝ) + 1 ≤ (2 : ℝ) ^ a := by exact_mod_cast hn
    exact hn'.trans (pow_le_pow_left₀ (by norm_num) hpe a)

lemma prod_rpow' (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (r : ℝ) :
    ∏ i ∈ s, f i ^ r = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
      Real.mul_rpow (hf a) (Finset.prod_nonneg (fun i _ => hf i))]

lemma card_divisors_le (N : ℕ) (hN0 : N ≠ 0) :
    N.divisors.card ≤ ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
  have hfac : ∀ d ∈ N.divisors, ∀ p, d.factorization p ≤ N.factorization p := by
    intro d hd p
    have hdvd : d ∣ N := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    exact Finsupp.le_def.1 ((Nat.factorization_le_iff_dvd hd0 hN0).mpr hdvd) p
  calc N.divisors.card
      ≤ (N.primeFactors.pi (fun p => Finset.range (N.factorization p + 1))).card := by
        apply Finset.card_le_card_of_injOn (fun d p _ => d.factorization p)
        · intro d hd
          rw [Finset.mem_coe] at hd
          rw [Finset.mem_coe, Finset.mem_pi]
          intro p _
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hfac d hd p))
        · intro d1 hd1 d2 hd2 heq
          rw [Finset.mem_coe] at hd1 hd2
          have h10 : d1 ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd1)
          have h20 : d2 ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd2)
          apply Nat.eq_of_factorization_eq h10 h20
          intro p
          by_cases hp : p ∈ N.primeFactors
          · exact congrFun (congrFun heq p) hp
          · have hz : N.factorization p = 0 := by
              rw [← Nat.support_factorization] at hp
              exact Finsupp.notMem_support_iff.mp hp
            have e1 := hfac d1 hd1 p
            have e2 := hfac d2 hd2 p
            omega
    _ = ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
        rw [Finset.card_pi]
        simp

end R0001

theorem R0001.proved : R0001.Claim := by
  intro ε hε
  set M := ⌈(2 : ℝ) ^ (1 / ε)⌉₊ with hMdef
  set K : ℝ := 1 + 1 / (ε * Real.log 2) with hKdef
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 1 / (ε * Real.log 2) := by positivity
    rw [hKdef]; linarith
  have hKpos : 0 < K := by linarith
  refine ⟨K ^ M, by positivity, ?_⟩
  intro N hN
  have hN0 : N ≠ 0 := hN.ne'
  have hcard : (N.divisors.card : ℝ) ≤ ∏ p ∈ N.primeFactors, ((N.factorization p : ℝ) + 1) := by
    have := R0001.card_divisors_le N hN0
    exact_mod_cast this
  refine hcard.trans ?_
  have hNeq : (N : ℝ) = ∏ p ∈ N.primeFactors, ((p : ℝ) ^ (N.factorization p)) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN0]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast
    rfl
  rw [hNeq, ← R0001.prod_rpow' _ (fun p => (p : ℝ) ^ (N.factorization p)) (fun p => by positivity)]
  have hc : ∏ p ∈ N.primeFactors, (if p < M then K else 1) ≤ K ^ M := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    apply pow_le_pow_right₀ hK1
    calc (N.primeFactors.filter (fun p => p < M)).card ≤ (Finset.range M).card :=
          Finset.card_le_card (fun x hx => by
            simp only [Finset.mem_filter] at hx
            exact Finset.mem_range.mpr hx.2)
      _ = M := Finset.card_range M
  calc ∏ p ∈ N.primeFactors, ((N.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ N.primeFactors, ((if p < M then K else 1) * (((p : ℝ) ^ (N.factorization p)) ^ ε)) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity)
          (fun p hp => R0001.key ε hε p _ (Nat.prime_of_mem_primeFactors hp).two_le)
    _ = (∏ p ∈ N.primeFactors, (if p < M then K else 1)) *
          ∏ p ∈ N.primeFactors, (((p : ℝ) ^ (N.factorization p)) ^ ε) :=
        Finset.prod_mul_distrib
    _ ≤ K ^ M * ∏ p ∈ N.primeFactors, (((p : ℝ) ^ (N.factorization p)) ^ ε) :=
        mul_le_mul_of_nonneg_right hc
          (Finset.prod_nonneg (fun p _ => by positivity))

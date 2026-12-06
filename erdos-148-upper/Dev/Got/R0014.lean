module

public import Dev.Stmts2

@[expose] public section

namespace R0014

/-- sum of u^(-3/2) over a finite set of positive integers is at most 3 -/
def Claim : Prop := E148.ZetaS

end R0014

namespace R0014

lemma rpow_neg_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 / 2) : ℝ) = 1 / (x * Real.sqrt x) := by
  rw [Real.rpow_neg hx.le, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx.le (by norm_num)]
  norm_num [one_div]

lemma step_ineq (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb2 : b ^ 2 = a ^ 2 + 1) :
    1 / (b ^ 2 * b) ≤ 2 / a - 2 / b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : (b - a) * (b + a) = 1 := by nlinarith
  have h2 : a * (b + a) ≤ 2 * b ^ 2 := by nlinarith
  have h3 : a ≤ 2 * b ^ 2 * (b - a) := by
    have hba : 0 < b + a := by linarith
    have : a * (b + a) ≤ 2 * b ^ 2 * (b - a) * (b + a) := by nlinarith
    exact le_of_mul_le_mul_right this hba
  rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma icc_bound (M : ℕ) (hM : 1 ≤ M) :
    ∑ u ∈ Finset.Icc 1 M, (u : ℝ) ^ (-(3 / 2) : ℝ) ≤ 3 - 2 / Real.sqrt M := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [rpow_neg_three_halves hpos]
    have key := step_ineq (Real.sqrt n) (Real.sqrt ((n + 1 : ℕ) : ℝ))
      (Real.sqrt_pos.mpr hn') (Real.sqrt_le_sqrt (by push_cast; linarith))
      (by rw [Real.sq_sqrt hn'.le, Real.sq_sqrt hpos.le]; push_cast; ring)
    rw [Real.sq_sqrt hpos.le] at key
    linarith

end R0014

theorem R0014.proved : R0014.Claim := by
  intro s hs
  by_cases hse : s = ∅
  · subst hse; simp
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hse
  set M := s.sup id with hMdef
  have hsub : s ⊆ Finset.Icc 1 M := by
    intro u hu
    rw [Finset.mem_Icc]
    exact ⟨hs u hu, Finset.le_sup (f := id) hu⟩
  have hM : 1 ≤ M := by
    obtain ⟨u, hu⟩ := hne
    exact le_trans (hs u hu) (Finset.le_sup (f := id) hu)
  calc ∑ u ∈ s, (u : ℝ) ^ (-(3 / 2) : ℝ)
      ≤ ∑ u ∈ Finset.Icc 1 M, (u : ℝ) ^ (-(3 / 2) : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro i _ _
        positivity
    _ ≤ 3 - 2 / Real.sqrt M := R0014.icc_bound M hM
    _ ≤ 3 := by
        have : 0 ≤ 2 / Real.sqrt M := by positivity
        linarith

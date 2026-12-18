module

public import HybridJacobsthal.Defs
public import HybridJacobsthal.R0001
public import HybridJacobsthal.R0002

@[expose] public section

open Classical

namespace R0003

/-- Sub-Gaussian tail (L61 (b)) from the exponential-moment bound, by Markov with `s = ± λ / (2 σ2)`. -/
def Claim : Prop :=
  R0001.Claim → R0002.Claim →
  ∀ (W : Finset ℕ) (J : ℝ) (T : Finset ℕ), (∀ t ∈ T, 1 ≤ t) →
    (W.card : ℝ) ≤ J →
    (∀ t ∈ T, ∀ r : ℕ, ((W.filter fun n => n % t = r).card : ℝ) ≤ J / t + 1) →
    ∀ lam σ2 : ℝ, 0 < lam → 0 < σ2 →
    ∑ t ∈ T, (J / t + 1) * (J / t) ≤ σ2 →
    (∀ t ∈ T, lam * (J / t + 1) ≤ 2 * σ2) →
    ∀ A ⊆ W,
      (((HJ.sysT T).filter fun a => lam ≤ |(HJ.sift T a A : ℝ) - A.card * HJ.V T|).card : ℝ) ≤
        2 * (HJ.sysT T).card * Real.exp (-(lam ^ 2 / (4 * σ2)))

end R0003

namespace R0003

lemma markov {α : Type*} (S : Finset α) (D : α → ℝ) (s lam B : ℝ) (hs : 0 < s)
    (h : ∑ a ∈ S, Real.exp (s * D a) ≤ B) :
    ((S.filter fun a => lam ≤ D a).card : ℝ) ≤ B * Real.exp (-(s * lam)) := by
  have h1 : ((S.filter fun a => lam ≤ D a).card : ℝ) * Real.exp (s * lam) ≤ B := by
    calc ((S.filter fun a => lam ≤ D a).card : ℝ) * Real.exp (s * lam)
        = ∑ a ∈ S.filter (fun a => lam ≤ D a), Real.exp (s * lam) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ S.filter (fun a => lam ≤ D a), Real.exp (s * D a) :=
          Finset.sum_le_sum (fun a ha => Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp ha).2 hs.le))
      _ ≤ ∑ a ∈ S, Real.exp (s * D a) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => (Real.exp_pos _).le)
      _ ≤ B := h
  have he : Real.exp (s * lam) * Real.exp (-(s * lam)) = 1 := by
    rw [← Real.exp_add]; simp
  calc ((S.filter fun a => lam ≤ D a).card : ℝ)
      = ((S.filter fun a => lam ≤ D a).card : ℝ) * Real.exp (s * lam) * Real.exp (-(s * lam)) := by
        rw [mul_assoc, he, mul_one]
    _ ≤ B * Real.exp (-(s * lam)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

end R0003

theorem R0003.proved : R0003.Claim := by
  intro h1 h2 W J T hT hW hres lam σ2 hlam hσ hsum hadm A hA
  set N : ℝ := ((HJ.sysT T).card : ℝ) with hN
  set D : (ℕ → ℕ) → ℝ := fun a => (HJ.sift T a A : ℝ) - A.card * HJ.V T with hD
  set s : ℝ := lam / (2 * σ2) with hsdef
  have hs : 0 < s := by positivity
  have hadm' : ∀ t ∈ T, |s| * (J / t + 1) ≤ 1 := by
    intro t ht
    rw [abs_of_pos hs, hsdef, div_mul_eq_mul_div, div_le_one (by positivity)]
    linarith [hadm t ht]
  have hadm'' : ∀ t ∈ T, |-s| * (J / t + 1) ≤ 1 := by
    intro t ht; rw [abs_neg]; exact hadm' t ht
  have hP := h2 h1 W J T hT hW hres s hadm' A hA
  have hM := h2 h1 W J T hT hW hres (-s) hadm'' A hA
  have hB : N * Real.exp (s ^ 2 * ∑ t ∈ T, (J / t + 1) * (J / t)) ≤ N * Real.exp (s ^ 2 * σ2) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))) (Nat.cast_nonneg _)
  rw [neg_sq] at hM
  have hP' : ∑ a ∈ HJ.sysT T, Real.exp (s * D a) ≤ N * Real.exp (s ^ 2 * σ2) := le_trans hP hB
  have hM' : ∑ a ∈ HJ.sysT T, Real.exp (s * (fun a => -D a) a) ≤ N * Real.exp (s ^ 2 * σ2) := by
    refine le_trans (le_of_eq ?_) (le_trans hM hB)
    refine Finset.sum_congr rfl (fun a _ => ?_)
    congr 1; simp only [hD]; ring
  have k1 := R0003.markov (HJ.sysT T) D s lam _ hs hP'
  have k2 := R0003.markov (HJ.sysT T) (fun a => -D a) s lam _ hs hM'
  have hexp : Real.exp (s ^ 2 * σ2) * Real.exp (-(s * lam)) = Real.exp (-(lam ^ 2 / (4 * σ2))) := by
    rw [← Real.exp_add]; congr 1; rw [hsdef]; field_simp; ring
  rw [mul_assoc, hexp] at k1 k2
  have hsub : ((HJ.sysT T).filter fun a => lam ≤ |(HJ.sift T a A : ℝ) - A.card * HJ.V T|) ⊆
      ((HJ.sysT T).filter fun a => lam ≤ D a) ∪ ((HJ.sysT T).filter fun a => lam ≤ -D a) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases le_abs.mp ha.2 with h | h
    · exact Or.inl ⟨ha.1, h⟩
    · exact Or.inr ⟨ha.1, h⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc' : (((HJ.sysT T).filter fun a => lam ≤ |(HJ.sift T a A : ℝ) - A.card * HJ.V T|).card : ℝ)
      ≤ (((HJ.sysT T).filter fun a => lam ≤ D a).card : ℝ)
        + (((HJ.sysT T).filter fun a => lam ≤ -D a).card : ℝ) := by
    exact_mod_cast hc
  linarith

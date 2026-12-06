module

public import Dev.Stmts

@[expose] public section

namespace R0019

/-- majorization lemma -/
def Claim : Prop := E148.MajorS

end R0019

namespace R0019

theorem abel_key (n : ℕ) (w z : ℕ → ℝ) (hw : ∀ l < n, 0 < w l)
    (hmono : ∀ l, l + 1 < n → w l ≤ w (l + 1))
    (hs : ∀ k ≤ n, ∑ l ∈ Finset.range k, z l ≤ ∑ l ∈ Finset.range k, w l) :
    ∀ k, k ≤ n → ∑ l ∈ Finset.range k, (z l - w l) / w l ≤
      (∑ l ∈ Finset.range k, (z l - w l)) / w (k - 1) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel]
    have hD : ∑ l ∈ Finset.range k, (z l - w l) ≤ 0 := by
      rw [Finset.sum_sub_distrib]; linarith [hs k (by omega)]
    have hwk : 0 < w k := hw k (by omega)
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0; simp
    · have hwk1 : 0 < w (k-1) := hw (k-1) (by omega)
      have hle : w (k-1) ≤ w k := by
        have := hmono (k-1) (by omega)
        rwa [Nat.sub_add_cancel hpos] at this
      have h1 := ih (by omega)
      have h2 : (∑ l ∈ Finset.range k, (z l - w l)) / w (k-1)
          ≤ (∑ l ∈ Finset.range k, (z l - w l)) / w k := by
        rw [div_le_div_iff₀ hwk1 hwk]
        nlinarith
      rw [add_div]
      linarith

end R0019

theorem R0019.proved : R0019.Claim := by
  intro n w z hw hz hmono hs
  have hS : ∑ l ∈ Finset.range n, (z l - w l) / w l ≤ 0 := by
    have h := R0019.abel_key n w z hw hmono hs n le_rfl
    have hD : ∑ l ∈ Finset.range n, (z l - w l) ≤ 0 := by
      rw [Finset.sum_sub_distrib]; linarith [hs n le_rfl]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · have hwn : 0 < w (n - 1) := hw (n-1) (by omega)
      have : (∑ l ∈ Finset.range n, (z l - w l)) / w (n - 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hD hwn.le
      linarith
  have hlog : ∑ l ∈ Finset.range n, Real.log (z l / w l) ≤ 0 := by
    calc ∑ l ∈ Finset.range n, Real.log (z l / w l)
        ≤ ∑ l ∈ Finset.range n, (z l - w l) / w l := by
          apply Finset.sum_le_sum
          intro l hl
          rw [Finset.mem_range] at hl
          have hwl := hw l hl
          have hzl := hz l hl
          have := Real.log_le_sub_one_of_pos (div_pos hzl hwl)
          have e : z l / w l - 1 = (z l - w l) / w l := by
            field_simp
          linarith
      _ ≤ 0 := hS
  have hprod : ∏ l ∈ Finset.range n, (z l / w l) ≤ 1 := by
    have e : ∏ l ∈ Finset.range n, (z l / w l)
        = Real.exp (∑ l ∈ Finset.range n, Real.log (z l / w l)) := by
      rw [Real.exp_sum]
      apply Finset.prod_congr rfl
      intro l hl
      rw [Finset.mem_range] at hl
      rw [Real.exp_log (div_pos (hz l hl) (hw l hl))]
    rw [e]
    calc Real.exp _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hlog
      _ = 1 := Real.exp_zero
  have hz' : ∏ l ∈ Finset.range n, z l
      = (∏ l ∈ Finset.range n, w l) * ∏ l ∈ Finset.range n, (z l / w l) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro l hl
    rw [Finset.mem_range] at hl
    have := (hw l hl).ne'
    field_simp
  have hWpos : 0 ≤ ∏ l ∈ Finset.range n, w l := by
    apply Finset.prod_nonneg
    intro l hl
    rw [Finset.mem_range] at hl
    exact (hw l hl).le
  rw [hz']
  calc (∏ l ∈ Finset.range n, w l) * ∏ l ∈ Finset.range n, (z l / w l)
      ≤ (∏ l ∈ Finset.range n, w l) * 1 := mul_le_mul_of_nonneg_left hprod hWpos
    _ = ∏ l ∈ Finset.range n, w l := mul_one _

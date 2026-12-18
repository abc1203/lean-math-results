/-
Mertens-type inputs, derived from Lean Pool (Apache License 2.0,
https://github.com/LeanPool/lean-pool), module `LeanPool.IwaniecLinearSieve.PrimeSums.Product`.
-/
module

public import HybridJacobsthal.Defs
public import LeanPool.IwaniecLinearSieve.PrimeSums.Product

@[expose] public section

open Classical Filter

namespace HJ

theorem sum_primesLE_eq_S (y : ℝ) :
    ∑ t ∈ primesLE y, (1 / (t : ℝ)) = IwaniecLinearSieve.S y := by
  rw [IwaniecLinearSieve.S_eq_sum, primesLE, Finset.sum_filter]
  simp [one_div]

theorem primesLE_eq_primesLT (y : ℝ) :
    primesLE y = IwaniecLinearSieve.primesLT ((⌊y⌋₊ : ℝ) + 1) := by
  ext p
  rw [IwaniecLinearSieve.mem_primesLT, primesLE, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    exact_mod_cast h1
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    exact_mod_cast h2

theorem V_eq_R (y : ℝ) : V (primesLE y) = IwaniecLinearSieve.R ((⌊y⌋₊ : ℝ) + 1) := by
  rw [V, IwaniecLinearSieve.R, primesLE_eq_primesLT]
  simp [one_div]

theorem mertens_V_lower : ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, 2 ≤ y → c / Real.log y ≤ V (primesLE y) := by
  obtain ⟨c, hc, h⟩ := IwaniecLinearSieve.R_lower
  refine ⟨c / 2, by positivity, fun y hy => ?_⟩
  have hfl : (2 : ℝ) ≤ (⌊y⌋₊ : ℝ) + 1 := by
    have : (1 : ℝ) ≤ ⌊y⌋₊ := by
      have : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_num; linarith)
      exact_mod_cast this
    linarith
  have h1 := h _ hfl
  rw [V_eq_R]
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hle : Real.log ((⌊y⌋₊ : ℝ) + 1) ≤ 2 * Real.log y := by
    rw [← Real.log_rpow (by linarith)]
    apply Real.log_le_log (by linarith)
    have : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
    have h3 : y ^ (2:ℝ) = y * y := by rw [Real.rpow_two, sq]
    have h4 : y + 1 ≤ y * y := by nlinarith
    rw [h3]
    linarith
  have hpos : 0 < Real.log ((⌊y⌋₊ : ℝ) + 1) := Real.log_pos (by linarith)
  calc c / 2 / Real.log y = c / (2 * Real.log y) := by ring
    _ ≤ c / Real.log ((⌊y⌋₊ : ℝ) + 1) := by
        apply div_le_div_of_nonneg_left hc.le hpos hle
    _ ≤ _ := h1

theorem mertens_sum_upper : ∃ C : ℝ, ∀ y : ℝ, 3 ≤ y →
    ∑ t ∈ primesLE y, (1 / (t : ℝ)) ≤ Real.log (Real.log y) + C := by
  obtain ⟨c₅, C, h⟩ := IwaniecLinearSieve.S_asymp
  refine ⟨c₅ + |C|, fun y hy => ?_⟩
  rw [sum_primesLE_eq_S]
  have h1 := h y (by linarith)
  have h2 : C * IwaniecLinearSieve.pntE y ≤ |C| := by
    have := IwaniecLinearSieve.pntE_le_one y
    have := IwaniecLinearSieve.pntE_nonneg y
    calc C * IwaniecLinearSieve.pntE y ≤ |C| * IwaniecLinearSieve.pntE y := by
          apply mul_le_mul_of_nonneg_right (le_abs_self C) (by assumption)
      _ ≤ |C| * 1 := by apply mul_le_mul_of_nonneg_left (by assumption) (abs_nonneg C)
      _ = |C| := mul_one _
  have := (abs_le.mp h1).2
  linarith

theorem mertens_tail (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ z : ℝ in atTop,
      ∑ p ∈ primesLE z \ primesLE (z ^ θ), (1 / (p : ℝ)) ≤ Real.log (1 / θ) + η := by
  obtain ⟨c₅, C, h⟩ := IwaniecLinearSieve.S_asymp
  have hzθ : Tendsto (fun z : ℝ => z ^ θ) atTop atTop := tendsto_rpow_atTop hθ0
  have hE : Tendsto (fun z : ℝ => IwaniecLinearSieve.pntE (z ^ θ)) atTop (nhds 0) :=
    IwaniecLinearSieve.tendsto_pntE.comp hzθ
  have hsmall : ∀ᶠ z : ℝ in atTop, 2 * |C| * IwaniecLinearSieve.pntE (z ^ θ) < η := by
    have : Tendsto (fun z : ℝ => 2 * |C| * IwaniecLinearSieve.pntE (z ^ θ)) atTop (nhds 0) := by
      simpa using hE.const_mul (2 * |C|)
    exact this.eventually (gt_mem_nhds hη)
  filter_upwards [hsmall, hzθ.eventually (eventually_ge_atTop 2), eventually_ge_atTop (2 : ℝ)]
    with z hs hz2 hz
  have hle : z ^ θ ≤ z := by
    calc z ^ θ ≤ z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ1.le
      _ = z := Real.rpow_one z
  have hsub : primesLE (z ^ θ) ⊆ primesLE z := by
    intro p hp
    simp only [primesLE, Finset.mem_filter, Finset.mem_range] at hp ⊢
    refine ⟨?_, hp.2⟩
    have : ⌊z ^ θ⌋₊ ≤ ⌊z⌋₊ := Nat.floor_le_floor hle
    omega
  rw [Finset.sum_sdiff_eq_sub hsub, sum_primesLE_eq_S, sum_primesLE_eq_S]
  have h1 := h z hz
  have h2 := h (z ^ θ) hz2
  have hloglog : Real.log (Real.log (z ^ θ)) = Real.log θ + Real.log (Real.log z) := by
    rw [Real.log_rpow (by linarith)]
    rw [Real.log_mul hθ0.ne' (Real.log_pos (by linarith)).ne']
  have hinv : Real.log (1 / θ) = - Real.log θ := by
    rw [one_div, Real.log_inv]
  have hEle : IwaniecLinearSieve.pntE z ≤ IwaniecLinearSieve.pntE (z ^ θ) :=
    IwaniecLinearSieve.pntE_le_pntE (by linarith) hle
  have hE0 := IwaniecLinearSieve.pntE_nonneg z
  have hC1 : C * IwaniecLinearSieve.pntE z ≤ |C| * IwaniecLinearSieve.pntE (z ^ θ) := by
    calc C * IwaniecLinearSieve.pntE z ≤ |C| * IwaniecLinearSieve.pntE z :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hE0
      _ ≤ |C| * IwaniecLinearSieve.pntE (z ^ θ) :=
          mul_le_mul_of_nonneg_left hEle (abs_nonneg C)
  have hC2 : C * IwaniecLinearSieve.pntE (z ^ θ) ≤ |C| * IwaniecLinearSieve.pntE (z ^ θ) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (IwaniecLinearSieve.pntE_nonneg _)
  have a1 := (abs_le.mp h1).2
  have a2 := (abs_le.mp h2).1
  rw [hinv]
  linarith

end HJ

module

public import Erdos148.Stmts2

@[expose] public section

open Erdos148

namespace R0005

/-- Sum of u^(-4/3) over any finite set of positive integers is at most 4 (zeta(4/3) = 3.60...; compare with
1 + integral of x^(-4/3) from 1 to infinity = 4). For the analogous prior proof with exponent 3/2 and bound 3 see
reading/prior-multi/Dev/P/Zeta.lean. -/
def Claim : Prop := E148.ZetaS2

end R0005

/-- Telescoping step: `(x+1)^(-4/3) ≤ 3 (x^(-1/3) - (x+1)^(-1/3))` for `x ≥ 1`. -/
theorem R0005.step (x : ℝ) (hx : 1 ≤ x) :
    (x + 1) ^ (-(4 / 3) : ℝ) ≤ 3 * (x ^ (-(1 / 3) : ℝ) - (x + 1) ^ (-(1 / 3) : ℝ)) := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hx1 : (0 : ℝ) ≤ x + 1 := by linarith
  set a : ℝ := x ^ ((1 : ℝ) / 3) with ha
  set b : ℝ := (x + 1) ^ ((1 : ℝ) / 3) with hb
  have ha3 : a ^ 3 = x := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hb3 : b ^ 3 = x + 1 := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hx1]; norm_num
  have hb4 : (x + 1) ^ ((4 : ℝ) / 3) = b ^ 4 := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hx1]; norm_num
  have hapos : 0 < a := Real.rpow_pos_of_pos (by linarith) _
  have hab : a ≤ b := Real.rpow_le_rpow hx0 (by linarith) (by norm_num)
  have hbpos : 0 < b := lt_of_lt_of_le hapos hab
  have e0 : (b - a) * (a ^ 2 + a * b + b ^ 2) = b ^ 3 - a ^ 3 := by ring
  have e1 : (b - a) * (a ^ 2 + a * b + b ^ 2) = 1 := by rw [e0, ha3, hb3]; ring
  have e2 : a ^ 2 + a * b + b ^ 2 ≤ 3 * b ^ 2 := by nlinarith
  have hba : 0 ≤ b - a := by linarith
  have e3 : 1 ≤ (b - a) * (3 * b ^ 2) := e1 ▸ mul_le_mul_of_nonneg_left e2 hba
  have e4 : b ≤ (b - a) * (3 * b ^ 2) * b := by nlinarith
  have hkey : a ≤ 3 * (b - a) * b ^ 3 := by nlinarith
  rw [Real.rpow_neg hx0, Real.rpow_neg hx1, Real.rpow_neg hx1, ← ha, ← hb]
  rw [show (4 / 3 : ℝ) = (4 : ℝ) / 3 by norm_num, hb4]
  have hdiff : 3 * (a⁻¹ - b⁻¹) - (b ^ 4)⁻¹ = (3 * (b - a) * b ^ 3 - a) / (a * b ^ 4) := by
    field_simp
  have hnn : 0 ≤ (3 * (b - a) * b ^ 3 - a) / (a * b ^ 4) :=
    div_nonneg (by linarith) (by positivity)
  linarith

open Finset in
theorem R0005.key (N : ℕ) :
    ∑ i ∈ range N, ((i + 1 : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) ≤ 4 - 3 * (N : ℝ) ^ (-(1 / 3) : ℝ) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_zero, Nat.cast_zero, Real.zero_rpow (by norm_num)]
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp
      norm_num
    · have hn : (1 : ℝ) ≤ n := by exact_mod_cast h
      have := R0005.step (n : ℝ) hn
      push_cast at ih ⊢
      linarith

theorem R0005.proved : R0005.Claim := by
  intro s hs
  have hsub : s ⊆ (Finset.range (s.sup id)).image (fun i : ℕ => i + 1) := by
    intro u hu
    rw [Finset.mem_image]
    have h1 : id u ≤ s.sup id := Finset.le_sup (f := id) hu
    have h2 := hs u hu
    simp only [id] at h1
    refine ⟨u - 1, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · omega
  have hN : 0 ≤ ((s.sup id : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc ∑ u ∈ s, ((u : ℕ) : ℝ) ^ (-(4 / 3) : ℝ)
      ≤ ∑ u ∈ (Finset.range (s.sup id)).image (fun i : ℕ => i + 1),
          ((u : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun u _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = ∑ i ∈ Finset.range (s.sup id), ((i + 1 : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) :=
        Finset.sum_image (by intro a _ b _ h; simpa using h)
    _ ≤ 4 - 3 * ((s.sup id : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) := R0005.key _
    _ ≤ 4 := by linarith

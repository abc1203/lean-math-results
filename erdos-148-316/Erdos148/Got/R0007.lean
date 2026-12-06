module

public import Erdos148.Stmts3
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

open Erdos148

namespace R0007

/-- Harmonic sums over subsets of `[1, M]` are at most `H * M^ε`.
Proof sketch. Take `H = 1 + 1/ε`. If `I` is empty the sum is 0 and the right side is nonnegative.
Otherwise `M ≥ 1`, and `I ⊆ Finset.Icc 1 M`, so the sum is at most `∑ y ∈ Icc 1 M, 1/y`, which is
`harmonic M` (cast to ℝ) `≤ 1 + Real.log M` (Mathlib `harmonic_le_one_add_log`), and
`Real.log M ≤ M^ε / ε` (Mathlib `Real.log_le_rpow_div`), and `1 ≤ M^ε` (`Real.one_le_rpow`).
A direct proof by induction on `M` avoiding `harmonic` is also fine. -/
def Claim : Prop := E148.HarmS

end R0007

theorem R0007.proved : R0007.Claim := by
  intro ε hε
  refine ⟨1 + 1 / ε, by positivity, ?_⟩
  intro M I hI
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    have : I = ∅ := by
      ext y
      simp only [Finset.notMem_empty, iff_false]
      intro hy
      have := hI y hy
      omega
    subst this
    simp only [Finset.sum_empty, Nat.cast_zero]
    positivity
  · have hsub : I ⊆ Finset.Icc 1 M := by
      intro y hy
      have := hI y hy
      simp only [Finset.mem_Icc]
      exact this
    have h1 : ∑ y ∈ I, (y : ℝ)⁻¹ ≤ ∑ y ∈ Finset.Icc 1 M, (y : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 : ∑ y ∈ Finset.Icc 1 M, (y : ℝ)⁻¹ = (harmonic M : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    have h3 := harmonic_le_one_add_log M
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h4 : Real.log (M : ℝ) ≤ (M : ℝ) ^ ε / ε :=
      Real.log_le_rpow_div (by positivity) hε
    have h5 : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow hM1 hε.le
    have h6 : (M : ℝ) ^ ε / ε = 1 / ε * (M : ℝ) ^ ε := by ring
    calc ∑ y ∈ I, (y : ℝ)⁻¹ ≤ 1 + Real.log M := by linarith
      _ ≤ (M : ℝ) ^ ε + 1 / ε * (M : ℝ) ^ ε := by linarith
      _ = (1 + 1 / ε) * (M : ℝ) ^ ε := by ring

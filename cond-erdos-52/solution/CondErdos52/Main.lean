module

public import CondErdos52.Statement
public import CondErdos52.Sums

@[expose] public section

/-!
# `Target`: Alpöge's statement implies Erdős Problem 52

Only the second half of the hypothesis, `ManyTerms`, is used, at `h = 2`, `d = 1`, `F = ℚ` and `n` with
`1/(n+1) < ε`. For nonempty `A : Finset ℤ` it is applied to the image `B` of `A` in `ℚ`; `sums 2 B` and
`prods 2 B` have the cardinalities of `A + A` and `A * A` (`DevSums`). The constant is
`C = 1 / tower 9 (10^9 · 2^4 · (n+1)^2 + 1 + 1)`. The empty set is covered by `0 ^ (2 - ε) = 0`.
-/

open scoped Pointwise
open ErdosSzemeredi ErdosSzemeredi.Corollaries.SumProduct
open ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm ErdosSzemeredi.AbcStatement

namespace CondErdos52

theorem solved : Target := by
  intro hS ε hε _hε1
  obtain ⟨-, hMany⟩ := hS
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hc1 : 1 ≤ tower 9 (10 ^ 9 * 2 ^ 4 * (n + 1) ^ 2 + 1 + 1) := Nat.one_le_two_pow
  have hMany2 : ∀ B : Finset ℚ, B.Nonempty →
      (B.card : ℝ) ^ (((2 : ℕ) : ℝ) - 1 / ((n : ℝ) + 1)) ≤
        ((tower 9 (10 ^ 9 * 2 ^ 4 * (n + 1) ^ 2 + 1 + 1) : ℕ) : ℝ) *
          max ((sums 2 B).card : ℝ) ((prods 2 B).card : ℝ) :=
    fun B hB => hMany 2 1 n le_rfl ℚ (by simp) B hB
  generalize tower 9 (10 ^ 9 * 2 ^ 4 * (n + 1) ^ 2 + 1 + 1) = c at hc1 hMany2
  have hcpos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv : (0 : ℝ) ≤ 1 / (c : ℝ) := le_of_lt (one_div_pos.mpr hcpos)
  refine ⟨1 / (c : ℝ), one_div_pos.mpr hcpos, ?_⟩
  intro A
  have hmax : (0 : ℝ) ≤ max ((A + A).card : ℝ) ((A * A).card : ℝ) :=
    le_max_of_le_left (Nat.cast_nonneg _)
  rcases A.eq_empty_or_nonempty with hA | hA
  · subst hA
    have h0 : ((∅ : Finset ℤ).card : ℝ) ^ (2 - ε) = 0 := by
      rw [Finset.card_empty, Nat.cast_zero]
      exact Real.zero_rpow (by linarith)
    rw [h0, mul_zero]
    exact hmax
  · have hBne : (A.image (Int.cast : ℤ → ℚ)).Nonempty := hA.image _
    have hBcard : (A.image (Int.cast : ℤ → ℚ)).card = A.card :=
      Finset.card_image_of_injective _ Int.cast_injective
    have key := hMany2 (A.image (Int.cast : ℤ → ℚ)) hBne
    rw [DevSums.card_sums_cast, DevSums.card_prods_cast, hBcard] at key
    have hA1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hA.card_pos
    have hexp : (A.card : ℝ) ^ (2 - ε) ≤ (A.card : ℝ) ^ (((2 : ℕ) : ℝ) - 1 / ((n : ℝ) + 1)) := by
      apply Real.rpow_le_rpow_of_exponent_le hA1
      push_cast
      linarith
    calc 1 / (c : ℝ) * (A.card : ℝ) ^ (2 - ε)
        ≤ 1 / (c : ℝ) * (A.card : ℝ) ^ (((2 : ℕ) : ℝ) - 1 / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hexp hinv
      _ ≤ 1 / (c : ℝ) * ((c : ℝ) * max ((A + A).card : ℝ) ((A * A).card : ℝ)) :=
          mul_le_mul_of_nonneg_left key hinv
      _ = max ((A + A).card : ℝ) ((A * A).card : ℝ) := by
          field_simp

end CondErdos52

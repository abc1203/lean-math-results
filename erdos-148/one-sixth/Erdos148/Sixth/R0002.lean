module

public import Erdos148.Sixth.Chain
public import Erdos148.P.BdLemmas

@[expose] public section

open Erdos148

namespace Sixth2

/-- Iterated lifting: from the five-term bound `R5S2`, for every `δ > 0` and every `j`, the
`(5+j)`-term count of `a/N` is at most `K · N^((8/3+δ)·2^j)`. -/
def Claim : Prop :=
  E148.R5S2 → ∀ δ : ℝ, 0 < δ → ∀ j : ℕ, ∃ K : ℝ, 0 < K ∧
    ∀ a N : ℕ, 0 < a → 0 < N →
      E148.Bd (5 + j) ((a : ℚ) / N) 0 (K * (N : ℝ) ^ ((8 / 3 + δ) * 2 ^ j))

end Sixth2

namespace Sixth2Aux
open Erdos148

theorem strong (h5 : E148.R5S2) (δ : ℝ) (hδ : 0 < δ) : ∀ j : ℕ, ∃ K : ℝ, 0 < K ∧
    ∃ p : ℝ, 4 / 3 ≤ p ∧ ∀ m n : ℕ, 0 < m → 0 < n →
      E148.Bd (5 + j) ((m : ℚ) / n) 0
        (K * (n : ℝ) ^ ((8 / 3 + δ) * 2 ^ j) / (m : ℝ) ^ p)
  | 0 => by
    obtain ⟨K, hK, H⟩ := h5 δ hδ
    refine ⟨K, hK, 4 / 3, le_refl _, ?_⟩
    intro m n hm hn
    have := H m n hm hn
    simpa using this
  | j + 1 => by
    obtain ⟨K, hK, p, hp, H⟩ := strong h5 δ hδ j
    have he : (0 : ℝ) ≤ (8 / 3 + δ) * 2 ^ j := by positivity
    have hL := SixthChain.lift (5 + j) (by omega) K ((8 / 3 + δ) * 2 ^ j) p hK.le hp he H
    refine ⟨4 * K * (((5 + j : ℕ) : ℝ) + 1) ^ ((8 / 3 + δ) * 2 ^ j), by positivity,
      (8 / 3 + δ) * 2 ^ j, ?_, ?_⟩
    · have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    · intro m n hm hn
      have h2 : (2 : ℝ) * ((8 / 3 + δ) * 2 ^ j) = (8 / 3 + δ) * 2 ^ (j + 1) := by
        rw [pow_succ]; ring
      have := hL m n hm hn
      rw [h2] at this
      exact this

end Sixth2Aux

theorem Sixth2.proved : Sixth2.Claim := by
  intro h5 δ hδ j
  obtain ⟨K, hK, p, hp, H⟩ := Sixth2Aux.strong h5 δ hδ j
  refine ⟨K, hK, ?_⟩
  intro a N ha hN
  apply E148.bd_mono (H a N ha hN)
  have hnn : (0 : ℝ) ≤ K * (N : ℝ) ^ ((8 / 3 + δ) * 2 ^ j) := by positivity
  have h1 : (1 : ℝ) ≤ (a : ℝ) ^ p := by
    apply Real.one_le_rpow
    · exact_mod_cast ha
    · linarith
  exact div_le_self hnn h1

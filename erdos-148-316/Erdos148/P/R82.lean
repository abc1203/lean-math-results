module

public import Erdos148.P.BdLemmas
public import Erdos148.Stmts2

@[expose] public section

open Erdos148

/-! Eight-term bound (exponent 22) from the five-term bound (exponent 8/3 + 1/12) and three lifting steps. -/

namespace E148

theorem R8_of2 (h5 : R5S2) (hL : LiftS2) : R8S2 := by
  obtain ⟨K, hK, h5⟩ := h5 (1 / 12) (by norm_num)
  have h6 := hL 5 (by norm_num) K (8 / 3 + 1 / 12) (4 / 3) hK.le le_rfl (by norm_num) h5
  have h7 := hL 6 (by norm_num) _ (2 * (8 / 3 + 1 / 12)) (8 / 3 + 1 / 12) (by positivity)
    (by norm_num) (by norm_num) h6
  have h8 := hL 7 (by norm_num) _ (2 * (2 * (8 / 3 + 1 / 12))) (2 * (8 / 3 + 1 / 12))
    (by positivity) (by norm_num) (by norm_num) h7
  refine ⟨4 * (4 * (4 * K * (((5 : ℕ) : ℝ) + 1) ^ (8 / 3 + 1 / 12 : ℝ)) *
      (((6 : ℕ) : ℝ) + 1) ^ (2 * (8 / 3 + 1 / 12) : ℝ)) *
      (((7 : ℕ) : ℝ) + 1) ^ (2 * (2 * (8 / 3 + 1 / 12)) : ℝ),
    ?_, fun m n hm hn => bd_mono (h8 m n hm hn) ?_⟩
  · positivity
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpow : (1 : ℝ) ≤ (m : ℝ) ^ (2 * (2 * (8 / 3 + 1 / 12)) : ℝ) :=
      Real.one_le_rpow hm1 (by norm_num)
    have he : (2 * (2 * (2 * (8 / 3 + 1 / 12))) : ℝ) = 22 := by norm_num
    rw [he]
    apply div_le_self _ hpow
    positivity

end E148

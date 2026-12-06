module

public import Dev.Stmts

@[expose] public section

/-! The eight-term bound from the five-term bound and three lifting steps. -/

namespace E148

theorem bd_mono {r : ℕ} {q : ℚ} {L : ℕ} {B B' : ℝ} (h : Bd r q L B) (hB : B ≤ B') :
    Bd r q L B' :=
  fun 𝒮 h𝒮 => (h 𝒮 h𝒮).trans hB

theorem R8_of (h5 : R5S) (hL : LiftS) : R8S := by
  obtain ⟨K, hK, h5⟩ := h5 0.02 (by norm_num)
  have h6 := hL 5 (by norm_num) K (3 + 0.02) (3 / 2) hK.le le_rfl (by norm_num) h5
  have h7 := hL 6 (by norm_num) _ (2 * (3 + 0.02)) (3 + 0.02) (by positivity) (by norm_num)
    (by norm_num) h6
  have h8 := hL 7 (by norm_num) _ (2 * (2 * (3 + 0.02))) (2 * (3 + 0.02)) (by positivity)
    (by norm_num) (by norm_num) h7
  refine ⟨3 * (3 * (3 * K * (((5 : ℕ) : ℝ) + 1) ^ (3 + 0.02 : ℝ)) *
      (((6 : ℕ) : ℝ) + 1) ^ (2 * (3 + 0.02) : ℝ)) * (((7 : ℕ) : ℝ) + 1) ^ (2 * (2 * (3 + 0.02)) : ℝ),
    ?_, fun m n hm hn => bd_mono (h8 m n hm hn) ?_⟩
  · positivity
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpow : (1 : ℝ) ≤ (m : ℝ) ^ (2 * (2 * (3 + 0.02)) : ℝ) :=
      Real.one_le_rpow hm1 (by norm_num)
    have he : (2 * (2 * (2 * (3 + 0.02))) : ℝ) = 24.16 := by norm_num
    rw [he]
    apply div_le_self _ hpow
    positivity

end E148

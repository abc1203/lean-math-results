module

public import Erdos148.Statement
public import Erdos148.Sixth.Chain
public import Erdos148.Sixth.R0001
public import Erdos148.Sixth.R0002
public import Erdos148.Sixth.R0003
public import Erdos148.Sixth.R0004
public import Erdos148.Sixth.Statement

@[expose] public section

open Erdos148

/-! Assembly: `Target` from the divisor bound (Sixth1), the iterated lift (Sixth2), the prefix count in
log form (Sixth3) and the final estimate (Sixth4). -/

namespace SixthFinal
open Erdos148 Filter

theorem target_of (h1 : Sixth1.Claim) (h2 : Sixth2.Claim) (h3 : Sixth3.Claim) (h4 : Sixth4.Claim) :
    SixthStatement.Target := by
  intro c hc
  have hR5 : E148.R5S2 := SixthChain.r5_of_div h1
  obtain ⟨r, hr5, δ, hδ, hev⟩ := h4 c hc
  obtain ⟨K, hK, hB⟩ := h2 hR5 δ hδ (r - 5)
  have hr : 5 + (r - 5) = r := by omega
  rw [hr] at hB
  set E : ℝ := (8 / 3 + δ) * 2 ^ (r - 5) with hE
  have hE0 : 0 ≤ E := by positivity
  set K' : ℝ := max K 1 with hK'
  have hB' : ∀ a N : ℕ, 0 < a → 0 < N →
      E148.Bd r ((a : ℚ) / N) 0 (K' * (N : ℝ) ^ E) := by
    intro a N ha hN
    refine E148.bd_mono (hB a N ha hN) ?_
    have : 0 ≤ (N : ℝ) ^ E := by positivity
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  have hcount := h3 r E K' (by omega) (le_max_right _ _) hE0 hB'
  filter_upwards [hev K' (by positivity), eventually_ge_atTop r] with k hk hkr
  exact (hcount k hkr).trans hk

end SixthFinal

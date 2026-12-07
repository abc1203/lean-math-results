module

public import Erdos148.P.BdLemmas
public import Erdos148.Stmts2

@[expose] public section

open Erdos148

/-! Five-term bound from the new four-term bound and the sum over the least element. -/

namespace PR52

open E148 in
theorem proved :
    E148.R4RealS2 → E148.BridgeS → E148.RecS → E148.DivBoundS → E148.SumS2 → E148.R5S2 := by
  intro hR4 hBr hRec hDiv hSum δ hδ
  set ε : ℝ := δ / 5 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨K4, hK4, hR4'⟩ := hR4 ε hε0
  obtain ⟨C, hC, hC'⟩ := hDiv ε hε0
  obtain ⟨K, hK, hS⟩ := hSum ε C hε0 hC hC'
  refine ⟨K4 * K, by positivity, ?_⟩
  intro m n hm hn
  set q : ℚ := (m : ℚ) / n with hq
  have hq0 : 0 < q := by positivity
  let f : ℕ → ℝ := fun x => ((n * x : ℕ) : ℝ) ^ ε *
        (((n * x : ℕ) : ℝ) ^ (4 / 3 : ℝ) /
          (((m * x - n : ℕ) : ℝ) ^ (2 / 3 : ℝ) *
            (((m * x - n) - (n * x) % (m * x - n) : ℕ) : ℝ) ^ (1 / 3 : ℝ)) + 1)
  let B : ℕ → ℝ := fun x => if n < m * x then K4 * f x else 0
  have hyp : ∀ x : ℕ, 0 < x → (x : ℚ) ≤ (((4 : ℕ) : ℚ) + 1) / q →
      Bd 4 (q - 1 / x) (x - 1) (B x) := by
    intro x hx _
    by_cases hlt : n < m * x
    · simp only [B, if_pos hlt]
      have hM : 0 < m * x - n := Nat.sub_pos_of_lt hlt
      have hN : 0 < n * x := Nat.mul_pos hn hx
      have hQ := hR4' (m * x - n) (n * x) hM hN
      have hBd := hBr (m * x - n) (n * x) hN _ hQ
      have heq : q - 1 / (x : ℚ) = (((m * x - n : ℕ) : ℚ) / ((n * x : ℕ) : ℚ)) := by
        rw [Nat.cast_sub hlt.le]
        have hn' : (n : ℚ) ≠ 0 := by positivity
        have hx' : (x : ℚ) ≠ 0 := by positivity
        rw [hq]
        push_cast
        field_simp
      rw [heq]
      apply bd_L
      convert hBd using 1
      simp only [f]
      ring
    · simp only [B, if_neg hlt]
      apply bd_empty (by norm_num) _ le_rfl
      have hle : (m : ℚ) * x ≤ n := by exact_mod_cast (not_lt.mp hlt)
      have hn' : (0 : ℚ) < n := by positivity
      have hx' : (0 : ℚ) < x := by positivity
      rw [hq, sub_nonpos, div_le_div_iff₀ hn' hx']
      linarith
  have hB := hRec 4 q 0 B hq0 hyp
  apply bd_mono hB
  -- bound the sum
  set U := ⌊(((4 : ℕ) : ℚ) + 1) / q⌋₊ with hU
  have hsum : ∑ x ∈ Finset.Ioc 0 U, B x
      = K4 * ∑ x ∈ (Finset.Ioc 0 U).filter (fun x => n < m * x), f x := by
    simp only [B]
    rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hsum]
  have hmem : ∀ x ∈ (Finset.Ioc 0 U).filter (fun x => n < m * x), n < m * x ∧ m * x ≤ 5 * n := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_Ioc] at hx
    refine ⟨hx.2, ?_⟩
    have h1 : (x : ℚ) ≤ (((4 : ℕ) : ℚ) + 1) / q := by
      have := hx.1.2
      have hpos : (0 : ℚ) ≤ (((4 : ℕ) : ℚ) + 1) / q := by positivity
      exact (Nat.le_floor_iff hpos).mp this
    have hn' : (0 : ℚ) < n := by positivity
    have hm' : (0 : ℚ) < m := by positivity
    rw [hq] at h1
    push_cast at h1
    rw [div_div_eq_mul_div, le_div_iff₀ hm'] at h1
    have : ((m * x : ℕ) : ℚ) ≤ ((5 * n : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have hS' := hS m n hm hn _ hmem
  have h34 : (8 / 3 + 5 * ε) = 8 / 3 + δ := by rw [hε]; ring
  rw [h34] at hS'
  calc K4 * ∑ x ∈ (Finset.Ioc 0 U).filter (fun x => n < m * x), f x
      ≤ K4 * (K * (n : ℝ) ^ (8 / 3 + δ) / (m : ℝ) ^ (4 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hS' hK4.le
    _ = K4 * K * (n : ℝ) ^ (8 / 3 + δ) / (m : ℝ) ^ (4 / 3 : ℝ) := by ring

end PR52

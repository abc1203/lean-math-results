module

public import Dev.Stmts2

@[expose] public section

namespace R0017

/-- five-term bound from the four-term bound, the bridge, the recursion and the sum estimate -/
def Claim : Prop :=
  E148.R4RealS → E148.BridgeS → E148.RecS → E148.DivBoundS → E148.SumS → E148.R5S

end R0017

namespace R0017

open E148

lemma bd_mono {r : ℕ} {q : ℚ} {L : ℕ} {B B' : ℝ} (h : Bd r q L B) (hle : B ≤ B') :
    Bd r q L B' := fun 𝒮 h𝒮 => (h 𝒮 h𝒮).trans hle

lemma bd_L {r : ℕ} {q : ℚ} {L : ℕ} {B : ℝ} (h : Bd r q 0 B) : Bd r q L B := by
  intro 𝒮 h𝒮
  apply h 𝒮
  intro S hS
  obtain ⟨h1, h2, h3⟩ := h𝒮 S hS
  exact ⟨h1, fun n hn => lt_of_le_of_lt (Nat.zero_le _) (h2 n hn), h3⟩

lemma bd_empty {r : ℕ} {q : ℚ} {L : ℕ} (hr : 0 < r) (hq : q ≤ 0) : Bd r q L 0 := by
  intro 𝒮 h𝒮
  have : 𝒮 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    obtain ⟨h1, h2, h3⟩ := h𝒮 S hS
    have hne : S.Nonempty := by
      rw [← Finset.card_pos, h1]; exact hr
    have hpos : 0 < ∑ n ∈ S, (1 : ℚ) / n := by
      apply Finset.sum_pos _ hne
      intro i hi
      have : (0 : ℚ) < i := by
        have := h2 i hi
        exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) this)
      positivity
    linarith
  simp [this]

end R0017

open E148 in
theorem R0017.proved : R0017.Claim := by
  intro hR4 hBr hRec hDiv hSum δ hδ
  set ε : ℝ := δ / 4 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨K4, hK4, hR4'⟩ := hR4 ε hε0
  obtain ⟨C, hC, hC'⟩ := hDiv ε hε0
  obtain ⟨K, hK, hS⟩ := hSum ε C hε0 hC hC'
  refine ⟨K4 * K, by positivity, ?_⟩
  intro m n hm hn
  set q : ℚ := (m : ℚ) / n with hq
  have hq0 : 0 < q := by positivity
  let f : ℕ → ℝ := fun x => ((n * x : ℕ) : ℝ) ^ ε *
        ((((n * x : ℕ) : ℝ) / ((m * x - n : ℕ) : ℝ)) ^ (3 / 2 : ℝ)
          + ((n * x : ℕ) : ℝ) ^ (3 / 2 : ℝ) /
              (((m * x - n : ℕ) : ℝ) *
                (((m * x - n) - (n * x) % (m * x - n) : ℕ) : ℝ)) ^ (3 / 4 : ℝ)
          + 1)
  let B : ℕ → ℝ := fun x => if n < m * x then K4 * f x else 0
  have hyp : ∀ x : ℕ, 0 < x → (x : ℚ) ≤ (((4 : ℕ) : ℚ) + 1) / q →
      Bd 4 (q - 1 / x) x (B x) := by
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
      apply bd_empty (by norm_num)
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
  have h34 : (3 + 4 * ε) = 3 + δ := by rw [hε]; ring
  rw [h34] at hS'
  calc K4 * ∑ x ∈ (Finset.Ioc 0 U).filter (fun x => n < m * x), f x
      ≤ K4 * (K * (n : ℝ) ^ (3 + δ) / (m : ℝ) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hS' hK4.le
    _ = K4 * K * (n : ℝ) ^ (3 + δ) / (m : ℝ) ^ (3 / 2 : ℝ) := by ring

module

public import Dev.Stmts2

@[expose] public section

namespace R0018

/-- generic lifting step from the recursion and the zeta bound -/
def Claim : Prop := E148.RecS → E148.ZetaS → E148.LiftS

end R0018

open E148 in
theorem R0018.proved : R0018.Claim := by
  intro hRec hZeta r hr K e p hK hp he hB m n hm hn
  set q : ℚ := (m : ℚ) / n with hqdef
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : 0 < q := div_pos hmQ hnQ
  set B : ℕ → ℝ := fun x => if n < m * x then
      K * ((n * x : ℕ) : ℝ) ^ e / ((m * x - n : ℕ) : ℝ) ^ p else 0 with hBdef
  have h1 := hRec r q 0 B hq (by
    intro x hx _hxle 𝒮 h𝒮
    by_cases hnx : n < m * x
    · have hpos1 : 0 < m * x - n := Nat.sub_pos_of_lt hnx
      have hpos2 : 0 < n * x := Nat.mul_pos hn hx
      have key := hB (m * x - n) (n * x) hpos1 hpos2
      have hxQ : (0 : ℚ) < x := by exact_mod_cast hx
      have hqeq : q - 1 / (x : ℚ) = ((m * x - n : ℕ) : ℚ) / ((n * x : ℕ) : ℚ) := by
        rw [Nat.cast_sub hnx.le, hqdef]
        push_cast
        field_simp
      simp only [B, if_pos hnx]
      apply key 𝒮
      intro S hS
      obtain ⟨h1, h2, h3⟩ := h𝒮 S hS
      refine ⟨h1, fun y hy => Nat.zero_lt_of_lt (h2 y hy), ?_⟩
      rw [h3, hqeq]
    · simp only [B, if_neg hnx]
      have hempty : 𝒮 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        obtain ⟨h1, h2, h3⟩ := h𝒮 S hS
        have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        have hpos : 0 < ∑ y ∈ S, (1 : ℚ) / y := by
          apply Finset.sum_pos _ hne
          intro y hy
          have hy0 : (0 : ℚ) < y := by exact_mod_cast Nat.zero_lt_of_lt (h2 y hy)
          exact div_pos one_pos hy0
        have hxQ : (0 : ℚ) < x := by exact_mod_cast hx
        have hmx : ((m * x : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast (not_lt.mp hnx)
        push_cast at hmx
        have hle : q - 1 / (x : ℚ) ≤ 0 := by
          rw [hqdef, sub_nonpos, div_le_div_iff₀ hnQ hxQ]
          linarith
        linarith
      simp [hempty])
  -- bound the sum
  set s := Finset.Ioc 0 ⌊((r : ℚ) + 1) / q⌋₊ with hsdef
  set M : ℝ := (((r : ℝ) + 1) * (n : ℝ) ^ 2 / m) ^ e with hMdef
  have hM0 : 0 ≤ M := by positivity
  set f : ℕ → ℝ := fun x => if n < m * x then ((m * x - n : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) else 0
    with hfdef
  have hterm : ∀ x ∈ s, B x ≤ K * M * f x := by
    intro x hx
    rw [hsdef, Finset.mem_Ioc] at hx
    obtain ⟨hx0, hxf⟩ := hx
    by_cases hnx : n < m * x
    · simp only [B, f, if_pos hnx]
      have hxQ : (x : ℚ) ≤ ((r : ℚ) + 1) / q :=
        (Nat.le_floor_iff (by positivity)).mp hxf
      rw [hqdef, le_div_iff₀ (div_pos hmQ hnQ)] at hxQ
      have hxQ' : (x : ℚ) * m ≤ ((r : ℚ) + 1) * n := by
        have : (x : ℚ) * (m / n) * n = x * m := by field_simp
        have h := mul_le_mul_of_nonneg_right hxQ hnQ.le
        rw [this] at h
        linarith
      have hxN : x * m ≤ (r + 1) * n := by exact_mod_cast hxQ'
      have hxR : (x : ℝ) * m ≤ ((r : ℝ) + 1) * n := by exact_mod_cast hxN
      have hnxle : ((n * x : ℕ) : ℝ) ≤ ((r : ℝ) + 1) * (n : ℝ) ^ 2 / m := by
        rw [le_div_iff₀ hmR]
        push_cast
        nlinarith
      have hpow : ((n * x : ℕ) : ℝ) ^ e ≤ M :=
        Real.rpow_le_rpow (by positivity) hnxle he
      have hU : (1 : ℝ) ≤ ((m * x - n : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt hnx
      have hU0 : (0 : ℝ) < ((m * x - n : ℕ) : ℝ) := by linarith
      have hUp : ((m * x - n : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤ ((m * x - n : ℕ) : ℝ) ^ p :=
        Real.rpow_le_rpow_of_exponent_le hU hp
      have hUp0 : (0 : ℝ) < ((m * x - n : ℕ) : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hU0 _
      rw [Real.rpow_neg hU0.le, div_eq_mul_inv]
      have hinv : (((m * x - n : ℕ) : ℝ) ^ p)⁻¹ ≤ (((m * x - n : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
        inv_anti₀ hUp0 hUp
      have hA : 0 ≤ ((n * x : ℕ) : ℝ) ^ e := by positivity
      have hI : 0 ≤ (((m * x - n : ℕ) : ℝ) ^ p)⁻¹ := by positivity
      calc K * ((n * x : ℕ) : ℝ) ^ e * (((m * x - n : ℕ) : ℝ) ^ p)⁻¹
          ≤ K * M * (((m * x - n : ℕ) : ℝ) ^ p)⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ hI
            exact mul_le_mul_of_nonneg_left hpow hK
        _ ≤ K * M * (((m * x - n : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left hinv (mul_nonneg hK hM0)
    · simp [B, f, if_neg hnx]
  have hsumf : ∑ x ∈ s, f x ≤ 3 := by
    rw [hfdef, ← Finset.sum_filter]
    have hinj : Set.InjOn (fun x => m * x - n) (s.filter (fun x => n < m * x) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      simp only at hab
      have : m * a = m * b := by omega
      exact Nat.eq_of_mul_eq_mul_left hm this
    rw [← Finset.sum_image (f := fun u : ℕ => (u : ℝ) ^ (-(3 / 2) : ℝ)) hinj]
    apply hZeta
    intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    rw [Finset.mem_filter] at hx
    exact Nat.sub_pos_of_lt hx.2
  have hfin : ∑ x ∈ s, B x ≤ 3 * K * ((r : ℝ) + 1) ^ e * (n : ℝ) ^ (2 * e) / (m : ℝ) ^ e := by
    have hMeq : M = ((r : ℝ) + 1) ^ e * (n : ℝ) ^ (2 * e) / (m : ℝ) ^ e := by
      rw [hMdef, Real.div_rpow (by positivity) hmR.le, Real.mul_rpow (by positivity) (by positivity),
        Real.rpow_mul hnR.le]
      norm_cast
    calc ∑ x ∈ s, B x ≤ ∑ x ∈ s, K * M * f x := Finset.sum_le_sum hterm
      _ = K * M * ∑ x ∈ s, f x := by rw [Finset.mul_sum]
      _ ≤ K * M * 3 := mul_le_mul_of_nonneg_left hsumf (mul_nonneg hK hM0)
      _ = 3 * K * ((r : ℝ) + 1) ^ e * (n : ℝ) ^ (2 * e) / (m : ℝ) ^ e := by
        rw [hMeq]; ring
  intro 𝒮 h𝒮
  exact (h1 𝒮 h𝒮).trans hfin

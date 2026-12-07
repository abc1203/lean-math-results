module

public import Dev.Stmts

@[expose] public section

namespace R0011

/-- four-term bound (real form) from the natural form and the divisor bound -/
def Claim : Prop := E148.R4NatS → E148.DivBoundS → E148.R4RealS

end R0011

theorem R0011.proved : R0011.Claim := by
  unfold R0011.Claim E148.R4RealS E148.QBd E148.R4NatS E148.DivBoundS
  intro hNat hDiv ε hε
  obtain ⟨C, hC, hCb⟩ := hDiv (ε / 480) (by positivity)
  set D : ℝ := C * (100:ℝ) ^ (ε / 6) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨36 * (D + 1) ^ 6, by positivity, ?_⟩
  intro m n hm hn S hS
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  set u : ℕ := m - n % m with hu
  have hu1 : 1 ≤ u := by have := Nat.mod_lt n hm; omega
  have huR : (1:ℝ) ≤ u := by exact_mod_cast hu1
  set A : ℝ := ((n:ℝ) / m) ^ (3/2:ℝ) with hA
  set Bq : ℝ := (n:ℝ) ^ (3/2:ℝ) / ((m:ℝ) * (u:ℝ)) ^ (3/4:ℝ) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ Bq := by positivity
  set T : ℕ := ⌈12 * A + 7 * Bq⌉₊ with hT
  set τ : ℕ := ⌈D * (n:ℝ) ^ (ε/6)⌉₊ with hτ
  have hTge : 12 * A + 7 * Bq ≤ (T:ℝ) := Nat.le_ceil _
  have hTle : (T:ℝ) < 12 * A + 7 * Bq + 1 := Nat.ceil_lt_add_one (by positivity)
  have hτle : (τ:ℝ) < D * (n:ℝ) ^ (ε/6) + 1 := Nat.ceil_lt_add_one (by positivity)
  -- divisor bound hypothesis
  have hdiv : E148.DivLe ((100 * n) ^ 80) τ := by
    intro N hN hNle
    have h1 := hCb N hN
    have h2 : (N:ℝ) ^ (ε/480) ≤ (((100 * n) ^ 80 : ℕ) : ℝ) ^ (ε/480) := by
      apply Real.rpow_le_rpow (by positivity) (by exact_mod_cast hNle) (by positivity)
    have h3 : (((100 * n) ^ 80 : ℕ) : ℝ) ^ (ε/480) = (100:ℝ) ^ (ε / 6) * (n:ℝ) ^ (ε/6) := by
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        Real.mul_rpow (by norm_num) (by positivity)]
      congr 2 <;> push_cast <;> ring
    have h4 : (N.divisors.card : ℝ) ≤ τ := by
      calc (N.divisors.card : ℝ) ≤ C * (N:ℝ) ^ (ε/480) := h1
        _ ≤ C * ((100:ℝ) ^ (ε / 6) * (n:ℝ) ^ (ε/6)) := by
            rw [← h3]; exact mul_le_mul_of_nonneg_left h2 hC.le
        _ = D * (n:ℝ) ^ (ε/6) := by rw [hD]; ring
        _ ≤ τ := Nat.le_ceil _
    exact_mod_cast h4
  -- powers
  have hA4 : A ^ 4 = ((n:ℝ) / m) ^ 6 := by
    rw [hA, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    norm_num
  have hB4 : Bq ^ 4 = (n:ℝ) ^ 6 / ((m:ℝ) * u) ^ 3 := by
    rw [hB, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (((m:ℝ) * u) ^ (3/4:ℝ)), ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_natCast (((m:ℝ) * u))]
    norm_num
  have hmpos : (0:ℝ) < m := by linarith
  have hupos : (0:ℝ) < u := by linarith
  -- condition 1
  have c1 : 18432 * n ^ 6 ≤ m ^ 6 * T ^ 4 := by
    have h12 : 12 * A ≤ (T:ℝ) := by linarith
    have hp := pow_le_pow_left₀ (by positivity) h12 4
    have : (18432:ℝ) * (n:ℝ) ^ 6 ≤ (m:ℝ) ^ 6 * (T:ℝ) ^ 4 := by
      calc (18432:ℝ) * (n:ℝ) ^ 6 ≤ 20736 * (n:ℝ) ^ 6 := by nlinarith [pow_pos (by linarith : (0:ℝ) < n) 6]
        _ = (m:ℝ) ^ 6 * (12 * A) ^ 4 := by
            rw [mul_pow, hA4, div_pow]; field_simp; ring
        _ ≤ (m:ℝ) ^ 6 * (T:ℝ) ^ 4 := by gcongr
    exact_mod_cast this
  -- condition 2
  have c2 : 2304 * n ^ 6 ≤ (m * u) ^ 3 * T ^ 4 := by
    have h7 : 7 * Bq ≤ (T:ℝ) := by linarith
    have hp := pow_le_pow_left₀ (by positivity) h7 4
    have : (2304:ℝ) * (n:ℝ) ^ 6 ≤ ((m:ℝ) * u) ^ 3 * (T:ℝ) ^ 4 := by
      calc (2304:ℝ) * (n:ℝ) ^ 6 ≤ 2401 * (n:ℝ) ^ 6 := by nlinarith [pow_pos (by linarith : (0:ℝ) < n) 6]
        _ = ((m:ℝ) * u) ^ 3 * (7 * Bq) ^ 4 := by
            rw [mul_pow (7:ℝ) Bq, hB4]; field_simp; ring
        _ ≤ ((m:ℝ) * u) ^ 3 * (T:ℝ) ^ 4 := by gcongr
    exact_mod_cast this
  -- condition 3
  have hn32 : (n:ℝ) ^ (3/2:ℝ) ≤ (n:ℝ) ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have hAle : A ≤ (n:ℝ) ^ (3/2:ℝ) := by
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    rw [div_le_iff₀ hmpos]; nlinarith
  have hBle : Bq ≤ (n:ℝ) ^ (3/2:ℝ) := by
    apply div_le_self (by positivity)
    exact Real.one_le_rpow (by nlinarith) (by norm_num)
  have c3 : T ≤ (100 * n) ^ 80 := by
    have hTn : (T:ℝ) ≤ 20 * (n:ℝ) ^ 2 := by nlinarith
    have hTn' : T ≤ 20 * n ^ 2 := by exact_mod_cast hTn
    have : 20 * n ^ 2 ≤ (100 * n) ^ 80 :=
      calc 20 * n ^ 2 ≤ (100 * n) ^ 2 := by ring_nf; omega
        _ ≤ (100 * n) ^ 80 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hcard := hNat m n τ T hm hn hdiv c1 c2 c3 S hS
  have hcardR : (S.card : ℝ) ≤ 3 * (τ:ℝ) ^ 6 * T := by exact_mod_cast hcard
  -- final bound
  have hn1 : (1:ℝ) ≤ (n:ℝ) ^ (ε/6) := Real.one_le_rpow hnR (by positivity)
  have hτ' : (τ:ℝ) ≤ (D + 1) * (n:ℝ) ^ (ε/6) := by nlinarith
  have hτ6 : (τ:ℝ) ^ 6 ≤ (D + 1) ^ 6 * (n:ℝ) ^ ε := by
    calc (τ:ℝ) ^ 6 ≤ ((D + 1) * (n:ℝ) ^ (ε/6)) ^ 6 := pow_le_pow_left₀ (by positivity) hτ' 6
      _ = (D + 1) ^ 6 * (n:ℝ) ^ ε := by
          rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
          congr 2; push_cast; ring
  have hT12 : (T:ℝ) ≤ 12 * (A + Bq + 1) := by linarith
  calc (S.card : ℝ) ≤ 3 * (τ:ℝ) ^ 6 * T := hcardR
    _ ≤ 3 * ((D + 1) ^ 6 * (n:ℝ) ^ ε) * (12 * (A + Bq + 1)) := by gcongr
    _ = 36 * (D + 1) ^ 6 * (n:ℝ) ^ ε * (A + Bq + 1) := by ring

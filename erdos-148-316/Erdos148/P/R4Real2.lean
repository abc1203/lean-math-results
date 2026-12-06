module

public import Erdos148.Stmts3

@[expose] public section

open Erdos148

/-! Four-term bound with exponent 4/3, real form: first for reduced fractions, then in general. -/

namespace PR4R2

theorem cop : E148.R4NatS2 → E148.DivBoundS → E148.R4CopS := by
  unfold E148.R4CopS E148.QBd E148.R4NatS2 E148.DivBoundS
  intro hNat hDiv ε hε
  obtain ⟨C, hC, hCb⟩ := hDiv (ε / 560) (by positivity)
  set D : ℝ := C * (100:ℝ) ^ (ε / 7) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨72 * (D + 1) ^ 7, by positivity, ?_⟩
  intro m n hm hn hcop S hS
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  set u : ℕ := m - n % m with hu
  have hu1 : 1 ≤ u := by have := Nat.mod_lt n hm; omega
  have hum : u ≤ m := by omega
  have huR : (1:ℝ) ≤ u := by exact_mod_cast hu1
  have humR : (u:ℝ) ≤ m := by exact_mod_cast hum
  have hmpos : (0:ℝ) < m := by linarith
  have hupos : (0:ℝ) < u := by linarith
  have hnpos : (0:ℝ) < n := by linarith
  have hm23 : (0:ℝ) < (m:ℝ) ^ (2/3:ℝ) := Real.rpow_pos_of_pos hmpos _
  have hu13 : (0:ℝ) < (u:ℝ) ^ (1/3:ℝ) := Real.rpow_pos_of_pos hupos _
  have hn43 : (0:ℝ) < (n:ℝ) ^ (4/3:ℝ) := Real.rpow_pos_of_pos hnpos _
  have hden0 : (0:ℝ) < (m:ℝ) ^ (2/3:ℝ) * (u:ℝ) ^ (1/3:ℝ) := mul_pos hm23 hu13
  set A : ℝ := (n:ℝ) ^ (4/3:ℝ) / ((m:ℝ) ^ (2/3:ℝ) * (u:ℝ) ^ (1/3:ℝ)) with hA
  have hA0 : 0 ≤ A := (div_pos hn43 hden0).le
  have hnm0 : (0:ℝ) ≤ (n:ℝ) / m := (div_pos hnpos hmpos).le
  set T : ℕ := ⌈21 * A + 3 * ((n:ℝ) / m) + 1⌉₊ with hT
  set τ : ℕ := ⌈D * (n:ℝ) ^ (ε/7)⌉₊ with hτ
  have hTge : 21 * A + 3 * ((n:ℝ) / m) + 1 ≤ (T:ℝ) := Nat.le_ceil _
  have hTle : (T:ℝ) < 21 * A + 3 * ((n:ℝ) / m) + 1 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hτle : (τ:ℝ) < D * (n:ℝ) ^ (ε/7) + 1 := Nat.ceil_lt_add_one (by positivity)
  -- divisor bound hypothesis
  have hdiv : E148.DivLe ((100 * n) ^ 80) τ := by
    intro N hN hNle
    have h1 := hCb N hN
    have h2 : (N:ℝ) ^ (ε/560) ≤ (((100 * n) ^ 80 : ℕ) : ℝ) ^ (ε/560) := by
      apply Real.rpow_le_rpow (by positivity) (by exact_mod_cast hNle) (by positivity)
    have h3 : (((100 * n) ^ 80 : ℕ) : ℝ) ^ (ε/560) = (100:ℝ) ^ (ε / 7) * (n:ℝ) ^ (ε/7) := by
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        Real.mul_rpow (by norm_num) (by positivity)]
      congr 2 <;> push_cast <;> ring
    have h4 : (N.divisors.card : ℝ) ≤ τ := by
      calc (N.divisors.card : ℝ) ≤ C * (N:ℝ) ^ (ε/560) := h1
        _ ≤ C * ((100:ℝ) ^ (ε / 7) * (n:ℝ) ^ (ε/7)) := by
            rw [← h3]; exact mul_le_mul_of_nonneg_left h2 hC.le
        _ = D * (n:ℝ) ^ (ε/7) := by rw [hD]; ring
        _ ≤ τ := Nat.le_ceil _
    exact_mod_cast h4
  -- powers
  have e1 : ((n:ℝ) ^ (4/3:ℝ)) ^ (3:ℕ) = (n:ℝ) ^ (4:ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le, ← Real.rpow_natCast]
    norm_num
  have e2 : ((m:ℝ) ^ (2/3:ℝ)) ^ (3:ℕ) = (m:ℝ) ^ (2:ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmpos.le, ← Real.rpow_natCast]
    norm_num
  have e3 : ((u:ℝ) ^ (1/3:ℝ)) ^ (3:ℕ) = (u:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hupos.le]
    norm_num
  have hA3 : A ^ 3 = (n:ℝ) ^ 4 / ((m:ℝ) ^ 2 * u) := by
    rw [hA, div_pow, mul_pow, e1, e2, e3]
  -- condition 1
  have c1 : 9216 * n ^ 4 ≤ m ^ 2 * u * T ^ 3 := by
    have h21 : 21 * A ≤ (T:ℝ) := by linarith
    have : (9216:ℝ) * (n:ℝ) ^ 4 ≤ (m:ℝ) ^ 2 * (u:ℝ) * (T:ℝ) ^ 3 := by
      calc (9216:ℝ) * (n:ℝ) ^ 4 ≤ 9261 * (n:ℝ) ^ 4 := by
            nlinarith [pow_pos hnpos 4]
        _ = (m:ℝ) ^ 2 * (u:ℝ) * (21 * A) ^ 3 := by
            rw [mul_pow, hA3]; field_simp; ring
        _ ≤ (m:ℝ) ^ 2 * (u:ℝ) * (T:ℝ) ^ 3 := by gcongr
    exact_mod_cast this
  -- condition 2
  have c2 : 3 * n + m ≤ m * T := by
    have h1 : 3 * ((n:ℝ) / m) + 1 ≤ (T:ℝ) := by linarith
    have : (3:ℝ) * n + m ≤ m * T := by
      calc (3:ℝ) * n + m = m * (3 * ((n:ℝ) / m) + 1) := by field_simp
        _ ≤ m * T := by gcongr
    exact_mod_cast this
  -- sizes
  have hn2 : (n:ℝ) ^ (4/3:ℝ) ≤ (n:ℝ) ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have hden1 : (1:ℝ) ≤ (m:ℝ) ^ (2/3:ℝ) * (u:ℝ) ^ (1/3:ℝ) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hmR (by norm_num))
      (Real.one_le_rpow huR (by norm_num))
  have hAle : A ≤ (n:ℝ) ^ 2 := le_trans (div_le_self hn43.le hden1) hn2
  have hnn2 : (n:ℝ) ≤ (n:ℝ) ^ 2 := by nlinarith
  have hnmle : (n:ℝ) / m ≤ (n:ℝ) ^ 2 := le_trans (div_le_self hnpos.le hmR) hnn2
  have c3 : T ≤ (100 * n) ^ 80 := by
    have hTn : (T:ℝ) ≤ 26 * (n:ℝ) ^ 2 := by nlinarith
    have hTn' : T ≤ 26 * n ^ 2 := by exact_mod_cast hTn
    have : 26 * n ^ 2 ≤ (100 * n) ^ 80 :=
      calc 26 * n ^ 2 ≤ (100 * n) ^ 2 := by ring_nf; omega
        _ ≤ (100 * n) ^ 80 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hcard := hNat m n τ T hm hn hcop hdiv c1 c2 c3 S hS
  have hcardR : (S.card : ℝ) ≤ 3 * (τ:ℝ) ^ 7 * T := by exact_mod_cast hcard
  -- n/m ≤ A
  have hden : (m:ℝ) ^ (2/3:ℝ) * (u:ℝ) ^ (1/3:ℝ) ≤ m := by
    have hle : (u:ℝ) ^ (1/3:ℝ) ≤ (m:ℝ) ^ (1/3:ℝ) :=
      Real.rpow_le_rpow hupos.le humR (by norm_num)
    calc (m:ℝ) ^ (2/3:ℝ) * (u:ℝ) ^ (1/3:ℝ) ≤ (m:ℝ) ^ (2/3:ℝ) * (m:ℝ) ^ (1/3:ℝ) :=
          mul_le_mul_of_nonneg_left hle hm23.le
      _ = m := by rw [← Real.rpow_add hmpos]; norm_num
  have hn1' : (n:ℝ) ≤ (n:ℝ) ^ (4/3:ℝ) := by
    calc (n:ℝ) = (n:ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (n:ℝ) ^ (4/3:ℝ) := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have hnmA : (n:ℝ) / m ≤ A := div_le_div₀ hn43.le hn1' hden0 hden
  -- final bound
  have hn1 : (1:ℝ) ≤ (n:ℝ) ^ (ε/7) := Real.one_le_rpow hnR (by positivity)
  have hτ' : (τ:ℝ) ≤ (D + 1) * (n:ℝ) ^ (ε/7) := by nlinarith
  have hτ7 : (τ:ℝ) ^ 7 ≤ (D + 1) ^ 7 * (n:ℝ) ^ ε := by
    calc (τ:ℝ) ^ 7 ≤ ((D + 1) * (n:ℝ) ^ (ε/7)) ^ 7 := pow_le_pow_left₀ (by positivity) hτ' 7
      _ = (D + 1) ^ 7 * (n:ℝ) ^ ε := by
          rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
          congr 2; push_cast; ring
  have hT24 : (T:ℝ) ≤ 24 * (A + 1) := by linarith
  calc (S.card : ℝ) ≤ 3 * (τ:ℝ) ^ 7 * T := hcardR
    _ ≤ 3 * ((D + 1) ^ 7 * (n:ℝ) ^ ε) * (24 * (A + 1)) := by gcongr
    _ = 72 * (D + 1) ^ 7 * (n:ℝ) ^ ε * (A + 1) := by ring

theorem key (g a b c : ℝ) (hg : 1 ≤ g) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a ^ (4/3:ℝ) / (b ^ (2/3:ℝ) * c ^ (1/3:ℝ))
      ≤ (g * a) ^ (4/3:ℝ) / ((g * b) ^ (2/3:ℝ) * (g * c) ^ (1/3:ℝ)) := by
  have hg0 : 0 < g := by linarith
  rw [Real.mul_rpow hg0.le ha.le, Real.mul_rpow hg0.le hb.le, Real.mul_rpow hg0.le hc.le]
  have h1 : g ^ (2/3:ℝ) * g ^ (1/3:ℝ) = g := by rw [← Real.rpow_add hg0]; norm_num
  have h2 : g ≤ g ^ (4/3:ℝ) := by
    calc g = g ^ (1:ℝ) := (Real.rpow_one g).symm
      _ ≤ g ^ (4/3:ℝ) := Real.rpow_le_rpow_of_exponent_le hg (by norm_num)
  have hA : 0 < a ^ (4/3:ℝ) := Real.rpow_pos_of_pos ha _
  have hB : 0 < b ^ (2/3:ℝ) := Real.rpow_pos_of_pos hb _
  have hC : 0 < c ^ (1/3:ℝ) := Real.rpow_pos_of_pos hc _
  have hP : 0 < g ^ (2/3:ℝ) := Real.rpow_pos_of_pos hg0 _
  have hQ : 0 < g ^ (1/3:ℝ) := Real.rpow_pos_of_pos hg0 _
  rw [div_le_div_iff₀ (mul_pos hB hC) (mul_pos (mul_pos hP hB) (mul_pos hQ hC))]
  have h3 : 0 ≤ a ^ (4/3:ℝ) * b ^ (2/3:ℝ) * c ^ (1/3:ℝ) := by positivity
  calc a ^ (4/3:ℝ) * (g ^ (2/3:ℝ) * b ^ (2/3:ℝ) * (g ^ (1/3:ℝ) * c ^ (1/3:ℝ)))
      = (g ^ (2/3:ℝ) * g ^ (1/3:ℝ)) * (a ^ (4/3:ℝ) * b ^ (2/3:ℝ) * c ^ (1/3:ℝ)) := by ring
    _ = g * (a ^ (4/3:ℝ) * b ^ (2/3:ℝ) * c ^ (1/3:ℝ)) := by rw [h1]
    _ ≤ g ^ (4/3:ℝ) * (a ^ (4/3:ℝ) * b ^ (2/3:ℝ) * c ^ (1/3:ℝ)) :=
        mul_le_mul_of_nonneg_right h2 h3
    _ = g ^ (4/3:ℝ) * a ^ (4/3:ℝ) * (b ^ (2/3:ℝ) * c ^ (1/3:ℝ)) := by ring

theorem gen : E148.R4CopS → E148.R4RealS2 := by
  unfold E148.R4CopS E148.R4RealS2 E148.QBd
  intro hcop ε hε
  obtain ⟨K, hK, hKb⟩ := hcop ε hε
  refine ⟨K, hK, ?_⟩
  intro m n hm hn S hS
  have hex : ∃ g m' n' : ℕ, 0 < g ∧ m = g * m' ∧ n = g * n' ∧ Nat.Coprime m' n' := by
    have hg : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
    refine ⟨Nat.gcd m n, m / Nat.gcd m n, n / Nat.gcd m n, hg, ?_, ?_,
      Nat.coprime_div_gcd_div_gcd hg⟩
    · exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm
    · exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm
  obtain ⟨g, m', n', hg, rfl, rfl, hc⟩ := hex
  have hm' : 0 < m' := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hn' : 0 < n' := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hsub : ∀ x ∈ S, x ∈ E148.Quad m' n' := by
    intro x hx
    obtain ⟨h1, h2, h3, h4, h5⟩ := hS x hx
    refine ⟨h1, h2, h3, h4, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hg
    calc g * (m' * x.1 * x.2.1 * x.2.2.1 * x.2.2.2)
        = g * m' * x.1 * x.2.1 * x.2.2.1 * x.2.2.2 := by ring
      _ = g * n' * (x.2.1 * x.2.2.1 * x.2.2.2 + x.1 * x.2.2.1 * x.2.2.2 + x.1 * x.2.1 * x.2.2.2
            + x.1 * x.2.1 * x.2.2.1) := h5
      _ = g * (n' * (x.2.1 * x.2.2.1 * x.2.2.2 + x.1 * x.2.2.1 * x.2.2.2 + x.1 * x.2.1 * x.2.2.2
            + x.1 * x.2.1 * x.2.2.1)) := by ring
  have hmod := Nat.mod_lt n' hm'
  have hu : g * m' - (g * n') % (g * m') = g * (m' - n' % m') := by
    rw [Nat.mul_mod_mul_left, Nat.mul_sub]
  have hu0 : 0 < m' - n' % m' := by omega
  have hb := hKb m' n' hm' hn' hc S hsub
  refine hb.trans ?_
  rw [hu]
  simp only [Nat.cast_mul]
  have hgR : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hmR : (0:ℝ) < m' := by exact_mod_cast hm'
  have hnR : (0:ℝ) < n' := by exact_mod_cast hn'
  have huR : (0:ℝ) < ((m' - n' % m' : ℕ) : ℝ) := by exact_mod_cast hu0
  have hkey := key g n' m' ((m' - n' % m' : ℕ) : ℝ) hgR hnR hmR huR
  have hεle : (n':ℝ) ^ ε ≤ ((g:ℝ) * n') ^ ε :=
    Real.rpow_le_rpow hnR.le (by nlinarith) hε.le
  have hX0 : (0:ℝ) ≤ (n':ℝ) ^ (4/3:ℝ) /
      ((m':ℝ) ^ (2/3:ℝ) * (((m' - n' % m' : ℕ) : ℝ)) ^ (1/3:ℝ)) + 1 := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left hεle hK.le) (by linarith) hX0 (by positivity)

theorem proved : E148.R4NatS2 → E148.DivBoundS → E148.R4RealS2 :=
  fun h1 h2 => gen (cop h1 h2)

end PR4R2

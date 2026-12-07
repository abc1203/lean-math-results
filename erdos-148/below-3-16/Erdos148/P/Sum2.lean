module

public import Erdos148.Stmts3

@[expose] public section

open Erdos148

/-! The sum over the least element, given the harmonic bound and the fiber-in-t bound. -/

namespace PSum2

lemma sq_rpow (n : ℕ) (e : ℝ) : (((n : ℝ) ^ 2) ^ e) = (n : ℝ) ^ (2 * e) := by
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n)]
  norm_num

lemma npow43 (n m N : ℕ) (hm : 0 < m)
    (hN : (N : ℝ) * m ≤ 5 * (n : ℝ) ^ 2) :
    (N : ℝ) ^ (4 / 3 : ℝ) ≤ (5 : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (8 / 3 : ℝ) / (m : ℝ) ^ (4 / 3 : ℝ) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (N : ℝ) ≤ 5 * (n : ℝ) ^ 2 / m := by
    rw [le_div_iff₀ hmpos]; exact hN
  have h2 : (N : ℝ) ^ (4 / 3 : ℝ) ≤ (5 * (n : ℝ) ^ 2 / m) ^ (4 / 3 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by norm_num)
  have h3 : (5 * (n : ℝ) ^ 2 / m) ^ (4 / 3 : ℝ)
      = (5 : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (8 / 3 : ℝ) / (m : ℝ) ^ (4 / 3 : ℝ) := by
    rw [Real.div_rpow (by positivity) hmpos.le, Real.mul_rpow (by norm_num) (by positivity),
      sq_rpow]
    norm_num
  linarith

lemma neps (n N : ℕ) (e : ℝ) (he : 0 < e) (k : ℝ) (hk : 0 ≤ k)
    (hN : (N : ℝ) ≤ k * (n : ℝ) ^ 2) :
    (N : ℝ) ^ e ≤ k ^ e * (n : ℝ) ^ (2 * e) := by
  rw [← sq_rpow, ← Real.mul_rpow hk (by positivity)]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) hN he.le

lemma perx (N U t : ℕ) (e a E k : ℝ) (hNe : (N : ℝ) ^ e ≤ a * E)
    (h43 : (N : ℝ) ^ (4 / 3 : ℝ) ≤ k) (ht1 : 1 ≤ t) (htU : t ≤ U) (haE : 0 ≤ a * E) :
    (N : ℝ) ^ e * ((N : ℝ) ^ (4 / 3 : ℝ) / ((U : ℝ) ^ (2 / 3 : ℝ) * (t : ℝ) ^ (1 / 3 : ℝ)) + 1)
      ≤ a * E * k * (t : ℝ)⁻¹ + a * E := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht1
  have hUt : (t : ℝ) ≤ U := by exact_mod_cast htU
  have h1 : (t : ℝ) ^ (2 / 3 : ℝ) ≤ (U : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow htpos.le hUt (by norm_num)
  have h2 : (t : ℝ) ^ (2 / 3 : ℝ) * (t : ℝ) ^ (1 / 3 : ℝ) = t := by
    rw [← Real.rpow_add htpos]
    norm_num
  have hden : (t : ℝ) ≤ (U : ℝ) ^ (2 / 3 : ℝ) * (t : ℝ) ^ (1 / 3 : ℝ) := by
    calc (t : ℝ) = (t : ℝ) ^ (2 / 3 : ℝ) * (t : ℝ) ^ (1 / 3 : ℝ) := h2.symm
      _ ≤ (U : ℝ) ^ (2 / 3 : ℝ) * (t : ℝ) ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
  have hNn : 0 ≤ (N : ℝ) ^ (4 / 3 : ℝ) := by positivity
  have hk : 0 ≤ k := le_trans hNn h43
  have hti : 0 ≤ (t : ℝ)⁻¹ := by positivity
  have hY : (N : ℝ) ^ (4 / 3 : ℝ) / ((U : ℝ) ^ (2 / 3 : ℝ) * (t : ℝ) ^ (1 / 3 : ℝ)) + 1
      ≤ k * (t : ℝ)⁻¹ + 1 := by
    have s1 : (N : ℝ) ^ (4 / 3 : ℝ) / ((U : ℝ) ^ (2 / 3 : ℝ) * (t : ℝ) ^ (1 / 3 : ℝ))
        ≤ (N : ℝ) ^ (4 / 3 : ℝ) / (t : ℝ) := div_le_div_of_nonneg_left hNn htpos hden
    have s2 : (N : ℝ) ^ (4 / 3 : ℝ) / (t : ℝ) ≤ k * (t : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right h43 hti
    linarith
  have hY0 : 0 ≤ (N : ℝ) ^ (4 / 3 : ℝ) / ((U : ℝ) ^ (2 / 3 : ℝ) * (t : ℝ) ^ (1 / 3 : ℝ)) + 1 := by
    positivity
  calc _ ≤ (a * E) * (k * (t : ℝ)⁻¹ + 1) := mul_le_mul hNe hY hY0 haE
    _ = _ := by ring

theorem proved : E148.HarmS → E148.FiberTS → E148.SumS2 := by
  intro hH hF ε C hε hC hd
  obtain ⟨H, hH0, hHb⟩ := hH ε hε
  have ha : 0 < (5 : ℝ) ^ ε := Real.rpow_pos_of_pos (by norm_num) _
  have hb : 0 < (21 : ℝ) ^ ε := Real.rpow_pos_of_pos (by norm_num) _
  have hc : 0 < (5 : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hh : 0 < (4 : ℝ) ^ ε := Real.rpow_pos_of_pos (by norm_num) _
  set a : ℝ := (5 : ℝ) ^ ε with ha_def
  set b : ℝ := (21 : ℝ) ^ ε with hb_def
  set c : ℝ := (5 : ℝ) ^ (4 / 3 : ℝ) with hc_def
  set h : ℝ := (4 : ℝ) ^ ε with hh_def
  refine ⟨a * (c * C * b * H * h + 5 * c), by positivity, ?_⟩
  intro m n hm hn s hs
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hmpos _
  rcases s.eq_empty_or_nonempty with hs0 | ⟨x0, hx0⟩
  · subst hs0
    simp only [Finset.sum_empty]
    positivity
  have hE1 : 1 ≤ (n : ℝ) ^ (2 * ε) := Real.one_le_rpow hn1 (by positivity)
  have hF1 : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 hε.le
  set E : ℝ := (n : ℝ) ^ (2 * ε) with hE_def
  set F : ℝ := (n : ℝ) ^ ε with hF_def
  set p : ℝ := (m : ℝ) ^ (4 / 3 : ℝ) with hp_def
  set R : ℝ := (n : ℝ) ^ (8 / 3 : ℝ) with hR_def
  have hR0 : 0 < R := Real.rpow_pos_of_pos hnpos _
  have hfact : ∀ x ∈ s, 1 ≤ x ∧ m ≤ 5 * n ∧ 0 < m * x - n ∧ m * x - n ≤ 4 * n ∧
      1 ≤ (m * x - n) - (n * x) % (m * x - n) ∧
      (m * x - n) - (n * x) % (m * x - n) ≤ m * x - n ∧ n * x * m ≤ 5 * n ^ 2 ∧
      n * x ≤ 5 * n ^ 2 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hs x hx
    have hx1 : 1 ≤ x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at h1
      · exact h
    have hm5 : m ≤ 5 * n := le_trans (by simpa using Nat.mul_le_mul_left m hx1) h2
    have hU : 0 < m * x - n := by omega
    have hr := Nat.mod_lt (n * x) hU
    have hnxm : n * x * m ≤ 5 * n ^ 2 := by
      have := Nat.mul_le_mul_left n h2
      calc n * x * m = n * (m * x) := by ring
        _ ≤ n * (5 * n) := this
        _ = 5 * n ^ 2 := by ring
    have hnx : n * x ≤ n * x * m := Nat.le_mul_of_pos_right _ hm
    refine ⟨hx1, hm5, hU, by omega, by omega, by omega, hnxm, by omega⟩
  -- sum of 1/t
  have hSt : ∑ x ∈ s, ((((m * x - n) - (n * x) % (m * x - n) : ℕ) : ℝ))⁻¹
      ≤ C * b * E * (H * (h * F)) := by
    rw [Finset.sum_comp (fun y : ℕ => ((y : ℝ))⁻¹)
      (fun x => (m * x - n) - (n * x) % (m * x - n))]
    calc _ ≤ ∑ y ∈ s.image (fun x => (m * x - n) - (n * x) % (m * x - n)),
          C * b * E * ((y : ℝ))⁻¹ := by
          apply Finset.sum_le_sum
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨hx1, hm5, hU, hU4, ht1, htU, hnxm, hnx⟩ := hfact x hx
          rw [nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard := hF m n ((m * x - n) - (n * x) % (m * x - n)) hn
            (s.filter (fun z => (m * z - n) - (n * z) % (m * z - n)
              = (m * x - n) - (n * x) % (m * x - n)))
            (by
              intro z hz
              rw [Finset.mem_filter] at hz
              exact ⟨(hs z hz.1).1, hz.2⟩)
          have hcardR : ((s.filter (fun z => (m * z - n) - (n * z) % (m * z - n)
              = (m * x - n) - (n * x) % (m * x - n))).card : ℝ)
              ≤ ((n ^ 2 + m * ((m * x - n) - (n * x) % (m * x - n))).divisors.card : ℝ) := by
            exact_mod_cast hcard
          have hpos : 0 < n ^ 2 + m * ((m * x - n) - (n * x) % (m * x - n)) := by positivity
          have hdiv := hd _ hpos
          have hle21 : n ^ 2 + m * ((m * x - n) - (n * x) % (m * x - n)) ≤ 21 * n ^ 2 := by
            have := Nat.mul_le_mul hm5 (le_trans htU hU4)
            nlinarith
          have hle21R : ((n ^ 2 + m * ((m * x - n) - (n * x) % (m * x - n)) : ℕ) : ℝ)
              ≤ 21 * (n : ℝ) ^ 2 := by exact_mod_cast hle21
          have hpw := neps n _ ε hε 21 (by norm_num) hle21R
          calc _ ≤ _ := hcardR
            _ ≤ _ := hdiv
            _ ≤ C * (b * E) := mul_le_mul_of_nonneg_left hpw hC.le
            _ = C * b * E := by ring
      _ = C * b * E * ∑ y ∈ s.image (fun x => (m * x - n) - (n * x) % (m * x - n)),
          ((y : ℝ))⁻¹ := by rw [Finset.mul_sum]
      _ ≤ C * b * E * (H * (h * F)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hb4 := hHb (4 * n) (s.image (fun x => (m * x - n) - (n * x) % (m * x - n))) (by
            intro u hu
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨hx1, hm5, hU, hU4, ht1, htU, hnxm, hnx⟩ := hfact x hx
            exact ⟨ht1, le_trans htU hU4⟩)
          have e4 : (((4 * n : ℕ) : ℝ)) ^ ε = h * F := by
            push_cast
            rw [Real.mul_rpow (by norm_num) hnpos.le]
          rw [e4] at hb4
          exact hb4
  -- card bound
  have hcard : (s.card : ℝ) ≤ 5 * n := by
    have hsub : s ⊆ Finset.Icc 1 (5 * n) := by
      intro x hx
      obtain ⟨hx1, hm5, hU, hU4, ht1, htU, hnxm, hnx⟩ := hfact x hx
      have h2 := (hs x hx).2
      have : x ≤ m * x := Nat.le_mul_of_pos_left x hm
      rw [Finset.mem_Icc]; omega
    have := Finset.card_le_card hsub
    simp at this
    exact_mod_cast this
  -- p bound: n * p ≤ c * R
  set q43 : ℝ := (n : ℝ) ^ (4 / 3 : ℝ) with hq43_def
  have hq0 : 0 < q43 := Real.rpow_pos_of_pos hnpos _
  have hRR : q43 * q43 = R := by
    rw [hq43_def, hR_def, ← Real.rpow_add hnpos]
    norm_num
  have hn43 : (n : ℝ) ≤ q43 := by
    have := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 : ℝ) ≤ 4 / 3)
    rwa [Real.rpow_one] at this
  have hp5 : p ≤ c * q43 := by
    have hm5 : (m : ℝ) ≤ 5 * n := by exact_mod_cast (hfact x0 hx0).2.1
    have := Real.rpow_le_rpow hmpos.le hm5 (by norm_num : (0 : ℝ) ≤ 4 / 3)
    rwa [Real.mul_rpow (by norm_num) hnpos.le] at this
  have g1 : (n : ℝ) * p ≤ c * R := by
    calc (n : ℝ) * p ≤ q43 * (c * q43) := mul_le_mul hn43 hp5 hp.le hq0.le
      _ = c * R := by rw [← hRR]; ring
  have hEq : (n : ℝ) ^ (8 / 3 + 5 * ε) = R * E * E * F := by
    rw [hR_def, hE_def, hF_def, ← Real.rpow_add hnpos, ← Real.rpow_add hnpos,
      ← Real.rpow_add hnpos]
    congr 1
    ring
  have haE : 0 ≤ a * E := by positivity
  calc _ ≤ ∑ x ∈ s, (a * E * (c * R / p) *
          ((((m * x - n) - (n * x) % (m * x - n) : ℕ) : ℝ))⁻¹ + a * E) := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨hx1, hm5, hU, hU4, ht1, htU, hnxm, hnx⟩ := hfact x hx
        apply perx (n * x) (m * x - n) _ ε a E (c * R / p) _ _ ht1 htU haE
        · have h' : ((n * x : ℕ) : ℝ) ≤ 5 * (n : ℝ) ^ 2 := by exact_mod_cast hnx
          exact neps n (n * x) ε hε 5 (by norm_num) h'
        · have h' : ((n * x : ℕ) : ℝ) * m ≤ 5 * (n : ℝ) ^ 2 := by exact_mod_cast hnxm
          exact npow43 n m (n * x) hm h'
    _ = a * E * (c * R / p) *
          (∑ x ∈ s, ((((m * x - n) - (n * x) % (m * x - n) : ℕ) : ℝ))⁻¹)
          + (s.card : ℝ) * (a * E) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ a * E * (c * R / p) * (C * b * E * (H * (h * F))) + (5 * n) * (a * E) := by
        have h0 : 0 ≤ a * E * (c * R / p) := by positivity
        gcongr
    _ ≤ a * (c * C * b * H * h + 5 * c) * (n : ℝ) ^ (8 / 3 + 5 * ε) / p := by
        rw [hEq, le_div_iff₀ hp]
        have e1 : (a * E * (c * R / p) * (C * b * E * (H * (h * F))) + (5 * n) * (a * E)) * p
            = a * E * c * R * (C * b * E * (H * (h * F))) + 5 * n * (a * E) * p := by
          field_simp
        rw [e1]
        have hEF : 1 ≤ E * F := one_le_mul_of_one_le_of_one_le hE1 hF1
        have g2 : E ≤ E * E * F := by nlinarith
        have f2 : (5 * a) * (((n : ℝ) * p) * E) ≤ (5 * a) * ((c * R) * (E * E * F)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul g1 g2 (by positivity) (by positivity)
        nlinarith [f2]

end PSum2

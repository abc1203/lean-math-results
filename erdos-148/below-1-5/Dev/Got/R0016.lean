module

public import Dev.Stmts2

@[expose] public section

namespace R0016

/-- the sum over the least element, given the zeta bound and the fiber-in-t bound -/
def Claim : Prop := E148.ZetaS → E148.FiberTS → E148.SumS

end R0016

namespace R0016H

lemma sq_rpow (n : ℕ) (e : ℝ) : (((n : ℝ) ^ 2) ^ e) = (n : ℝ) ^ (2 * e) := by
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n)]
  norm_num

lemma npow32 (n m N : ℕ) (hm : 0 < m)
    (hN : (N : ℝ) * m ≤ 5 * (n : ℝ) ^ 2) :
    (N : ℝ) ^ (3 / 2 : ℝ) ≤ (5 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ 3 / (m : ℝ) ^ (3 / 2 : ℝ) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (N : ℝ) ≤ 5 * (n : ℝ) ^ 2 / m := by
    rw [le_div_iff₀ hmpos]; exact hN
  have h2 : (N : ℝ) ^ (3 / 2 : ℝ) ≤ (5 * (n : ℝ) ^ 2 / m) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by norm_num)
  have h3 : (5 * (n : ℝ) ^ 2 / m) ^ (3 / 2 : ℝ)
      = (5 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ 3 / (m : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow (by positivity) hmpos.le, Real.mul_rpow (by norm_num) (by positivity)]
    congr 2
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n)]
    norm_num
  linarith

lemma neps (n N : ℕ) (e : ℝ) (he : 0 < e) (k : ℝ) (hk : 0 ≤ k)
    (hN : (N : ℝ) ≤ k * (n : ℝ) ^ 2) :
    (N : ℝ) ^ e ≤ k ^ e * (n : ℝ) ^ (2 * e) := by
  rw [← sq_rpow, ← Real.mul_rpow hk (by positivity)]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) hN he.le

lemma div32 (N U : ℕ) :
    ((N : ℝ) / U) ^ (3 / 2 : ℝ) = (N : ℝ) ^ (3 / 2 : ℝ) * (U : ℝ) ^ (-(3 / 2) : ℝ) := by
  rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _),
    div_eq_mul_inv]

lemma term2 (A : ℝ) (hA : 0 ≤ A) (U t : ℕ) (ht : 1 ≤ t) (hUt : t ≤ U) :
    A / ((U : ℝ) * t) ^ (3 / 4 : ℝ) ≤ A * (t : ℝ) ^ (-(3 / 2) : ℝ) := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hle : (t : ℝ) * t ≤ (U : ℝ) * t := by
    have : (t : ℝ) ≤ U := by exact_mod_cast hUt
    nlinarith
  have hpow : (t : ℝ) ^ (3 / 2 : ℝ) = ((t : ℝ) * t) ^ (3 / 4 : ℝ) := by
    rw [Real.mul_rpow htpos.le htpos.le, ← Real.rpow_add htpos]
    norm_num
  have hp : 0 < (t : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos htpos _
  have h2 : ((t : ℝ) * t) ^ (3 / 4 : ℝ) ≤ ((U : ℝ) * t) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hle (by norm_num)
  rw [Real.rpow_neg htpos.le, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left hA hp
  rw [hpow]; exact h2

lemma perx (N U t : ℕ) (e a E k : ℝ) (hNe : (N : ℝ) ^ e ≤ a * E)
    (h32 : (N : ℝ) ^ (3 / 2 : ℝ) ≤ k) (ht1 : 1 ≤ t) (htU : t ≤ U) (haE : 0 ≤ a * E) :
    (N : ℝ) ^ e * (((N : ℝ) / U) ^ (3 / 2 : ℝ) + (N : ℝ) ^ (3 / 2 : ℝ) / ((U : ℝ) * t) ^ (3 / 4 : ℝ) + 1)
      ≤ a * E * k * ((U : ℝ) ^ (-(3 / 2) : ℝ) + (t : ℝ) ^ (-(3 / 2) : ℝ)) + a * E := by
  rw [div32]
  have hT2 := term2 ((N : ℝ) ^ (3 / 2 : ℝ)) (by positivity) U t ht1 htU
  have hUn : 0 ≤ (U : ℝ) ^ (-(3 / 2) : ℝ) := by positivity
  have htn : 0 ≤ (t : ℝ) ^ (-(3 / 2) : ℝ) := by positivity
  have hNn : 0 ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hk : 0 ≤ k := le_trans hNn h32
  have hY : (N : ℝ) ^ (3 / 2 : ℝ) * (U : ℝ) ^ (-(3 / 2) : ℝ)
      + (N : ℝ) ^ (3 / 2 : ℝ) / ((U : ℝ) * t) ^ (3 / 4 : ℝ) + 1
      ≤ k * ((U : ℝ) ^ (-(3 / 2) : ℝ) + (t : ℝ) ^ (-(3 / 2) : ℝ)) + 1 := by
    nlinarith [mul_le_mul_of_nonneg_right h32 hUn, mul_le_mul_of_nonneg_right h32 htn]
  have hY0 : 0 ≤ (N : ℝ) ^ (3 / 2 : ℝ) * (U : ℝ) ^ (-(3 / 2) : ℝ)
      + (N : ℝ) ^ (3 / 2 : ℝ) / ((U : ℝ) * t) ^ (3 / 4 : ℝ) + 1 := by positivity
  calc _ ≤ (a * E) * (k * ((U : ℝ) ^ (-(3 / 2) : ℝ) + (t : ℝ) ^ (-(3 / 2) : ℝ)) + 1) :=
        mul_le_mul hNe hY hY0 haE
    _ = _ := by ring

end R0016H

open R0016H in
theorem R0016.proved : R0016.Claim := by
  intro hZ hF ε C hε hC hd
  have ha : 0 < (5 : ℝ) ^ ε := Real.rpow_pos_of_pos (by norm_num) _
  have hb : 0 < (21 : ℝ) ^ ε := Real.rpow_pos_of_pos (by norm_num) _
  have hc : 0 < (5 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  set a : ℝ := (5 : ℝ) ^ ε with ha_def
  set b : ℝ := (21 : ℝ) ^ ε with hb_def
  set c : ℝ := (5 : ℝ) ^ (3 / 2 : ℝ) with hc_def
  refine ⟨a * (3 * c + 3 * C * b * c + 125), by positivity, ?_⟩
  intro m n hm hn s hs
  rcases s.eq_empty_or_nonempty with hs0 | ⟨x0, hx0⟩
  · subst hs0
    simp only [Finset.sum_empty]
    have : (0 : ℝ) < (m : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hm) _
    positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hE1 : 1 ≤ (n : ℝ) ^ (2 * ε) := Real.one_le_rpow hn1 (by positivity)
  have hp : 0 < (m : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hmpos _
  set E : ℝ := (n : ℝ) ^ (2 * ε) with hE_def
  set p : ℝ := (m : ℝ) ^ (3 / 2 : ℝ) with hp_def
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
  -- sum of U^(-3/2)
  have hSU : ∑ x ∈ s, ((m * x - n : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) ≤ 3 := by
    have hinj : Set.InjOn (fun x => m * x - n) (s : Set ℕ) := by
      intro x hx y hy hxy
      have h1 := hs x hx
      have h2 := hs y hy
      simp only at hxy
      have : m * x = m * y := by omega
      exact Nat.eq_of_mul_eq_mul_left hm this
    rw [← Finset.sum_image (f := fun u : ℕ => (u : ℝ) ^ (-(3 / 2) : ℝ)) hinj]
    apply hZ
    intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact (hfact x hx).2.2.1
  -- sum of t^(-3/2)
  have hSt : ∑ x ∈ s, (((m * x - n) - (n * x) % (m * x - n) : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)
      ≤ C * b * E * 3 := by
    rw [Finset.sum_comp (fun y : ℕ => (y : ℝ) ^ (-(3 / 2) : ℝ))
      (fun x => (m * x - n) - (n * x) % (m * x - n))]
    calc _ ≤ ∑ y ∈ s.image (fun x => (m * x - n) - (n * x) % (m * x - n)),
          C * b * E * (y : ℝ) ^ (-(3 / 2) : ℝ) := by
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
          (y : ℝ) ^ (-(3 / 2) : ℝ) := by rw [Finset.mul_sum]
      _ ≤ C * b * E * 3 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply hZ
          intro u hu
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
          have := (hfact x hx).2.2.2.2.1
          omega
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
  -- p bound
  have hp25 : p ≤ 25 * (n : ℝ) ^ 2 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm5 : (m : ℝ) ≤ 5 * n := by exact_mod_cast (hfact x0 hx0).2.1
    have h1 : p ≤ (m : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
    rw [Real.rpow_two] at h1
    nlinarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hEq : (n : ℝ) ^ (3 + 4 * ε) = (n : ℝ) ^ 3 * E * E := by
    rw [hE_def, mul_assoc, ← Real.rpow_add hnpos, ← Real.rpow_natCast, ← Real.rpow_add hnpos]
    congr 1
    push_cast
    ring
  have haE : 0 ≤ a * E := by positivity
  calc _ ≤ ∑ x ∈ s, (a * E * (c * (n : ℝ) ^ 3 / p) *
          (((m * x - n : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)
            + (((m * x - n) - (n * x) % (m * x - n) : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)) + a * E) := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨hx1, hm5, hU, hU4, ht1, htU, hnxm, hnx⟩ := hfact x hx
        apply perx (n * x) (m * x - n) _ ε a E (c * (n : ℝ) ^ 3 / p) _ _ ht1 htU haE
        · have h' : ((n * x : ℕ) : ℝ) ≤ 5 * (n : ℝ) ^ 2 := by exact_mod_cast hnx
          exact neps n (n * x) ε hε 5 (by norm_num) h'
        · have h' : ((n * x : ℕ) : ℝ) * m ≤ 5 * (n : ℝ) ^ 2 := by exact_mod_cast hnxm
          exact npow32 n m (n * x) hm h'
    _ = a * E * (c * (n : ℝ) ^ 3 / p) *
          (∑ x ∈ s, ((m * x - n : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)
            + ∑ x ∈ s, (((m * x - n) - (n * x) % (m * x - n) : ℕ) : ℝ) ^ (-(3 / 2) : ℝ))
          + (s.card : ℝ) * (a * E) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul]
    _ ≤ a * E * (c * (n : ℝ) ^ 3 / p) * (3 + C * b * E * 3) + (5 * n) * (a * E) := by
        have h0 : 0 ≤ a * E * (c * (n : ℝ) ^ 3 / p) := by positivity
        gcongr
    _ ≤ a * (3 * c + 3 * C * b * c + 125) * (n : ℝ) ^ (3 + 4 * ε) / p := by
        rw [hEq, le_div_iff₀ hp]
        have e1 : (a * E * (c * (n : ℝ) ^ 3 / p) * (3 + C * b * E * 3) + (5 * n) * (a * E)) * p
            = a * E * c * (n : ℝ) ^ 3 * (3 + C * b * E * 3) + 5 * n * (a * E) * p := by
          field_simp
        rw [e1]
        have hEE : E ≤ E * E := by nlinarith
        have hn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
        have f1 : a * c * (n : ℝ) ^ 3 * 3 * E ≤ a * c * (n : ℝ) ^ 3 * 3 * (E * E) :=
          mul_le_mul_of_nonneg_left hEE (by positivity)
        have g1 : 5 * n * p ≤ 125 * (n : ℝ) ^ 3 := by nlinarith
        have g2 : 125 * (n : ℝ) ^ 3 ≤ 125 * (n : ℝ) ^ 3 * E := by nlinarith
        have f2 : (a * E) * (5 * n * p) ≤ (a * E) * (125 * (n : ℝ) ^ 3 * E) :=
          mul_le_mul_of_nonneg_left (le_trans g1 g2) haE
        nlinarith

module

public import HybridJacobsthal.Defs
public import HybridJacobsthal.R0004
public import HybridJacobsthal.R0005
public import HybridJacobsthal.R0006
public import HybridJacobsthal.R0007
public import HybridJacobsthal.R0008
public import HybridJacobsthal.R0009

@[expose] public section

open Classical

namespace R0010

/-- Fundamental lemma (Brun's pure sieve form): sieving an AP of length `J ≥ exp((log y)^3)` by all
primes `≤ y` with arbitrary classes gives `J V (1 ± η)` once `y` is large. -/
def Claim : Prop :=
  R0004.Claim → R0005.Claim → R0006.Claim → R0007.Claim → R0008.Claim → R0009.Claim →
  ∀ η : ℝ, 0 < η → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
  ∀ h d J : ℕ, 1 ≤ d → (∀ t ∈ HJ.primesLE y, Nat.Coprime d t) →
    Real.exp (Real.log y ^ 3) ≤ (J : ℝ) →
    ∀ a : ℕ → ℕ, (∀ t ∈ HJ.primesLE y, a t < t) →
      |(HJ.sift (HJ.primesLE y) a (HJ.ap h d J) : ℝ) - J * HJ.V (HJ.primesLE y)| ≤
        η * J * HJ.V (HJ.primesLE y)

end R0010

namespace R0010

/-- Rankin's trick for the tail of the Brun expansion. -/
lemma tail_bound (T : Finset ℕ) (K : ℕ) :
    ∑ Q ∈ T.powerset.filter (fun Q => K ≤ Q.card), ∏ t ∈ Q, (1 / (t : ℝ)) ≤
      Real.exp (-(K : ℝ)) * Real.exp (Real.exp 1 * ∑ t ∈ T, (1 / (t : ℝ))) := by
  have hf : ∀ i : ℕ, 0 ≤ Real.exp 1 * (1 / (i : ℝ)) := fun i => by positivity
  have h1 : ∀ Q ∈ T.powerset.filter (fun Q => K ≤ Q.card),
      ∏ t ∈ Q, (1 / (t : ℝ)) ≤ Real.exp (-(K : ℝ)) * ∏ t ∈ Q, (Real.exp 1 * (1 / (t : ℝ))) := by
    intro Q hQ
    rw [Finset.mem_filter] at hQ
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_nat_mul, mul_one, ← mul_assoc,
      ← Real.exp_add]
    have hP : 0 ≤ ∏ t ∈ Q, (1 / (t : ℝ)) := Finset.prod_nonneg (fun t _ => by positivity)
    have hK : (K : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hQ.2
    have : 1 ≤ Real.exp (-(K : ℝ) + (Q.card : ℝ)) := Real.one_le_exp (by linarith)
    nlinarith
  calc _ ≤ ∑ Q ∈ T.powerset.filter (fun Q => K ≤ Q.card),
        Real.exp (-(K : ℝ)) * ∏ t ∈ Q, (Real.exp 1 * (1 / (t : ℝ))) := Finset.sum_le_sum h1
    _ = Real.exp (-(K : ℝ)) * ∑ Q ∈ T.powerset.filter (fun Q => K ≤ Q.card),
        ∏ t ∈ Q, (Real.exp 1 * (1 / (t : ℝ))) := by rw [Finset.mul_sum]
    _ ≤ Real.exp (-(K : ℝ)) * ∑ Q ∈ T.powerset, ∏ t ∈ Q, (Real.exp 1 * (1 / (t : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro Q _ _
        exact Finset.prod_nonneg (fun t _ => hf t)
    _ = Real.exp (-(K : ℝ)) * ∏ t ∈ T, (1 + Real.exp 1 * (1 / (t : ℝ))) := by
        rw [Finset.prod_one_add]
    _ ≤ Real.exp (-(K : ℝ)) * Real.exp (∑ t ∈ T, Real.exp 1 * (1 / (t : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact Real.prod_one_add_le_exp_sum T hf
    _ = _ := by rw [Finset.mul_sum]

/-- Number of subsets of size at most `K`. -/
lemma count_bound (T : Finset ℕ) (K : ℕ) :
    (T.powerset.filter fun Q => Q.card ≤ K).card ≤ (K + 1) * (T.card + 1) ^ K := by
  have hsub : T.powerset.filter (fun Q => Q.card ≤ K) ⊆
      (Finset.range (K + 1)).biUnion (fun j => T.powersetCard j) := by
    intro Q hQ
    rw [Finset.mem_filter, Finset.mem_powerset] at hQ
    rw [Finset.mem_biUnion]
    exact ⟨Q.card, Finset.mem_range.mpr (by omega), Finset.mem_powersetCard.mpr ⟨hQ.1, rfl⟩⟩
  calc _ ≤ ((Finset.range (K + 1)).biUnion (fun j => T.powersetCard j)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (K + 1)).card * (T.card + 1) ^ K := by
        apply Finset.card_biUnion_le_card_mul
        intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.card_powersetCard]
        calc T.card.choose j ≤ T.card ^ j := Nat.choose_le_pow _ _
          _ ≤ (T.card + 1) ^ j := Nat.pow_le_pow_left (by omega) _
          _ ≤ (T.card + 1) ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    _ = _ := by rw [Finset.card_range]

lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (-(1/2:ℝ)) + 1 ≤ Real.exp (-(1/2)) := Real.add_one_le_exp _
  have hpos := Real.exp_pos (1/2:ℝ)
  have hm : Real.exp (-(1/2)) * Real.exp (1/2) = 1 := by rw [← Real.exp_add]; norm_num
  have h2 : Real.exp (1/2) ≤ 2 := by nlinarith
  have h3 : Real.exp 1 = Real.exp (1/2) * Real.exp (1/2) := by rw [← Real.exp_add]; norm_num
  nlinarith

lemma poly_aux (ℓ b : ℝ) (h20 : 20 ≤ ℓ) (hb : b ≤ ℓ) :
    b + (ℓ + (6 * ℓ + 1) * (1 + 2 * ℓ)) ≤ ℓ ^ 3 := by
  have h1 : 0 ≤ (ℓ - 20) * ℓ ^ 2 := mul_nonneg (by linarith) (sq_nonneg ℓ)
  have h2 : 0 ≤ (ℓ - 20) * ℓ := mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma card_primesLE (y : ℝ) (hy : 0 ≤ y) : ((HJ.primesLE y).card : ℝ) ≤ y + 1 := by
  have h1 : (HJ.primesLE y).card ≤ ⌊y⌋₊ + 1 := by
    unfold HJ.primesLE
    calc _ ≤ (Finset.range (⌊y⌋₊ + 1)).card := Finset.card_filter_le _ _
      _ = _ := Finset.card_range _
  have h2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  have h3 : ((HJ.primesLE y).card : ℝ) ≤ (⌊y⌋₊ : ℝ) + 1 := by exact_mod_cast h1
  linarith

end R0010

theorem R0010.proved : R0010.Claim := by
  intro h4 h5 h6 h7 h8 h9 η hη
  obtain ⟨⟨c, hc, hV⟩, ⟨C, hL⟩, _⟩ := h9
  refine ⟨Real.exp (max 20 (max (4 * C - Real.log (η * c / 4))
    |Real.log 4 - Real.log (η * c)|)), ?_⟩
  intro y hy h d J hd hcop hJ a ha
  have hypos : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy
  have hℓ0 : max 20 (max (4 * C - Real.log (η * c / 4)) |Real.log 4 - Real.log (η * c)|)
      ≤ Real.log y := by
    have := Real.log_le_log (Real.exp_pos _) hy
    rwa [Real.log_exp] at this
  have hℓ20 : 20 ≤ Real.log y := le_trans (le_max_left _ _) hℓ0
  have hℓA : 4 * C - Real.log (η * c / 4) ≤ Real.log y :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hℓ0
  have hℓB : |Real.log 4 - Real.log (η * c)| ≤ Real.log y :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hℓ0
  have hy3 : 3 ≤ y := by
    have h1 : Real.exp 20 ≤ y := le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) hy
    have h2 : (20:ℝ) + 1 ≤ Real.exp 20 := Real.add_one_le_exp 20
    linarith
  have hVlow : c / Real.log y ≤ HJ.V (HJ.primesLE y) := hV y (by linarith)
  have hLup : ∑ t ∈ HJ.primesLE y, (1 / (t : ℝ)) ≤ Real.log (Real.log y) + C := hL y hy3
  have hTprime : ∀ t ∈ HJ.primesLE y, t.Prime := by
    intro t ht
    unfold HJ.primesLE at ht
    exact (Finset.mem_filter.mp ht).2
  have hn : ((HJ.primesLE y).card : ℝ) ≤ y + 1 := R0010.card_primesLE y hypos.le
  set ℓ := Real.log y with hℓ
  set T := HJ.primesLE y with hT
  have hℓpos : 0 < ℓ := by linarith
  have hJ0 : (0:ℝ) ≤ J := Nat.cast_nonneg J
  have hηc : 0 < η * c := mul_pos hη hc
  have hℓexp : ℓ ≤ Real.exp ℓ := by have := Real.add_one_le_exp ℓ; linarith
  -- choice of K
  set K : ℕ := ⌈6 * ℓ⌉₊ with hK
  have hK1 : 6 * ℓ ≤ (K : ℝ) := Nat.le_ceil _
  have hK2 : (K : ℝ) < 6 * ℓ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hKpos : 1 ≤ K := by
    have : (0:ℝ) < K := by linarith
    exact Nat.cast_pos.mp this
  have hmain := h7 h4 h5 h6 T hTprime a ha h d J hd hcop (K - 1)
  rw [Nat.sub_add_cancel hKpos] at hmain
  set S1 := ∑ Q ∈ T.powerset.filter (fun Q => K ≤ Q.card), ∏ t ∈ Q, (1 / (t : ℝ)) with hS1
  set N := (T.powerset.filter fun Q => Q.card ≤ K).card with hN
  -- tail
  set L := ∑ t ∈ T, (1 / (t : ℝ)) with hLdef
  have hL0 : 0 ≤ L := Finset.sum_nonneg (fun t _ => by positivity)
  have hlogℓ : Real.log ℓ ≤ ℓ - 1 := Real.log_le_sub_one_of_pos hℓpos
  have he3 : Real.exp 1 ≤ 4 := R0010.exp_one_le_four
  have heL : Real.exp 1 * L ≤ 4 * ℓ + 4 * C := by
    have := mul_le_mul_of_nonneg_right he3 hL0
    linarith
  have htail : S1 ≤ Real.exp (-(K : ℝ)) * Real.exp (Real.exp 1 * L) := R0010.tail_bound T K
  have hlog4 : Real.exp (Real.log (η * c / 4)) = η * c / 4 := Real.exp_log (by positivity)
  have htail2 : S1 ≤ Real.exp (-ℓ) * (η * c / 4) := by
    refine le_trans htail ?_
    rw [← Real.exp_add, ← hlog4, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hlexp : ℓ * Real.exp (-ℓ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hℓexp (Real.exp_pos (-ℓ)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  have htail3 : 2 * (J : ℝ) * S1 ≤ η / 2 * J * HJ.V T := by
    have h1 : ℓ * S1 ≤ η * c / 4 := by
      calc ℓ * S1 ≤ ℓ * (Real.exp (-ℓ) * (η * c / 4)) :=
            mul_le_mul_of_nonneg_left htail2 hℓpos.le
        _ = (ℓ * Real.exp (-ℓ)) * (η * c / 4) := by ring
        _ ≤ 1 * (η * c / 4) := mul_le_mul_of_nonneg_right hlexp (by positivity)
        _ = _ := one_mul _
    have h2 : S1 ≤ η * c / 4 / ℓ := by rw [le_div_iff₀ hℓpos]; linarith
    have h3 : η * (c / ℓ) ≤ η * HJ.V T := mul_le_mul_of_nonneg_left hVlow hη.le
    have h4 : 2 * S1 ≤ η / 2 * HJ.V T := by
      have : η * c / 4 / ℓ = η * (c / ℓ) / 4 := by ring
      linarith
    calc 2 * (J : ℝ) * S1 = J * (2 * S1) := by ring
      _ ≤ J * (η / 2 * HJ.V T) := mul_le_mul_of_nonneg_left h4 hJ0
      _ = _ := by ring
  -- count
  have hcount := R0010.count_bound T K
  have hNr : (N : ℝ) ≤ ((K:ℝ) + 1) * ((T.card : ℝ) + 1) ^ K := by exact_mod_cast hcount
  have hy2 : (T.card : ℝ) + 1 ≤ Real.exp (2 * ℓ) := by
    have : Real.exp (2 * ℓ) = y * y := by rw [two_mul, Real.exp_add, hℓ, Real.exp_log hypos]
    rw [this]
    have := mul_le_mul_of_nonneg_left hy3 hypos.le
    linarith
  have hK1' : (K:ℝ) + 1 ≤ Real.exp K := Real.add_one_le_exp _
  have hNexp : (N : ℝ) ≤ Real.exp ((K:ℝ) * (1 + 2 * ℓ)) := by
    calc (N:ℝ) ≤ ((K:ℝ) + 1) * ((T.card : ℝ) + 1) ^ K := hNr
      _ ≤ Real.exp K * (Real.exp (2 * ℓ)) ^ K := by
          apply mul_le_mul hK1' _ (by positivity) (Real.exp_pos _).le
          exact pow_le_pow_left₀ (by positivity) hy2 K
      _ = Real.exp ((K:ℝ) * (1 + 2 * ℓ)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hKl : (K:ℝ) * (1 + 2 * ℓ) ≤ (6 * ℓ + 1) * (1 + 2 * ℓ) := by
    apply mul_le_mul_of_nonneg_right hK2.le; linarith
  have hpoly : Real.log 4 + (ℓ + (6 * ℓ + 1) * (1 + 2 * ℓ)) ≤ Real.log (η * c) + ℓ ^ 3 := by
    have hb : Real.log 4 - Real.log (η * c) ≤ ℓ := le_trans (le_abs_self _) hℓB
    have := R0010.poly_aux ℓ _ hℓ20 hb
    linarith
  have hcount2 : 2 * (N:ℝ) ≤ η / 2 * J * HJ.V T := by
    have hN' : (N:ℝ) ≤ Real.exp ((6 * ℓ + 1) * (1 + 2 * ℓ)) :=
      hNexp.trans (Real.exp_le_exp.mpr hKl)
    have h1a : ℓ * N ≤ Real.exp ℓ * Real.exp ((6 * ℓ + 1) * (1 + 2 * ℓ)) :=
      mul_le_mul hℓexp hN' (Nat.cast_nonneg _) (Real.exp_pos _).le
    have e4 : Real.exp (Real.log 4) = 4 := Real.exp_log (by norm_num)
    have eηc : Real.exp (Real.log (η * c)) = η * c := Real.exp_log hηc
    have h1c : 4 * (Real.exp ℓ * Real.exp ((6 * ℓ + 1) * (1 + 2 * ℓ))) ≤
        η * c * Real.exp (ℓ ^ 3) := by
      calc 4 * (Real.exp ℓ * Real.exp ((6 * ℓ + 1) * (1 + 2 * ℓ)))
          = Real.exp (Real.log 4) * Real.exp (ℓ + (6 * ℓ + 1) * (1 + 2 * ℓ)) := by
            rw [e4, Real.exp_add]
        _ = Real.exp (Real.log 4 + (ℓ + (6 * ℓ + 1) * (1 + 2 * ℓ))) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (Real.log (η * c) + ℓ ^ 3) := Real.exp_le_exp.mpr hpoly
        _ = η * c * Real.exp (ℓ ^ 3) := by rw [Real.exp_add, eηc]
    have h1d : η * c * Real.exp (ℓ ^ 3) ≤ η * c * J := mul_le_mul_of_nonneg_left hJ hηc.le
    have h1 : ℓ * N * 4 ≤ η * c * J := by linarith
    have h2 : (N:ℝ) ≤ η * c * J / (ℓ * 4) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have h3 : η * c * J / (ℓ * 4) = (η * J / 4) * (c / ℓ) := by
      field_simp
    have h4 : (η * J / 4) * (c / ℓ) ≤ (η * J / 4) * HJ.V T :=
      mul_le_mul_of_nonneg_left hVlow (by positivity)
    calc 2 * (N:ℝ) ≤ 2 * ((η * J / 4) * HJ.V T) := by linarith
      _ = η / 2 * J * HJ.V T := by ring
  calc _ ≤ 2 * (J : ℝ) * S1 + 2 * (N : ℝ) := hmain
    _ ≤ η / 2 * J * HJ.V T + η / 2 * J * HJ.V T := add_le_add htail3 hcount2
    _ = η * J * HJ.V T := by ring

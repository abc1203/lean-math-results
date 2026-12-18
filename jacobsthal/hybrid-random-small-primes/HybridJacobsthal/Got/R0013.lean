module

public import HybridJacobsthal.Statement
public import HybridJacobsthal.Defs
public import HybridJacobsthal.Windows
public import HybridJacobsthal.R0009

@[expose] public section

open Classical Filter HybridJacobsthal

namespace R0013

/-- The Bonferroni step (L64 (a), step 2): if all windows are `η`-good then the large primes
cannot complete the covering, for `z` large. -/
def Claim : Prop :=
  R0009.Claim →
  ∀ θ : ℝ, Real.exp (-1) < θ → θ < 1 → ∀ δ : ℝ, 0 < δ →
  ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ,
    HJ.good (z ^ θ) z (z ^ (1 + δ)) η a →
      ¬ Completable (z ^ θ) z (z ^ (1 + δ)) (fun p => a p.1)

end R0013

theorem R0013.proved : R0013.Claim := by
  intro h9 θ hθ1 hθ2 δ hδ
  have hθpos : 0 < θ := lt_trans (Real.exp_pos _) hθ1
  have hlogθneg : Real.log θ < 0 := Real.log_neg hθpos hθ2
  have hlogθgt : -1 < Real.log θ := by
    have := Real.log_lt_log (Real.exp_pos (-1)) hθ1
    rwa [Real.log_exp] at this
  have hL0eq' : Real.log (1 / θ) = - Real.log θ := by
    rw [one_div, Real.log_inv]
  obtain ⟨L0, hL0⟩ : ∃ L0 : ℝ, L0 = Real.log (1 / θ) := ⟨_, rfl⟩
  have hL0pos : 0 < L0 := by rw [hL0, hL0eq']; linarith
  have hL0lt : L0 < 1 := by rw [hL0, hL0eq']; linarith
  refine ⟨(1 - L0) / 5, by linarith, by linarith, ?_⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (1 - L0) / 5 := ⟨_, rfl⟩
  rw [← hη]
  have hηpos : 0 < η := by rw [hη]; linarith
  have hη1 : η ≤ 1 := by rw [hη]; linarith
  have hL0eq : L0 = 1 - 5 * η := by rw [hη]; ring
  have hev1 := h9.2.2 θ hθpos hθ2 η hηpos
  have hev2 : ∀ᶠ z : ℝ in atTop, 5 / η < z ^ δ := by
    have hM : (0 : ℝ) < 5 / η + 1 := by positivity
    filter_upwards [eventually_ge_atTop ((5 / η + 1) ^ (1 / δ))] with z hz
    have h0 : (0 : ℝ) ≤ (5 / η + 1) ^ (1 / δ) := Real.rpow_nonneg hM.le _
    have h1 := Real.rpow_le_rpow h0 hz hδ.le
    rw [← Real.rpow_mul hM.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at h1
    linarith
  filter_upwards [hev1, hev2, eventually_ge_atTop (1 : ℝ)] with z hsum hzδ hz1
  intro a hgood hcomp
  obtain ⟨c, hc⟩ := hcomp
  obtain ⟨hg1, hg2⟩ := hgood
  have hz0 : (0 : ℝ) ≤ z := by linarith
  have hzpos : (0 : ℝ) < z := by linarith
  set w := z ^ θ with hw
  set Y := z ^ (1 + δ) with hY
  set T := HJ.primesLE w with hT
  set V := HJ.V T with hV
  set N := ⌊Y⌋₊ with hN
  set P := HJ.primesLE z \ T with hP
  have hw0 : (0 : ℝ) ≤ w := Real.rpow_nonneg hz0 _
  have hY0 : (0 : ℝ) ≤ Y := Real.rpow_nonneg hz0 _
  have hYeq : Y = z * z ^ δ := by
    rw [hY, Real.rpow_add hzpos, Real.rpow_one]
  have hVpos : 0 < V := by
    rw [hV]
    unfold HJ.V
    apply Finset.prod_pos
    intro t ht
    have h2 := (Finset.mem_filter.mp ht).2.two_le
    have h2' : (2 : ℝ) ≤ t := by exact_mod_cast h2
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ → ℕ, c' = fun p => if c p % p = 0 then p else c p % p :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Finset ℕ, G = (HJ.ap 1 1 N).filter (fun n => ∀ t ∈ T, n % t ≠ a t) :=
    ⟨_, rfl⟩
  have hGcard : HJ.sift T a (HJ.ap 1 1 N) = G.card := by rw [hG]; rfl
  have hsub : G ⊆ P.biUnion (fun p =>
      (HJ.ap (c' p) p (⌊Y / p⌋₊ + 1)).filter (fun n => ∀ t ∈ T, n % t ≠ a t)) := by
    intro n hn
    rw [hG, Finset.mem_filter] at hn
    obtain ⟨hnap, hnsieve⟩ := hn
    have hnN : 1 ≤ n ∧ n ≤ N := by
      unfold HJ.ap at hnap
      rw [Finset.mem_image] at hnap
      obtain ⟨j, hj, hjn⟩ := hnap
      rw [Finset.mem_range] at hj
      omega
    have hnY : (n : ℝ) ≤ Y := by
      have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN.2
      exact le_trans this (Nat.floor_le hY0)
    rcases hc n hnN.1 hnY with ⟨p, hp⟩ | ⟨p, hpp, hwp, hpz, hpc⟩
    · exact absurd hp (hnsieve p.1 p.2)
    · rw [Finset.mem_biUnion]
      have hppos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hdivfloor : n / p ≤ ⌊Y / p⌋₊ := by
        apply Nat.le_floor
        refine le_trans Nat.cast_div_le ?_
        gcongr
      refine ⟨p, ?_, ?_⟩
      · rw [hP, Finset.mem_sdiff]
        constructor
        · unfold HJ.primesLE
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, hpp⟩
          have := Nat.le_floor hpz
          omega
        · intro hpT
          rw [hT] at hpT
          unfold HJ.primesLE at hpT
          rw [Finset.mem_filter, Finset.mem_range] at hpT
          have h1 : p ≤ ⌊w⌋₊ := by omega
          have h2 : (p : ℝ) ≤ ⌊w⌋₊ := by exact_mod_cast h1
          have h3 := Nat.floor_le hw0
          linarith
      · rw [Finset.mem_filter]
        refine ⟨?_, hnsieve⟩
        unfold HJ.ap
        rw [Finset.mem_image]
        have hdm := Nat.div_add_mod n p
        by_cases hr : c p % p = 0
        · have hn0 : n % p = 0 := by rw [hpc, hr]
          obtain ⟨k', hk'⟩ : ∃ k', n / p = k' + 1 := by
            refine ⟨n / p - 1, ?_⟩
            rcases Nat.eq_zero_or_pos (n / p) with h | h
            · rw [h, hn0] at hdm
              omega
            · omega
          refine ⟨k', ?_, ?_⟩
          · rw [Finset.mem_range]; omega
          · simp only [hc', hr, ite_true]
            rw [hk', hn0] at hdm
            rw [← hdm]
            ring
        · refine ⟨n / p, ?_, ?_⟩
          · rw [Finset.mem_range]; omega
          · simp only [hc', hr, ite_false]
            rw [← hpc]
            have := Nat.mod_add_div n p
            linarith
  have hcardN : G.card ≤ ∑ p ∈ P, HJ.sift T a (HJ.ap (c' p) p (⌊Y / p⌋₊ + 1)) :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hcard : (G.card : ℝ) ≤ ∑ p ∈ P, (HJ.sift T a (HJ.ap (c' p) p (⌊Y / p⌋₊ + 1)) : ℝ) := by
    exact_mod_cast hcardN
  have h1η : 0 < 1 + η := by linarith
  have hsift_le : ∀ p ∈ P, (HJ.sift T a (HJ.ap (c' p) p (⌊Y / p⌋₊ + 1)) : ℝ) ≤
      (1 + η) * V * (Y * (1 / (p : ℝ)) + 1) := by
    intro p hp
    have hpprime : p.Prime := by
      have := (Finset.mem_sdiff.mp hp).1
      unfold HJ.primesLE at this
      exact (Finset.mem_filter.mp this).2
    have hc'mem : c' p ∈ Finset.Icc 1 p := by
      simp only [hc', Finset.mem_Icc]
      split_ifs with h0
      · exact ⟨hpprime.one_lt.le, le_rfl⟩
      · exact ⟨Nat.pos_of_ne_zero h0, (Nat.mod_lt _ hpprime.pos).le⟩
    have h := (abs_sub_le_iff.mp (hg2 p hp (c' p) hc'mem)).1
    have hfl : ((⌊Y / p⌋₊ + 1 : ℕ) : ℝ) ≤ Y * (1 / (p : ℝ)) + 1 := by
      push_cast
      have := Nat.floor_le (div_nonneg hY0 (Nat.cast_nonneg (α := ℝ) p))
      rw [mul_one_div]
      linarith
    have hm := mul_le_mul_of_nonneg_left hfl (le_of_lt (mul_pos h1η hVpos))
    nlinarith
  have hsumle : ∑ p ∈ P, (HJ.sift T a (HJ.ap (c' p) p (⌊Y / p⌋₊ + 1)) : ℝ) ≤
      ∑ p ∈ P, (1 + η) * V * (Y * (1 / (p : ℝ)) + 1) := Finset.sum_le_sum hsift_le
  have hS : ∑ p ∈ P, (1 + η) * V * (Y * (1 / (p : ℝ)) + 1) =
      (1 + η) * V * (Y * ∑ p ∈ P, (1 / (p : ℝ)) + P.card) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hPcard : (P.card : ℝ) ≤ z + 1 := by
    have h1 : P.card ≤ ⌊z⌋₊ + 1 := by
      calc P.card ≤ (HJ.primesLE z).card := Finset.card_le_card Finset.sdiff_subset
        _ ≤ (Finset.range (⌊z⌋₊ + 1)).card := by
          unfold HJ.primesLE; exact Finset.card_filter_le _ _
        _ = ⌊z⌋₊ + 1 := Finset.card_range _
    have h2 := Nat.floor_le hz0
    have h3 : (P.card : ℝ) ≤ ⌊z⌋₊ + 1 := by exact_mod_cast h1
    linarith
  have hlow : (1 - η) * N * V ≤ G.card := by
    have := (abs_sub_le_iff.mp hg1).2
    rw [hGcard] at this
    linarith
  set S := ∑ p ∈ P, (1 / (p : ℝ)) with hSdef
  have hSle : S ≤ L0 + η := by rw [hL0]; exact hsum
  have hcomb : ((1 - η) * N) * V ≤ ((1 + η) * (Y * S + P.card)) * V := by
    have := le_trans hlow (le_trans hcard (le_trans hsumle hS.le))
    linarith
  have hdiv := le_of_mul_le_mul_right hcomb hVpos
  have hNlt : Y - 1 < N := by
    have := Nat.lt_floor_add_one Y
    linarith
  have hA : (1 - η) * (Y - 1) ≤ (1 - η) * N :=
    mul_le_mul_of_nonneg_left hNlt.le (by linarith)
  have hB : Y * S ≤ Y * (L0 + η) := mul_le_mul_of_nonneg_left hSle hY0
  have hC : (1 + η) * (Y * S + P.card) ≤ (1 + η) * (Y * (L0 + η) + (z + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) h1η.le
  have hmain : (1 - η) * (Y - 1) ≤ (1 + η) * (Y * (L0 + η) + (z + 1)) := by linarith
  rw [hL0eq] at hmain
  have h5 : 5 < z ^ δ * η := (div_lt_iff₀ hηpos).mp hzδ
  have hYη : 5 * z < Y * η := by
    rw [hYeq]
    nlinarith
  have hη0 : 0 ≤ η := hηpos.le
  nlinarith [mul_nonneg (mul_nonneg hY0 hη0) hη0, mul_le_mul_of_nonneg_right hη1 hz0]

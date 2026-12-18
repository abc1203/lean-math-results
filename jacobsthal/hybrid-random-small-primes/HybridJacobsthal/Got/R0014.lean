module

public import HybridJacobsthal.Statement
public import HybridJacobsthal.Defs
public import HybridJacobsthal.Windows
public import HybridJacobsthal.R0001
public import HybridJacobsthal.R0002
public import HybridJacobsthal.R0003
public import HybridJacobsthal.R0004
public import HybridJacobsthal.R0005
public import HybridJacobsthal.R0006
public import HybridJacobsthal.R0007
public import HybridJacobsthal.R0008
public import HybridJacobsthal.R0009
public import HybridJacobsthal.R0010
public import HybridJacobsthal.R0011
public import HybridJacobsthal.R0012
public import HybridJacobsthal.R0013

@[expose] public section

open Classical Filter HybridJacobsthal

namespace R0014

/-- Final assembly: union bound over the `≤ 1 + z²` windows (R0012), the Bonferroni step (R0013),
and transfer from `systems` (functions on the subtype) to `HJ.sysT` (total functions). -/
def Claim : Prop :=
  R0001.Claim → R0002.Claim → R0003.Claim → R0004.Claim → R0005.Claim → R0006.Claim →
  R0007.Claim → R0008.Claim → R0009.Claim → R0010.Claim → R0011.Claim → R0012.Claim →
  R0013.Claim → Target

end R0014

theorem R0014.extend_inj (T : Finset ℕ) : Function.Injective (HJ.extend T) := by
  intro f g hfg
  funext x
  obtain ⟨n, hn⟩ := x
  have := congrFun hfg n
  simpa [HJ.extend, hn] using this

theorem R0014.key (θ δ η ε z : ℝ) (hδ : 0 < δ) (hz2 : 2 ≤ z) (hzε : 3 ≤ ε * z)
    (A13 : ∀ a : ℕ → ℕ, HJ.good (z ^ θ) z (z ^ (1 + δ)) η a →
      ¬ Completable (z ^ θ) z (z ^ (1 + δ)) (fun p => a p.1))
    (A12 : ∀ h d J : ℕ, 1 ≤ d → (∀ t ∈ HJ.primesLE (z ^ θ), Nat.Coprime d t) → z ^ δ ≤ (J : ℝ) →
      (((HJ.sysT (HJ.primesLE (z ^ θ))).filter fun a =>
          η * J * HJ.V (HJ.primesLE (z ^ θ)) <
            |(HJ.sift (HJ.primesLE (z ^ θ)) a (HJ.ap h d J) : ℝ) -
              J * HJ.V (HJ.primesLE (z ^ θ))|).card : ℝ) ≤
        (HJ.sysT (HJ.primesLE (z ^ θ))).card / z ^ 3) :
    (((systems (z ^ θ)).filter (Completable (z ^ θ) z (z ^ (1 + δ)))).card : ℝ)
      ≤ ε * (systems (z ^ θ)).card := by
  set w := z ^ θ with hw
  set Y := z ^ (1 + δ) with hY
  set P := HJ.primesLE w with hP
  set N := (HJ.sysT P).card with hN
  have hz0 : 0 < z := by linarith
  have hz1 : (1 : ℝ) ≤ z := by linarith
  have hzd1 : (1 : ℝ) ≤ z ^ δ := Real.one_le_rpow hz1 hδ.le
  have hYeq : Y = z * z ^ δ := by
    rw [hY, Real.rpow_add hz0, Real.rpow_one]
  let bad : ℕ → ℕ → ℕ → Finset (ℕ → ℕ) := fun h d J =>
    (HJ.sysT P).filter fun a =>
      η * J * HJ.V P < |(HJ.sift P a (HJ.ap h d J) : ℝ) - J * HJ.V P|
  set S := HJ.primesLE z \ P with hS
  set B := (HJ.sysT P).filter fun a => ¬ HJ.good w z Y η a with hB
  have hsub : B ⊆ bad 1 1 ⌊Y⌋₊ ∪
      S.biUnion (fun p => (Finset.Icc 1 p).biUnion fun c => bad c p (⌊Y / p⌋₊ + 1)) := by
    intro a ha
    rw [hB, Finset.mem_filter] at ha
    obtain ⟨haT, hng⟩ := ha
    unfold HJ.good at hng
    by_cases h1 : |(HJ.sift (HJ.primesLE w) a (HJ.ap 1 1 ⌊Y⌋₊) : ℝ) - ⌊Y⌋₊ * HJ.V (HJ.primesLE w)| ≤
        η * ⌊Y⌋₊ * HJ.V (HJ.primesLE w)
    · have h2 : ¬ ∀ p ∈ HJ.primesLE z \ HJ.primesLE w, ∀ c ∈ Finset.Icc 1 p,
          |(HJ.sift (HJ.primesLE w) a (HJ.ap c p (⌊Y / p⌋₊ + 1)) : ℝ) -
              ((⌊Y / p⌋₊ + 1 : ℕ) : ℝ) * HJ.V (HJ.primesLE w)| ≤
            η * ((⌊Y / p⌋₊ + 1 : ℕ) : ℝ) * HJ.V (HJ.primesLE w) := fun h => hng ⟨h1, h⟩
      push_neg at h2
      obtain ⟨p, hp, c, hc, hlt⟩ := h2
      apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      refine ⟨p, hp, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨c, hc, ?_⟩
      simp only [bad, Finset.mem_filter]
      exact ⟨haT, hlt⟩
    · apply Finset.mem_union_left
      simp only [bad, Finset.mem_filter]
      exact ⟨haT, lt_of_not_ge h1⟩
  -- facts about primes in S
  have hSprop : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ z ∧ p ∉ P := by
    intro p hp
    rw [hS, Finset.mem_sdiff] at hp
    obtain ⟨hpz, hpP⟩ := hp
    unfold HJ.primesLE at hpz
    rw [Finset.mem_filter, Finset.mem_range] at hpz
    refine ⟨hpz.2, ?_, hpP⟩
    have : p ≤ ⌊z⌋₊ := Nat.lt_succ_iff.mp hpz.1
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le hz0.le)
  have hScard : (S.card : ℝ) ≤ z + 1 := by
    have h1 : S.card ≤ (HJ.primesLE z).card := Finset.card_le_card Finset.sdiff_subset
    have h2 : (HJ.primesLE z).card ≤ ⌊z⌋₊ + 1 := by
      unfold HJ.primesLE
      exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have h3 : ((⌊z⌋₊ + 1 : ℕ) : ℝ) ≤ z + 1 := by
      push_cast
      linarith [Nat.floor_le hz0.le]
    exact (Nat.cast_le.mpr (h1.trans h2)).trans h3
  -- bounds on windows
  have hK0 : 0 ≤ (N : ℝ) / z ^ 3 := by positivity
  have hW1 : ((bad 1 1 ⌊Y⌋₊).card : ℝ) ≤ N / z ^ 3 := by
    apply A12 1 1 ⌊Y⌋₊ le_rfl (fun t _ => Nat.coprime_one_left t)
    have := Nat.sub_one_lt_floor Y
    have hY2 : z ^ δ ≤ Y - 1 := by
      rw [hYeq]; nlinarith
    linarith
  have hWp : ∀ p ∈ S, ∀ c ∈ Finset.Icc 1 p,
      ((bad c p (⌊Y / p⌋₊ + 1)).card : ℝ) ≤ N / z ^ 3 := by
    intro p hp c _
    obtain ⟨hpp, hpz, hpP⟩ := hSprop p hp
    apply A12 c p (⌊Y / p⌋₊ + 1) hpp.one_lt.le
    · intro t ht
      have htp : t.Prime := by
        rw [hP] at ht
        unfold HJ.primesLE at ht
        exact (Finset.mem_filter.mp ht).2
      rw [Nat.coprime_primes hpp htp]
      rintro rfl
      exact hpP ht
    · have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have h1 : z ^ δ ≤ Y / p := by
        rw [le_div_iff₀ hp0, hYeq]
        nlinarith
      have h2 := Nat.lt_floor_add_one (Y / p)
      push_cast
      linarith
  have hcardB : (B.card : ℝ) ≤ (1 + (z + 1) * z) * (N / z ^ 3) := by
    have h1 : B.card ≤ (bad 1 1 ⌊Y⌋₊).card +
        ∑ p ∈ S, ∑ c ∈ Finset.Icc 1 p, (bad c p (⌊Y / p⌋₊ + 1)).card := by
      calc B.card ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ _ := by
          apply Nat.add_le_add_left
          exact Finset.card_biUnion_le.trans
            (Finset.sum_le_sum fun p _ => Finset.card_biUnion_le)
    have h1' : (B.card : ℝ) ≤ ((bad 1 1 ⌊Y⌋₊).card : ℝ) +
        ∑ p ∈ S, ∑ c ∈ Finset.Icc 1 p, ((bad c p (⌊Y / p⌋₊ + 1)).card : ℝ) := by
      exact_mod_cast h1
    have h2 : ∑ p ∈ S, ∑ c ∈ Finset.Icc 1 p, ((bad c p (⌊Y / p⌋₊ + 1)).card : ℝ) ≤
        ∑ p ∈ S, z * (N / z ^ 3) := by
      apply Finset.sum_le_sum
      intro p hp
      calc ∑ c ∈ Finset.Icc 1 p, ((bad c p (⌊Y / p⌋₊ + 1)).card : ℝ)
          ≤ ∑ c ∈ Finset.Icc 1 p, (N : ℝ) / z ^ 3 := Finset.sum_le_sum (hWp p hp)
        _ = (p : ℝ) * (N / z ^ 3) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp
        _ ≤ z * (N / z ^ 3) := mul_le_mul_of_nonneg_right (hSprop p hp).2.1 hK0
    have h3 : ∑ p ∈ S, z * ((N : ℝ) / z ^ 3) ≤ (z + 1) * (z * (N / z ^ 3)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hScard (by positivity)
    nlinarith
  have hfin : (1 + (z + 1) * z) * ((N : ℝ) / z ^ 3) ≤ ε * N := by
    have hz3 : 0 < z ^ 3 := by positivity
    have hpoly : 1 + (z + 1) * z ≤ ε * z ^ 3 := by
      have : 3 * z ^ 2 ≤ ε * z * z ^ 2 := mul_le_mul_of_nonneg_right hzε (sq_nonneg z)
      nlinarith
    rw [mul_div_assoc', div_le_iff₀ hz3]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  -- transfer
  have hinj := R0014.extend_inj P
  have hNsys : N = (systems w).card := by
    rw [hN]
    unfold HJ.sysT
    rw [Finset.card_image_of_injective _ hinj]
    rfl
  rw [← hNsys]
  refine le_trans (Nat.cast_le.mpr ?_) (hcardB.trans hfin)
  · apply Finset.card_le_card_of_injOn (fun a : smallPrimes w → ℕ => HJ.extend P a)
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      rw [Finset.mem_coe, hB, Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨a, ha'.1, rfl⟩, ?_⟩
      intro hg
      apply A13 _ hg
      have heq : (fun p : smallPrimes w => HJ.extend P a p.1) = a := by
        funext p
        unfold HJ.extend
        exact dif_pos (show (p : ℕ) ∈ P from p.2)
      rw [heq]
      exact ha'.2
    · intro a _ b _ hab
      exact hinj hab

theorem R0014.proved : R0014.Claim := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  intro θ hθ hθ1 δ hδ ε hε
  have hθ0 : 0 < θ := lt_trans (Real.exp_pos _) hθ
  obtain ⟨η, hη0, hη1, H13⟩ := h13 h9 θ hθ hθ1 δ hδ
  have H12 := h12 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 θ hθ0 hθ1 δ hδ η hη0 hη1
  have HL : ∀ᶠ z : ℝ in atTop, max 2 (3 / ε) ≤ z := eventually_ge_atTop _
  obtain ⟨z₀, hz₀⟩ := eventually_atTop.mp (H13.and (H12.and HL))
  refine ⟨z₀, fun z hz => ?_⟩
  obtain ⟨A13, A12, AL⟩ := hz₀ z hz
  have hz2 : 2 ≤ z := (le_max_left _ _).trans AL
  have hzε : 3 ≤ ε * z := by
    have : 3 / ε ≤ z := (le_max_right _ _).trans AL
    rw [div_le_iff₀ hε] at this
    linarith
  exact R0014.key θ δ η ε z hδ hz2 hzε A13 A12

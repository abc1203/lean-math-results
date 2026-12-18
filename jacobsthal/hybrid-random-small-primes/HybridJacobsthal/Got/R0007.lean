module

public import HybridJacobsthal.Defs
public import HybridJacobsthal.R0004
public import HybridJacobsthal.R0005
public import HybridJacobsthal.R0006

@[expose] public section

open Classical

namespace R0007

/-- Brun's pure sieve on an arithmetic progression (step coprime to the sieving primes). -/
def Claim : Prop :=
  R0004.Claim → R0005.Claim → R0006.Claim →
  ∀ (T : Finset ℕ), (∀ t ∈ T, t.Prime) → ∀ a : ℕ → ℕ, (∀ t ∈ T, a t < t) →
  ∀ h d J : ℕ, 1 ≤ d → (∀ t ∈ T, Nat.Coprime d t) → ∀ k : ℕ,
    |(HJ.sift T a (HJ.ap h d J) : ℝ) - J * HJ.V T| ≤
      2 * J * ∑ Q ∈ T.powerset.filter (fun Q => k + 1 ≤ Q.card), ∏ t ∈ Q, (1 / (t : ℝ)) +
        2 * ((T.powerset.filter fun Q => Q.card ≤ k + 1).card : ℝ)

end R0007

namespace R0007

lemma V_expand (T : Finset ℕ) :
    HJ.V T = ∑ Q ∈ T.powerset, (-1 : ℝ) ^ Q.card * ∏ t ∈ Q, (1 / (t : ℝ)) := by
  unfold HJ.V
  have : ∀ t ∈ T, (1 - 1 / (t : ℝ)) = (-(1 / (t : ℝ))) + 1 := fun t _ => by ring
  rw [Finset.prod_congr rfl this, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro Q _
  simp only [Finset.prod_const_one, mul_one]
  have : ∀ t ∈ Q, (-(1 / (t : ℝ))) = (-1) * (1 / (t : ℝ)) := fun t _ => by ring
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const]

end R0007

theorem R0007.proved : R0007.Claim := by
  intro h4 h5 h6 T hT a ha h d J hd hcop k
  set W := HJ.ap h d J with hW
  set A : Finset ℕ → ℝ := fun Q => ((W.filter fun n => ∀ t ∈ Q, n % t = a t).card : ℝ) with hA
  set π : Finset ℕ → ℝ := fun Q => ∏ t ∈ Q, (1 / (t : ℝ)) with hπ
  have hπnn : ∀ Q, 0 ≤ π Q := fun Q => Finset.prod_nonneg fun t _ => by positivity
  have hJπnn : ∀ Q, 0 ≤ (J : ℝ) * π Q := fun Q => mul_nonneg (Nat.cast_nonneg _) (hπnn Q)
  -- CRT error bounds
  have hr : ∀ Q ∈ T.powerset, |A Q - J * π Q| ≤ 1 := by
    intro Q hQ
    rw [Finset.mem_powerset] at hQ
    have := h5 h4 Q (fun t ht => hT t (hQ ht)) a (fun t ht => ha t (hQ ht)) h d J hd
      (fun t ht => hcop t (hQ ht))
    have e : (J : ℝ) * π Q = (J : ℝ) / ∏ t ∈ Q, (t : ℝ) := by
      rw [div_eq_mul_inv]
      simp only [hπ, one_div, Finset.prod_inv_distrib]
    rw [e]
    exact this
  -- splitting the powerset
  have hsplit : ∀ f : Finset ℕ → ℝ, ∑ Q ∈ T.powerset, f Q =
      ∑ Q ∈ T.powerset.filter (fun Q => Q.card ≤ k), f Q +
        ∑ Q ∈ T.powerset.filter (fun Q => k + 1 ≤ Q.card), f Q := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not T.powerset (fun Q => Q.card ≤ k)]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    apply Finset.filter_congr
    intro Q _
    omega
  set L := T.powerset.filter (fun Q => Q.card ≤ k) with hL
  set H := T.powerset.filter (fun Q => k + 1 ≤ Q.card) with hH
  -- Bonferroni
  have hB := h6 W T (fun n t => n % t = a t) k
  set Sk := ∑ Q ∈ L, (-1 : ℝ) ^ Q.card * A Q with hSk
  set B := ∑ Q ∈ T.powersetCard (k + 1), A Q with hBdef
  have hsift : (HJ.sift T a W : ℝ) = ((W.filter fun n => ∀ t ∈ T, ¬ (n % t = a t)).card : ℝ) := rfl
  have hB' : |(HJ.sift T a W : ℝ) - Sk| ≤ B := by
    rw [hsift]; convert hB
  -- expansion of J * V
  have hJV : (J : ℝ) * HJ.V T =
      ∑ Q ∈ L, (-1 : ℝ) ^ Q.card * (J * π Q) + ∑ Q ∈ H, (-1 : ℝ) ^ Q.card * (J * π Q) := by
    rw [R0007.V_expand, Finset.mul_sum, ← hsplit]
    apply Finset.sum_congr rfl
    intro Q _
    simp only [hπ]
    ring
  set E1 := ∑ Q ∈ L, (-1 : ℝ) ^ Q.card * (A Q - J * π Q) with hE1
  set E2 := ∑ Q ∈ H, (-1 : ℝ) ^ Q.card * (J * π Q) with hE2
  have hdiff : Sk - (J : ℝ) * HJ.V T = E1 - E2 := by
    rw [hJV, hSk, hE1, hE2]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have habs : ∀ (n : ℕ) (x : ℝ), |(-1 : ℝ) ^ n * x| = |x| := by
    intro n x
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hE1b : |E1| ≤ (L.card : ℝ) := by
    calc |E1| ≤ ∑ Q ∈ L, |(-1 : ℝ) ^ Q.card * (A Q - J * π Q)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ Q ∈ L, |A Q - J * π Q| := by simp only [habs]
      _ ≤ ∑ Q ∈ L, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro Q hQ
          exact hr Q (Finset.mem_of_mem_filter Q hQ)
      _ = (L.card : ℝ) := by simp
  have hE2b : |E2| ≤ ∑ Q ∈ H, (J : ℝ) * π Q := by
    calc |E2| ≤ ∑ Q ∈ H, |(-1 : ℝ) ^ Q.card * (J * π Q)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ Q ∈ H, (J : ℝ) * π Q := by
          simp only [habs]
          apply Finset.sum_congr rfl
          intro Q _
          exact abs_of_nonneg (hJπnn Q)
  -- bound on B
  have hsubH : T.powersetCard (k + 1) ⊆ H := by
    intro Q hQ
    rw [Finset.mem_powersetCard] at hQ
    rw [hH, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hQ.1, hQ.2.ge⟩
  have hBb : B ≤ ∑ Q ∈ H, (J : ℝ) * π Q + ((T.powersetCard (k + 1)).card : ℝ) := by
    calc B ≤ ∑ Q ∈ T.powersetCard (k + 1), ((J : ℝ) * π Q + 1) := by
          apply Finset.sum_le_sum
          intro Q hQ
          have hQ' : Q ∈ T.powerset := by
            rw [Finset.mem_powerset]; exact (Finset.mem_powersetCard.mp hQ).1
          have := hr Q hQ'
          have := (abs_le.mp this).2
          linarith
      _ = ∑ Q ∈ T.powersetCard (k + 1), (J : ℝ) * π Q + ((T.powersetCard (k + 1)).card : ℝ) := by
          simp [Finset.sum_add_distrib]
      _ ≤ ∑ Q ∈ H, (J : ℝ) * π Q + ((T.powersetCard (k + 1)).card : ℝ) := by
          have := Finset.sum_le_sum_of_subset_of_nonneg hsubH (fun Q _ _ => hJπnn Q)
          linarith
  -- counting
  set C := T.powerset.filter fun Q => Q.card ≤ k + 1 with hC
  have hLC : L.card ≤ C.card := by
    apply Finset.card_le_card
    intro Q hQ
    rw [hL, Finset.mem_filter] at hQ
    rw [hC, Finset.mem_filter]
    exact ⟨hQ.1, by omega⟩
  have hPC : (T.powersetCard (k + 1)).card ≤ C.card := by
    apply Finset.card_le_card
    intro Q hQ
    rw [Finset.mem_powersetCard] at hQ
    rw [hC, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hQ.1, hQ.2.le⟩
  have hLC' : (L.card : ℝ) ≤ C.card := by exact_mod_cast hLC
  have hPC' : ((T.powersetCard (k + 1)).card : ℝ) ≤ C.card := by exact_mod_cast hPC
  have hRHS : 2 * (J : ℝ) * ∑ Q ∈ H, ∏ t ∈ Q, (1 / (t : ℝ)) = 2 * ∑ Q ∈ H, (J : ℝ) * π Q := by
    rw [mul_assoc, Finset.mul_sum]
  rw [hRHS]
  have htri : |(HJ.sift T a W : ℝ) - J * HJ.V T| ≤
      |(HJ.sift T a W : ℝ) - Sk| + |E1| + |E2| := by
    have e : (HJ.sift T a W : ℝ) - J * HJ.V T = ((HJ.sift T a W : ℝ) - Sk) + E1 - E2 := by
      linarith [hdiff]
    rw [e]
    calc |((HJ.sift T a W : ℝ) - Sk) + E1 - E2|
        ≤ |((HJ.sift T a W : ℝ) - Sk) + E1| + |E2| := abs_sub _ _
      _ ≤ |(HJ.sift T a W : ℝ) - Sk| + |E1| + |E2| := by gcongr; exact abs_add_le _ _
  linarith

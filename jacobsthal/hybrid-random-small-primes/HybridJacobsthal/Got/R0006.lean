module

public import HybridJacobsthal.Defs

@[expose] public section

open Classical

namespace R0006

/-- Bonferroni inequalities (truncated inclusion-exclusion), in the form used by Brun's pure sieve. -/
def Claim : Prop :=
  ∀ (W T : Finset ℕ) (P : ℕ → ℕ → Prop) (k : ℕ),
    |(((W.filter fun n => ∀ t ∈ T, ¬ P n t).card : ℝ)) -
        ∑ Q ∈ T.powerset.filter (fun Q => Q.card ≤ k),
          (-1 : ℝ) ^ Q.card * ((W.filter fun n => ∀ t ∈ Q, P n t).card : ℝ)| ≤
      ∑ Q ∈ T.powersetCard (k + 1), ((W.filter fun n => ∀ t ∈ Q, P n t).card : ℝ)

end R0006

namespace R0006

lemma alt_sum (M : Finset ℕ) (k : ℕ) :
    ∑ Q ∈ M.powerset.filter (fun Q => Q.card ≤ k), (-1 : ℝ) ^ Q.card =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (M.card.choose j : ℝ) := by
  have h : ∀ Q ∈ M.powerset.filter (fun Q => Q.card ≤ k), Finset.card Q ∈ Finset.range (k + 1) := by
    intro Q hQ
    rw [Finset.mem_filter] at hQ
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to h]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by
    rw [Finset.mem_range] at hj
    omega
  have hs : (M.powerset.filter (fun Q => Q.card ≤ k)).filter (fun Q => Q.card = j) =
      M.powersetCard j := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, h3 ▸ hjk⟩, h3⟩
  rw [hs, Finset.sum_congr rfl (fun Q hQ => by rw [(Finset.mem_powersetCard.1 hQ).2]),
    Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  ring

lemma per_set (M : Finset ℕ) (k : ℕ) :
    |(if M = ∅ then (1 : ℝ) else 0) -
        ∑ Q ∈ M.powerset.filter (fun Q => Q.card ≤ k), (-1 : ℝ) ^ Q.card| ≤
      (M.card.choose (k + 1) : ℝ) := by
  rw [alt_sum]
  rcases h : M.card with _ | n
  · have hM : M = ∅ := Finset.card_eq_zero.1 h
    simp [hM, Finset.sum_range_succ']
  · have hne : M ≠ ∅ := by
      intro h'
      simp [h'] at h
    have key : ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (((n + 1).choose j : ℕ) : ℝ) =
        (-1) ^ k * ((n.choose k : ℕ) : ℝ) := by
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := n) (m := k))
    rw [ite_eq_right_iff.2 (fun h' => absurd h' hne), key, zero_sub, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast, Nat.choose_succ_succ]
    push_cast
    have : (0 : ℝ) ≤ (n.choose (k + 1) : ℝ) := Nat.cast_nonneg _
    linarith

end R0006

theorem R0006.proved : R0006.Claim := by
  intro W T P k
  have hc : ∀ (p : ℕ → Prop) [DecidablePred p],
      ((W.filter p).card : ℝ) = ∑ n ∈ W, if p n then (1 : ℝ) else 0 := by
    intro p _
    rw [Finset.sum_boole]
  simp only [hc]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := T.powerset.filter (fun Q => Q.card ≤ k)),
    Finset.sum_comm (s := T.powersetCard (k + 1)), ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro n _
  have e1 : (if ∀ t ∈ T, ¬ P n t then (1 : ℝ) else 0) =
      if T.filter (P n) = ∅ then 1 else 0 := by
    simp only [Finset.filter_eq_empty_iff]
  have e2 : ∑ Q ∈ T.powerset.filter (fun Q => Q.card ≤ k),
      (-1 : ℝ) ^ Q.card * (if ∀ t ∈ Q, P n t then (1 : ℝ) else 0) =
      ∑ Q ∈ (T.filter (P n)).powerset.filter (fun Q => Q.card ≤ k), (-1 : ℝ) ^ Q.card := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext Q
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun x hx => Finset.mem_filter.2 ⟨h1 hx, h3 x hx⟩, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun x hx => (Finset.mem_filter.1 (h1 hx)).1, h2⟩,
        fun x hx => (Finset.mem_filter.1 (h1 hx)).2⟩
  have e3 : ∑ Q ∈ T.powersetCard (k + 1), (if ∀ t ∈ Q, P n t then (1 : ℝ) else 0) =
      ((T.filter (P n)).card.choose (k + 1) : ℝ) := by
    rw [Finset.sum_boole]
    norm_cast
    rw [← Finset.card_powersetCard]
    congr 1
    ext Q
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun x hx => Finset.mem_filter.2 ⟨h1 hx, h3 x hx⟩, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun x hx => (Finset.mem_filter.1 (h1 hx)).1, h2⟩,
        fun x hx => (Finset.mem_filter.1 (h1 hx)).2⟩
  rw [e1, e2, e3]
  exact R0006.per_set _ k

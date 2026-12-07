module

public import Dev.Stmts

@[expose] public section

namespace R0009

/-- number of positive pairs and triples with product at most T -/
def Claim : Prop := E148.CountS

end R0009

namespace R0009

lemma pairs (T τ : ℕ) (h : E148.DivLe T τ) (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 ≤ T) : S.card ≤ T * τ := by
  classical
  have hsub : S ⊆ (Finset.Icc 1 T).biUnion
      (fun N => N.divisors.image (fun a => (a, N / a))) := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hS p hp
    rw [Finset.mem_biUnion]
    refine ⟨p.1 * p.2, Finset.mem_Icc.2 ⟨Nat.mul_pos h1 h2, h3⟩, ?_⟩
    rw [Finset.mem_image]
    refine ⟨p.1, Nat.mem_divisors.2 ⟨dvd_mul_right _ _, (Nat.mul_pos h1 h2).ne'⟩, ?_⟩
    simp [Nat.mul_div_cancel_left _ h1]
  calc S.card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ N ∈ Finset.Icc 1 T, (N.divisors.image (fun a => (a, N / a))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ N ∈ Finset.Icc 1 T, τ := by
        apply Finset.sum_le_sum
        intro N hN
        obtain ⟨hN1, hN2⟩ := Finset.mem_Icc.1 hN
        exact Finset.card_image_le.trans (h N hN1 hN2)
    _ = T * τ := by simp

lemma triples (T τ : ℕ) (h : E148.DivLe T τ) (S : Finset (ℕ × ℕ × ℕ))
    (hS : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 * p.2.1 * p.2.2 ≤ T) :
    S.card ≤ T * τ ^ 2 := by
  classical
  have hsub : S ⊆ (Finset.Icc 1 T).biUnion
      (fun N => (N.divisors ×ˢ N.divisors).image
        (fun q => (q.1, q.2, N / (q.1 * q.2)))) := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hS p hp
    have hpos : 0 < p.1 * p.2.1 * p.2.2 := Nat.mul_pos (Nat.mul_pos h1 h2) h3
    rw [Finset.mem_biUnion]
    refine ⟨p.1 * p.2.1 * p.2.2, Finset.mem_Icc.2 ⟨hpos, h4⟩, ?_⟩
    rw [Finset.mem_image]
    refine ⟨(p.1, p.2.1), Finset.mem_product.2
      ⟨Nat.mem_divisors.2 ⟨⟨p.2.1 * p.2.2, by ring⟩, hpos.ne'⟩,
       Nat.mem_divisors.2 ⟨⟨p.1 * p.2.2, by ring⟩, hpos.ne'⟩⟩, ?_⟩
    simp [Nat.mul_div_cancel_left _ (Nat.mul_pos h1 h2)]
  calc S.card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ N ∈ Finset.Icc 1 T, ((N.divisors ×ˢ N.divisors).image
        (fun q => (q.1, q.2, N / (q.1 * q.2)))).card := Finset.card_biUnion_le
    _ ≤ ∑ N ∈ Finset.Icc 1 T, τ ^ 2 := by
        apply Finset.sum_le_sum
        intro N hN
        obtain ⟨hN1, hN2⟩ := Finset.mem_Icc.1 hN
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, sq]
        exact Nat.mul_le_mul (h N hN1 hN2) (h N hN1 hN2)
    _ = T * τ ^ 2 := by simp

end R0009

theorem R0009.proved : R0009.Claim := fun T τ h =>
  ⟨R0009.pairs T τ h, R0009.triples T τ h⟩

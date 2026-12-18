module

public import HybridJacobsthal.Defs

@[expose] public section

open Classical

namespace R0004

/-- Counting in arithmetic progressions: an AP of `J` terms with step coprime to `q` meets each
class mod `q` in `J/q ± 1` points. -/
def Claim : Prop :=
  (∀ h d J : ℕ, 1 ≤ d → (HJ.ap h d J).card = J) ∧
  (∀ h d J q : ℕ, 1 ≤ d → 1 ≤ q → Nat.Coprime d q →
    (∀ r : ℕ, (((HJ.ap h d J).filter fun n => n % q = r).card : ℝ) ≤ (J : ℝ) / q + 1) ∧
    (∀ r : ℕ, r < q → (J : ℝ) / q - 1 ≤ (((HJ.ap h d J).filter fun n => n % q = r).card : ℝ)))

end R0004

namespace R0004

lemma ap_inj (h d : ℕ) (hd : 1 ≤ d) : Function.Injective (fun j : ℕ => h + d * j) := by
  intro a b hab
  simp only at hab
  have h1 : d * a = d * b := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) h1

lemma ap_card (h d J : ℕ) (hd : 1 ≤ d) : (HJ.ap h d J).card = J := by
  unfold HJ.ap
  rw [Finset.card_image_of_injective _ (ap_inj h d hd), Finset.card_range]

lemma cancel_mod (h d q a b : ℕ) (hc : Nat.Coprime d q)
    (hab : (h + d * a) % q = (h + d * b) % q) : a % q = b % q := by
  have h1 : h + d * a ≡ h + d * b [MOD q] := hab
  have h2 : d * a ≡ d * b [MOD q] := Nat.ModEq.add_left_cancel' h h1
  exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hc) h2

lemma filter_card (h d J q r : ℕ) (hd : 1 ≤ d) :
    ((HJ.ap h d J).filter fun n => n % q = r).card
      = ((Finset.range J).filter fun j => (h + d * j) % q = r).card := by
  unfold HJ.ap
  rw [Finset.filter_image, Finset.card_image_of_injective _ (ap_inj h d hd)]

lemma upper_nat (h d J q r : ℕ) (hq : 1 ≤ q) (hc : Nat.Coprime d q) :
    ((Finset.range J).filter fun j => (h + d * j) % q = r).card ≤ J / q + 1 := by
  have := Finset.card_le_card_of_injOn (fun j => j / q)
    (s := (Finset.range J).filter fun j => (h + d * j) % q = r)
    (t := Finset.range (J / q + 1)) ?_ ?_
  · simpa using this
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hj
    simp only [Finset.coe_range, Set.mem_Iio]
    have : j / q ≤ J / q := Nat.div_le_div_right hj.1.le
    omega
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha hb
    simp only at hab
    have hm : a % q = b % q := cancel_mod h d q a b hc (by rw [ha.2, hb.2])
    rw [← Nat.div_add_mod a q, ← Nat.div_add_mod b q, hab, hm]

lemma exists_c (h d q r : ℕ) (hq : 1 ≤ q) (hc : Nat.Coprime d q) (hr : r < q) :
    ∃ c, c < q ∧ (h + d * c) % q = r := by
  have hinj : Set.InjOn (fun j => (h + d * j) % q) (Finset.range q : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have := cancel_mod h d q a b hc hab
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range q) (t := Finset.range q)
    (fun j _ => (h + d * j) % q)
    (fun j _ => by simp only [Finset.mem_range]; exact Nat.mod_lt _ (by omega))
    (fun a b ha hb hab => hinj (by simpa using ha) (by simpa using hb) hab) le_rfl
  obtain ⟨c, hc', hcr⟩ := hsurj r (by simpa using hr)
  exact ⟨c, by simpa using hc', hcr.symm⟩

lemma lower_nat (h d J q r : ℕ) (hq : 1 ≤ q) (hc : Nat.Coprime d q) (hr : r < q) :
    J / q ≤ ((Finset.range J).filter fun j => (h + d * j) % q = r).card := by
  obtain ⟨c, hcq, hcr⟩ := exists_c h d q r hq hc hr
  have := Finset.card_le_card_of_injOn (fun k => c + q * k)
    (s := Finset.range (J / q))
    (t := (Finset.range J).filter fun j => (h + d * j) % q = r) ?_ ?_
  · simpa using this
  · intro k hk
    simp only [Finset.coe_range, Set.mem_Iio] at hk
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    refine ⟨?_, ?_⟩
    · have h1 : q * (k + 1) ≤ q * (J / q) := Nat.mul_le_mul_left q hk
      have h2 : q * (J / q) ≤ J := Nat.mul_div_le J q
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · rw [← hcr]
      have : h + d * (c + q * k) = (h + d * c) + q * (d * k) := by ring
      rw [this, Nat.add_mul_mod_self_left]
  · intro a _ b _ hab
    simp only at hab
    have : q * a = q * b := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this

theorem proved : Claim := by
  refine ⟨fun h d J hd => ap_card h d J hd, ?_⟩
  intro h d J q hd hq hc
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hfl : ((J / q : ℕ) : ℝ) ≤ (J : ℝ) / q := Nat.cast_div_le
  have hfl2 : (J : ℝ) / q - 1 ≤ ((J / q : ℕ) : ℝ) := by
    have h1 : J < q * (J / q + 1) := by
      have := Nat.lt_mul_div_succ J (show 0 < q by omega)
      exact this
    have h2 : (J : ℝ) < q * ((J / q : ℕ) + 1 : ℝ) := by exact_mod_cast h1
    rw [div_sub_one hqpos.ne', div_le_iff₀ hqpos]
    nlinarith
  refine ⟨fun r => ?_, fun r hr => ?_⟩
  · rw [filter_card h d J q r hd]
    have := upper_nat h d J q r hq hc
    have h3 : ((((Finset.range J).filter fun j => (h + d * j) % q = r).card : ℕ) : ℝ)
        ≤ ((J / q + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h3
    linarith
  · rw [filter_card h d J q r hd]
    have := lower_nat h d J q r hq hc hr
    have h3 : ((J / q : ℕ) : ℝ)
        ≤ ((((Finset.range J).filter fun j => (h + d * j) % q = r).card : ℕ) : ℝ) := by
      exact_mod_cast this
    linarith

end R0004

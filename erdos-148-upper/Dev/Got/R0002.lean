module

public import Mathlib.NumberTheory.Divisors

@[expose] public section

namespace R0002

/-- Bilinear lemma: `A X Y = B X + C Y + D` has at most `d(AD+BC)` positive solutions,
since `(A X - C)(A Y - B) = A D + B C`. -/
def Claim : Prop :=
  ∀ A B C D : ℕ, 0 < A → 0 < A * D + B * C →
    ∀ s : Finset (ℕ × ℕ),
      (∀ p ∈ s, 0 < p.1 ∧ 0 < p.2 ∧ A * p.1 * p.2 = B * p.1 + C * p.2 + D) →
      s.card ≤ (A * D + B * C).divisors.card

end R0002

theorem R0002.key (A B C D x y : ℕ) (hN : 0 < A * D + B * C)
    (hx : 0 < x) (hy : 0 < y) (he : A * x * y = B * x + C * y + D) :
    C < A * x ∧ B < A * y ∧ (A * x - C) * (A * y - B) = A * D + B * C := by
  have heZ : (A:ℤ) * x * y = B * x + C * y + D := by exact_mod_cast he
  have hNZ : (0:ℤ) < A * D + B * C := by exact_mod_cast hN
  have prod : ((A:ℤ) * x - C) * (A * y - B) = A * D + B * C := by grind
  have hx' : (0:ℤ) < x := by omega
  have hy' : (0:ℤ) < y := by omega
  have hC0 : (0:ℤ) ≤ C := by omega
  have hD0 : (0:ℤ) ≤ D := by omega
  have h1 : C < A * x := by
    by_contra h
    have h' : (A:ℤ) * x ≤ C := by exact_mod_cast (Nat.le_of_not_lt h)
    have h2 : (A:ℤ) * y < B := by
      by_contra h2
      have := Int.mul_nonpos_of_nonpos_of_nonneg (a := (A:ℤ) * x - C) (b := (A:ℤ) * y - B)
        (by omega) (by omega)
      omega
    have h3 := Int.mul_lt_mul_of_pos_right h2 hx'
    have h4 := Int.mul_nonneg hC0 hy'.le
    grind
  have h1Z : (C:ℤ) < A * x := by exact_mod_cast h1
  have h2 : B < A * y := by
    by_contra h
    have h' : (A:ℤ) * y ≤ B := by exact_mod_cast (Nat.le_of_not_lt h)
    have := Int.mul_nonpos_of_nonpos_of_nonneg (a := (A:ℤ) * y - B) (b := (A:ℤ) * x - C)
      (by omega) (by omega)
    rw [Int.mul_comm] at this
    omega
  refine ⟨h1, h2, ?_⟩
  have hc : (((A * x - C) * (A * y - B) : ℕ) : ℤ) = ((A * D + B * C : ℕ) : ℤ) := by
    push_cast [h1.le, h2.le]
    exact prod
  exact_mod_cast hc

theorem R0002.proved : R0002.Claim := by
  intro A B C D hA hN s hs
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => A * p.1 - C)
  · intro p hp
    obtain ⟨hx, hy, he⟩ := hs p hp
    obtain ⟨_, _, heq⟩ := R0002.key A B C D p.1 p.2 hN hx hy he
    simp only [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨Dvd.intro _ heq, hN.ne'⟩
  · intro p hp q hq hpq
    simp only at hpq
    obtain ⟨hx, hy, he⟩ := hs p hp
    obtain ⟨hx2, hy2, he2⟩ := hs q hq
    obtain ⟨c1, b1, e1⟩ := R0002.key A B C D p.1 p.2 hN hx hy he
    obtain ⟨c2, b2, e2⟩ := R0002.key A B C D q.1 q.2 hN hx2 hy2 he2
    have hAx : A * p.1 = A * q.1 := by omega
    have hx12 : p.1 = q.1 := Nat.eq_of_mul_eq_mul_left hA hAx
    have e3 : (A * p.1 - C) * (A * p.2 - B) = (A * p.1 - C) * (A * q.2 - B) := by
      rw [e1, hpq, e2]
    have hpos : 0 < A * p.1 - C := by omega
    have e4 := Nat.eq_of_mul_eq_mul_left hpos e3
    have hAy : A * p.2 = A * q.2 := by omega
    have hy12 : p.2 = q.2 := Nat.eq_of_mul_eq_mul_left hA hAy
    exact Prod.ext hx12 hy12

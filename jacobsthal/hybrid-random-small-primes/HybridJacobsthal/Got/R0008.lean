module

public import HybridJacobsthal.Defs

@[expose] public section

open Classical

namespace R0008

/-- Elementary symmetric functions are bounded by the power sum: `e_j ≤ p_1^j / j!`. -/
def Claim : Prop :=
  ∀ (T : Finset ℕ) (x : ℕ → ℝ), (∀ t ∈ T, 0 ≤ x t) → ∀ j : ℕ,
    ∑ Q ∈ T.powersetCard j, ∏ t ∈ Q, x t ≤ (∑ t ∈ T, x t) ^ j / (j.factorial : ℝ)

end R0008

namespace R0008

lemma bern (S y : ℝ) (hS : 0 ≤ S) (hy : 0 ≤ y) (n : ℕ) :
    S ^ (n + 1) + (n + 1) * y * S ^ n ≤ (S + y) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ S ^ n := pow_nonneg hS n
    have h2 : 0 ≤ y * y * S ^ n := by positivity
    have h3 : 0 ≤ S + y := by linarith
    calc S ^ (n + 1 + 1) + ((n + 1 : ℕ) + 1 : ℝ) * y * S ^ (n + 1)
        ≤ (S + y) * (S ^ (n + 1) + (n + 1) * y * S ^ n) := by
          push_cast
          rw [pow_succ S (n + 1), pow_succ S n]
          nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) + 1) h2]
      _ ≤ (S + y) * (S + y) ^ (n + 1) := mul_le_mul_of_nonneg_left ih h3
      _ = (S + y) ^ (n + 1 + 1) := by ring

lemma split (T : Finset ℕ) (x : ℕ → ℝ) (t : ℕ) (ht : t ∉ T) (j : ℕ) :
    ∑ Q ∈ (insert t T).powersetCard (j + 1), ∏ s ∈ Q, x s =
      ∑ Q ∈ T.powersetCard (j + 1), ∏ s ∈ Q, x s +
        x t * ∑ Q ∈ T.powersetCard j, ∏ s ∈ Q, x s := by
  rw [Finset.powersetCard_succ_insert ht, Finset.sum_union, Finset.sum_image,
    Finset.mul_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro R hR
    rw [Finset.mem_powersetCard] at hR
    have : t ∉ R := fun h => ht (hR.1 h)
    rw [Finset.prod_insert this]
  · intro R1 hR1 R2 hR2 heq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hR1 hR2
    have a1 : t ∉ R1 := fun h => ht (hR1.1 h)
    have a2 : t ∉ R2 := fun h => ht (hR2.1 h)
    rw [← Finset.erase_insert a1, ← Finset.erase_insert a2]
    exact congrArg (fun A => Finset.erase A t) heq
  · rw [Finset.disjoint_left]
    intro Q hQ hQ'
    rw [Finset.mem_image] at hQ'
    obtain ⟨R, _, rfl⟩ := hQ'
    rw [Finset.mem_powersetCard] at hQ
    exact ht (hQ.1 (Finset.mem_insert_self t R))

theorem main (x : ℕ → ℝ) (T : Finset ℕ) : (∀ t ∈ T, 0 ≤ x t) → ∀ j : ℕ,
    ∑ Q ∈ T.powersetCard j, ∏ t ∈ Q, x t ≤ (∑ t ∈ T, x t) ^ j / (j.factorial : ℝ) := by
  induction T using Finset.induction_on with
  | empty =>
    intro _ j
    cases j with
    | zero => simp
    | succ j =>
      rw [Finset.powersetCard_eq_empty.mpr (by simp)]
      simp
  | insert t T ht ih =>
    intro hx j
    have hxT : ∀ s ∈ T, 0 ≤ x s := fun s hs => hx s (Finset.mem_insert_of_mem hs)
    have hxt : 0 ≤ x t := hx t (Finset.mem_insert_self t T)
    have ih' := ih hxT
    have hS : 0 ≤ ∑ s ∈ T, x s := Finset.sum_nonneg hxT
    cases j with
    | zero => simp
    | succ j =>
      rw [split T x t ht j, Finset.sum_insert ht]
      set S := ∑ s ∈ T, x s
      have e1 := ih' (j + 1)
      have e2 := ih' j
      have hb := bern S (x t) hS hxt j
      have hf : (0:ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
      have hfs : ((j + 1).factorial : ℝ) = (j + 1) * (j.factorial : ℝ) := by
        push_cast [Nat.factorial_succ]; ring
      rw [hfs] at e1 ⊢
      have hj : (0:ℝ) < (j:ℝ) + 1 := by positivity
      calc ∑ Q ∈ T.powersetCard (j + 1), ∏ s ∈ Q, x s + x t * ∑ Q ∈ T.powersetCard j, ∏ s ∈ Q, x s
          ≤ S ^ (j + 1) / ((j + 1) * (j.factorial : ℝ)) + x t * (S ^ j / (j.factorial : ℝ)) := by
            gcongr
        _ = (S ^ (j + 1) + (j + 1) * x t * S ^ j) / ((j + 1) * (j.factorial : ℝ)) := by
            field_simp
        _ ≤ (x t + S) ^ (j + 1) / ((j + 1) * (j.factorial : ℝ)) := by
            gcongr
            rw [add_comm (x t) S]
            exact hb

end R0008

theorem R0008.proved : R0008.Claim := fun T x hx j => R0008.main x T hx j

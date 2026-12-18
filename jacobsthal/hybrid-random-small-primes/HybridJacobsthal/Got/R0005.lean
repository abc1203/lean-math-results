module

public import HybridJacobsthal.Defs
public import HybridJacobsthal.R0004

@[expose] public section

open Classical

namespace R0005

/-- CRT: the points of an AP (step coprime to all `t ∈ T`) lying in the prescribed class mod every
`t ∈ T` number `J / ∏ T ± 1`. -/
def Claim : Prop :=
  R0004.Claim →
  ∀ (T : Finset ℕ), (∀ t ∈ T, t.Prime) → ∀ a : ℕ → ℕ, (∀ t ∈ T, a t < t) →
  ∀ h d J : ℕ, 1 ≤ d → (∀ t ∈ T, Nat.Coprime d t) →
    |(((HJ.ap h d J).filter fun n => ∀ t ∈ T, n % t = a t).card : ℝ) - (J : ℝ) / ∏ t ∈ T, (t : ℝ)| ≤ 1

end R0005

namespace R0005

theorem coprime_prod (x : ℕ) (T : Finset ℕ) (h : ∀ t ∈ T, Nat.Coprime x t) :
    Nat.Coprime x (∏ t ∈ T, t) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    rw [Finset.prod_insert hpS]
    exact Nat.Coprime.mul_right (h p (Finset.mem_insert_self p S))
      (ih fun t ht => h t (Finset.mem_insert_of_mem ht))

theorem crt_class (T : Finset ℕ) (hT : ∀ t ∈ T, t.Prime) (a : ℕ → ℕ) (ha : ∀ t ∈ T, a t < t) :
    ∃ r < ∏ t ∈ T, t, ∀ n : ℕ, (∀ t ∈ T, n % t = a t) ↔ n % (∏ t ∈ T, t) = r := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp, fun n => by simp [Nat.mod_one]⟩
  | @insert p S hpS ih =>
    have hp : p.Prime := hT p (Finset.mem_insert_self p S)
    have hS : ∀ t ∈ S, t.Prime := fun t ht => hT t (Finset.mem_insert_of_mem ht)
    have haS : ∀ t ∈ S, a t < t := fun t ht => ha t (Finset.mem_insert_of_mem ht)
    have hap : a p < p := ha p (Finset.mem_insert_self p S)
    obtain ⟨r, hr, hrn⟩ := ih hS haS
    have hqpos : 0 < ∏ t ∈ S, t := Finset.prod_pos fun t ht => (hS t ht).pos
    have hco : Nat.Coprime p (∏ t ∈ S, t) := by
      apply coprime_prod
      intro t ht
      exact (Nat.coprime_primes hp (hS t ht)).2 (fun e => hpS (e ▸ ht))
    let c := Nat.chineseRemainder hco (a p) r
    have hc_lt : (c : ℕ) < p * ∏ t ∈ S, t :=
      Nat.chineseRemainder_lt_mul hco (a p) r hp.ne_zero hqpos.ne'
    refine ⟨c, ?_, ?_⟩
    · rw [Finset.prod_insert hpS]; exact hc_lt
    · intro n
      rw [Finset.prod_insert hpS]
      have key : (n % p = a p ∧ n % (∏ t ∈ S, t) = r) ↔ n % (p * ∏ t ∈ S, t) = c := by
        have e1 : n % p = a p ↔ n ≡ (c : ℕ) [MOD p] := by
          constructor
          · intro h1
            have : n ≡ a p [MOD p] := by
              unfold Nat.ModEq; rw [h1, Nat.mod_eq_of_lt hap]
            exact this.trans c.2.1.symm
          · intro h1
            have := h1.trans c.2.1
            unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hap]
        have e2 : n % (∏ t ∈ S, t) = r ↔ n ≡ (c : ℕ) [MOD (∏ t ∈ S, t)] := by
          constructor
          · intro h1
            have : n ≡ r [MOD (∏ t ∈ S, t)] := by
              unfold Nat.ModEq; rw [h1, Nat.mod_eq_of_lt hr]
            exact this.trans c.2.2.symm
          · intro h1
            have := h1.trans c.2.2
            unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hr]
        rw [e1, e2, Nat.modEq_and_modEq_iff_modEq_mul hco]
        unfold Nat.ModEq
        rw [Nat.mod_eq_of_lt hc_lt]
      rw [← key, ← hrn n]
      constructor
      · intro h1
        exact ⟨h1 p (Finset.mem_insert_self p S), fun t ht => h1 t (Finset.mem_insert_of_mem ht)⟩
      · rintro ⟨h1, h2⟩ t ht
        rcases Finset.mem_insert.1 ht with rfl | ht'
        · exact h1
        · exact h2 t ht'

end R0005

theorem R0005.proved : R0005.Claim := by
  intro h4 T hT a ha h d J hd hdT
  obtain ⟨r, hr, hrn⟩ := R0005.crt_class T hT a ha
  have hqpos : 0 < ∏ t ∈ T, t := Finset.prod_pos fun t ht => (hT t ht).pos
  have hco : Nat.Coprime d (∏ t ∈ T, t) := R0005.coprime_prod d T hdT
  have hfil : ((HJ.ap h d J).filter fun n => ∀ t ∈ T, n % t = a t)
      = (HJ.ap h d J).filter fun n => n % (∏ t ∈ T, t) = r :=
    Finset.filter_congr fun n _ => hrn n
  rw [hfil]
  have hcast : (∏ t ∈ T, (t : ℝ)) = ((∏ t ∈ T, t : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast]
  obtain ⟨hup, hlo⟩ := h4.2 h d J (∏ t ∈ T, t) hd hqpos hco
  have u := hup r
  have l := hlo r hr
  rw [abs_le]
  constructor <;> linarith

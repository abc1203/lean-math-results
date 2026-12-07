module

public import Erdos148.Stmts

@[expose] public section

open Erdos148

/-! Lemma G. (The prior-multi file referenced in WHY.md is not present in the workspace,
so this is a direct proof.)  Idea: with `k = ε a b / c`, `k ∣ ε β γ` and
`(α a - β)(α b - γ) = β γ + α k`. -/

namespace PG

theorem key (α β γ ε a b c : ℕ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hε : 0 < ε)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : Nat.Coprime a b)
    (h : α * a * b * c = β * b * c + γ * a * c + ε * a * b) :
    ∃ k, c * k = ε * a * b ∧ k ∣ ε * β * γ ∧ β < α * a ∧ γ < α * b ∧
      (α * a - β) * (α * b - γ) = β * γ + α * k := by
  have hcd : c ∣ ε * a * b := by
    have : c ∣ β * b * c + γ * a * c + ε * a * b := by
      rw [← h]; exact ⟨α * a * b, by ring⟩
    have h1 : c ∣ β * b * c + γ * a * c := ⟨β * b + γ * a, by ring⟩
    exact (Nat.dvd_add_right h1).mp this
  obtain ⟨k, hk⟩ := hcd
  have hk' : c * k = ε * a * b := hk.symm
  have e1 : α * a * b = β * b + γ * a + k := by
    apply Nat.eq_of_mul_eq_mul_left hc
    calc c * (α * a * b) = α * a * b * c := by ring
      _ = β * b * c + γ * a * c + c * k := by rw [h, hk']
      _ = c * (β * b + γ * a + k) := by ring
  have h1 : β < α * a := by
    by_contra hh
    push_neg at hh
    have : α * a * b ≤ β * b := Nat.mul_le_mul_right b hh
    nlinarith [Nat.mul_pos hγ ha]
  have h2 : γ < α * b := by
    by_contra hh
    push_neg at hh
    have : α * b * a ≤ γ * a := Nat.mul_le_mul_right a hh
    nlinarith [Nat.mul_pos hβ hb]
  refine ⟨k, hk', ?_, h1, h2, ?_⟩
  · -- divisibility
    have hpos : 0 < ε * a * b := Nat.mul_pos (Nat.mul_pos hε ha) hb
    have hadv : a ∣ β * c := by
      have : a ∣ β * b * c + (γ * a * c + ε * a * b) := by
        have : β * b * c + (γ * a * c + ε * a * b) = a * (α * b * c) := by
          rw [← add_assoc, ← h]; ring
        rw [this]; exact Dvd.intro _ rfl
      have h3 : a ∣ γ * a * c + ε * a * b := ⟨γ * c + ε * b, by ring⟩
      have h4 : a ∣ β * b * c := (Nat.dvd_add_left h3).mp this
      have : a ∣ b * (β * c) := by
        have : β * b * c = b * (β * c) := by ring
        rwa [this] at h4
      exact hab.dvd_of_dvd_mul_left this
    have hbdv : b ∣ γ * c := by
      have : b ∣ γ * a * c + (β * b * c + ε * a * b) := by
        have : γ * a * c + (β * b * c + ε * a * b) = b * (α * a * c) := by
          have : γ * a * c + (β * b * c + ε * a * b) = α * a * b * c := by rw [h]; ring
          rw [this]; ring
        rw [this]; exact Dvd.intro _ rfl
      have h3 : b ∣ β * b * c + ε * a * b := ⟨β * c + ε * a, by ring⟩
      have h4 : b ∣ γ * a * c := (Nat.dvd_add_left h3).mp this
      have : b ∣ a * (γ * c) := by
        have : γ * a * c = a * (γ * c) := by ring
        rwa [this] at h4
      exact hab.symm.dvd_of_dvd_mul_left this
    have ha2 : a ∣ β * γ * c := by
      have : β * γ * c = γ * (β * c) := by ring
      rw [this]; exact Dvd.dvd.mul_left hadv γ
    have hb2 : b ∣ β * γ * c := by
      have : β * γ * c = β * (γ * c) := by ring
      rw [this]; exact Dvd.dvd.mul_left hbdv β
    obtain ⟨j, hj⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hab ha2 hb2
    refine ⟨j, ?_⟩
    have hab0 : 0 < a * b := Nat.mul_pos ha hb
    apply Nat.eq_of_mul_eq_mul_left hab0
    calc a * b * (ε * β * γ) = (ε * a * b) * (β * γ) := by ring
      _ = (c * k) * (β * γ) := by rw [hk']
      _ = k * (β * γ * c) := by ring
      _ = k * (a * b * j) := by rw [hj]
      _ = a * b * (k * j) := by ring
  · obtain ⟨x, hx⟩ : ∃ x, α * a = x + β := ⟨α * a - β, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y, α * b = y + γ := ⟨α * b - γ, by omega⟩
    have hx' : α * a - β = x := by omega
    have hy' : α * b - γ = y := by omega
    rw [hx', hy']
    have : α * (α * a * b) = (α * a) * (α * b) := by ring
    rw [e1, hx, hy] at this
    nlinarith [this]

theorem proved : E148.LemmaGS := by
  intro α β γ ε τ hα hβ hγ hε hτ S hS
  have hτ1 : 1 ≤ τ := by
    have := hτ 1 one_pos (by
      have : 1 ≤ (α + 1) * ε ^ 2 * β ^ 4 * γ ^ 4 := by
        have : 0 < (α + 1) * ε ^ 2 * β ^ 4 * γ ^ 4 := by positivity
        omega
      exact this)
    simpa using this
  set Bd := (α + 1) * ε ^ 2 * β ^ 4 * γ ^ 4 with hBd
  have hbig : ε * β * γ * ((α + 1) * ε * β ^ 3 * γ ^ 3) = Bd := by rw [hBd]; ring
  have hfac : 0 < (α + 1) * ε * β ^ 3 * γ ^ 3 := by positivity
  have hle : ∀ N, N ≤ ε * β * γ * ((α + 1)) → N ≤ Bd := by
    intro N hN
    rw [← hbig]
    refine hN.trans ?_
    have : 1 ≤ ε * β ^ 3 * γ ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc ε * β * γ * (α + 1) = ε * β * γ * ((α + 1) * 1) := by ring
      _ ≤ ε * β * γ * ((α + 1) * (ε * β ^ 3 * γ ^ 3)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
      _ = _ := by ring
  have hεβγ : 0 < ε * β * γ := by positivity
  let kf : ℕ × ℕ × ℕ → ℕ := fun p => ε * p.1 * p.2.1 / p.2.2
  have hkey : ∀ p ∈ S, p.2.2 * kf p = ε * p.1 * p.2.1 ∧ kf p ∣ ε * β * γ ∧
      β < α * p.1 ∧ γ < α * p.2.1 ∧
      (α * p.1 - β) * (α * p.2.1 - γ) = β * γ + α * kf p := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := hS p hp
    obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ :=
      key α β γ ε p.1 p.2.1 p.2.2 hα hβ hγ hε h1 h2 h3 h4 (by linarith)
    have : kf p = k := by
      show ε * p.1 * p.2.1 / p.2.2 = k
      rw [← hk1]; exact Nat.mul_div_cancel_left k h3
    rw [this]; exact ⟨hk1, hk2, hk3, hk4, hk5⟩
  have himg : S.image kf ⊆ (ε * β * γ).divisors := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    exact Nat.mem_divisors.mpr ⟨(hkey p hp).2.1, hεβγ.ne'⟩
  have hdiv1 : (ε * β * γ).divisors.card ≤ τ :=
    hτ _ hεβγ (hle _ (Nat.le_mul_of_pos_right _ (by omega)))
  have hfib : ∀ k ∈ S.image kf, (S.filter fun x => kf x = k).card ≤ τ := by
    intro k hk
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hk
    have hkle : kf p0 ≤ ε * β * γ := Nat.le_of_dvd hεβγ (hkey p0 hp0).2.1
    have hMpos : 0 < β * γ + α * kf p0 := by
      have := Nat.mul_pos hβ hγ; omega
    have hMle : β * γ + α * kf p0 ≤ Bd := by
      apply hle
      have h1 : β * γ ≤ ε * β * γ := by
        have : β * γ * 1 ≤ β * γ * ε := Nat.mul_le_mul_left _ hε
        calc β * γ = β * γ * 1 := by ring
          _ ≤ β * γ * ε := this
          _ = ε * β * γ := by ring
      have h2 : α * kf p0 ≤ α * (ε * β * γ) := Nat.mul_le_mul_left _ hkle
      calc β * γ + α * kf p0 ≤ ε * β * γ + α * (ε * β * γ) := Nat.add_le_add h1 h2
        _ = ε * β * γ * (α + 1) := by ring
    have hdiv2 : (β * γ + α * kf p0).divisors.card ≤ τ := hτ _ hMpos hMle
    refine le_trans ?_ hdiv2
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ × ℕ => α * p.1 - β)
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      obtain ⟨_, _, _, _, h5⟩ := hkey p hp'.1
      rw [hp'.2] at h5
      simp only [Finset.mem_coe, Nat.mem_divisors]
      exact ⟨⟨α * p.2.1 - γ, h5.symm⟩, hMpos.ne'⟩
    · intro p hp q hq hpq
      have hp' := Finset.mem_filter.mp hp
      have hq' := Finset.mem_filter.mp hq
      obtain ⟨c1, d1, e1, f1, g1⟩ := hkey p hp'.1
      obtain ⟨c2, d2, e2, f2, g2⟩ := hkey q hq'.1
      have hpq' : α * p.1 - β = α * q.1 - β := hpq
      have hkk : kf q = kf p := by rw [hq'.2, hp'.2]
      rw [hkk] at g2 c2
      have hdpos : 0 < α * p.1 - β := by omega
      have h1eq : p.1 = q.1 := by
        have : α * p.1 = α * q.1 := by omega
        exact Nat.eq_of_mul_eq_mul_left hα this
      have h2eq : p.2.1 = q.2.1 := by
        have : α * p.2.1 - γ = α * q.2.1 - γ := by
          apply Nat.eq_of_mul_eq_mul_left hdpos
          rw [g1, hpq', g2]
        have : α * p.2.1 = α * q.2.1 := by omega
        exact Nat.eq_of_mul_eq_mul_left hα this
      have hp3 := (hS p hp'.1).2.2.1
      have hq3 := (hS q hq'.1).2.2.1
      have hk0 : 0 < kf p := by
        rcases Nat.eq_zero_or_pos (kf p) with h0 | h0
        · rw [h0] at c1
          have := (hS p hp'.1)
          have : 0 < ε * p.1 * p.2.1 := Nat.mul_pos (Nat.mul_pos hε this.1) this.2.1
          omega
        · exact h0
      have h3eq : p.2.2 = q.2.2 := by
        apply Nat.eq_of_mul_eq_mul_right hk0
        have c2' : q.2.2 * kf p = ε * p.1 * p.2.1 := by rw [c2, h1eq, h2eq]
        rw [c1, c2']
      exact Prod.ext h1eq (Prod.ext h2eq h3eq)
  have hcard := Finset.card_le_mul_card_image (f := kf) S τ hfib
  calc S.card ≤ τ * (S.image kf).card := hcard
    _ ≤ τ * τ := Nat.mul_le_mul_left _ ((Finset.card_le_card himg).trans hdiv1)
    _ ≤ τ ^ 4 := by
      calc τ * τ = τ ^ 2 := by ring
        _ ≤ τ ^ 4 := Nat.pow_le_pow_right hτ1 (by norm_num)

end PG

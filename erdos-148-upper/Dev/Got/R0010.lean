module

public import Dev.Stmts

@[expose] public section

namespace R0010

/-- four-term bound (natural form) from the fiber bounds, the certificate and the tuple count -/
def Claim : Prop :=
  E148.FiberAS → E148.FiberBS → E148.FiberCS → E148.CertS → E148.CountS → E148.R4NatS

end R0010

theorem R0010.proved : R0010.Claim := by
  intro hA hB hC hCert hCount m n τ T hm hn hτ h1 h2 hT S hS
  have hDT : E148.DivLe T τ := fun N hN hNT => hτ N hN (le_trans hNT hT)
  have hτ1 : 1 ≤ τ := by
    have := hτ 1 one_pos (Nat.one_le_pow _ _ (by omega))
    simpa using this
  have hCx := fun x (hx : x ∈ S) => hCert m n T hm hn h1 h2 x (hS x hx)
  obtain ⟨hcount2, hcount3⟩ := hCount T τ hDT
  set SA := S.filter (fun x => E148.PA x ≤ T) with hSAdef
  set SB := S.filter (fun x => E148.PB m n x ≤ T) with hSBdef
  set SC := S.filter (fun x => E148.PC m n x ≤ T) with hSCdef
  have hU : S ⊆ SA ∪ SB ∪ SC := by
    intro x hx
    rcases (hCx x hx).2 with h | h | h <;> simp [SA, SB, SC, hx, h]
  have hcard : S.card ≤ SA.card + SB.card + SC.card := by
    have a := Finset.card_le_card hU
    have b := Finset.card_union_le (SA ∪ SB) SC
    have c := Finset.card_union_le SA SB
    omega
  have hSA : SA.card ≤ τ ^ 4 * (T * τ ^ 2) := by
    refine (Finset.card_le_mul_card_image (f := E148.keyA) SA (τ ^ 4) ?_).trans ?_
    · intro k _
      apply hA m n τ hm hn hτ k
      intro x hx
      simp only [Finset.mem_filter, SA] at hx
      exact ⟨hS x hx.1.1, hx.2⟩
    · apply Nat.mul_le_mul_left
      apply hcount3
      intro p hp
      simp only [Finset.mem_image] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      simp only [Finset.mem_filter, SA] at hx
      obtain ⟨⟨_, _, hd, he, _⟩, _⟩ := hCx x hx.1
      have hq := hS x hx.1
      simp only [E148.Quad, Set.mem_setOf_eq] at hq
      have hd2 : E148.dd x ∣ x.2.1 := Nat.gcd_dvd_left _ _
      have hd3 : E148.dd x ∣ x.2.2.1 := Nat.gcd_dvd_right _ _
      refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd2) hd,
        Nat.div_pos (Nat.le_of_dvd (by omega) hd3) hd, he, ?_⟩
      exact hx.2
  have hSB : SB.card ≤ τ ^ 5 * (T * τ) := by
    refine (Finset.card_le_mul_card_image
      (f := fun x => (E148.w1 m n x, E148.dd x / E148.ee x)) SB (τ ^ 5) ?_).trans ?_
    · intro k _
      apply hB m n τ hm hn hτ (k.1 + n / m, k.2)
      intro x hx
      simp only [Finset.mem_filter, SB] at hx
      obtain ⟨⟨hxS, _⟩, hk⟩ := hx
      obtain ⟨⟨hw1, _⟩, _⟩ := hCx x hxS
      refine ⟨hS x hxS, ?_⟩
      subst hk
      refine Prod.ext ?_ rfl
      simp only [E148.keyB, E148.w1] at hw1 ⊢
      omega
    · apply Nat.mul_le_mul_left
      apply hcount2
      intro p hp
      simp only [Finset.mem_image] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      simp only [Finset.mem_filter, SB] at hx
      obtain ⟨⟨hw1, _, hd, he, hed⟩, _⟩ := hCx x hx.1
      exact ⟨hw1, Nat.div_pos (Nat.le_of_dvd hd hed) he, hx.2⟩
  have hSC : SC.card ≤ τ * (T * τ) := by
    refine (Finset.card_le_mul_card_image
      (f := fun x => (E148.w1 m n x, E148.w2 m n x)) SC τ ?_).trans ?_
    · intro k _
      apply hC m n τ hm hn hτ (k.1 + n / m,
        k.2 + n * (k.1 + n / m) / (m * (k.1 + n / m) - n))
      intro x hx
      simp only [Finset.mem_filter, SC] at hx
      obtain ⟨⟨hxS, _⟩, hk⟩ := hx
      obtain ⟨⟨hw1, hw2, _⟩, _⟩ := hCx x hxS
      refine ⟨hS x hxS, ?_⟩
      subst hk
      have e1 : E148.w1 m n x + n / m = x.1 := by
        simp only [E148.w1] at hw1 ⊢
        omega
      simp only [e1]
      refine Prod.ext rfl ?_
      simp only [E148.keyC, E148.w2] at hw2 ⊢
      generalize n * x.1 / (m * x.1 - n) = q at *
      omega
    · apply Nat.mul_le_mul_left
      apply hcount2
      intro p hp
      simp only [Finset.mem_image] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      simp only [Finset.mem_filter, SC] at hx
      obtain ⟨⟨hw1, hw2, _⟩, _⟩ := hCx x hx.1
      exact ⟨hw1, hw2, hx.2⟩
  have hp : τ ^ 2 ≤ τ ^ 6 := Nat.pow_le_pow_right hτ1 (by norm_num)
  have e3 : τ * (T * τ) ≤ τ ^ 6 * T := by
    calc τ * (T * τ) = τ ^ 2 * T := by ring
      _ ≤ τ ^ 6 * T := Nat.mul_le_mul_right _ hp
  have e1 : τ ^ 4 * (T * τ ^ 2) = τ ^ 6 * T := by ring
  have e2 : τ ^ 5 * (T * τ) = τ ^ 6 * T := by ring
  have e4 : 3 * τ ^ 6 * T = τ ^ 6 * T + τ ^ 6 * T + τ ^ 6 * T := by ring
  rw [e4]
  omega

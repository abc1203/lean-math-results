module

public import Erdos148.Stmts2

@[expose] public section

open Erdos148

/-! Four-term bound, natural number form, with the three keys B, C, D. -/

namespace PR4N2
open E148

lemma x1_eq (m n : ℕ) (x : ℕ × ℕ × ℕ × ℕ) (hW : 0 < W1 m n x) :
    x.1 = hh n x * (W1 m n x + n / (m * hh n x)) := by
  have hd : hh n x ∣ x.1 := Nat.gcd_dvd_left _ _
  have e : W1 m n x + n / (m * hh n x) = x.1 / hh n x := by
    simp only [W1] at hW ⊢
    omega
  rw [e, Nat.mul_div_cancel' hd]

lemma fibD (hD : FiberDS) (hPi : PiDvdS) (hSz : SizesS) (m n τ : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hτ : DivLe ((100 * n) ^ 80) τ) (a q : ℕ) (G : Finset (ℕ × ℕ × ℕ × ℕ))
    (hG : ∀ x ∈ G, x ∈ Quad m n ∧ x.1 = a ∧ qq n x = q) : G.card ≤ τ ^ 3 := by
  rcases G.eq_empty_or_nonempty with hE | ⟨x0, hx0⟩
  · simp [hE]
  obtain ⟨hq0, ha0, -⟩ := hG x0 hx0
  have hapos : 0 < a := by rw [← ha0]; exact hq0.1
  have ha4 : a ≤ 4 * n := by
    have := (hSz m n hn x0 hq0).2.1
    rw [ha0] at this
    exact le_trans (Nat.le_mul_of_pos_left _ hm) this
  have hNpos : 0 < n * a := Nat.mul_pos hn hapos
  have hNle : n * a ≤ (100 * n) ^ 80 := by
    calc n * a ≤ n * (4 * n) := Nat.mul_le_mul_left _ ha4
      _ ≤ (100 * n) ^ 2 := by nlinarith
      _ ≤ (100 * n) ^ 80 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hdiv : (n * a).divisors.card ≤ τ := hτ _ hNpos hNle
  have h1 : G.card ≤ τ ^ 2 * (n * a).divisors.card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := et n)
    · intro x hx
      obtain ⟨-, hxa, -⟩ := hG x hx
      rw [Nat.mem_divisors]
      refine ⟨?_, hNpos.ne'⟩
      rw [← hxa]; exact Nat.gcd_dvd_right _ _
    · intro η _
      have h2 : (G.filter (fun x => et n x = η)).card ≤ τ * (n * a).divisors.card := by
        apply Finset.card_le_mul_card_image_of_maps_to (f := pp)
        · intro x hx
          obtain ⟨hxG, -⟩ := Finset.mem_filter.mp hx
          obtain ⟨hxq, hxa, -⟩ := hG x hxG
          rw [Nat.mem_divisors]
          refine ⟨?_, hNpos.ne'⟩
          rw [← hxa]; exact hPi m n hn x hxq
        · intro π _
          apply hD m n τ hm hn hτ (a, η, π, q)
          intro x hx
          obtain ⟨hx1, hxπ⟩ := Finset.mem_filter.mp hx
          obtain ⟨hxG, hxη⟩ := Finset.mem_filter.mp hx1
          obtain ⟨hxq, hxa, hxqq⟩ := hG x hxG
          refine ⟨hxq, ?_⟩
          simp only [keyD, hxa, hxη, hxπ, hxqq]
      calc _ ≤ τ * (n * a).divisors.card := h2
        _ ≤ τ * τ := Nat.mul_le_mul_left _ hdiv
        _ = τ ^ 2 := by ring
  calc G.card ≤ τ ^ 2 * (n * a).divisors.card := h1
    _ ≤ τ ^ 2 * τ := Nat.mul_le_mul_left _ hdiv
    _ = τ ^ 3 := by ring

theorem proved :
    FiberBS → FiberCS → FiberDS → PiDvdS → SizesS → CertS2 → CountS → R4NatS2 := by
  intro hB hC hD hPi hSz hCert hCount m n τ T hm hn hmn hτ h1 h2 hT S hS
  have hDT : DivLe T τ := fun N hN hNT => hτ N hN (le_trans hNT hT)
  have hτ1 : 1 ≤ τ := by
    have := hτ 1 one_pos (Nat.one_le_pow _ _ (by omega))
    simpa using this
  have hCx := fun x (hx : x ∈ S) => hCert m n T hm hn hmn h1 h2 x (hS x hx)
  obtain ⟨hcount2, -⟩ := hCount T τ hDT
  have hnle : n ≤ (100 * n) ^ 80 :=
    calc n ≤ 100 * n := by omega
      _ ≤ (100 * n) ^ 80 := Nat.le_self_pow (by norm_num) _
  have hndiv : n.divisors.card ≤ τ := hτ n hn hnle
  have hhmem : ∀ x : ℕ × ℕ × ℕ × ℕ, hh n x ∈ n.divisors := fun x =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hn.ne'⟩
  set SB := S.filter (fun x => QB m n x ≤ T) with hSBdef
  set SC := S.filter (fun x => QC m n x ≤ T) with hSCdef
  set SD := S.filter (fun x => QD m n x ≤ T) with hSDdef
  have hU : S ⊆ SB ∪ SC ∪ SD := by
    intro x hx
    rcases (hCx x hx).2 with h | h | h <;> simp [SB, SC, SD, hx, h]
  have hcard : S.card ≤ SB.card + SC.card + SD.card := by
    have a := Finset.card_le_card hU
    have b := Finset.card_union_le (SB ∪ SC) SD
    have c := Finset.card_union_le SB SC
    omega
  have hSB : SB.card ≤ (τ ^ 5 * (T * τ)) * n.divisors.card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := hh n)
    · intro x _; exact hhmem x
    · intro h _
      refine (Finset.card_le_mul_card_image
        (f := fun x => (W1 m n x, dd x / ee x)) _ (τ ^ 5) ?_).trans ?_
      · intro k _
        apply hB m n τ hm hn hτ (h * (k.1 + n / (m * h)), k.2)
        intro x hx
        obtain ⟨hx1, hk⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx2, hxh⟩ := Finset.mem_filter.mp hx1
        obtain ⟨hxS, _⟩ := Finset.mem_filter.mp hx2
        obtain ⟨⟨hw1, _⟩, _⟩ := hCx x hxS
        refine ⟨hS x hxS, ?_⟩
        subst hk
        have e := x1_eq m n x hw1
        rw [hxh] at e
        exact Prod.ext e rfl
      · apply Nat.mul_le_mul_left
        apply hcount2
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hx2, _⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, hxT⟩ := Finset.mem_filter.mp hx2
        obtain ⟨⟨hw1, _, hd, he, hed⟩, _⟩ := hCx x hxS
        exact ⟨hw1, Nat.div_pos (Nat.le_of_dvd hd hed) he, hxT⟩
  have hSC : SC.card ≤ (τ * (T * τ)) * n.divisors.card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := hh n)
    · intro x _; exact hhmem x
    · intro h _
      refine (Finset.card_le_mul_card_image
        (f := fun x => (W1 m n x, w2 m n x)) _ τ ?_).trans ?_
      · intro k _
        apply hC m n τ hm hn hτ (h * (k.1 + n / (m * h)),
          k.2 + n * (h * (k.1 + n / (m * h))) / (m * (h * (k.1 + n / (m * h))) - n))
        intro x hx
        obtain ⟨hx1, hk⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx2, hxh⟩ := Finset.mem_filter.mp hx1
        obtain ⟨hxS, _⟩ := Finset.mem_filter.mp hx2
        obtain ⟨⟨hw1, hw2, _⟩, _⟩ := hCx x hxS
        refine ⟨hS x hxS, ?_⟩
        subst hk
        have e := x1_eq m n x hw1
        rw [hxh] at e
        simp only [keyC]
        rw [← e]
        refine Prod.ext rfl ?_
        simp only [w2] at hw2 ⊢
        omega
      · apply Nat.mul_le_mul_left
        apply hcount2
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hx2, _⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, hxT⟩ := Finset.mem_filter.mp hx2
        obtain ⟨⟨hw1, hw2, _⟩, _⟩ := hCx x hxS
        exact ⟨hw1, hw2, hxT⟩
  have hSD : SD.card ≤ (τ ^ 3 * (T * τ)) * n.divisors.card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := hh n)
    · intro x _; exact hhmem x
    · intro h _
      refine (Finset.card_le_mul_card_image
        (f := fun x => (W1 m n x, qq n x + 1)) _ (τ ^ 3) ?_).trans ?_
      · intro k _
        apply fibD hD hPi hSz m n τ hm hn hτ (h * (k.1 + n / (m * h))) (k.2 - 1)
        intro x hx
        obtain ⟨hx1, hk⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx2, hxh⟩ := Finset.mem_filter.mp hx1
        obtain ⟨hxS, _⟩ := Finset.mem_filter.mp hx2
        obtain ⟨⟨hw1, _⟩, _⟩ := hCx x hxS
        subst hk
        have e := x1_eq m n x hw1
        rw [hxh] at e
        exact ⟨hS x hxS, e, by simp⟩
      · apply Nat.mul_le_mul_left
        apply hcount2
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hx2, _⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, hxT⟩ := Finset.mem_filter.mp hx2
        obtain ⟨⟨hw1, _⟩, _⟩ := hCx x hxS
        exact ⟨hw1, Nat.succ_pos _, hxT⟩
  have hp3 : τ ^ 3 ≤ τ ^ 7 := Nat.pow_le_pow_right hτ1 (by norm_num)
  have hp5 : τ ^ 5 ≤ τ ^ 7 := Nat.pow_le_pow_right hτ1 (by norm_num)
  have eB : (τ ^ 5 * (T * τ)) * n.divisors.card ≤ τ ^ 7 * T := by
    calc (τ ^ 5 * (T * τ)) * n.divisors.card ≤ (τ ^ 5 * (T * τ)) * τ :=
          Nat.mul_le_mul_left _ hndiv
      _ = τ ^ 7 * T := by ring
  have eC : (τ * (T * τ)) * n.divisors.card ≤ τ ^ 7 * T := by
    calc (τ * (T * τ)) * n.divisors.card ≤ (τ * (T * τ)) * τ :=
          Nat.mul_le_mul_left _ hndiv
      _ = τ ^ 3 * T := by ring
      _ ≤ τ ^ 7 * T := Nat.mul_le_mul_right _ hp3
  have eD : (τ ^ 3 * (T * τ)) * n.divisors.card ≤ τ ^ 7 * T := by
    calc (τ ^ 3 * (T * τ)) * n.divisors.card ≤ (τ ^ 3 * (T * τ)) * τ :=
          Nat.mul_le_mul_left _ hndiv
      _ = τ ^ 5 * T := by ring
      _ ≤ τ ^ 7 * T := Nat.mul_le_mul_right _ hp5
  have e4 : 3 * τ ^ 7 * T = τ ^ 7 * T + τ ^ 7 * T + τ ^ 7 * T := by ring
  rw [e4]
  omega

end PR4N2

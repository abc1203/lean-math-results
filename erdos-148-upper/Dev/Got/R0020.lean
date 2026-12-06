module

public import Dev.Stmts

@[expose] public section

namespace R0020

/-- Curtiss' theorem from the majorization lemma -/
def Claim : Prop := E148.MajorS → E148.CurtissS

end R0020

theorem R0020H.u_pos : ∀ n, 0 < u n
  | 0 => by simp [u]
  | n + 1 => by
    have := R0020H.u_pos n
    simp only [u]
    positivity

theorem R0020H.prod_u (i : ℕ) : ∏ l ∈ Finset.range i, (u l + 1) = u i := by
  induction i with
  | zero => simp [u]
  | succ i ih => rw [Finset.prod_range_succ, ih]; rfl

theorem R0020H.sum_u (i : ℕ) :
    ∑ l ∈ Finset.range i, (1 : ℚ) / ((u l : ℚ) + 1) = 1 - 1 / (u i : ℚ) := by
  induction i with
  | zero => simp [u]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih]
    have h := R0020H.u_pos i
    have h' : (0 : ℚ) < u i := by exact_mod_cast h
    simp only [u]
    push_cast
    field_simp
    ring

theorem R0020H.sum_reflect (f : ℕ → ℝ) (i : ℕ) : ∀ k ≤ i,
    ∑ j ∈ Finset.range k, f (i - 1 - j) = ∑ l ∈ Finset.Ico (i - k) i, f l := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ, ih (by omega),
      Finset.sum_eq_sum_Ico_succ_bot (show i - (k + 1) < i by omega)]
    rw [show i - (k + 1) + 1 = i - k by omega, show i - 1 - k = i - (k + 1) by omega, add_comm]

theorem R0020H.integral (i : ℕ) (x : ℕ → ℕ) (hpos : ∀ l < i, 0 < x l)
    (hs : ∑ l ∈ Finset.range i, (1 : ℚ) / x l < 1) :
    1 / ((∏ l ∈ Finset.range i, x l : ℕ) : ℚ) ≤ 1 - ∑ l ∈ Finset.range i, (1 : ℚ) / x l := by
  have hDpos : 0 < ∏ l ∈ Finset.range i, x l :=
    Finset.prod_pos (fun l hl => hpos l (Finset.mem_range.mp hl))
  have key : ((∏ l ∈ Finset.range i, x l : ℕ) : ℚ) * ∑ l ∈ Finset.range i, (1 : ℚ) / x l
      = ((∑ l ∈ Finset.range i, ∏ m ∈ (Finset.range i).erase l, x m : ℕ) : ℚ) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    have hx : (x l : ℚ) ≠ 0 := by
      have := hpos l (Finset.mem_range.mp hl)
      positivity
    rw [← Finset.mul_prod_erase (Finset.range i) (fun m => (x m : ℚ)) hl]
    field_simp
  have hDq : (0 : ℚ) < ((∏ l ∈ Finset.range i, x l : ℕ) : ℚ) := by exact_mod_cast hDpos
  have hlt : ((∑ l ∈ Finset.range i, ∏ m ∈ (Finset.range i).erase l, x m : ℕ) : ℚ)
      < ((∏ l ∈ Finset.range i, x l : ℕ) : ℚ) := by
    have := mul_lt_mul_of_pos_left hs hDq
    rw [key] at this
    linarith
  have hlt' : (∑ l ∈ Finset.range i, ∏ m ∈ (Finset.range i).erase l, x m) + 1
      ≤ ∏ l ∈ Finset.range i, x l := by exact_mod_cast hlt
  have hle : ((∑ l ∈ Finset.range i, ∏ m ∈ (Finset.range i).erase l, x m : ℕ) : ℚ) + 1
      ≤ ((∏ l ∈ Finset.range i, x l : ℕ) : ℚ) := by exact_mod_cast hlt'
  rw [div_le_iff₀ hDq]
  have e : (1 - ∑ l ∈ Finset.range i, (1 : ℚ) / x l) * ((∏ l ∈ Finset.range i, x l : ℕ) : ℚ)
      = ((∏ l ∈ Finset.range i, x l : ℕ) : ℚ)
        - ((∑ l ∈ Finset.range i, ∏ m ∈ (Finset.range i).erase l, x m : ℕ) : ℚ) := by
    rw [← key]; ring
  rw [e]
  linarith

theorem R0020H.main (hM : E148.MajorS) : ∀ i : ℕ, ∀ x : ℕ → ℕ, (∀ l < i, 0 < x l) →
    (∀ l, l + 1 < i → x l ≤ x (l + 1)) →
    ∑ l ∈ Finset.range i, (1 : ℚ) / x l < 1 →
    1 / (u i : ℚ) ≤ 1 - ∑ l ∈ Finset.range i, (1 : ℚ) / x l := by
  unfold E148.MajorS at hM
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
  intro x hpos hmono hs
  by_contra hcon
  rw [not_le] at hcon
  have htail : ∀ k ≤ i, ∑ l ∈ Finset.Ico k i, (1 : ℚ) / ((u l : ℚ) + 1)
      ≤ ∑ l ∈ Finset.Ico k i, (1 : ℚ) / x l := by
    intro k hk
    rcases Nat.lt_or_ge k i with hki | hki
    · have h1 := Finset.sum_range_add_sum_Ico (fun l => (1 : ℚ) / x l) hk
      have h2 := Finset.sum_range_add_sum_Ico (fun l => (1 : ℚ) / ((u l : ℚ) + 1)) hk
      have hnn : 0 ≤ ∑ l ∈ Finset.Ico k i, (1 : ℚ) / x l :=
        Finset.sum_nonneg (fun l _ => by positivity)
      have hk1 : ∑ l ∈ Finset.range k, (1 : ℚ) / x l < 1 := by linarith
      have ih := IH k hki x (fun l hl => hpos l (by omega)) (fun l hl => hmono l (by omega)) hk1
      have e1 := R0020H.sum_u k
      have e2 := R0020H.sum_u i
      linarith
    · have : k = i := le_antisymm hk hki
      subst this
      simp
  have hmaj := hM i (fun j => 1 / (x (i - 1 - j) : ℝ)) (fun j => 1 / ((u (i - 1 - j) : ℝ) + 1))
    (fun l hl => by
      have := hpos (i - 1 - l) (by omega)
      positivity)
    (fun l hl => by positivity)
    (fun l hl => by
      have h := hmono (i - 1 - (l + 1)) (by omega)
      rw [show i - 1 - (l + 1) + 1 = i - 1 - l by omega] at h
      have h0 := hpos (i - 1 - (l + 1)) (by omega)
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h))
    (fun k hk => by
      rw [R0020H.sum_reflect (fun l => 1 / ((u l : ℝ) + 1)) i k hk,
        R0020H.sum_reflect (fun l => 1 / (x l : ℝ)) i k hk]
      have h := htail (i - k) (by omega)
      have h' := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at h'
      exact h')
  rw [Finset.prod_range_reflect (fun l => 1 / (x l : ℝ)) i,
    Finset.prod_range_reflect (fun l => 1 / ((u l : ℝ) + 1)) i] at hmaj
  simp only [one_div, Finset.prod_inv_distrib] at hmaj
  have hxpos : (0 : ℝ) < ∏ l ∈ Finset.range i, (x l : ℝ) :=
    Finset.prod_pos (fun l hl => by
      have := hpos l (Finset.mem_range.mp hl)
      positivity)
  have hupos : (0 : ℝ) < ∏ l ∈ Finset.range i, ((u l : ℝ) + 1) :=
    Finset.prod_pos (fun l hl => by positivity)
  rw [inv_le_inv₀ hupos hxpos] at hmaj
  have hDR : ((∏ l ∈ Finset.range i, x l : ℕ) : ℝ) ≤ ((∏ l ∈ Finset.range i, (u l + 1) : ℕ) : ℝ) := by
    push_cast
    exact hmaj
  rw [R0020H.prod_u] at hDR
  have hD : (∏ l ∈ Finset.range i, x l) ≤ u i := by exact_mod_cast hDR
  have hDpos : 0 < ∏ l ∈ Finset.range i, x l :=
    Finset.prod_pos (fun l hl => hpos l (Finset.mem_range.mp hl))
  have hint := R0020H.integral i x hpos hs
  have hcmp : 1 / (u i : ℚ) ≤ 1 / ((∏ l ∈ Finset.range i, x l : ℕ) : ℚ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hDpos) (by exact_mod_cast hD)
  linarith

theorem R0020.proved : R0020.Claim := by
  unfold R0020.Claim E148.CurtissS
  intro hM P hP hs
  let g := P.orderEmbOfFin rfl
  let x : ℕ → ℕ := fun l => if h : l < P.card then g ⟨l, h⟩ else 0
  have hsum : ∀ f : ℕ → ℚ, P.sum f = (Finset.range P.card).sum (fun l => f (x l)) := by
    intro f
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ P rfl]
    rw [Finset.sum_map, ← Fin.sum_univ_eq_sum_range (fun l => f (x l)) P.card]
    apply Finset.sum_congr rfl
    intro j _
    simp [x, g]
  have hpos : ∀ l < P.card, 0 < x l := by
    intro l hl
    show 0 < (if h : l < P.card then g ⟨l, h⟩ else 0)
    rw [dif_pos hl]
    exact hP _ (Finset.orderEmbOfFin_mem P rfl _)
  have hmono : ∀ l, l + 1 < P.card → x l ≤ x (l + 1) := by
    intro l hl
    show (if h : l < P.card then g ⟨l, h⟩ else 0)
      ≤ (if h : l + 1 < P.card then g ⟨l + 1, h⟩ else 0)
    rw [dif_pos (by omega), dif_pos hl]
    exact g.monotone (Fin.mk_le_mk.mpr (by omega))
  have h1 := hsum (fun n => (1 : ℚ) / n)
  rw [h1] at hs ⊢
  exact R0020H.main hM P.card x hpos hmono hs

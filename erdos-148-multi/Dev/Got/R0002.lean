module

public import Dev.Stmts

@[expose] public section

namespace R0002

/-- Curtiss' theorem (multiset version) from the majorization lemma -/
def Claim : Prop := E148.MajorS → E148.CurtissS

end R0002

namespace R0002Aux

open Finset

theorem u_pos (n : ℕ) : 0 < u n := by
  induction n with
  | zero => simp [u]
  | succ n ih => simp only [u]; positivity

theorem prod_u (j : ℕ) : ∏ l ∈ range j, ((u l : ℝ) + 1) = (u j : ℝ) := by
  induction j with
  | zero => simp [u]
  | succ j ih => rw [prod_range_succ, ih]; simp [u]

theorem sum_u (j : ℕ) : ∑ l ∈ range j, (1 : ℝ) / ((u l : ℝ) + 1) = 1 - 1 / (u j : ℝ) := by
  induction j with
  | zero => simp [u]
  | succ j ih =>
    rw [sum_range_succ, ih]
    have h := u_pos j
    have h' : (0 : ℝ) < (u j : ℝ) := by exact_mod_cast h
    simp only [u]
    push_cast
    field_simp
    ring

theorem sum_reflect (g : ℕ → ℝ) (j : ℕ) : ∀ k, k ≤ j →
    ∑ m ∈ range k, g (j - 1 - m) + ∑ l ∈ range (j - k), g l = ∑ l ∈ range j, g l := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have e1 : j - k = (j - (k + 1)) + 1 := by omega
    have e2 : j - 1 - k = j - (k + 1) := by omega
    rw [e1, sum_range_succ] at h1
    rw [sum_range_succ, e2]
    linarith

theorem integral_aux (x : ℕ → ℕ) (j : ℕ) :
    ∃ N : ℕ, (∑ l ∈ range j, (1 : ℝ) / (x l : ℝ)) * ∏ l ∈ range j, (x l : ℝ) = (N : ℝ)
      ∨ (∃ l < j, x l = 0) := by
  induction j with
  | zero => exact ⟨0, Or.inl (by simp)⟩
  | succ j ih =>
    obtain ⟨N, hN⟩ := ih
    rcases hN with hN | hN
    · by_cases hx : x j = 0
      · exact ⟨0, Or.inr ⟨j, by omega, hx⟩⟩
      · refine ⟨N * x j + ∏ l ∈ range j, x l, Or.inl ?_⟩
        have hx' : (x j : ℝ) ≠ 0 := by exact_mod_cast hx
        rw [sum_range_succ, prod_range_succ]
        push_cast
        rw [← hN]
        field_simp
    · obtain ⟨l, hl, hl0⟩ := hN
      exact ⟨0, Or.inr ⟨l, by omega, hl0⟩⟩

theorem integral (x : ℕ → ℕ) (j : ℕ) (hpos : ∀ l < j, 0 < x l)
    (hlt : ∑ l ∈ range j, (1 : ℝ) / (x l : ℝ) < 1) :
    1 / ∏ l ∈ range j, (x l : ℝ) ≤ 1 - ∑ l ∈ range j, (1 : ℝ) / (x l : ℝ) := by
  obtain ⟨N, hN⟩ := integral_aux x j
  rcases hN with hN | hN
  · have hP : (0 : ℝ) < ∏ l ∈ range j, (x l : ℝ) := by
      apply prod_pos
      intro l hl
      have := hpos l (mem_range.mp hl)
      exact_mod_cast this
    have hPn : ∏ l ∈ range j, (x l : ℝ) = ((∏ l ∈ range j, x l : ℕ) : ℝ) := by push_cast; rfl
    set S := ∑ l ∈ range j, (1 : ℝ) / (x l : ℝ)
    set Pn := ∏ l ∈ range j, x l
    rw [hPn] at hN hP ⊢
    have hlt2 : (N : ℝ) < (Pn : ℝ) := by
      rw [← hN]
      calc S * (Pn : ℝ) < 1 * (Pn : ℝ) := by
            exact mul_lt_mul_of_pos_right hlt hP
        _ = Pn := one_mul _
    have hlt3 : N + 1 ≤ Pn := by
      have : N < Pn := by exact_mod_cast hlt2
      omega
    have hlt4 : (N : ℝ) + 1 ≤ (Pn : ℝ) := by exact_mod_cast hlt3
    rw [div_le_iff₀ hP]
    nlinarith
  · obtain ⟨l, hl, hl0⟩ := hN
    have := hpos l hl
    omega

theorem main (hM : E148.MajorS) (k : ℕ) (x : ℕ → ℕ) (hpos : ∀ l < k, 0 < x l)
    (hmono : ∀ l, l + 1 < k → x l ≤ x (l + 1))
    (hlt : ∑ l ∈ range k, (1 : ℝ) / (x l : ℝ) < 1) :
    ∑ l ∈ range k, (1 : ℝ) / (x l : ℝ) ≤ ∑ l ∈ range k, (1 : ℝ) / ((u l : ℝ) + 1) := by
  by_contra hcon
  push_neg at hcon
  classical
  let p : ℕ → Prop := fun j =>
    ∑ l ∈ range j, (1 : ℝ) / ((u l : ℝ) + 1) < ∑ l ∈ range j, (1 : ℝ) / (x l : ℝ)
  have hex : ∃ j, p j := ⟨k, hcon⟩
  set j := Nat.find hex with hjdef
  have hj : p j := Nat.find_spec hex
  have hmin : ∀ i < j, ¬ p i := fun i hi => Nat.find_min hex hi
  have hjk : j ≤ k := Nat.find_min' hex hcon
  have hj0 : j ≠ 0 := by
    intro h0
    have := hj
    simp only [p, h0, range_zero, sum_empty] at this
    exact lt_irrefl _ this
  -- partial sum of x below one
  have hltj : ∑ l ∈ range j, (1 : ℝ) / (x l : ℝ) < 1 := by
    refine lt_of_le_of_lt ?_ hlt
    apply sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hjk)
    intro i _ _
    positivity
  have hint := integral x j (fun l hl => hpos l (by omega)) hltj
  -- majorization
  have hmaj := hM j (fun m => (1 : ℝ) / (x (j - 1 - m) : ℝ))
    (fun m => (1 : ℝ) / ((u (j - 1 - m) : ℝ) + 1))
    (by
      intro l hl
      have := hpos (j - 1 - l) (by omega)
      have : (0 : ℝ) < (x (j - 1 - l) : ℝ) := by exact_mod_cast this
      positivity)
    (by intro l _; positivity)
    (by
      intro l hl
      have e : j - 1 - l = (j - 1 - (l + 1)) + 1 := by omega
      have h1 := hmono (j - 1 - (l + 1)) (by omega)
      have h2 := hpos (j - 1 - (l + 1)) (by omega)
      have h1' : (x (j - 1 - (l + 1)) : ℝ) ≤ (x (j - 1 - l) : ℝ) := by
        rw [e]; exact_mod_cast h1
      have h2' : (0 : ℝ) < (x (j - 1 - (l + 1)) : ℝ) := by exact_mod_cast h2
      exact one_div_le_one_div_of_le h2' h1')
    (by
      intro k' hk'
      rcases Nat.eq_zero_or_pos k' with h0 | hpos'
      · subst h0; simp
      · have r1 := sum_reflect (fun l => (1 : ℝ) / (x l : ℝ)) j k' hk'
        have r2 := sum_reflect (fun l => (1 : ℝ) / ((u l : ℝ) + 1)) j k' hk'
        have hm := hmin (j - k') (by omega)
        simp only [p, not_lt] at hm
        have hj' : p j := hj
        simp only [p] at hj'
        linarith)
  rw [prod_range_reflect (fun m => (1 : ℝ) / (x m : ℝ)) j,
    prod_range_reflect (fun m => (1 : ℝ) / ((u m : ℝ) + 1)) j] at hmaj
  simp only [prod_div_distrib, prod_const_one, prod_u] at hmaj
  have hsj := sum_u j
  have hj' : p j := hj
  simp only [p] at hj'
  linarith

theorem sum_list (f : ℕ → ℚ) (L : List ℕ) :
    (L.map f).sum = ∑ i ∈ range L.length, f (L.getD i 0) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, sum_range_succ']
    simp [add_comm]

theorem getD_get (L : List ℕ) (i : ℕ) (h : i < L.length) : L.getD i 0 = L[i] := by
  simp [List.getD_eq_getElem?_getD, h]

end R0002Aux

open Finset in
theorem R0002.proved : R0002.Claim := by
  intro hM P hpos hlt
  set L := P.sort with hL
  have hPL : (L : Multiset ℕ) = P := Multiset.sort_eq _ _
  have hlen : L.length = Multiset.card P := Multiset.length_sort _
  have hsum : (P.map fun n : ℕ => (1 : ℚ) / n).sum
      = ∑ i ∈ range (Multiset.card P), (1 : ℚ) / ((L.getD i 0 : ℕ) : ℚ) := by
    rw [← hPL, Multiset.map_coe, Multiset.sum_coe, R0002Aux.sum_list, hlen, hPL]
  rw [hsum] at hlt ⊢
  have hpw : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hxpos : ∀ l < Multiset.card P, 0 < L.getD l 0 := by
    intro l hl
    have hl' : l < L.length := by omega
    rw [R0002Aux.getD_get L l hl']
    apply hpos
    rw [← hPL]
    exact Multiset.mem_coe.mpr (List.getElem_mem hl')
  have hxmono : ∀ l, l + 1 < Multiset.card P → L.getD l 0 ≤ L.getD (l + 1) 0 := by
    intro l hl
    have hl' : l + 1 < L.length := by omega
    rw [R0002Aux.getD_get L l (by omega), R0002Aux.getD_get L (l + 1) hl']
    exact List.pairwise_iff_getElem.mp hpw l (l + 1) (by omega) hl' (by omega)
  have hltR : ∑ i ∈ range (Multiset.card P), (1 : ℝ) / ((L.getD i 0 : ℕ) : ℝ) < 1 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hlt
    push_cast at this
    exact this
  have key := R0002Aux.main hM (Multiset.card P) (fun i => L.getD i 0) hxpos hxmono hltR
  rw [R0002Aux.sum_u] at key
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  linarith

module

public import Dev.Stmts

@[expose] public section

namespace R0004

/-- prefix counting (multiset version), from Curtiss' theorem and the recursion on the least element -/
def Claim : Prop := E148.CurtissS → E148.RecS → E148.PrefixS

end R0004

namespace R0004
open E148

lemma u_pos : ∀ n, 0 < u n
  | 0 => by simp [u]
  | n + 1 => by
    have := u_pos n
    simp only [u]
    positivity

lemma int_mul (P : Multiset ℕ) : ∃ z : ℤ,
    ((P.prod : ℕ) : ℚ) * (1 - (P.map fun n : ℕ => (1 : ℚ) / n).sum) = z := by
  induction P using Multiset.induction with
  | empty => exact ⟨1, by simp⟩
  | cons x P ih =>
    obtain ⟨z, hz⟩ := ih
    rcases Nat.eq_zero_or_pos x with hx | hx
    · subst hx
      exact ⟨0, by simp⟩
    · refine ⟨x * z - P.prod, ?_⟩
      have hx' : (x : ℚ) ≠ 0 := by positivity
      have hinv : (x : ℚ) * (1 / x) = 1 := mul_one_div_cancel hx'
      rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, Nat.cast_mul, Int.cast_sub,
        Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
      linear_combination (x : ℚ) * hz - ((P.prod : ℕ) : ℚ) * hinv

lemma bd_mono {r : ℕ} {q : ℚ} {L : ℕ} {B B' : ℝ} (h : Bd r q L B) (hB : B ≤ B') :
    Bd r q L B' :=
  fun 𝒮 h𝒮 => (h 𝒮 h𝒮).trans hB

lemma bd_L {r : ℕ} {q : ℚ} {L : ℕ} {B : ℝ} (h : Bd r q 0 B) : Bd r q L B := by
  intro 𝒮 h𝒮
  apply h 𝒮
  intro S hS
  obtain ⟨h1, h2, h3⟩ := h𝒮 S hS
  exact ⟨h1, fun n hn => lt_of_le_of_lt (Nat.zero_le L) (h2 n hn), h3⟩

lemma bd_eq {r r' : ℕ} {q : ℚ} {L : ℕ} {B : ℝ} (e : r = r') (h : Bd r q L B) : Bd r' q L B := by
  subst e
  exact h

lemma recip_sum_nonneg (S : Multiset ℕ) : 0 ≤ (S.map fun n : ℕ => (1 : ℚ) / n).sum := by
  induction S using Multiset.induction with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    have : (0 : ℚ) ≤ 1 / (a : ℚ) := by positivity
    linarith

lemma bd_empty {r : ℕ} {q : ℚ} {L : ℕ} {B : ℝ} (hr : 1 ≤ r) (hq : q ≤ 0) (hB : 0 ≤ B) :
    Bd r q L B := by
  intro 𝒮 h𝒮
  rcases 𝒮.eq_empty_or_nonempty with h | ⟨S, hS⟩
  · simp [h, hB]
  · exfalso
    obtain ⟨h1, h2, h3⟩ := h𝒮 S hS
    have hne : S ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at h1
      omega
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.map_cons, Multiset.sum_cons] at h3
    have h4 : (0 : ℚ) < a := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le L) (h2 a ha))
    have h5 : (0 : ℚ) < 1 / (a : ℚ) := by positivity
    have h6 := recip_sum_nonneg T
    linarith

theorem inner (hC : CurtissS) (hR : RecS) (r j : ℕ) (hr : 1 ≤ r) (M : ℝ) (hM : 0 ≤ M)
    (H : ∀ a N : ℕ, 0 < a → 0 < N → N ≤ ∏ l ∈ Finset.range j, ((j + r) * u l) →
      Bd r ((a : ℚ) / N) 0 M) :
    ∀ s i : ℕ, i + s = j → ∀ (P : Multiset ℕ) (L : ℕ), Multiset.card P = i →
      (∀ n ∈ P, 0 < n) →
      (P.map fun n : ℕ => (1 : ℚ) / n).sum < 1 →
      P.prod ≤ ∏ l ∈ Finset.range i, ((j + r) * u l) →
      Bd (r + s) (1 - (P.map fun n : ℕ => (1 : ℚ) / n).sum) L
        (((∏ l ∈ Finset.Ico i j, ((j + r) * u l) : ℕ) : ℝ) * M) := by
  intro s
  induction s with
  | zero =>
    intro i hij P L hcard hpos hsum hprod
    simp only [Nat.add_zero] at hij
    subst hij
    simp only [Finset.Ico_self, Finset.prod_empty, Nat.cast_one, one_mul, Nat.add_zero]
    apply bd_L
    obtain ⟨z, hz⟩ := int_mul P
    have hN : 0 < P.prod := Multiset.prod_pos hpos
    have hNq : (0 : ℚ) < (P.prod : ℚ) := by exact_mod_cast hN
    have hzpos : (0 : ℚ) < z := by
      rw [← hz]
      apply mul_pos hNq
      linarith
    have hz0 : 0 < z := by exact_mod_cast hzpos
    have hzn : ((z.toNat : ℕ) : ℚ) = (z : ℚ) := by
      have : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0.le
      exact_mod_cast this
    have hq : (1 - (P.map fun n : ℕ => (1 : ℚ) / n).sum)
        = ((z.toNat : ℕ) : ℚ) / ((P.prod : ℕ) : ℚ) := by
      rw [eq_div_iff hNq.ne', hzn, ← hz]
      ring
    rw [hq]
    exact H _ _ (by omega) hN hprod
  | succ s ih =>
    intro i hij P L hcard hpos hsum hprod
    have hcur := hC P hpos hsum
    rw [hcard] at hcur
    generalize hqdef : 1 - (P.map fun n : ℕ => (1 : ℚ) / n).sum = q
    rw [hqdef] at hcur
    have hq : 0 < q := by
      rw [← hqdef]
      linarith
    have hu := u_pos i
    have hu' : (0 : ℚ) < u i := by exact_mod_cast hu
    have huq : (1 : ℚ) ≤ q * u i := by
      rw [div_le_iff₀ hu'] at hcur
      linarith
    have hxb : ∀ x : ℕ, (x : ℚ) ≤ (((r + s : ℕ) : ℚ) + 1) / q → x ≤ (j + r) * u i := by
      intro x hx
      rw [le_div_iff₀ hq] at hx
      have h1 : (((r + s : ℕ) : ℚ) + 1) ≤ ((j + r : ℕ) : ℚ) := by
        exact_mod_cast (show r + s + 1 ≤ j + r by omega)
      have hjr : (0 : ℚ) ≤ ((j + r : ℕ) : ℚ) := Nat.cast_nonneg _
      have h2 : (x : ℚ) ≤ ((j + r : ℕ) : ℚ) * (u i : ℚ) := by
        by_contra hcon
        push_neg at hcon
        have h3 : ((j + r : ℕ) : ℚ) * (u i : ℚ) * q < (x : ℚ) * q := mul_lt_mul_of_pos_right hcon hq
        nlinarith
      have h4 : ((x : ℕ) : ℚ) ≤ (((j + r) * u i : ℕ) : ℚ) := by
        push_cast at h2 ⊢
        exact h2
      exact_mod_cast h4
    have hBnn : (0 : ℝ) ≤ ((∏ l ∈ Finset.Ico (i + 1) j, ((j + r) * u l) : ℕ) : ℝ) * M :=
      mul_nonneg (Nat.cast_nonneg _) hM
    have hrec := hR (r + s) q L
      (fun _ => ((∏ l ∈ Finset.Ico (i + 1) j, ((j + r) * u l) : ℕ) : ℝ) * M) hq ?_
    · rw [Finset.sum_const, nsmul_eq_mul] at hrec
      rw [show r + (s + 1) = r + s + 1 by ring]
      apply bd_mono hrec
      rw [Finset.prod_eq_prod_Ico_succ_bot (by omega : i < j), Nat.card_Ioc]
      have hfl : ⌊(((r + s : ℕ) : ℚ) + 1) / q⌋₊ ≤ (j + r) * u i :=
        hxb _ (Nat.floor_le (div_nonneg (by positivity) hq.le))
      have hK : ⌊(((r + s : ℕ) : ℚ) + 1) / q⌋₊ - L ≤ (j + r) * u i :=
        le_trans (Nat.sub_le _ _) hfl
      have hK' : (((⌊(((r + s : ℕ) : ℚ) + 1) / q⌋₊ - L : ℕ)) : ℝ) ≤ (((j + r) * u i : ℕ) : ℝ) := by
        exact_mod_cast hK
      calc (((⌊(((r + s : ℕ) : ℚ) + 1) / q⌋₊ - L : ℕ)) : ℝ)
            * (((∏ l ∈ Finset.Ico (i + 1) j, ((j + r) * u l) : ℕ) : ℝ) * M)
          ≤ (((j + r) * u i : ℕ) : ℝ)
            * (((∏ l ∈ Finset.Ico (i + 1) j, ((j + r) * u l) : ℕ) : ℝ) * M) :=
            mul_le_mul_of_nonneg_right hK' hBnn
        _ = ((((j + r) * u i * ∏ l ∈ Finset.Ico (i + 1) j, ((j + r) * u l)) : ℕ) : ℝ) * M := by
            push_cast
            ring
    · intro x hxL hx
      have hxle := hxb x hx
      have hx0 : 0 < x := by omega
      by_cases hs' : ((x ::ₘ P).map fun n : ℕ => (1 : ℚ) / n).sum < 1
      · have key := ih (i + 1) (by omega) (x ::ₘ P) (x - 1) (by simp [hcard]) ?_ hs' ?_
        · have e : q - 1 / (x : ℚ) = 1 - ((x ::ₘ P).map fun n : ℕ => (1 : ℚ) / n).sum := by
            rw [← hqdef, Multiset.map_cons, Multiset.sum_cons]
            ring
          rw [e]
          exact key
        · intro n hn
          rcases Multiset.mem_cons.mp hn with h | h
          · rw [h]
            exact hx0
          · exact hpos n h
        · rw [Multiset.prod_cons, Finset.prod_range_succ, mul_comm]
          exact Nat.mul_le_mul hprod hxle
      · apply bd_empty (by omega) ?_ hBnn
        push_neg at hs'
        simp only [Multiset.map_cons, Multiset.sum_cons] at hs'
        rw [← hqdef]
        linarith

end R0004

theorem R0004.proved : R0004.Claim := by
  intro hC hR r j hr M hM H
  have h := R0004.inner hC hR r j hr M hM H j 0 (by simp) 0 0 (by simp) (by simp) (by simp)
    (by simp)
  simp only [Multiset.map_zero, Multiset.sum_zero, sub_zero] at h
  rw [← Finset.range_eq_Ico] at h
  exact R0004.bd_eq (Nat.add_comm r j) h

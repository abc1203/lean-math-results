module

public import Dev.Stmts

@[expose] public section

namespace R0021

/-- prefix counting from Curtiss' theorem and the recursion -/
def Claim : Prop := E148.CurtissS → E148.RecS → E148.PrefixS

end R0021

namespace R0021Aux
open E148

theorem u_pos : ∀ n, 0 < u n
  | 0 => by simp [u]
  | n+1 => by simp only [u]; exact Nat.mul_pos (u_pos n) (Nat.succ_pos _)

theorem bd_mono {r : ℕ} {q : ℚ} {L : ℕ} {B B' : ℝ} (h : Bd r q L B) (hB : B ≤ B') :
    Bd r q L B' :=
  fun 𝒮 h𝒮 => (h 𝒮 h𝒮).trans hB

theorem bd_L {r : ℕ} {q : ℚ} {L : ℕ} {B : ℝ} (h : Bd r q 0 B) : Bd r q L B := by
  intro 𝒮 h𝒮
  apply h
  intro S hS
  have h1 := h𝒮 S hS
  simp only [Sols, Set.mem_setOf_eq] at h1 ⊢
  exact ⟨h1.1, fun n hn => lt_of_le_of_lt (Nat.zero_le _) (h1.2.1 n hn), h1.2.2⟩

theorem bd_nonpos {r : ℕ} {q : ℚ} {L : ℕ} {B : ℝ} (hr : 1 ≤ r) (hq : q ≤ 0) (hB : 0 ≤ B) :
    Bd r q L B := by
  intro 𝒮 h𝒮
  have : 𝒮 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    have h := h𝒮 S hS
    simp only [Sols, Set.mem_setOf_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hne : S.Nonempty := by
      rw [← Finset.card_pos]; omega
    have : 0 < ∑ n ∈ S, (1 : ℚ) / n := by
      apply Finset.sum_pos _ hne
      intro n hn
      have : (0:ℚ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (h2 n hn))
      exact one_div_pos.mpr this
    linarith
  subst this
  simp [hB]

theorem int_mul (P : Finset ℕ) (hP : ∀ n ∈ P, 0 < n) :
    ∃ z : ℤ, ((∏ n ∈ P, n : ℕ) : ℚ) * (1 - ∑ n ∈ P, (1:ℚ)/n) = z := by
  obtain ⟨N, hN⟩ : ∃ N, N = ∏ n ∈ P, n := ⟨_, rfl⟩
  rw [← hN]
  have key : ∀ n ∈ P, (N:ℚ) * (1/(n:ℚ)) = ((N/n:ℕ):ℚ) := by
    intro n hn
    have hd : n ∣ N := by rw [hN]; exact Finset.dvd_prod_of_mem (fun n => n) hn
    have hn0 : (n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hP n hn).ne'
    rw [Nat.cast_div hd hn0]; ring
  refine ⟨(N:ℤ) - ∑ n ∈ P, ((N/n : ℕ) : ℤ), ?_⟩
  rw [mul_sub, mul_one, Finset.mul_sum, Finset.sum_congr rfl key]
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_natCast]

theorem main (hC : CurtissS) (hR : RecS) (r j : ℕ) (hr : 1 ≤ r) (M : ℝ) (hM : 0 ≤ M)
    (H : ∀ a N : ℕ, 0 < a → 0 < N → N ≤ ∏ l ∈ Finset.range j, ((j + r) * u l) →
      Bd r ((a : ℚ) / N) 0 M) :
    ∀ s i : ℕ, i + s = j → ∀ (P : Finset ℕ) (L : ℕ), P.card = i →
      (∀ n ∈ P, 0 < n ∧ n ≤ L) →
      ∑ n ∈ P, (1:ℚ)/n < 1 → ∏ n ∈ P, n ≤ ∏ l ∈ Finset.range i, ((j + r) * u l) →
      Bd (r + s) (1 - ∑ n ∈ P, (1:ℚ)/n) L
        (((∏ l ∈ Finset.Ico i j, ((j + r) * u l) : ℕ) : ℝ) * M) := by
  intro s
  induction s with
  | zero =>
    intro i hi P L hcard hP hsum hprod
    simp only [add_zero] at hi
    subst hi
    simp only [Finset.Ico_self, Finset.prod_empty, Nat.cast_one, one_mul, add_zero]
    apply bd_L
    obtain ⟨z, hz⟩ := int_mul P (fun n hn => (hP n hn).1)
    have hNpos : 0 < ∏ n ∈ P, n := Finset.prod_pos (fun n hn => (hP n hn).1)
    have hq : (0:ℚ) < 1 - ∑ n ∈ P, (1:ℚ)/n := by linarith
    have hNq : (0:ℚ) < ((∏ n ∈ P, n : ℕ) : ℚ) := by exact_mod_cast hNpos
    have hzpos : (0:ℚ) < z := by rw [← hz]; exact mul_pos hNq hq
    have hz0 : 0 < z := by exact_mod_cast hzpos
    have hq_eq : 1 - ∑ n ∈ P, (1:ℚ)/n
        = ((z.toNat : ℕ) : ℚ) / ((∏ n ∈ P, n : ℕ) : ℚ) := by
      have hc : ((z.toNat : ℕ) : ℚ) = (z : ℚ) := by
        have : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0.le
        exact_mod_cast this
      rw [hc, ← hz]
      exact (mul_div_cancel_left₀ _ hNq.ne').symm
    rw [hq_eq]
    exact H _ _ (by omega) hNpos hprod
  | succ s ih =>
    intro i hi P L hcard hP hsum hprod
    have hij : i < j := by omega
    set q : ℚ := 1 - ∑ n ∈ P, (1:ℚ)/n with hqdef
    have hq : 0 < q := by rw [hqdef]; linarith
    have hcur : 1 / (u i : ℚ) ≤ q := by
      have := hC P (fun n hn => (hP n hn).1) hsum
      rw [hcard] at this; exact this
    have hui : (0:ℚ) < u i := by exact_mod_cast u_pos i
    have hxb : (((r + s : ℕ) : ℚ) + 1) / q ≤ (((j + r) * u i : ℕ) : ℚ) := by
      rw [div_le_iff₀ hq]
      have h1 : 1 ≤ (u i : ℚ) * q := by
        have := mul_le_mul_of_nonneg_left hcur hui.le
        rwa [mul_one_div_cancel hui.ne'] at this
      have hks : (((r + s : ℕ) : ℚ) + 1) ≤ (j : ℚ) + r := by
        have : r + s + 1 ≤ j + r := by omega
        exact_mod_cast this
      push_cast at hks ⊢
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℚ) ≤ (j:ℚ) + r)]
    have hB0 : (0:ℝ) ≤ ((∏ l ∈ Finset.Ico (i+1) j, ((j + r) * u l) : ℕ) : ℝ) * M :=
      mul_nonneg (Nat.cast_nonneg _) hM
    have hrec := hR (r + s) q L
      (fun _ => ((∏ l ∈ Finset.Ico (i+1) j, ((j + r) * u l) : ℕ) : ℝ) * M) hq ?_
    · apply bd_mono hrec
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
      have hfl := Nat.floor_le_of_le hxb
      have hIco : ∏ l ∈ Finset.Ico i j, ((j + r) * u l)
          = ((j + r) * u i) * ∏ l ∈ Finset.Ico (i+1) j, ((j + r) * u l) :=
        Finset.prod_eq_prod_Ico_succ_bot hij _
      calc _ ≤ (((j + r) * u i : ℕ) : ℝ)
            * (((∏ l ∈ Finset.Ico (i+1) j, ((j + r) * u l) : ℕ) : ℝ) * M) := by
            apply mul_le_mul_of_nonneg_right _ hB0
            exact_mod_cast (Nat.sub_le _ _).trans hfl
        _ = _ := by rw [hIco]; push_cast; ring
    · intro x hxL hxle
      by_cases hpos : q - 1 / (x:ℚ) ≤ 0
      · exact bd_nonpos (by omega) hpos hB0
      · push_neg at hpos
        have hxP : x ∉ P := fun h => by have := (hP x h).2; omega
        have hx0 : 0 < x := by omega
        have hsum' : ∑ n ∈ insert x P, (1:ℚ)/n = 1/(x:ℚ) + ∑ n ∈ P, (1:ℚ)/n :=
          Finset.sum_insert hxP
        have hxk : x ≤ (j + r) * u i := by
          have : (x:ℚ) ≤ (((j + r) * u i : ℕ) : ℚ) := hxle.trans hxb
          exact_mod_cast this
        have := ih (i+1) (by omega) (insert x P) x
          (by rw [Finset.card_insert_of_notMem hxP, hcard]) ?_ ?_ ?_
        · rw [hsum'] at this
          have e : q - 1/(x:ℚ) = 1 - (1/(x:ℚ) + ∑ n ∈ P, (1:ℚ)/n) := by rw [hqdef]; ring
          rw [e]; exact this
        · intro n hn
          rw [Finset.mem_insert] at hn
          rcases hn with rfl | hn
          · exact ⟨hx0, le_rfl⟩
          · exact ⟨(hP n hn).1, ((hP n hn).2).trans hxL.le⟩
        · rw [hsum']; linarith
        · rw [Finset.prod_insert hxP, Finset.prod_range_succ, mul_comm]
          exact Nat.mul_le_mul hprod hxk

end R0021Aux

theorem R0021.proved : R0021.Claim := by
  intro hC hR r j hr M hM H
  have := R0021Aux.main hC hR r j hr M hM H j 0 (by simp) ∅ 0 rfl (by simp) (by simp) (by simp)
  simp only [Finset.sum_empty, sub_zero, Nat.Ico_zero_eq_range] at this
  have e : j + r = r + j := Nat.add_comm j r
  rw [e] at this ⊢
  exact this

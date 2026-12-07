module

public import Dev.Stmts

@[expose] public section

namespace R0022

/-- the target from the eight-term bound and the prefix counting -/
def Claim : Prop := E148.R8S → E148.PrefixS → Target

end R0022

namespace R0022

open Filter

lemma u_pos : ∀ l, 0 < u l
  | 0 => by simp [u]
  | l + 1 => by
    have := u_pos l
    simp only [u]; positivity

lemma u_succ_bound (l : ℕ) : (u (l + 1) + 1) ≤ (u l + 1) ^ 2 := by
  simp only [u]; nlinarith

lemma u_big : ∀ l, 3 ≤ l → (u l + 1) ^ 8 ≤ 43 ^ (2 ^ l) := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    calc (u (l + 1) + 1) ^ 8 ≤ ((u l + 1) ^ 2) ^ 8 := Nat.pow_le_pow_left (u_succ_bound l) 8
      _ = ((u l + 1) ^ 8) ^ 2 := by ring
      _ ≤ (43 ^ (2 ^ l)) ^ 2 := Nat.pow_le_pow_left ih 2
      _ = 43 ^ (2 ^ (l + 1)) := by rw [← pow_mul, pow_succ]

lemma u_bound (l : ℕ) : (u l) ^ 8 ≤ 43 ^ (2 ^ l) := by
  match l with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | l + 3 =>
    have h : 3 ≤ l + 3 := by omega
    exact le_trans (Nat.pow_le_pow_left (Nat.le_succ _) 8) (u_big (l + 3) h)

lemma prod_u_bound (j : ℕ) : (∏ l ∈ Finset.range j, u l) ^ 8 ≤ 43 ^ (2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, mul_pow]
    calc (∏ l ∈ Finset.range j, u l) ^ 8 * u j ^ 8 ≤ 43 ^ (2 ^ j) * 43 ^ (2 ^ j) :=
          Nat.mul_le_mul ih (u_bound j)
      _ = 43 ^ (2 ^ (j + 1)) := by rw [← pow_add, pow_succ]; ring_nf

lemma W_bound (k j : ℕ) :
    (∏ l ∈ Finset.range j, (k * u l)) ^ 8 ≤ k ^ (8 * j) * 43 ^ (2 ^ j) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, mul_pow, ← pow_mul,
    mul_comm j 8]
  exact Nat.mul_le_mul_left _ (prod_u_bound j)

lemma F_eq (k : ℕ) : F k = (E148.Sols k 1 0).ncard := by
  unfold F E148.Sols
  congr 1
  ext S
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun n hn => Nat.pos_of_ne_zero (fun h => h2 (h ▸ hn)), h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun h => (lt_irrefl 0 (h2 0 h)), h3⟩

lemma ncard_le {k : ℕ} {B : ℝ} (hB : E148.Bd k 1 0 B) (hB0 : 0 ≤ B) :
    ((E148.Sols k 1 0).ncard : ℝ) ≤ B := by
  by_cases hf : (E148.Sols k 1 0).Finite
  · rw [Set.ncard_eq_toFinset_card _ hf]
    exact hB _ (fun S hS => by simpa using hS)
  · rw [Set.Infinite.ncard hf]; simpa using hB0

lemma c_lt : 25.3 * Real.log 43 / 2048 < Real.log (u 3) / (5 * 2 ^ (3 + 1)) := by
  have h1 : (43 : ℕ) ^ 253 < 42 ^ 256 := by norm_num
  have h1' : ((43 : ℝ)) ^ 253 < (42 : ℝ) ^ 256 := by exact_mod_cast h1
  have h2 := Real.log_lt_log (by positivity) h1'
  rw [Real.log_pow, Real.log_pow] at h2
  have hu : (u 3 : ℝ) = 42 := by norm_num [u]
  rw [hu]
  push_cast at h2
  norm_num
  linarith

lemma asym (A δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, A + 25.16 * (k : ℝ) ^ 2 ≤ δ * 2 ^ k := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)
  set B : ℝ := |A| + 25.16 with hBdef
  have hB : 0 < B := by positivity
  have hev := (tendsto_order.1 t).2 (δ / B) (by positivity)
  filter_upwards [hev, eventually_ge_atTop 1] with k hk hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_lt_div_iff₀ h2k hB] at hk
  have hA : A ≤ |A| * (k : ℝ) ^ 2 := by
    nlinarith [le_abs_self A, abs_nonneg A]
  nlinarith

end R0022

theorem R0022.proved : R0022.Claim := by
  intro hR8 hPre
  obtain ⟨K, hK, hR⟩ := hR8
  set δ : ℝ := 0.14 * Real.log 43 / 2048 with hδdef
  have h43 : 0 < Real.log 43 := Real.log_pos (by norm_num)
  have hδ : 0 < δ := by positivity
  refine ⟨25.3 * Real.log 43 / 2048, 3, R0022.c_lt, ?_⟩
  have hev := R0022.asym (Real.log K) δ hδ
  rw [Filter.eventually_atTop] at hev ⊢
  obtain ⟨N, hN⟩ := hev
  refine ⟨N + 8, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 8 := ⟨k - 8, by omega⟩
  have hNk := hN (j + 8) (by omega)
  set W : ℕ := ∏ l ∈ Finset.range j, ((j + 8) * u l) with hWdef
  have hW : 0 < W := Finset.prod_pos (fun l _ => Nat.mul_pos (by omega) (R0022.u_pos l))
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  set M : ℝ := K * (W : ℝ) ^ (24.16 : ℝ) with hMdef
  have hM : 0 ≤ M := by positivity
  have hB := hPre 8 j (by norm_num) M hM (fun a N' ha hN' hNW => by
    intro S hS
    refine le_trans (hR a N' ha hN' S hS) ?_
    apply mul_le_mul_of_nonneg_left _ hK.le
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hNW) (by norm_num))
  have hF : (F (j + 8) : ℝ) ≤ W * M := by
    rw [R0022.F_eq]; exact R0022.ncard_le hB (by positivity)
  have hlogW : 8 * Real.log W ≤ 8 * j * Real.log ((j : ℝ) + 8) + 2 ^ j * Real.log 43 := by
    have h0 := R0022.W_bound (j + 8) j
    have h' : ((W : ℝ)) ^ 8 ≤ (((j + 8 : ℕ) : ℝ)) ^ (8 * j) * (43 : ℝ) ^ (2 ^ j) := by
      exact_mod_cast h0
    have h3 := Real.log_le_log (by positivity) h'
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow] at h3
    push_cast at h3 ⊢
    linarith
  have hjk : (j : ℝ) * Real.log ((j : ℝ) + 8) ≤ ((j : ℝ) + 8) ^ 2 := by
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have h0 : 0 ≤ Real.log ((j : ℝ) + 8) := Real.log_nonneg (by linarith)
    have h1 : Real.log ((j : ℝ) + 8) ≤ (j : ℝ) + 8 := Real.log_le_self (by positivity)
    nlinarith
  by_cases hF0 : F (j + 8) = 0
  · rw [hF0]; simp; positivity
  have hF1 : (0 : ℝ) < F (j + 8) := by exact_mod_cast Nat.pos_of_ne_zero hF0
  have hlog : Real.log (F (j + 8)) ≤ Real.log W + Real.log K + 24.16 * Real.log W := by
    calc Real.log (F (j + 8)) ≤ Real.log (W * M) := Real.log_le_log hF1 hF
      _ = Real.log W + Real.log K + 24.16 * Real.log W := by
        rw [hMdef, Real.log_mul hWr.ne' (by positivity), Real.log_mul hK.ne' (by positivity),
          Real.log_rpow hWr]
        ring
  have hpow : (2 : ℝ) ^ (j + 8) = 2 ^ j * 256 := by rw [pow_add]; norm_num
  push_cast at hNk
  rw [hpow] at hNk ⊢
  rw [hδdef] at hNk
  linarith

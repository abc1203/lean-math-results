module

public import Erdos148.Statement
public import Erdos148.P.Final2

@[expose] public section

open Erdos148

namespace Sixth4

/-- The final estimate: given `c` above `(1/6)·sup log u_n / 2^(n+1)` by a margin `ε`, there are
`r ≥ 5` and `δ > 0` such that, with `E = (8/3+δ)·2^(r-5)`, for every `K > 0` eventually
`log K + (1+E)(k log k + Σ_{l<k-r} log u_l) ≤ c 2^k`. -/
def Claim : Prop :=
  ∀ c : ℝ, (∃ ε > 0, ∀ n : ℕ, Real.log (u n) / (6 * 2 ^ (n + 1)) + ε ≤ c) →
    ∃ r : ℕ, 5 ≤ r ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℝ, 0 < K → ∀ᶠ k : ℕ in Filter.atTop,
      Real.log K + (1 + (8 / 3 + δ) * 2 ^ (r - 5)) *
        ((k : ℝ) * Real.log k + ∑ l ∈ Finset.range (k - r), Real.log (u l)) ≤ c * 2 ^ k

end Sixth4

namespace Sixth4

lemma sum_bound (L : ℝ) (hl : ∀ l : ℕ, Real.log (u l) ≤ L * 2 ^ (l + 1)) (m : ℕ) :
    ∑ l ∈ Finset.range m, Real.log (u l) ≤ L * (2 ^ (m + 1) - 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have := hl m
    have e : (2:ℝ) ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
    rw [e]
    linarith

lemma u_pos : ∀ l, 1 ≤ u l
  | 0 => by simp [u]
  | l + 1 => by
    have := u_pos l
    simp only [u]
    nlinarith

lemma klogk (k : ℕ) : (k : ℝ) * Real.log k ≤ (k : ℝ) ^ 2 := by
  have h0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : Real.log k ≤ k := Real.log_le_self h0
  nlinarith

theorem main : Claim := by
  intro c ⟨ε, hε, h⟩
  have h0 := h 0
  simp [u] at h0
  have hc : 0 < c := by linarith
  have hl : ∀ l : ℕ, Real.log (u l) ≤ 6 * (c - ε) * 2 ^ (l + 1) := by
    intro l
    have := h l
    have hp : (0:ℝ) < 6 * 2 ^ (l + 1) := by positivity
    have h2 : Real.log (u l) / (6 * 2 ^ (l + 1)) ≤ c - ε := by linarith
    rw [div_le_iff₀ hp] at h2
    linarith
  have hu0 : ∀ l : ℕ, 0 ≤ Real.log (u l) := fun l =>
    Real.log_nonneg (by exact_mod_cast u_pos l)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (48 * c / ε) (by norm_num : (1:ℝ) < 2)
  refine ⟨n + 5, by omega, 2 * ε / (3 * c), by positivity, ?_⟩
  intro K hK
  simp only [Nat.add_sub_cancel]
  set P : ℝ := (2:ℝ) ^ n with hP
  set δ : ℝ := 2 * ε / (3 * c) with hδ
  have hPpos : 0 < P := by positivity
  have hδc : δ * c = 2 * ε / 3 := by rw [hδ]; field_simp
  have hPε : 48 * c ≤ P * ε := by
    have := (div_lt_iff₀ hε).mp hn
    linarith
  set E : ℝ := 1 + (8 / 3 + δ) * P with hE
  have hEpos : 0 < E := by positivity
  set M : ℝ := E / 23 with hM
  have hMpos : 0 < M := by positivity
  have hA := PFin2.asym (Real.log K / M) ((ε / 2) / M) (by positivity)
  filter_upwards [hA, Filter.eventually_ge_atTop (n + 5)] with k hk hkr
  obtain ⟨m, rfl⟩ : ∃ m, k = m + (n + 5) := ⟨k - (n + 5), by omega⟩
  rw [Nat.add_sub_cancel]
  have hS := sum_bound (6 * (c - ε)) hl m
  have hS2 : ∑ l ∈ Finset.range m, Real.log (u l) ≤ 6 * (c - ε) * 2 ^ (m + 1) := by
    have : 0 ≤ c - ε := by linarith
    nlinarith
  have hkl := klogk (m + (n + 5))
  -- asymptotic part
  have hA2 : Real.log K + E * ((((m + (n + 5) : ℕ) : ℝ)) ^ 2) ≤ (ε / 2) * 2 ^ (m + (n + 5)) := by
    have := mul_le_mul_of_nonneg_left hk hMpos.le
    have e1 : M * (Real.log K / M + 23 * (((m + (n + 5) : ℕ) : ℝ)) ^ 2)
        = Real.log K + E * ((((m + (n + 5) : ℕ) : ℝ)) ^ 2) := by
      rw [hM]; field_simp
    have e2 : M * (ε / 2 / M * 2 ^ (m + (n + 5))) = (ε / 2) * 2 ^ (m + (n + 5)) := by
      field_simp
    linarith
  -- main part
  have hpow : (2:ℝ) ^ (m + (n + 5)) = 32 * P * 2 ^ m := by rw [hP]; ring
  have hpow2 : (2:ℝ) ^ (m + 1) = 2 * 2 ^ m := by ring
  have hm : (0:ℝ) < 2 ^ m := by positivity
  have hmain : E * (6 * (c - ε) * 2 ^ (m + 1)) ≤ (c - ε / 2) * 2 ^ (m + (n + 5)) := by
    rw [hpow, hpow2, hE]
    have key : (1 + (8 / 3 + δ) * P) * (12 * (c - ε)) ≤ (c - ε / 2) * (32 * P) := by
      have hδpos : 0 < δ := by positivity
      have hce : 0 ≤ c - ε := by linarith
      have t1 : 12 * δ * P * (c - ε) ≤ 8 * ε * P := by
        have : δ * (c - ε) ≤ δ * c := by nlinarith
        nlinarith
      nlinarith
    have := mul_le_mul_of_nonneg_right key hm.le
    nlinarith
  have hS3 : E * ∑ l ∈ Finset.range m, Real.log (u l) ≤ E * (6 * (c - ε) * 2 ^ (m + 1)) :=
    mul_le_mul_of_nonneg_left hS2 hEpos.le
  have hk3 : E * (((m + (n + 5) : ℕ) : ℝ) * Real.log ((m + (n + 5) : ℕ) : ℝ))
      ≤ E * ((((m + (n + 5) : ℕ) : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hkl hEpos.le
  rw [mul_add]
  linarith

end Sixth4

theorem Sixth4.proved : Sixth4.Claim := Sixth4.main

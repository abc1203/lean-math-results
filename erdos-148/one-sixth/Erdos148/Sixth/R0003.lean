module

public import Erdos148.Sixth.Chain
public import Erdos148.P.BdLemmas

@[expose] public section

open Erdos148

namespace Sixth3

/-- Prefix counting in log form: if every `r`-term count of `a/N` is at most `K N^E` (`K ≥ 1`,
`E ≥ 0`), then `log f(k) ≤ log K + (1+E)(k log k + Σ_{l<k-r} log u_l)` for every `k ≥ r`. -/
def Claim : Prop :=
  ∀ (r : ℕ) (E K : ℝ), 1 ≤ r → 1 ≤ K → 0 ≤ E →
    (∀ a N : ℕ, 0 < a → 0 < N → E148.Bd r ((a : ℚ) / N) 0 (K * (N : ℝ) ^ E)) →
    ∀ k : ℕ, r ≤ k → Real.log (f k) ≤
      Real.log K + (1 + E) * ((k : ℝ) * Real.log k + ∑ l ∈ Finset.range (k - r), Real.log (u l))

end Sixth3

namespace Sixth3Aux

theorem u_pos' (l : ℕ) : 0 < Erdos148.u l := by
  rw [← SixthChain.u_eq]; exact PFin2.u_pos l

theorem log_u_nonneg (l : ℕ) : 0 ≤ Real.log (Erdos148.u l : ℝ) :=
  Real.log_nonneg (by exact_mod_cast u_pos' l)

end Sixth3Aux

open Sixth3Aux in
theorem Sixth3.proved : Sixth3.Claim := by
  intro r E K hr hK hE hB k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsub : j + r - r = j := Nat.add_sub_cancel j r
  rw [hsub]
  set Wn : ℕ := ∏ l ∈ Finset.range j, ((j + r) * u l) with hWn
  set W : ℝ := (Wn : ℝ) with hW
  have hWeq : W = ∏ l ∈ Finset.range j, (((j + r : ℕ) : ℝ) * (Erdos148.u l : ℝ)) := by
    rw [hW, hWn]; push_cast
    refine Finset.prod_congr rfl (fun l _ => ?_)
    rw [SixthChain.u_eq]
  have hjr : (0 : ℝ) < ((j + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j + r)
  have hWpos : 0 < W := by
    rw [hWeq]
    exact Finset.prod_pos (fun l _ => mul_pos hjr (by exact_mod_cast u_pos' l))
  have hK0 : 0 < K := by linarith
  set M : ℝ := K * W ^ E with hM
  have hMpos : 0 < M := mul_pos hK0 (Real.rpow_pos_of_pos hWpos E)
  have hBd : E148.Bd (j + r) 1 0 (W * M) := by
    refine SixthChain.prefix' r j hr M hMpos.le (fun a N ha hN hNW => ?_)
    refine E148.bd_mono (hB a N ha hN) ?_
    refine mul_le_mul_of_nonneg_left ?_ hK0.le
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by rw [hW]; exact_mod_cast hNW) hE
  have hf : ((f (j + r) : ℕ) : ℝ) ≤ W * M := by
    rw [← SixthChain.f_eq, PFin2.f_eq]
    exact PFin2.ncard_le hBd (mul_pos hWpos hMpos).le
  -- log W bound
  have hlogW : Real.log W ≤
      ((j + r : ℕ) : ℝ) * Real.log ((j + r : ℕ) : ℝ) +
        ∑ l ∈ Finset.range j, Real.log (Erdos148.u l : ℝ) := by
    rw [hWeq, Real.log_prod (fun l _ => (mul_pos hjr (by exact_mod_cast u_pos' l)).ne')]
    rw [Finset.sum_congr rfl (fun l _ => Real.log_mul hjr.ne'
      (by exact_mod_cast (u_pos' l).ne'))]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hlog0 : 0 ≤ Real.log ((j + r : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ j + r))
    have : (j : ℝ) ≤ ((j + r : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ j + r)
    nlinarith
  have hS0 : 0 ≤ ∑ l ∈ Finset.range j, Real.log (Erdos148.u l : ℝ) :=
    Finset.sum_nonneg (fun l _ => log_u_nonneg l)
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hlog0 : 0 ≤ Real.log ((j + r : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ j + r))
  have hkl : 0 ≤ ((j + r : ℕ) : ℝ) * Real.log ((j + r : ℕ) : ℝ) := mul_nonneg hjr.le hlog0
  rcases Nat.eq_zero_or_pos (f (j + r)) with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
    have : 0 ≤ (1 + E) * (((j + r : ℕ) : ℝ) * Real.log ((j + r : ℕ) : ℝ) +
        ∑ l ∈ Finset.range j, Real.log (Erdos148.u l : ℝ)) := by positivity
    linarith
  · have hfpos : (0 : ℝ) < ((f (j + r) : ℕ) : ℝ) := by exact_mod_cast hpos
    have h1 : Real.log ((f (j + r) : ℕ) : ℝ) ≤ Real.log (W * M) := Real.log_le_log hfpos hf
    have h2 : Real.log (W * M) = Real.log K + (1 + E) * Real.log W := by
      rw [hM, Real.log_mul hWpos.ne' hMpos.ne', Real.log_mul hK0.ne'
        (Real.rpow_pos_of_pos hWpos E).ne', Real.log_rpow hWpos]
      ring
    have h3 : (1 + E) * Real.log W ≤ (1 + E) * (((j + r : ℕ) : ℝ) * Real.log ((j + r : ℕ) : ℝ) +
        ∑ l ∈ Finset.range j, Real.log (Erdos148.u l : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogW (by linarith)
    linarith

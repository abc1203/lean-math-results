module

public import HybridJacobsthal.Defs
public import HybridJacobsthal.R0001

@[expose] public section

open Classical

namespace R0002

/-- Martingale exponential-moment bound (L61 (a)) in finite recursive form.
Exposure order: the inserted prime first. -/
def Claim : Prop :=
  R0001.Claim →
  ∀ (W : Finset ℕ) (J : ℝ) (T : Finset ℕ), (∀ t ∈ T, 1 ≤ t) →
    (W.card : ℝ) ≤ J →
    (∀ t ∈ T, ∀ r : ℕ, ((W.filter fun n => n % t = r).card : ℝ) ≤ J / t + 1) →
    ∀ s : ℝ, (∀ t ∈ T, |s| * (J / t + 1) ≤ 1) →
    ∀ A ⊆ W,
      ∑ a ∈ HJ.sysT T, Real.exp (s * ((HJ.sift T a A : ℝ) - A.card * HJ.V T)) ≤
        (HJ.sysT T).card * Real.exp (s ^ 2 * ∑ t ∈ T, (J / t + 1) * (J / t))

end R0002

namespace R0002H

/-- One exposure step: averaging over the class `c` of the inserted modulus `t`. -/
theorem step (t : ℕ) (ht : 1 ≤ t) (W A : Finset ℕ) (hA : A ⊆ W) (J : ℝ)
    (hWJ : (W.card : ℝ) ≤ J)
    (hres : ∀ r : ℕ, ((W.filter fun n => n % t = r).card : ℝ) ≤ J / t + 1)
    (s : ℝ) (hs : |s| * (J / t + 1) ≤ 1) (V : ℝ) (hV0 : 0 ≤ V) (hV1 : V ≤ 1) :
    ∑ c ∈ Finset.range t, Real.exp (s * ((((A.filter fun n => n % t ≠ c).card : ℝ)
        - A.card * (1 - 1 / (t : ℝ))) * V)) ≤
      t * Real.exp (s ^ 2 * ((J / t + 1) * (J / t))) := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hcard : ∀ c, ((A.filter fun n => n % t ≠ c).card : ℝ)
      = A.card - ((A.filter fun n => n % t = c).card : ℝ) := by
    intro c
    have := Finset.card_filter_add_card_filter_not (s := A) (fun n => n % t = c)
    have h' : ((A.filter fun n => n % t = c).card : ℝ)
        + ((A.filter fun n => n % t ≠ c).card : ℝ) = A.card := by exact_mod_cast this
    linarith
  have hsum : ∑ c ∈ Finset.range t, ((A.filter fun n => n % t = c).card : ℝ) = A.card := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun n => n % t) (s := A)
      (t := Finset.range t)
      (fun x _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ ht)))
    exact_mod_cast this.symm
  have hAJ : (A.card : ℝ) ≤ J := le_trans (by exact_mod_cast Finset.card_le_card hA) hWJ
  have hJ0 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hAJ
  have hJ1 : 0 ≤ J / t + 1 := by positivity
  have hr0 : ∀ c, (0 : ℝ) ≤ ((A.filter fun n => n % t = c).card : ℝ) := fun c => Nat.cast_nonneg _
  have hrle : ∀ c, ((A.filter fun n => n % t = c).card : ℝ) ≤ J / t + 1 := fun c =>
    le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hA)) (hres c)
  have hm0 : (0 : ℝ) ≤ A.card / t := by positivity
  have hmle : (A.card : ℝ) / t ≤ J / t := div_le_div_of_nonneg_right hAJ htpos.le
  have htm : (t : ℝ) * (A.card / t) = A.card := by field_simp
  have htJ : (t : ℝ) * (J / t) = J := by field_simp
  have hx : ∀ c, s * ((((A.filter fun n => n % t ≠ c).card : ℝ) - A.card * (1 - 1 / (t : ℝ))) * V)
      = s * ((A.card / t - ((A.filter fun n => n % t = c).card : ℝ)) * V) := by
    intro c; rw [hcard c]; ring
  rw [Finset.sum_congr rfl (fun c _ => by rw [hx c])]
  generalize hrdef : (fun c => ((A.filter fun n => n % t = c).card : ℝ)) = r at *
  have hr : ∀ c, ((A.filter fun n => n % t = c).card : ℝ) = r c := fun c => by rw [← hrdef]
  simp only [hr] at hsum hr0 hrle ⊢
  generalize hmdef : (A.card : ℝ) / t = m at *
  have hbound : ∀ c, |s * ((m - r c) * V)| ≤ 1 := by
    intro c
    rw [abs_mul, abs_mul, abs_of_nonneg hV0]
    have h1 : |m - r c| ≤ J / t + 1 := by
      rw [abs_le]; constructor <;> linarith [hr0 c, hrle c]
    have h2 : |m - r c| * V ≤ (J / t + 1) * 1 := mul_le_mul h1 hV1 hV0 hJ1
    calc |s| * (|m - r c| * V) ≤ |s| * ((J / t + 1) * 1) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg s)
      _ = |s| * (J / t + 1) := by ring
      _ ≤ 1 := hs
  have hexp : ∀ c, Real.exp (s * ((m - r c) * V)) ≤
      1 + s * ((m - r c) * V) + (s * ((m - r c) * V)) ^ 2 := by
    intro c
    have := Real.abs_exp_sub_one_sub_id_le (hbound c)
    have := (abs_le.1 this).2
    linarith
  have hlin : ∑ c ∈ Finset.range t, s * ((m - r c) * V) = 0 := by
    calc ∑ c ∈ Finset.range t, s * ((m - r c) * V)
        = ∑ c ∈ Finset.range t, (s * V * m - s * V * r c) :=
          Finset.sum_congr rfl (fun c _ => by ring)
      _ = t * (s * V * m) - s * V * ∑ c ∈ Finset.range t, r c := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Finset.mul_sum]
      _ = 0 := by rw [hsum]; linear_combination (s * V) * htm
  have hquad : ∑ c ∈ Finset.range t, (s * ((m - r c) * V)) ^ 2 ≤ s ^ 2 * ((J / t + 1) * J) := by
    have hV2 : V ^ 2 ≤ 1 := by nlinarith
    have h1 : ∀ c, (s * ((m - r c) * V)) ^ 2 ≤ s ^ 2 * (m - r c) ^ 2 := by
      intro c
      have h0 : 0 ≤ s ^ 2 * (m - r c) ^ 2 := by positivity
      calc (s * ((m - r c) * V)) ^ 2 = s ^ 2 * (m - r c) ^ 2 * V ^ 2 := by ring
        _ ≤ s ^ 2 * (m - r c) ^ 2 * 1 := mul_le_mul_of_nonneg_left hV2 h0
        _ = s ^ 2 * (m - r c) ^ 2 := by ring
    have h2 : ∑ c ∈ Finset.range t, (m - r c) ^ 2
        = ∑ c ∈ Finset.range t, (r c) ^ 2 - t * m ^ 2 := by
      calc ∑ c ∈ Finset.range t, (m - r c) ^ 2
          = ∑ c ∈ Finset.range t, ((r c) ^ 2 - 2 * m * r c + m ^ 2) :=
            Finset.sum_congr rfl (fun c _ => by ring)
        _ = ∑ c ∈ Finset.range t, (r c) ^ 2 - 2 * m * ∑ c ∈ Finset.range t, r c + t * m ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
        _ = ∑ c ∈ Finset.range t, (r c) ^ 2 - t * m ^ 2 := by
            rw [hsum]; linear_combination (2 * m) * htm
    have h3 : ∑ c ∈ Finset.range t, (r c) ^ 2 ≤ (J / t + 1) * A.card := by
      rw [← hsum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro c _
      nlinarith [mul_nonneg (hr0 c) (sub_nonneg.2 (hrle c))]
    have h4 : (J / t + 1) * (A.card : ℝ) ≤ (J / t + 1) * J := mul_le_mul_of_nonneg_left hAJ hJ1
    have h5 : 0 ≤ (t : ℝ) * m ^ 2 := by positivity
    calc ∑ c ∈ Finset.range t, (s * ((m - r c) * V)) ^ 2
        ≤ ∑ c ∈ Finset.range t, s ^ 2 * (m - r c) ^ 2 := Finset.sum_le_sum (fun c _ => h1 c)
      _ = s ^ 2 * ∑ c ∈ Finset.range t, (m - r c) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ s ^ 2 * ((J / t + 1) * J) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
          rw [h2]; linarith
  calc ∑ c ∈ Finset.range t, Real.exp (s * ((m - r c) * V))
      ≤ ∑ c ∈ Finset.range t, (1 + s * ((m - r c) * V) + (s * ((m - r c) * V)) ^ 2) :=
        Finset.sum_le_sum (fun c _ => hexp c)
    _ = t + ∑ c ∈ Finset.range t, s * ((m - r c) * V)
          + ∑ c ∈ Finset.range t, (s * ((m - r c) * V)) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one]
    _ ≤ t + 0 + s ^ 2 * ((J / t + 1) * J) := by rw [hlin]; linarith [hquad]
    _ = t * (s ^ 2 * ((J / t + 1) * (J / t)) + 1) := by
        linear_combination (-(s ^ 2 * (J / t + 1))) * htJ
    _ ≤ t * Real.exp (s ^ 2 * ((J / t + 1) * (J / t))) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) htpos.le

theorem main (h1 : R0001.Claim) (W : Finset ℕ) (J : ℝ) (hWJ : (W.card : ℝ) ≤ J) (s : ℝ)
    (T : Finset ℕ) :
    (∀ t ∈ T, 1 ≤ t) →
    (∀ t ∈ T, ∀ r : ℕ, ((W.filter fun n => n % t = r).card : ℝ) ≤ J / t + 1) →
    (∀ t ∈ T, |s| * (J / t + 1) ≤ 1) →
    ∀ A ⊆ W,
      ∑ a ∈ HJ.sysT T, Real.exp (s * ((HJ.sift T a A : ℝ) - A.card * HJ.V T)) ≤
        (HJ.sysT T).card * Real.exp (s ^ 2 * ∑ t ∈ T, (J / t + 1) * (J / t)) := by
  induction T using Finset.induction_on with
  | empty =>
    intro _ _ _ A _
    apply le_of_eq
    simp [HJ.sift, HJ.V]
  | insert t T htT ih =>
    intro hpos hres hs A hA
    have htT' : ∀ u ∈ T, u ≠ t := fun u hu h => htT (h ▸ hu)
    have ht1 : 1 ≤ t := hpos t (Finset.mem_insert_self t T)
    have ihA := fun (A' : Finset ℕ) (hA' : A' ⊆ W) =>
      ih (fun u hu => hpos u (Finset.mem_insert_of_mem hu))
        (fun u hu => hres u (Finset.mem_insert_of_mem hu))
        (fun u hu => hs u (Finset.mem_insert_of_mem hu)) A' hA'
    have hsift : ∀ (a : ℕ → ℕ) (c : ℕ),
        HJ.sift (insert t T) (Function.update a t c) A
          = HJ.sift T a (A.filter fun n => n % t ≠ c) := by
      intro a c
      unfold HJ.sift
      congr 1
      ext n
      simp only [Finset.mem_filter, Finset.forall_mem_insert, Function.update_self]
      constructor
      · rintro ⟨hn, h0, h⟩
        exact ⟨⟨hn, h0⟩, fun u hu => by
          have := h u hu; rwa [Function.update_of_ne (htT' u hu)] at this⟩
      · rintro ⟨⟨hn, h0⟩, h⟩
        exact ⟨hn, h0, fun u hu => by rw [Function.update_of_ne (htT' u hu)]; exact h u hu⟩
    have hV : HJ.V (insert t T) = (1 - 1 / (t : ℝ)) * HJ.V T := by
      unfold HJ.V; rw [Finset.prod_insert htT]
    have hcardT : ((HJ.sysT (insert t T)).card : ℝ) = t * (HJ.sysT T).card := by
      rw [h1.1, h1.1, Finset.prod_insert htT]
    have hfac : ∀ u ∈ T, 0 ≤ 1 - 1 / (u : ℝ) ∧ 1 - 1 / (u : ℝ) ≤ 1 := by
      intro u hu
      have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hpos u (Finset.mem_insert_of_mem hu)
      have : 1 / (u : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hu1
      have : 0 ≤ 1 / (u : ℝ) := by positivity
      constructor <;> linarith
    have hV0 : 0 ≤ HJ.V T := Finset.prod_nonneg (fun u hu => (hfac u hu).1)
    have hV1 : HJ.V T ≤ 1 :=
      Finset.prod_le_one₀ (fun u hu => (hfac u hu).1) (fun u hu => (hfac u hu).2)
    rw [h1.2.2.1 T t htT, Finset.sum_insert htT, hcardT]
    simp_rw [hsift, hV]
    have hNE : 0 ≤ ((HJ.sysT T).card : ℝ) *
        Real.exp (s ^ 2 * ∑ u ∈ T, (J / u + 1) * (J / u)) := by positivity
    have hc : ∀ c ∈ Finset.range t,
        ∑ a ∈ HJ.sysT T, Real.exp (s * ((HJ.sift T a (A.filter fun n => n % t ≠ c) : ℝ)
          - A.card * ((1 - 1 / (t : ℝ)) * HJ.V T))) ≤
        Real.exp (s * ((((A.filter fun n => n % t ≠ c).card : ℝ)
          - A.card * (1 - 1 / (t : ℝ))) * HJ.V T)) *
        (((HJ.sysT T).card : ℝ) * Real.exp (s ^ 2 * ∑ u ∈ T, (J / u + 1) * (J / u))) := by
      intro c _
      have hih := ihA (A.filter fun n => n % t ≠ c) ((Finset.filter_subset _ _).trans hA)
      calc ∑ a ∈ HJ.sysT T, Real.exp (s * ((HJ.sift T a (A.filter fun n => n % t ≠ c) : ℝ)
            - A.card * ((1 - 1 / (t : ℝ)) * HJ.V T)))
          = ∑ a ∈ HJ.sysT T, Real.exp (s * ((((A.filter fun n => n % t ≠ c).card : ℝ)
              - A.card * (1 - 1 / (t : ℝ))) * HJ.V T)) *
            Real.exp (s * ((HJ.sift T a (A.filter fun n => n % t ≠ c) : ℝ)
              - ((A.filter fun n => n % t ≠ c).card : ℝ) * HJ.V T)) :=
            Finset.sum_congr rfl (fun a _ => by rw [← Real.exp_add]; congr 1; ring)
        _ = Real.exp (s * ((((A.filter fun n => n % t ≠ c).card : ℝ)
              - A.card * (1 - 1 / (t : ℝ))) * HJ.V T)) *
            ∑ a ∈ HJ.sysT T, Real.exp (s * ((HJ.sift T a (A.filter fun n => n % t ≠ c) : ℝ)
              - ((A.filter fun n => n % t ≠ c).card : ℝ) * HJ.V T)) := by
            rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
    refine le_trans (Finset.sum_le_sum hc) ?_
    rw [← Finset.sum_mul]
    have hst := step t ht1 W A hA J hWJ (hres t (Finset.mem_insert_self t T)) s
      (hs t (Finset.mem_insert_self t T)) (HJ.V T) hV0 hV1
    calc (∑ c ∈ Finset.range t, Real.exp (s * ((((A.filter fun n => n % t ≠ c).card : ℝ)
            - A.card * (1 - 1 / (t : ℝ))) * HJ.V T))) *
          (((HJ.sysT T).card : ℝ) * Real.exp (s ^ 2 * ∑ u ∈ T, (J / u + 1) * (J / u)))
        ≤ (t * Real.exp (s ^ 2 * ((J / t + 1) * (J / t)))) *
          (((HJ.sysT T).card : ℝ) * Real.exp (s ^ 2 * ∑ u ∈ T, (J / u + 1) * (J / u))) :=
          mul_le_mul_of_nonneg_right hst hNE
      _ = _ := by rw [mul_add, Real.exp_add]; ring

end R0002H

theorem R0002.proved : R0002.Claim := by
  intro h1 W J T hpos hWJ hres s hs A hA
  exact R0002H.main h1 W J hWJ s T hpos hres hs A hA

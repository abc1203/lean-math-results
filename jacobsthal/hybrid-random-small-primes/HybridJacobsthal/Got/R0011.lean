module

public import HybridJacobsthal.Defs
public import HybridJacobsthal.R0001
public import HybridJacobsthal.R0002
public import HybridJacobsthal.R0003
public import HybridJacobsthal.R0004

@[expose] public section

open Classical

namespace R0011

/-- One window, all classes random (L61 (d) for one window), non-asymptotic form.
Fixed part: primes `≤ y` (controlled by the hypothesis `hFL`, a fundamental lemma);
random part: primes in `(y, w]` (martingale tail R0003). -/
def Claim : Prop :=
  R0001.Claim → R0002.Claim → R0003.Claim → R0004.Claim →
  ∀ y w : ℝ, 1 ≤ y → y ≤ w →
  ∀ h d J : ℕ, 1 ≤ d → (∀ t ∈ HJ.primesLE w, Nat.Coprime d t) → 1 ≤ J →
  ∀ η : ℝ, 0 < η → η ≤ 1 →
  (∀ a : ℕ → ℕ, (∀ t ∈ HJ.primesLE y, a t < t) →
      |(HJ.sift (HJ.primesLE y) a (HJ.ap h d J) : ℝ) - J * HJ.V (HJ.primesLE y)| ≤
        η / 2 * J * HJ.V (HJ.primesLE y)) →
    ((((HJ.sysT (HJ.primesLE w)).filter fun a =>
        η * J * HJ.V (HJ.primesLE w) <
          |(HJ.sift (HJ.primesLE w) a (HJ.ap h d J) : ℝ) - J * HJ.V (HJ.primesLE w)|).card : ℝ) ≤
      2 * (HJ.sysT (HJ.primesLE w)).card *
        Real.exp (-((η * J * HJ.V (HJ.primesLE w) / 2) ^ 2 /
          (4 * (2 * (J : ℝ) ^ 2 / y + J * (∑ t ∈ HJ.primesLE w, (1 / (t : ℝ)) + 1))))))

end R0011

namespace R0011H

lemma mem_primesLE (y : ℝ) (t : ℕ) : t ∈ HJ.primesLE y ↔ t ≤ ⌊y⌋₊ ∧ Nat.Prime t := by
  unfold HJ.primesLE
  simp [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

lemma V_pos_le (T : Finset ℕ) (hT : ∀ t ∈ T, 2 ≤ t) : 0 < HJ.V T ∧ HJ.V T ≤ 1 := by
  have hfac : ∀ t ∈ T, 0 < 1 - 1 / (t : ℝ) ∧ 1 - 1 / (t : ℝ) ≤ 1 := by
    intro t ht
    have h2 : (2 : ℝ) ≤ t := by exact_mod_cast hT t ht
    have h3 : 1 / (t : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    have h4 : 0 < 1 / (t : ℝ) := by positivity
    constructor <;> linarith
  exact ⟨Finset.prod_pos (fun t ht => (hfac t ht).1),
    Finset.prod_le_one₀ (fun t ht => (hfac t ht).1.le) (fun t ht => (hfac t ht).2)⟩

lemma sum_inv_sq_Ioc (m : ℕ) (hm : 1 ≤ m) : ∀ N, m ≤ N →
    ∑ t ∈ Finset.Ioc m N, (1 / (t : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / (N : ℝ) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hmN ih =>
    rw [Finset.sum_Ioc_succ_top hmN]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans hm hmN
    have key : 1 / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma sum_inv_sq_tail (S : Finset ℕ) (y : ℝ) (hy : 1 ≤ y) (hS : ∀ t ∈ S, ⌊y⌋₊ < t) :
    ∑ t ∈ S, (1 / (t : ℝ) ^ 2) ≤ 2 / y := by
  have hm : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  have hsub : S ⊆ Finset.Ioc ⌊y⌋₊ (max ⌊y⌋₊ (S.sup id)) := by
    intro t ht
    rw [Finset.mem_Ioc]
    exact ⟨hS t ht, le_trans (Finset.le_sup (f := id) ht) (le_max_right _ _)⟩
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun t : ℕ => 1 / (t : ℝ) ^ 2) (fun t _ _ => by positivity)
  have h2 := sum_inv_sq_Ioc ⌊y⌋₊ hm (max ⌊y⌋₊ (S.sup id)) (le_max_left _ _)
  have h3 : (0 : ℝ) ≤ 1 / ((max ⌊y⌋₊ (S.sup id) : ℕ) : ℝ) := by positivity
  have h4 : 1 / (⌊y⌋₊ : ℝ) ≤ 2 / y := by
    have hy' : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
    have hm1 : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast hm
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    linarith
  linarith

end R0011H

theorem R0011.proved : R0011.Claim := by
  intro h1 h2 h3 h4 y w hy hyw h d J hd hcop hJ η hη hη1 hFL
  set Tf := HJ.primesLE y with hTf
  set Tw := HJ.primesLE w with hTw
  set Tr := Tw \ Tf with hTr
  set W := HJ.ap h d J with hW
  set L := ∑ t ∈ Tw, (1 / (t : ℝ)) with hL
  set σ2 : ℝ := 2 * (J : ℝ) ^ 2 / y + J * (L + 1) with hσ2
  set V := HJ.V Tw with hV
  set lam : ℝ := η * J * V / 2 with hlam
  have hfw : ⌊y⌋₊ ≤ ⌊w⌋₊ := Nat.floor_le_floor hyw
  have hsubf : Tf ⊆ Tw := by
    intro t ht
    rw [hTf, R0011H.mem_primesLE] at ht
    rw [hTw, R0011H.mem_primesLE]
    exact ⟨le_trans ht.1 hfw, ht.2⟩
  have hunion : Tf ∪ Tr = Tw := Finset.union_sdiff_of_subset hsubf
  have hdisj : Disjoint Tf Tr := Finset.disjoint_sdiff
  have hprimeW : ∀ t ∈ Tw, Nat.Prime t := fun t ht => ((R0011H.mem_primesLE w t).1 ht).2
  have hTr_mem : ∀ t ∈ Tr, Nat.Prime t ∧ ⌊y⌋₊ < t ∧ t ∈ Tw := by
    intro t ht
    rw [hTr, Finset.mem_sdiff] at ht
    have hp := hprimeW t ht.1
    refine ⟨hp, ?_, ht.1⟩
    by_contra hc
    exact ht.2 ((R0011H.mem_primesLE y t).2 ⟨not_lt.1 hc, hp⟩)
  have hVf := R0011H.V_pos_le Tf (fun t ht => ((R0011H.mem_primesLE y t).1 ht).2.two_le)
  have hVr := R0011H.V_pos_le Tr (fun t ht => (hTr_mem t ht).1.two_le)
  have hVw := R0011H.V_pos_le Tw (fun t ht => (hprimeW t ht).two_le)
  have hVsplit : V = HJ.V Tf * HJ.V Tr := by
    rw [hV, ← hunion]; unfold HJ.V; exact Finset.prod_union hdisj
  have hVpos : 0 < V := hVw.1
  have hV1 : V ≤ 1 := hVw.2
  have hJpos : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hypos : 0 < y := by linarith
  have hL0 : 0 ≤ L := Finset.sum_nonneg (fun t _ => by positivity)
  have hσpos : 0 < σ2 := by rw [hσ2]; positivity
  have hlampos : 0 < lam := by rw [hlam]; positivity
  -- R0003 hypotheses
  have hsumcond : ∑ t ∈ Tr, ((J : ℝ) / t + 1) * (J / t) ≤ σ2 := by
    have e : ∀ t ∈ Tr, ((J : ℝ) / t + 1) * (J / t)
        = (J : ℝ) ^ 2 * (1 / (t : ℝ) ^ 2) + J * (1 / (t : ℝ)) := by
      intro t ht
      have : (t : ℝ) ≠ 0 := by exact_mod_cast (hTr_mem t ht).1.ne_zero
      field_simp
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hA := R0011H.sum_inv_sq_tail Tr y hy (fun t ht => (hTr_mem t ht).2.1)
    have hB : ∑ t ∈ Tr, (1 / (t : ℝ)) ≤ L :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => (hTr_mem t ht).2.2)
        (fun t _ _ => by positivity)
    have hC : (J : ℝ) ^ 2 * ∑ t ∈ Tr, (1 / (t : ℝ) ^ 2) ≤ (J : ℝ) ^ 2 * (2 / y) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have hD : (J : ℝ) * ∑ t ∈ Tr, (1 / (t : ℝ)) ≤ J * (L + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hE : (J : ℝ) ^ 2 * (2 / y) = 2 * (J : ℝ) ^ 2 / y := by ring
    rw [hσ2]; linarith
  have hadm : ∀ t ∈ Tr, lam * ((J : ℝ) / t + 1) ≤ 2 * σ2 := by
    intro t ht
    have hty : y ≤ t := by
      have h0 := (hTr_mem t ht).2.1
      have h' : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      have h'' : ((⌊y⌋₊ : ℕ) : ℝ) + 1 ≤ t := by exact_mod_cast h0
      linarith
    have hJt : (J : ℝ) / t ≤ J / y := div_le_div_of_nonneg_left (by positivity) hypos hty
    have hlamJ : lam ≤ J / 2 := by
      rw [hlam]
      have : η * V ≤ 1 := by nlinarith
      nlinarith
    have h0 : 0 ≤ (J : ℝ) / t + 1 := by positivity
    calc lam * ((J : ℝ) / t + 1) ≤ (J / 2) * (J / y + 1) :=
          mul_le_mul hlamJ (by linarith) h0 (by positivity)
      _ ≤ 2 * σ2 := by
        rw [hσ2]
        have hid : 2 * (2 * (J : ℝ) ^ 2 / y + J * (L + 1)) - (J / 2) * (J / y + 1)
            = (7 / 2) * (J * (J / y)) + 2 * J * L + (3 / 2) * J := by ring
        have : 0 ≤ (7 / 2) * ((J : ℝ) * (J / y)) + 2 * J * L + (3 / 2) * J := by positivity
        linarith
  have hWcard : (W.card : ℝ) ≤ (J : ℝ) := by rw [hW, h4.1 h d J hd]
  have hres : ∀ t ∈ Tr, ∀ r : ℕ, ((W.filter fun n => n % t = r).card : ℝ) ≤ (J : ℝ) / t + 1 :=
    fun t ht r => (h4.2 h d J t hd (hTr_mem t ht).1.one_lt.le (hcop t (hTr_mem t ht).2.2)).1 r
  -- a bad combined system gives a large deviation for the random part
  have hkey : ∀ a1 ∈ HJ.sysT Tf, ∀ a2 : ℕ → ℕ,
      η * J * V < |(HJ.sift Tw (fun n => if n ∈ Tf then a1 n else a2 n) W : ℝ) - J * V| →
      lam ≤ |(HJ.sift Tr a2 (W.filter fun n => ∀ t ∈ Tf, n % t ≠ a1 t) : ℝ) -
        ((W.filter fun n => ∀ t ∈ Tf, n % t ≠ a1 t).card : ℝ) * HJ.V Tr| := by
    intro a1 ha1 a2 hbad
    have hsift : HJ.sift Tw (fun n => if n ∈ Tf then a1 n else a2 n) W =
        HJ.sift Tr a2 (W.filter fun n => ∀ t ∈ Tf, n % t ≠ a1 t) := by
      unfold HJ.sift
      rw [Finset.filter_filter]
      congr 1
      apply Finset.filter_congr
      intro n _
      constructor
      · intro hn
        refine ⟨fun t ht => ?_, fun t ht => ?_⟩
        · have := hn t (hsubf ht); simpa only [ht, if_true] using this
        · have htf : t ∉ Tf := (Finset.mem_sdiff.1 ht).2
          have := hn t (Finset.mem_sdiff.1 ht).1; simpa only [htf, if_false] using this
      · rintro ⟨hf, hr⟩ t ht
        by_cases htf : t ∈ Tf
        · simp only [htf, if_true]; exact hf t htf
        · simp only [htf, if_false]; exact hr t (Finset.mem_sdiff.2 ⟨ht, htf⟩)
    have hA : |(HJ.sift Tf a1 W : ℝ) - J * HJ.V Tf| ≤ η / 2 * J * HJ.V Tf :=
      hFL a1 (h1.2.1 Tf a1 ha1).1
    have hAc : ((W.filter fun n => ∀ t ∈ Tf, n % t ≠ a1 t).card : ℝ) = HJ.sift Tf a1 W := rfl
    rw [hsift] at hbad
    rw [hAc]
    have hVr0 : 0 < HJ.V Tr := hVr.1
    have h5 : |(HJ.sift Tf a1 W : ℝ) * HJ.V Tr - J * V| ≤ lam := by
      rw [hVsplit, show (HJ.sift Tf a1 W : ℝ) * HJ.V Tr - J * (HJ.V Tf * HJ.V Tr)
          = ((HJ.sift Tf a1 W : ℝ) - J * HJ.V Tf) * HJ.V Tr by ring, abs_mul,
        abs_of_pos hVr0, hlam, hVsplit]
      have := mul_le_mul_of_nonneg_right hA hVr0.le
      linarith
    have h6 := abs_sub_le
      (HJ.sift Tr a2 (W.filter fun n => ∀ t ∈ Tf, n % t ≠ a1 t) : ℝ)
      ((HJ.sift Tf a1 W : ℝ) * HJ.V Tr) (J * V)
    have h7 : η * J * V = 2 * lam := by rw [hlam]; ring
    linarith
  have hR3 : ∀ a1 ∈ HJ.sysT Tf,
      (((HJ.sysT Tr).filter fun a2 =>
        lam ≤ |(HJ.sift Tr a2 (W.filter fun n => ∀ t ∈ Tf, n % t ≠ a1 t) : ℝ) -
          ((W.filter fun n => ∀ t ∈ Tf, n % t ≠ a1 t).card : ℝ) * HJ.V Tr|).card : ℝ) ≤
        2 * (HJ.sysT Tr).card * Real.exp (-(lam ^ 2 / (4 * σ2))) := by
    intro a1 _
    exact h3 h1 h2 W (J : ℝ) Tr (fun t ht => (hTr_mem t ht).1.one_lt.le) hWcard hres lam σ2
      hlampos hσpos hsumcond hadm _ (Finset.filter_subset _ _)
  have hcount : ∀ (S : Finset (ℕ → ℕ)) (p : (ℕ → ℕ) → Prop) [DecidablePred p],
      ((S.filter p).card : ℝ) = ∑ a ∈ S, (if p a then (1 : ℝ) else 0) := by
    intro S p _; rw [Finset.sum_boole]
  have hcardw : ((HJ.sysT Tw).card : ℝ) = (HJ.sysT Tf).card * (HJ.sysT Tr).card := by
    rw [h1.1 Tw, h1.1 Tf, h1.1 Tr, ← hunion, Finset.prod_union hdisj]
  rw [hcount]
  have hsplit := h1.2.2.2 Tf Tr hdisj
    (fun a => if η * J * V < |(HJ.sift Tw a W : ℝ) - J * V| then (1 : ℝ) else 0)
  rw [hunion] at hsplit
  refine le_trans (le_of_eq hsplit) ?_
  calc ∑ a1 ∈ HJ.sysT Tf, ∑ a2 ∈ HJ.sysT Tr,
        (fun a => if η * J * V < |(HJ.sift Tw a W : ℝ) - J * V| then (1 : ℝ) else 0)
          (fun n => if n ∈ Tf then a1 n else a2 n)
      ≤ ∑ a1 ∈ HJ.sysT Tf, 2 * ((HJ.sysT Tr).card : ℝ) * Real.exp (-(lam ^ 2 / (4 * σ2))) := by
        apply Finset.sum_le_sum
        intro a1 ha1
        calc _ ≤ ∑ a2 ∈ HJ.sysT Tr,
              (if lam ≤ |(HJ.sift Tr a2 (W.filter fun n => ∀ t ∈ Tf, n % t ≠ a1 t) : ℝ) -
                ((W.filter fun n => ∀ t ∈ Tf, n % t ≠ a1 t).card : ℝ) * HJ.V Tr|
                then (1 : ℝ) else 0) := by
              apply Finset.sum_le_sum
              intro a2 _
              simp only []
              split_ifs with hP hQ
              · exact le_rfl
              · exact absurd (hkey a1 ha1 a2 hP) hQ
              · norm_num
              · exact le_rfl
          _ = _ := (hcount _ _).symm
          _ ≤ _ := hR3 a1 ha1
    _ = 2 * ((HJ.sysT Tw).card : ℝ) * Real.exp (-(lam ^ 2 / (4 * σ2))) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardw]; ring

module

public import HybridJacobsthal.Defs
public import HybridJacobsthal.R0001
public import HybridJacobsthal.R0002
public import HybridJacobsthal.R0003
public import HybridJacobsthal.R0004
public import HybridJacobsthal.R0005
public import HybridJacobsthal.R0006
public import HybridJacobsthal.R0007
public import HybridJacobsthal.R0008
public import HybridJacobsthal.R0009
public import HybridJacobsthal.R0010
public import HybridJacobsthal.R0011

@[expose] public section

open Classical Filter

namespace R0012

/-- L62 per window, asymptotic form: with `w = z^θ`, every AP of length `J ≥ z^δ` whose step is
coprime to the primes `≤ w` is `η`-good for all but a proportion `z^(-3)` of the class systems. -/
def Claim : Prop :=
  R0001.Claim → R0002.Claim → R0003.Claim → R0004.Claim → R0005.Claim → R0006.Claim →
  R0007.Claim → R0008.Claim → R0009.Claim → R0010.Claim → R0011.Claim →
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → η ≤ 1 →
  ∀ᶠ z : ℝ in atTop,
    ∀ h d J : ℕ, 1 ≤ d → (∀ t ∈ HJ.primesLE (z ^ θ), Nat.Coprime d t) → z ^ δ ≤ (J : ℝ) →
      (((HJ.sysT (HJ.primesLE (z ^ θ))).filter fun a =>
          η * J * HJ.V (HJ.primesLE (z ^ θ)) <
            |(HJ.sift (HJ.primesLE (z ^ θ)) a (HJ.ap h d J) : ℝ) -
              J * HJ.V (HJ.primesLE (z ^ θ))|).card : ℝ) ≤
        (HJ.sysT (HJ.primesLE (z ^ θ))).card / z ^ 3

end R0012

namespace R0012Aux

/-- Exponentials beat polynomials. -/
lemma exp_beats_pow (n : ℕ) {b : ℝ} (hb : 0 < b) (M : ℝ) :
    ∀ᶠ u : ℝ in atTop, M * u ^ n ≤ Real.exp (b * u) := by
  have h1 := (Real.tendsto_exp_div_pow_atTop n).comp (tendsto_id.const_mul_atTop hb)
  filter_upwards [h1.eventually_ge_atTop (|M| / b ^ n + 1), eventually_gt_atTop (0:ℝ)]
    with u hu hu0
  simp only [Function.comp, id] at hu
  have hbu : 0 < (b * u) ^ n := by positivity
  have hbn : 0 < b ^ n := by positivity
  rw [le_div_iff₀ hbu] at hu
  calc M * u ^ n ≤ |M| * u ^ n := mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity)
    _ = |M| / b ^ n * (b * u) ^ n := by rw [mul_pow]; field_simp
    _ ≤ (|M| / b ^ n + 1) * (b * u) ^ n :=
        mul_le_mul_of_nonneg_right (by linarith) hbu.le
    _ ≤ Real.exp (b * u) := hu

lemma key_arith (u l k η c V : ℝ) (hu1 : 1 ≤ u) (hl : 0 ≤ l) (e1 : 3 + l ≤ u * k)
    (hk : k = η ^ 2 * c ^ 2 / 48) (hc : 0 < c) (hcV : c ≤ V * u) :
    12 * (3 * u + l) ≤ η ^ 2 * V ^ 2 * u ^ 4 / 4 := by
  have e2 : 3 * u + l ≤ (3 + l) * u := by nlinarith
  have e3 : (3 + l) * u ≤ u * k * u := mul_le_mul_of_nonneg_right e1 (by linarith)
  have hc2 : c ^ 2 ≤ (V * u) ^ 2 := pow_le_pow_left₀ hc.le hcV 2
  have e4 : η ^ 2 * u ^ 2 * c ^ 2 ≤ η ^ 2 * u ^ 2 * (V * u) ^ 2 :=
    mul_le_mul_of_nonneg_left hc2 (by positivity)
  have e5 : u * k * u = η ^ 2 * u ^ 2 * c ^ 2 / 48 := by rw [hk]; ring
  have e6 : η ^ 2 * u ^ 2 * (V * u) ^ 2 = η ^ 2 * V ^ 2 * u ^ 4 := by ring
  linarith

lemma exponent_bound (u l k η c V Jr L K : ℝ) (hu1 : 1 ≤ u) (hl : 0 ≤ l) (hkpos : 0 < k)
    (huk : (3 + l) / k ≤ u) (hk : k = η ^ 2 * c ^ 2 / 48) (hc : 0 < c) (hcV : c ≤ V * u)
    (hL0 : 0 ≤ L) (hLu : L + 1 ≤ u + K) (hJbig : u ^ 4 * (u + K) ≤ Jr) (hJrpos : 0 < Jr) :
    3 * u + l ≤ (η * Jr * V / 2) ^ 2 / (4 * (2 * Jr ^ 2 / u ^ 4 + Jr * (L + 1))) := by
  have hupos : 0 < u := by linarith
  have hu4pos : 0 < u ^ 4 := by positivity
  have hkey := key_arith u l k η c V hu1 hl ((div_le_iff₀ hkpos).mp huk) hk hc hcV
  have hQpos : 0 < Jr ^ 2 / u ^ 4 := by positivity
  have hJL : Jr * (L + 1) ≤ Jr ^ 2 / u ^ 4 := by
    have h' : u + K ≤ Jr / u ^ 4 := by
      rw [le_div_iff₀ hu4pos]; linarith
    calc Jr * (L + 1) ≤ Jr * (Jr / u ^ 4) :=
          mul_le_mul_of_nonneg_left (hLu.trans h') hJrpos.le
      _ = Jr ^ 2 / u ^ 4 := by ring
  have h2Q : 2 * Jr ^ 2 / u ^ 4 = 2 * (Jr ^ 2 / u ^ 4) := by ring
  have hD12 : 4 * (2 * Jr ^ 2 / u ^ 4 + Jr * (L + 1)) ≤ 12 * (Jr ^ 2 / u ^ 4) := by
    linarith
  have hDpos : 0 < 4 * (2 * Jr ^ 2 / u ^ 4 + Jr * (L + 1)) := by
    have : 0 ≤ Jr * (L + 1) := mul_nonneg hJrpos.le (by linarith)
    linarith
  rw [le_div_iff₀ hDpos]
  have h3u : 0 ≤ 3 * u + l := by linarith
  calc (3 * u + l) * (4 * (2 * Jr ^ 2 / u ^ 4 + Jr * (L + 1)))
      ≤ (3 * u + l) * (12 * (Jr ^ 2 / u ^ 4)) := mul_le_mul_of_nonneg_left hD12 h3u
    _ = 12 * (3 * u + l) * (Jr ^ 2 / u ^ 4) := by ring
    _ ≤ (η ^ 2 * V ^ 2 * u ^ 4 / 4) * (Jr ^ 2 / u ^ 4) :=
        mul_le_mul_of_nonneg_right hkey hQpos.le
    _ = (η * Jr * V / 2) ^ 2 := by field_simp; ring

lemma final_step (N E u : ℝ) (hN : 0 ≤ N) (hE : 3 * u + Real.log 2 ≤ E) :
    2 * N * Real.exp (-E) ≤ N / Real.exp (3 * u) := by
  calc 2 * N * Real.exp (-E) ≤ 2 * N * Real.exp (-(3 * u + Real.log 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hE)) (by positivity)
    _ = N / Real.exp (3 * u) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by norm_num)]
        field_simp

lemma primesLE_mono {a b : ℝ} (hab : a ≤ b) : HJ.primesLE a ⊆ HJ.primesLE b := by
  intro t ht
  simp only [HJ.primesLE, Finset.mem_filter, Finset.mem_range] at ht ⊢
  exact ⟨lt_of_lt_of_le ht.1 (Nat.add_le_add_right (Nat.floor_mono hab) 1), ht.2⟩

end R0012Aux

open R0012Aux in
theorem R0012.proved : R0012.Claim := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 θ hθ hθ1 δ hδ η hη hη1
  obtain ⟨y0, hy0⟩ := h10 h4 h5 h6 h7 h8 h9 (η / 2) (by positivity)
  obtain ⟨⟨c, hc, hV⟩, ⟨C, hL⟩, _⟩ := h9
  have hkpos : 0 < η ^ 2 * c ^ 2 / 48 := by positivity
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hA : ∀ᶠ u : ℝ in atTop, u ^ 4 ≤ Real.exp (θ * u) := by
    filter_upwards [exp_beats_pow 4 hθ 1] with u hu
    linarith
  have hB : ∀ᶠ u : ℝ in atTop, 2 * u ^ 5 ≤ Real.exp (δ * u) := exp_beats_pow 5 hδ 2
  have hC : ∀ᶠ u : ℝ in atTop, 64 * Real.log u ^ 3 ≤ δ * u := by
    filter_upwards [Real.tendsto_log_atTop.eventually (exp_beats_pow 3 one_pos (64 / δ)),
      eventually_gt_atTop (0:ℝ)] with u hu hu0
    rw [one_mul, Real.exp_log hu0] at hu
    have : 64 * Real.log u ^ 3 = δ * (64 / δ * Real.log u ^ 3) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hu hδ.le
  have hP : ∀ᶠ u : ℝ in atTop, 2 ≤ u ∧ y0 ≤ u ∧ |C| + 1 ≤ u ∧
      (3 + Real.log 2) / (η ^ 2 * c ^ 2 / 48) ≤ u ∧
      u ^ 4 ≤ Real.exp (θ * u) ∧ 2 * u ^ 5 ≤ Real.exp (δ * u) ∧
      64 * Real.log u ^ 3 ≤ δ * u := by
    filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop y0,
      eventually_ge_atTop (|C| + 1),
      eventually_ge_atTop ((3 + Real.log 2) / (η ^ 2 * c ^ 2 / 48)), hA, hB, hC]
      with u a b c d e f g
    exact ⟨a, b, c, d, e, f, g⟩
  filter_upwards [Real.tendsto_log_atTop.eventually hP, eventually_gt_atTop (0:ℝ)] with z hPz hz
  obtain ⟨hu2, huy0, huK, huk, hyw, hJ5, hlog3⟩ := hPz
  intro h d J hd hcop hJ
  have hwexp : z ^ θ = Real.exp (θ * Real.log z) := by
    rw [Real.rpow_def_of_pos hz, mul_comm]
  have hzδ : z ^ δ = Real.exp (δ * Real.log z) := by
    rw [Real.rpow_def_of_pos hz, mul_comm]
  have hz3 : z ^ 3 = Real.exp (3 * Real.log z) := by
    rw [show (3:ℝ) * Real.log z = ((3:ℕ):ℝ) * Real.log z by norm_num, Real.exp_nat_mul,
      Real.exp_log hz]
  rw [hzδ] at hJ
  rw [hz3]
  rw [← hwexp] at hyw
  have hu1 : 1 ≤ Real.log z := by linarith
  have hupos : 0 < Real.log z := by linarith
  have hy1 : 1 ≤ Real.log z ^ 4 := one_le_pow₀ hu1
  have hy16 : (2:ℝ) ^ 4 ≤ Real.log z ^ 4 := pow_le_pow_left₀ (by norm_num) hu2 4
  have hw3 : 3 ≤ z ^ θ := by norm_num at hy16; linarith
  have hJexp : Real.exp (Real.log (Real.log z ^ 4) ^ 3) ≤ (J : ℝ) := by
    rw [Real.log_pow]
    refine le_trans (Real.exp_le_exp.mpr ?_) hJ
    push_cast
    have : (4 * Real.log (Real.log z)) ^ 3 = 64 * Real.log (Real.log z) ^ 3 := by ring
    linarith
  have hexp1 : 1 ≤ Real.exp (δ * Real.log z) := Real.one_le_exp (by positivity)
  have hJ1 : 1 ≤ J := by
    have : (1:ℝ) ≤ J := hexp1.trans hJ
    exact_mod_cast this
  have huy0' : y0 ≤ Real.log z ^ 4 := huy0.trans (le_self_pow₀ hu1 (by norm_num))
  have hFL := fun a ha => hy0 (Real.log z ^ 4) huy0' h d J hd
    (fun t ht => hcop t (primesLE_mono hyw ht)) hJexp a ha
  have hmain := h11 h1 h2 h3 h4 (Real.log z ^ 4) (z ^ θ) hy1 hyw h d J hd hcop hJ1 η hη hη1 hFL
  refine le_trans hmain (final_step _ _ _ (by positivity) ?_)
  have hlogw : Real.log (z ^ θ) = θ * Real.log z := by rw [hwexp, Real.log_exp]
  have hθu : θ * Real.log z ≤ Real.log z := by nlinarith
  have hθupos : 0 < θ * Real.log z := by positivity
  have hVl : c / (θ * Real.log z) ≤ HJ.V (HJ.primesLE (z ^ θ)) := by
    have := hV (z ^ θ) (by linarith)
    rwa [hlogw] at this
  have hVc : c / Real.log z ≤ HJ.V (HJ.primesLE (z ^ θ)) :=
    le_trans (div_le_div_of_nonneg_left hc.le hθupos hθu) hVl
  have hcV : c ≤ HJ.V (HJ.primesLE (z ^ θ)) * Real.log z := (div_le_iff₀ hupos).mp hVc
  have hLu : ∑ t ∈ HJ.primesLE (z ^ θ), (1 / (t : ℝ)) + 1 ≤ Real.log z + (|C| + 1) := by
    have h1' := hL (z ^ θ) hw3
    rw [hlogw] at h1'
    have := Real.log_le_sub_one_of_pos hθupos
    have := le_abs_self C
    linarith
  have hL0 : 0 ≤ ∑ t ∈ HJ.primesLE (z ^ θ), (1 / (t : ℝ)) :=
    Finset.sum_nonneg (fun t _ => by positivity)
  have hJbig : Real.log z ^ 4 * (Real.log z + (|C| + 1)) ≤ (J : ℝ) := by
    have e1 : Real.log z ^ 4 * (Real.log z + (|C| + 1)) ≤ Real.log z ^ 4 * (2 * Real.log z) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : Real.log z ^ 4 * (2 * Real.log z) = 2 * Real.log z ^ 5 := by ring
    linarith
  exact exponent_bound (Real.log z) (Real.log 2) _ η c _ (J : ℝ) _ (|C| + 1) hu1 hlog2 hkpos
    huk rfl hc hcV hL0 hLu hJbig (by linarith)

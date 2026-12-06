module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

namespace R0003

/-- Lemma G: positive solutions `(s,t,z)` with `gcd(s,t)=1` of
`α s t z = β t z + γ s z + ε s t` number at most `τ^4`, where `τ` bounds the number of
divisors of every positive integer up to `(α+1) ε^2 β^4 γ^4`. -/
def Claim : Prop :=
  ∀ α β γ ε τ : ℕ, 0 < α → 0 < β → 0 < γ → 0 < ε →
    (∀ N : ℕ, 0 < N → N ≤ (α + 1) * ε ^ 2 * β ^ 4 * γ ^ 4 → N.divisors.card ≤ τ) →
    ∀ S : Finset (ℕ × ℕ × ℕ),
      (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ Nat.Coprime p.1 p.2.1 ∧
        α * p.1 * p.2.1 * p.2.2 = β * p.2.1 * p.2.2 + γ * p.1 * p.2.2 + ε * p.1 * p.2.1) →
      S.card ≤ τ ^ 4

end R0003

namespace R0003

lemma bil (A B C D X Y : ℕ) (hD : 0 < D) (h : A * X * Y = B * X + C * Y + D) :
    C < A * X ∧ B < A * Y ∧ (A * X - C) * (A * Y - B) = A * D + B * C := by
  have h1 : C < A * X := by
    by_contra hc
    push Not at hc
    have : A * X * Y ≤ C * Y := Nat.mul_le_mul_right Y hc
    omega
  have h2 : B < A * Y := by
    by_contra hc
    push Not at hc
    have : A * X * Y ≤ B * X := by
      rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right X hc
    omega
  refine ⟨h1, h2, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, u = A * X - C := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = A * Y - B := ⟨_, rfl⟩
  rw [← hu, ← hv]
  have hu' : A * X = u + C := by omega
  have hv' : A * Y = v + B := by omega
  have k1 : (u + C) * (v + B) = A * (A * X * Y) := by
    rw [← hu', ← hv']; grind
  rw [h] at k1
  have k2 : A * (B * X + C * Y + D) = B * (u + C) + C * (v + B) + A * D := by
    rw [← hu', ← hv']; grind
  rw [k2] at k1
  grind

lemma inj_core (A B C D X Y X' Y' : ℕ) (hA : 0 < A) (hD : 0 < D)
    (h : A * X * Y = B * X + C * Y + D) (h' : A * X' * Y' = B * X' + C * Y' + D)
    (hu : A * X - C = A * X' - C) : X = X' ∧ Y = Y' := by
  obtain ⟨h1, h2, h3⟩ := bil A B C D X Y hD h
  obtain ⟨h1', h2', h3'⟩ := bil A B C D X' Y' hD h'
  have hX : A * X = A * X' := by omega
  have hX' : X = X' := Nat.eq_of_mul_eq_mul_left hA hX
  subst hX'
  refine ⟨rfl, ?_⟩
  have hpos : 0 < A * X - C := by omega
  have : A * Y - B = A * Y' - B := Nat.eq_of_mul_eq_mul_left hpos (h3.trans h3'.symm)
  have hY : A * Y = A * Y' := by omega
  exact Nat.eq_of_mul_eq_mul_left hA hY

lemma struct (α β γ ε s t z g h s1 t1 ζ : ℕ)
    (hs : 0 < s) (ht : 0 < t) (hz : 0 < z) (hst : Nat.Coprime s t)
    (heq : α * s * t * z = β * t * z + γ * s * z + ε * s * t)
    (hg : g = Nat.gcd s z) (hh : h = Nat.gcd t z) (hs1 : s1 = s / g) (ht1 : t1 = t / h)
    (hζ : ζ = z / (g * h)) :
    s = s1 * g ∧ t = t1 * h ∧ z = g * h * ζ ∧ s1 ∣ β ∧ t1 ∣ γ ∧ ζ ∣ ε * s1 * t1 ∧
      α * s1 * t1 * ζ * g * h = γ * s1 * ζ * g + β * t1 * ζ * h + ε * s1 * t1 := by
  have hg0 : 0 < g := hg ▸ Nat.gcd_pos_of_pos_left _ hs
  have hh0 : 0 < h := hh ▸ Nat.gcd_pos_of_pos_left _ ht
  have hgs : g ∣ s := hg ▸ Nat.gcd_dvd_left s z
  have hgz : g ∣ z := hg ▸ Nat.gcd_dvd_right s z
  have hht : h ∣ t := hh ▸ Nat.gcd_dvd_left t z
  have hhz : h ∣ z := hh ▸ Nat.gcd_dvd_right t z
  have hS : s = s1 * g := by rw [hs1, Nat.div_mul_cancel hgs]
  have hT : t = t1 * h := by rw [ht1, Nat.div_mul_cancel hht]
  have hcop : Nat.Coprime g h :=
    Nat.Coprime.coprime_dvd_left hgs (Nat.Coprime.coprime_dvd_right hht hst)
  have hghz : g * h ∣ z := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hgz hhz
  have hZ : z = g * h * ζ := by rw [hζ, Nat.mul_div_cancel' hghz]
  -- s divides beta z
  have e1 : β * t * z = α * s * t * z - (γ * s * z + ε * s * t) := by
    apply Nat.eq_sub_of_add_eq
    rw [heq]; grind
  have d1 : s ∣ β * z * t := by
    have : s ∣ β * t * z := by
      rw [e1]
      exact Nat.dvd_sub ⟨α * t * z, by grind⟩ ⟨γ * z + ε * t, by grind⟩
    rwa [show β * z * t = β * t * z by grind]
  have d2 : s ∣ β * z := Nat.Coprime.dvd_of_dvd_mul_right hst d1
  have hcop2 : Nat.Coprime s1 (z / g) := by
    rw [hs1, hg]; exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hs)
  have hZ1 : z = z / g * g := (Nat.div_mul_cancel hgz).symm
  have d3 : s1 ∣ β * (z / g) := by
    apply Nat.dvd_of_mul_dvd_mul_right hg0
    rw [← hS, mul_assoc, ← hZ1]; exact d2
  have hs1β : s1 ∣ β := Nat.Coprime.dvd_of_dvd_mul_right hcop2 d3
  -- t divides gamma z
  have e2 : γ * s * z = α * s * t * z - (β * t * z + ε * s * t) := by
    apply Nat.eq_sub_of_add_eq
    rw [heq]; grind
  have f1 : t ∣ γ * z * s := by
    have : t ∣ γ * s * z := by
      rw [e2]
      exact Nat.dvd_sub ⟨α * s * z, by grind⟩ ⟨β * z + ε * s, by grind⟩
    rwa [show γ * z * s = γ * s * z by grind]
  have f2 : t ∣ γ * z := Nat.Coprime.dvd_of_dvd_mul_right hst.symm f1
  have hcop3 : Nat.Coprime t1 (z / h) := by
    rw [ht1, hh]; exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ ht)
  have hZ2 : z = z / h * h := (Nat.div_mul_cancel hhz).symm
  have f3 : t1 ∣ γ * (z / h) := by
    apply Nat.dvd_of_mul_dvd_mul_right hh0
    rw [← hT, mul_assoc, ← hZ2]; exact f2
  have ht1γ : t1 ∣ γ := Nat.Coprime.dvd_of_dvd_mul_right hcop3 f3
  -- zeta divides eps s1 t1
  have e3 : ε * s * t = α * s * t * z - (β * t * z + γ * s * z) := by
    apply Nat.eq_sub_of_add_eq
    rw [heq]; grind
  have k1 : z ∣ ε * s * t := by
    rw [e3]
    exact Nat.dvd_sub ⟨α * s * t, by grind⟩ ⟨β * t + γ * s, by grind⟩
  have k2 : g * h * ζ ∣ (g * h) * (ε * s1 * t1) := by
    rw [← hZ, show (g * h) * (ε * s1 * t1) = ε * (s1 * g) * (t1 * h) by grind, ← hS, ← hT]
    exact k1
  have hζd : ζ ∣ ε * s1 * t1 := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hg0 hh0) k2
  refine ⟨hS, hT, hZ, hs1β, ht1γ, hζd, ?_⟩
  have key : (g * h) * (α * s1 * t1 * ζ * g * h)
      = (g * h) * (γ * s1 * ζ * g + β * t1 * ζ * h + ε * s1 * t1) := by
    calc (g * h) * (α * s1 * t1 * ζ * g * h) = α * (s1 * g) * (t1 * h) * (g * h * ζ) := by grind
      _ = α * s * t * z := by rw [← hS, ← hT, ← hZ]
      _ = β * t * z + γ * s * z + ε * s * t := heq
      _ = β * (t1 * h) * (g * h * ζ) + γ * (s1 * g) * (g * h * ζ) + ε * (s1 * g) * (t1 * h) := by
          rw [← hS, ← hT, ← hZ]
      _ = _ := by grind
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg0 hh0) key

def gA (p : ℕ × ℕ × ℕ) : ℕ := Nat.gcd p.1 p.2.2
def gB (p : ℕ × ℕ × ℕ) : ℕ := Nat.gcd p.2.1 p.2.2
def ss (p : ℕ × ℕ × ℕ) : ℕ := p.1 / gA p
def tt (p : ℕ × ℕ × ℕ) : ℕ := p.2.1 / gB p
def zz (p : ℕ × ℕ × ℕ) : ℕ := p.2.2 / (gA p * gB p)

def Fm (α β : ℕ) (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (ss p, tt p, zz p, α * ss p * tt p * zz p * gA p - β * tt p * zz p)

def Nk (α β γ ε d e c : ℕ) : ℕ := α * d * e * c * (ε * d * e) + γ * d * c * (β * e * c)

def Tset (α β γ ε : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  β.divisors.biUnion fun d => γ.divisors.biUnion fun e => (ε * d * e).divisors.biUnion fun c =>
    (Nk α β γ ε d e c).divisors.image fun u => (d, e, c, u)

lemma structP (α β γ ε : ℕ) (p : ℕ × ℕ × ℕ)
    (hp : 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ Nat.Coprime p.1 p.2.1 ∧
        α * p.1 * p.2.1 * p.2.2 = β * p.2.1 * p.2.2 + γ * p.1 * p.2.2 + ε * p.1 * p.2.1) :
    p.1 = ss p * gA p ∧ p.2.1 = tt p * gB p ∧ p.2.2 = gA p * gB p * zz p ∧ ss p ∣ β ∧
      tt p ∣ γ ∧ zz p ∣ ε * ss p * tt p ∧
      α * ss p * tt p * zz p * gA p * gB p
        = γ * ss p * zz p * gA p + β * tt p * zz p * gB p + ε * ss p * tt p :=
  struct α β γ ε p.1 p.2.1 p.2.2 (gA p) (gB p) (ss p) (tt p) (zz p) hp.1 hp.2.1 hp.2.2.1
    hp.2.2.2.1 hp.2.2.2.2 rfl rfl rfl rfl rfl

lemma posP (α β γ ε : ℕ) (p : ℕ × ℕ × ℕ)
    (hp : 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ Nat.Coprime p.1 p.2.1 ∧
        α * p.1 * p.2.1 * p.2.2 = β * p.2.1 * p.2.2 + γ * p.1 * p.2.2 + ε * p.1 * p.2.1) :
    0 < ss p ∧ 0 < tt p ∧ 0 < zz p := by
  obtain ⟨hS, hT, hZ, -⟩ := structP α β γ ε p hp
  obtain ⟨h1, h2, h3, -⟩ := hp
  refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.pos_of_ne_zero fun h0 => ?_,
    Nat.pos_of_ne_zero fun h0 => ?_⟩
  · rw [h0, zero_mul] at hS; omega
  · rw [h0, zero_mul] at hT; omega
  · rw [h0, mul_zero] at hZ; omega

lemma card_bu {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (f : ι → Finset κ) (n m : ℕ)
    (hs : s.card ≤ n) (hf : ∀ a ∈ s, (f a).card ≤ m) : (s.biUnion f).card ≤ n * m := by
  calc (s.biUnion f).card ≤ ∑ a ∈ s, (f a).card := Finset.card_biUnion_le
    _ ≤ s.card • m := Finset.sum_le_card_nsmul _ _ _ hf
    _ = s.card * m := by simp
    _ ≤ n * m := Nat.mul_le_mul_right m hs

lemma Nk_le (α β γ ε d e c : ℕ) (hd : d ≤ β) (he : e ≤ γ) (hc : c ≤ ε * β * γ)
    (hβ : 0 < β) (hγ : 0 < γ) : Nk α β γ ε d e c ≤ (α + 1) * ε ^ 2 * β ^ 4 * γ ^ 4 := by
  unfold Nk
  have h1 : α * d * e * c * (ε * d * e) ≤ α * β * γ * (ε * β * γ) * (ε * β * γ) := by gcongr
  have h2 : γ * d * c * (β * e * c) ≤ γ * β * (ε * β * γ) * (β * γ * (ε * β * γ)) := by gcongr
  have h3 : α * β * γ * (ε * β * γ) * (ε * β * γ)
      ≤ α * β * γ * (ε * β * γ) * (ε * β * γ) * (β * γ) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos hβ hγ)
  have h4 : (α + 1) * ε ^ 2 * β ^ 4 * γ ^ 4
      = α * β * γ * (ε * β * γ) * (ε * β * γ) * (β * γ)
        + γ * β * (ε * β * γ) * (β * γ * (ε * β * γ)) := by grind
  omega

lemma cardT (α β γ ε τ : ℕ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hε : 0 < ε)
    (hτ : ∀ N : ℕ, 0 < N → N ≤ (α + 1) * ε ^ 2 * β ^ 4 * γ ^ 4 → N.divisors.card ≤ τ) :
    (Tset α β γ ε).card ≤ τ ^ 4 := by
  have hεβγ : ε * β * γ ≤ (α + 1) * ε ^ 2 * β ^ 4 * γ ^ 4 := by
    calc ε * β * γ ≤ (ε * β * γ) * ((α + 1) * ε * β ^ 3 * γ ^ 3) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos α) hε)
            (pow_pos hβ 3)) (pow_pos hγ 3))
      _ = _ := by grind
  have hβb : β ≤ (α + 1) * ε ^ 2 * β ^ 4 * γ ^ 4 := by
    calc β ≤ β * (ε * γ) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hε hγ)
      _ = ε * β * γ := by grind
      _ ≤ _ := hεβγ
  have hγb : γ ≤ (α + 1) * ε ^ 2 * β ^ 4 * γ ^ 4 := by
    calc γ ≤ γ * (ε * β) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hε hβ)
      _ = ε * β * γ := by grind
      _ ≤ _ := hεβγ
  unfold Tset
  calc _ ≤ τ * (τ * (τ * τ)) := by
        apply card_bu _ _ _ _ (hτ β hβ hβb)
        intro d hd
        have hd' := Nat.mem_divisors.mp hd
        have hdβ : d ≤ β := Nat.le_of_dvd hβ hd'.1
        have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd'.1 hβ
        apply card_bu _ _ _ _ (hτ γ hγ hγb)
        intro e he
        have he' := Nat.mem_divisors.mp he
        have heγ : e ≤ γ := Nat.le_of_dvd hγ he'.1
        have he0 : 0 < e := Nat.pos_of_dvd_of_pos he'.1 hγ
        have hede : ε * d * e ≤ ε * β * γ := by gcongr
        have hede0 : 0 < ε * d * e := Nat.mul_pos (Nat.mul_pos hε hd0) he0
        apply card_bu _ _ _ _ (hτ _ hede0 (hede.trans hεβγ))
        intro c hc
        have hc' := Nat.mem_divisors.mp hc
        have hcle : c ≤ ε * β * γ := (Nat.le_of_dvd hede0 hc'.1).trans hede
        have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hc'.1 hede0
        have hN0 : 0 < Nk α β γ ε d e c := by
          unfold Nk
          have := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hα hd0) he0) hc0) hede0
          omega
        calc _ ≤ (Nk α β γ ε d e c).divisors.card := Finset.card_image_le
          _ ≤ τ := hτ _ hN0 (Nk_le α β γ ε d e c hdβ heγ hcle hβ hγ)
    _ = τ ^ 4 := by grind

lemma memT (α β γ ε : ℕ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hε : 0 < ε)
    (p : ℕ × ℕ × ℕ)
    (hp : 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ Nat.Coprime p.1 p.2.1 ∧
        α * p.1 * p.2.1 * p.2.2 = β * p.2.1 * p.2.2 + γ * p.1 * p.2.2 + ε * p.1 * p.2.1) :
    Fm α β p ∈ Tset α β γ ε := by
  obtain ⟨-, -, -, h1, h2, h3, heq⟩ := structP α β γ ε p hp
  obtain ⟨hs0, ht0, hz0⟩ := posP α β γ ε p hp
  have hA : 0 < α * ss p * tt p * zz p := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hα hs0) ht0) hz0
  have hD : 0 < ε * ss p * tt p := Nat.mul_pos (Nat.mul_pos hε hs0) ht0
  obtain ⟨-, -, b3⟩ := bil (α * ss p * tt p * zz p) (γ * ss p * zz p) (β * tt p * zz p)
    (ε * ss p * tt p) (gA p) (gB p) hD heq
  have hN0 : Nk α β γ ε (ss p) (tt p) (zz p) ≠ 0 := by
    unfold Nk
    have := Nat.mul_pos hA hD
    omega
  unfold Tset
  exact Finset.mem_biUnion.mpr ⟨ss p, Nat.mem_divisors.mpr ⟨h1, hβ.ne'⟩,
    Finset.mem_biUnion.mpr ⟨tt p, Nat.mem_divisors.mpr ⟨h2, hγ.ne'⟩,
      Finset.mem_biUnion.mpr ⟨zz p, Nat.mem_divisors.mpr ⟨h3, hD.ne'⟩,
        Finset.mem_image.mpr ⟨_, Nat.mem_divisors.mpr ⟨Dvd.intro _ b3, hN0⟩, rfl⟩⟩⟩⟩

end R0003

theorem R0003.proved : R0003.Claim := by
  intro α β γ ε τ hα hβ hγ hε hτ S hS
  calc S.card ≤ (R0003.Tset α β γ ε).card := by
        apply Finset.card_le_card_of_injOn (R0003.Fm α β)
        · intro p hp
          exact R0003.memT α β γ ε hα hβ hγ hε p (hS p hp)
        · intro p hp q hq hpq
          have hp' := hS p hp
          have hq' := hS q hq
          obtain ⟨hSp, hTp, hZp, -, -, -, heqp⟩ := R0003.structP α β γ ε p hp'
          obtain ⟨hSq, hTq, hZq, -, -, -, heqq⟩ := R0003.structP α β γ ε q hq'
          obtain ⟨hs0, ht0, hz0⟩ := R0003.posP α β γ ε q hq'
          simp only [R0003.Fm, Prod.mk.injEq] at hpq
          obtain ⟨e1, e2, e3, e4⟩ := hpq
          rw [e1, e2, e3] at heqp e4
          have hA : 0 < α * R0003.ss q * R0003.tt q * R0003.zz q :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hα hs0) ht0) hz0
          have hD : 0 < ε * R0003.ss q * R0003.tt q := Nat.mul_pos (Nat.mul_pos hε hs0) ht0
          obtain ⟨hX, hY⟩ := R0003.inj_core _ _ _ _ _ _ _ _ hA hD heqp heqq e4
          exact Prod.ext (by rw [hSp, hSq, e1, hX])
            (Prod.ext (by rw [hTp, hTq, e2, hY]) (by rw [hZp, hZq, hX, hY, e3]))
    _ ≤ τ ^ 4 := R0003.cardT α β γ ε τ hα hβ hγ hε hτ

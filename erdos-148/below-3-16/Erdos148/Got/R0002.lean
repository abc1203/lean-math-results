module

public import Erdos148.Stmts2

@[expose] public section

open Erdos148

namespace R0002

/-- n x1 x4 d ≤ h² η π x2 x3 for a reduced fraction m/n.
Proof sketch. N = n x1, u = m x1 - n > 0, d = gcd(x2,x3), L = lcm(x2,x3) = x2 x3 / d, γ = gcd(x4,L), π = x4/γ,
L' = L/γ, η = gcd(x4,N), h = gcd(x1,n).
(1) N ∣ u x4 L': the equation gives u x2 x3 x4 = N (x3 x4 + x2 x4 + x2 x3); dividing by d,
    u L x4 = N ((L/x2 + L/x3) x4 + L); γ divides both x4 and L, so u L' x4 = N ((L/x2 + L/x3) π + L').
(2) With G = gcd(N,u): N/G is coprime to u/G, so N/G ∣ x4 L', hence N/G ∣ gcd(N, x4 L') ∣ gcd(N,x4) L' = η L'.
    So N ∣ G η L'.
(3) G ∣ h²: write x1 = h x', n = h n' with gcd(x',n') = 1; u = h (m x' - n'), N = h² n' x'.
    g1 = gcd(m x' - n', h² n' x') is coprime to n' (as gcd(m x', n') = 1 by gcd(m,n) = 1) and to x' ; and G = h g1
    divides N = h² n' x', so g1 ∣ h n' x', so g1 ∣ h. Hence G ∣ h².
(4) N ∣ h² η L'; multiply by γ: N γ ∣ h² η L; multiply by π: N x4 ∣ h² η π L. So N x4 d ≤ h² η π L d = h² η π x2 x3. -/
def Claim : Prop := E148.IneqS

end R0002

namespace R0002

/-- `gcd(n a, u) ∣ gcd(a, n)^2` when `m a = u + n` and `gcd(m, n) = 1`. -/
theorem gcd_dvd_sq (m n a u : ℕ) (hmn : Nat.Coprime m n) (hu : m * a = u + n) :
    Nat.gcd (n * a) u ∣ (Nat.gcd a n) ^ 2 := by
  have hg1 : Nat.gcd (n * a) u ∣ n * a := Nat.gcd_dvd_left _ _
  have hg2 : Nat.gcd (n * a) u ∣ u := Nat.gcd_dvd_right _ _
  -- g ∣ n^2
  have hnn : Nat.gcd (n * a) u ∣ n ^ 2 := by
    have e : n ^ 2 + n * u = m * (n * a) := by
      have : m * (n * a) = n * (m * a) := by ring
      rw [this, hu]; ring
    have h1 : Nat.gcd (n * a) u ∣ n ^ 2 + n * u := by
      rw [e]; exact Dvd.dvd.mul_left hg1 m
    have h2 := Nat.dvd_sub h1 (Dvd.dvd.mul_left hg2 n)
    rwa [Nat.add_sub_cancel] at h2
  -- g ∣ m a^2
  have hmaa : Nat.gcd (n * a) u ∣ m * a ^ 2 := by
    have e : n * a + a * u = m * a ^ 2 := by
      have : m * a ^ 2 = a * (m * a) := by ring
      rw [this, hu]; ring
    rw [← e]
    exact Nat.dvd_add hg1 (Dvd.dvd.mul_left hg2 a)
  have hcop : Nat.Coprime (Nat.gcd (n * a) u) m := by
    have : Nat.Coprime (n ^ 2) m := Nat.Coprime.pow_left 2 hmn.symm
    exact Nat.Coprime.coprime_dvd_left hnn this
  have haa : Nat.gcd (n * a) u ∣ a ^ 2 := Nat.Coprime.dvd_of_dvd_mul_left hcop hmaa
  have : Nat.gcd (n * a) u ∣ Nat.gcd (a ^ 2) (n ^ 2) := Nat.dvd_gcd haa hnn
  rwa [Nat.pow_gcd_pow] at this

theorem core (m n a b c e : ℕ) (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (hq : m * a * b * c * e = n * (b * c * e + a * c * e + a * b * e + a * b * c)) :
    n * a * e * Nat.gcd b c ≤
      Nat.gcd a n ^ 2 * Nat.gcd e (n * a) * (e / Nat.gcd e (Nat.lcm b c)) * (b * c) := by
  -- u = m a - n > 0
  have hlt : n < m * a := by
    by_contra hcon
    push Not at hcon
    have h1 : m * a * (b * c * e) ≤ n * (b * c * e) := Nat.mul_le_mul_right _ hcon
    have h2 : 0 < n * (a * c * e) := by positivity
    have h3 : m * a * b * c * e = n * (b * c * e) + n * (a * c * e) + n * (a * b * e + a * b * c) := by
      rw [hq]; ring
    have h4 : m * a * (b * c * e) = m * a * b * c * e := by ring
    rw [h4, h3] at h1
    omega
  obtain ⟨u, hu⟩ : ∃ u, m * a = u + n := ⟨m * a - n, by omega⟩
  -- the reduced equation
  have key : u * b * c * e = n * a * (c * e + b * e + b * c) := by
    have hz : ((u : ℤ) + n) * b * c * e = n * (b * c * e + a * c * e + a * b * e + a * b * c) := by
      have : ((m * a : ℕ) : ℤ) * b * c * e
          = n * (b * c * e + a * c * e + a * b * e + a * b * c) := by
        push_cast
        exact_mod_cast hq
      rw [hu] at this
      push_cast at this
      exact this
    have : (u : ℤ) * b * c * e = n * a * (c * e + b * e + b * c) := by
      linear_combination hz
    exact_mod_cast this
  -- names
  have hGdvd := gcd_dvd_sq m n a u hmn hu
  generalize hG : Nat.gcd (n * a) u = G at hGdvd
  generalize hh : Nat.gcd a n = h at hGdvd ⊢
  have hhpos : 0 < h := by rw [← hh]; exact Nat.gcd_pos_of_pos_left _ ha
  have hdL := Nat.gcd_mul_lcm b c
  obtain ⟨b', hb'⟩ := Nat.gcd_dvd_left b c
  obtain ⟨c', hc'⟩ := Nat.gcd_dvd_right b c
  have hdpos : 0 < Nat.gcd b c := Nat.gcd_pos_of_pos_left _ hb
  have hγe := Nat.gcd_dvd_left e (Nat.lcm b c)
  have hγL := Nat.gcd_dvd_right e (Nat.lcm b c)
  have hγpos : 0 < Nat.gcd e (Nat.lcm b c) := Nat.gcd_pos_of_pos_left _ he
  generalize hγ : Nat.gcd e (Nat.lcm b c) = γ at hγe hγL hγpos ⊢
  generalize hL : Nat.lcm b c = L at hdL hγL
  generalize hd : Nat.gcd b c = d at hdL hb' hc' hdpos ⊢
  generalize hη : Nat.gcd e (n * a) = η
  have hηpos : 0 < η := by rw [← hη]; exact Nat.gcd_pos_of_pos_left _ he
  obtain ⟨p, hp⟩ := hγe
  obtain ⟨l, hl⟩ := hγL
  have hpdiv : e / γ = p := by rw [hp]; exact Nat.mul_div_cancel_left p hγpos
  rw [hpdiv]
  have hppos : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · rw [h0] at hp; omega
    · exact h0
  -- step 1: u L e = N (c' e + b' e + L)
  have s1 : u * L * e = n * a * (c' * e + b' * e + L) := by
    apply Nat.eq_of_mul_eq_mul_left hdpos
    calc d * (u * L * e) = u * (d * L) * e := by ring
      _ = u * b * c * e := by rw [hdL]; ring
      _ = n * a * (c * e + b * e + b * c) := key
      _ = n * a * ((d * c') * e + (d * b') * e + d * L) := by rw [hdL, ← hb', ← hc']
      _ = d * (n * a * (c' * e + b' * e + L)) := by ring
  -- step 1': u l e = N (c' p + b' p + l), so N ∣ u * (e * l)
  have s2 : u * l * e = n * a * (c' * p + b' * p + l) := by
    apply Nat.eq_of_mul_eq_mul_left hγpos
    calc γ * (u * l * e) = u * (γ * l) * e := by ring
      _ = n * a * (c' * e + b' * e + γ * l) := by rw [← hl]; exact s1
      _ = n * a * (c' * (γ * p) + b' * (γ * p) + γ * l) := by rw [← hp]
      _ = γ * (n * a * (c' * p + b' * p + l)) := by ring
  have hN1 : n * a ∣ u * (e * l) := ⟨c' * p + b' * p + l, by rw [← s2]; ring⟩
  -- step 2: N ∣ G e l, then N ∣ G η l
  have hN2 : n * a ∣ G * (e * l) := by
    rw [← hG, ← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (Dvd.intro _ rfl) hN1
  have hN3 : n * a ∣ G * η * l := by
    have e1 : Nat.gcd (G * e * l) (G * (n * a) * l) = G * η * l := by
      rw [Nat.gcd_mul_right, Nat.gcd_mul_left, hη]
    rw [← e1]
    apply Nat.dvd_gcd
    · have : G * e * l = G * (e * l) := by ring
      rw [this]; exact hN2
    · exact ⟨G * l, by ring⟩
  -- step 3: G ∣ h^2
  have hN4 : n * a ∣ h ^ 2 * η * l :=
    Nat.dvd_trans hN3 (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right hGdvd η) l)
  -- step 4
  have hdv : n * a * e * d ∣ h ^ 2 * η * p * (b * c) := by
    have e2 : h ^ 2 * η * p * (b * c) = h ^ 2 * η * l * e * d := by
      rw [← hdL, hl, hp]; ring
    rw [e2]
    exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right hN4 e) d
  apply Nat.le_of_dvd _ hdv
  positivity

theorem proved : R0002.Claim := by
  intro m n hm hn hmn x hx
  obtain ⟨a, b, c, e⟩ := x
  obtain ⟨ha, hab, hbc, hce, hq⟩ := hx
  simp only at ha hab hbc hce hq
  show n * a * e * Nat.gcd b c ≤
      Nat.gcd a n ^ 2 * Nat.gcd e (n * a) * (e / Nat.gcd e (Nat.lcm b c)) * (b * c)
  exact core m n a b c e hm hn hmn ha (by omega) (by omega) (by omega) hq

end R0002

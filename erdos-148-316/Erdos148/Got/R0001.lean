module

public import Erdos148.Stmts2

@[expose] public section

open Erdos148

namespace R0001

/-- Key D determines x4, and π divides n x1.
Proof sketch. Let x = (x1,x2,x3,x4) in Quad m n, N = n x1, u = m x1 - n > 0, L = lcm(x2,x3), γ = gcd(x4,L),
π = x4/γ, L' = L/γ, so gcd(π, L') = 1. The equation gives u x2 x3 x4 = N (x3 x4 + x2 x4 + x2 x3); dividing by
d = gcd(x2,x3): u L x4 = N (c x4 + L) with c = L/x2 + L/x3; dividing by γ: L' (u x4 - N) = N c π.
Hence π ∣ u x4 - N (coprime to L'), and since π ∣ x4, π ∣ N.
Let η = gcd(x4,N), y = x4/η, g0 = gcd(u, N/η), a = u/g0, b = (N/η)/g0 (coprime). Then u x4 - N = η g0 (a y - b) and
N = η g0 b, so L' (a y - b) = b c π, hence π ∣ a y - b. Also gcd(a, π) = 1: a common prime divides a y - b and a,
hence b, contradicting gcd(a,b) = 1.
Two solutions with the same key (x1, η, π, ⌊x4/(η π)⌋) have the same a, b, so a y ≡ b ≡ a y' (mod π), so
y ≡ y' (mod π); and ⌊y/π⌋ = ⌊x4/(η π)⌋ agree, so y = y' and x4 = η y = x4'. -/
def Claim : Prop := E148.PiDvdS ∧ E148.FiberD1S

end R0001

namespace R0001

theorem core {m n x1 x2 x3 x4 : ℕ} (hn : 0 < n) (hx : (x1, x2, x3, x4) ∈ E148.Quad m n) :
    0 < x1 ∧ 0 < x4 ∧ n < m * x1 ∧
      ∃ c, (m * x1 - n) * Nat.lcm x2 x3 * x4 = n * x1 * (c * x4 + Nat.lcm x2 x3) := by
  simp only [E148.Quad, Set.mem_ofPred_eq] at hx
  obtain ⟨h1, h12, h23, h34, heq⟩ := hx
  have h2 : 0 < x2 := by omega
  have h3 : 0 < x3 := by omega
  have h4 : 0 < x4 := by omega
  have hd : 0 < Nat.gcd x2 x3 := Nat.gcd_pos_of_pos_left _ h2
  obtain ⟨a2, ha2⟩ := Nat.gcd_dvd_left x2 x3
  obtain ⟨a3, ha3⟩ := Nat.gcd_dvd_right x2 x3
  have hgl := Nat.gcd_mul_lcm x2 x3
  generalize Nat.lcm x2 x3 = L at *
  generalize Nat.gcd x2 x3 = d at *
  subst ha2 ha3
  have hL : L = a2 * d * a3 := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [hgl]; ring
  subst hL
  have ha2pos : 0 < a2 := Nat.pos_of_ne_zero (by rintro rfl; simp at h2)
  have ha3pos : 0 < a3 := Nat.pos_of_ne_zero (by rintro rfl; simp at h3)
  have key : m * x1 * (a2 * d * a3) * x4
      = n * (a2 * d * a3 * x4 + x1 * a3 * x4 + x1 * a2 * x4 + x1 * (a2 * d * a3)) := by
    apply Nat.eq_of_mul_eq_mul_left hd
    calc d * (m * x1 * (a2 * d * a3) * x4) = m * x1 * (d * a2) * (d * a3) * x4 := by ring
      _ = n * ((d * a2) * (d * a3) * x4 + x1 * (d * a3) * x4 + x1 * (d * a2) * x4
            + x1 * (d * a2) * (d * a3)) := heq
      _ = _ := by ring
  have hLpos : 0 < a2 * d * a3 := by positivity
  have hlt : n < m * x1 := by
    have hpos : 0 < n * (x1 * (a2 * d * a3)) := by positivity
    have hA : 0 < a2 * d * a3 * x4 := by positivity
    have hlt' : n * (a2 * d * a3 * x4) < (m * x1) * (a2 * d * a3 * x4) := by
      have e : (m * x1) * (a2 * d * a3 * x4) = n * (a2 * d * a3 * x4) + n * (x1 * a3 * x4)
          + n * (x1 * a2 * x4) + n * (x1 * (a2 * d * a3)) := by
        rw [← mul_assoc, key]; ring
      rw [e]
      omega
    exact Nat.lt_of_mul_lt_mul_right hlt'
  refine ⟨h1, h4, hlt, a2 + a3, ?_⟩
  have hle : n ≤ m * x1 := hlt.le
  zify [hle]
  have keyZ := congrArg (Nat.cast : ℕ → ℤ) key
  push_cast at keyZ
  linear_combination keyZ

theorem part1_abs (u N L x4 c : ℕ) (hx4 : 0 < x4)
    (E : u * L * x4 = N * (c * x4 + L)) : x4 / Nat.gcd x4 L ∣ N := by
  have hγpos : 0 < Nat.gcd x4 L := Nat.gcd_pos_of_pos_left _ hx4
  have hcop : Nat.Coprime (x4 / Nat.gcd x4 L) (L / Nat.gcd x4 L) :=
    Nat.coprime_div_gcd_div_gcd hγpos
  have e1 : x4 = Nat.gcd x4 L * (x4 / Nat.gcd x4 L) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have e2 : L = Nat.gcd x4 L * (L / Nat.gcd x4 L) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hdvd : x4 ∣ N * L := by
    have h0 : x4 ∣ N * (c * x4) + N * L := by
      rw [← mul_add, ← E]; exact Dvd.intro_left _ rfl
    exact (Nat.dvd_add_right (Dvd.intro_left (N * c) (by ring))).mp h0
  generalize Nat.gcd x4 L = γ at *
  generalize x4 / γ = π at *
  generalize L / γ = L' at *
  rw [e1, e2] at hdvd
  have : γ * π ∣ γ * (N * L') := by
    have h' : N * (γ * L') = γ * (N * L') := by ring
    rwa [h'] at hdvd
  exact hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left hγpos this)

theorem part2_abs (u N L x4 c : ℕ) (hx4 : 0 < x4) (hN : 0 < N)
    (E : u * L * x4 = N * (c * x4 + L)) :
    Nat.Coprime (u / Nat.gcd u (N / Nat.gcd x4 N)) (N / Nat.gcd x4 N / Nat.gcd u (N / Nat.gcd x4 N)) ∧
    ((x4 / Nat.gcd x4 L : ℕ) : ℤ) ∣
      ((u / Nat.gcd u (N / Nat.gcd x4 N) : ℕ) : ℤ) * ((x4 / Nat.gcd x4 N : ℕ) : ℤ)
        - ((N / Nat.gcd x4 N / Nat.gcd u (N / Nat.gcd x4 N) : ℕ) : ℤ) := by
  have hγpos : 0 < Nat.gcd x4 L := Nat.gcd_pos_of_pos_left _ hx4
  have hηpos : 0 < Nat.gcd x4 N := Nat.gcd_pos_of_pos_left _ hx4
  have hcop : Nat.Coprime (x4 / Nat.gcd x4 L) (L / Nat.gcd x4 L) :=
    Nat.coprime_div_gcd_div_gcd hγpos
  have e1 : x4 = Nat.gcd x4 L * (x4 / Nat.gcd x4 L) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have e2 : L = Nat.gcd x4 L * (L / Nat.gcd x4 L) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have e3 : x4 = Nat.gcd x4 N * (x4 / Nat.gcd x4 N) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have e4 : N = Nat.gcd x4 N * (N / Nat.gcd x4 N) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hN'pos : 0 < N / Nat.gcd x4 N :=
    Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_right _ _)) hηpos
  generalize N / Nat.gcd x4 N = N' at *
  have hg0pos : 0 < Nat.gcd u N' := Nat.gcd_pos_of_pos_right _ hN'pos
  have hab : Nat.Coprime (u / Nat.gcd u N') (N' / Nat.gcd u N') :=
    Nat.coprime_div_gcd_div_gcd hg0pos
  refine ⟨hab, ?_⟩
  have e5 : u = Nat.gcd u N' * (u / Nat.gcd u N') :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have e6 : N' = Nat.gcd u N' * (N' / Nat.gcd u N') :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  generalize Nat.gcd x4 L = γ at *
  generalize x4 / γ = π at *
  generalize L / γ = L' at *
  generalize Nat.gcd u N' = g0 at *
  generalize u / g0 = a at *
  generalize N' / g0 = b at *
  generalize Nat.gcd x4 N = η at *
  generalize x4 / η = y at *
  subst e5 e2 e4 e6 e1
  have key : g0 * η * γ * (a * L' * y) = g0 * η * γ * (b * c * π + b * L') := by
    calc g0 * η * γ * (a * L' * y) = g0 * a * (γ * L') * (η * y) := by ring
      _ = g0 * a * (γ * L') * (γ * π) := by rw [← e3]
      _ = η * (g0 * b) * (c * (γ * π) + γ * L') := E
      _ = g0 * η * γ * (b * c * π + b * L') := by ring
  have key2 : a * L' * y = b * c * π + b * L' :=
    Nat.eq_of_mul_eq_mul_left (by positivity) key
  have keyZ := congrArg (Nat.cast : ℕ → ℤ) key2
  push_cast at keyZ
  have hz : (L' : ℤ) * ((a : ℤ) * y - b) = (π : ℤ) * (b * c) := by
    linear_combination keyZ
  have hd : (π : ℤ) ∣ (L' : ℤ) * ((a : ℤ) * y - b) := ⟨_, hz⟩
  have hc : IsCoprime (π : ℤ) (L' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  exact hc.dvd_of_dvd_mul_left hd

theorem cop_of (a b π y : ℕ) (hab : Nat.Coprime a b) (h : (π : ℤ) ∣ (a : ℤ) * y - b) :
    Nat.Coprime a π := by
  have hga : ((Nat.gcd a π : ℕ) : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hgp : ((Nat.gcd a π : ℕ) : ℤ) ∣ (π : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hgb : ((Nat.gcd a π : ℕ) : ℤ) ∣ (b : ℤ) := by
    have h1 := dvd_trans hgp h
    have h2 : ((Nat.gcd a π : ℕ) : ℤ) ∣ (a : ℤ) * y := dvd_mul_of_dvd_left hga _
    have h3 := dvd_sub h2 h1
    simpa using h3
  have hgb' : Nat.gcd a π ∣ b := Int.natCast_dvd_natCast.mp hgb
  have : Nat.gcd a π ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hgb'
  rw [hab] at this
  exact Nat.dvd_one.mp this

theorem fiber_abs (a b π y y' : ℕ) (hcop : Nat.Coprime a π)
    (h1 : (π : ℤ) ∣ (a : ℤ) * y - b) (h2 : (π : ℤ) ∣ (a : ℤ) * y' - b)
    (hq : y / π = y' / π) : y = y' := by
  have h3 : (π : ℤ) ∣ (a : ℤ) * ((y : ℤ) - y') := by
    have := dvd_sub h1 h2
    have e : (a : ℤ) * y - b - ((a : ℤ) * y' - b) = (a : ℤ) * ((y : ℤ) - y') := by ring
    rwa [e] at this
  have hc : IsCoprime (π : ℤ) (a : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  have h4 : (π : ℤ) ∣ (y : ℤ) - y' := hc.dvd_of_dvd_mul_left h3
  have hmod : y' ≡ y [MOD π] := Nat.modEq_iff_dvd.mpr h4
  calc y = π * (y / π) + y % π := (Nat.div_add_mod y π).symm
    _ = π * (y' / π) + y' % π := by rw [hq, hmod]
    _ = y' := Nat.div_add_mod y' π

theorem proved : R0001.Claim := by
  refine ⟨?_, ?_⟩
  · intro m n hn x hx
    obtain ⟨x1, x2, x3, x4⟩ := x
    obtain ⟨h1, h4, hlt, c, E⟩ := core hn hx
    simp only [E148.pp]
    exact part1_abs _ _ _ _ _ h4 E
  · intro m n hn x hx z hz hkey
    obtain ⟨x1, x2, x3, x4⟩ := x
    obtain ⟨z1, z2, z3, z4⟩ := z
    simp only [E148.keyD, E148.et, E148.pp, E148.qq, Prod.mk.injEq] at hkey
    obtain ⟨rfl, hη, hπ, hq⟩ := hkey
    show x4 = z4
    obtain ⟨hx1, hx4, hltx, cx, Ex⟩ := core hn hx
    obtain ⟨_, hz4, _, cz, Ez⟩ := core hn hz
    have hNpos : 0 < n * x1 := Nat.mul_pos hn hx1
    obtain ⟨habx, hdx⟩ := part2_abs _ _ _ _ _ hx4 hNpos Ex
    obtain ⟨_, hdz⟩ := part2_abs _ _ _ _ _ hz4 hNpos Ez
    rw [hπ, hη] at hdx
    rw [hη] at habx
    rw [hη, hπ] at hq
    have hcop := cop_of _ _ _ _ habx hdz
    have hq' : x4 / Nat.gcd z4 (n * x1) / (z4 / Nat.gcd z4 (Nat.lcm z2 z3))
        = z4 / Nat.gcd z4 (n * x1) / (z4 / Nat.gcd z4 (Nat.lcm z2 z3)) := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, hq]
    have hy := fiber_abs _ _ _ _ _ hcop hdx hdz hq'
    have ex : x4 = Nat.gcd x4 (n * x1) * (x4 / Nat.gcd x4 (n * x1)) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have ez : z4 = Nat.gcd z4 (n * x1) * (z4 / Nat.gcd z4 (n * x1)) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    rw [ex, ez, hη, hy]

end R0001

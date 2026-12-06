module

public import Dev.Stmts

@[expose] public section

namespace R0008

/-- certificate: one of the three keys is small, given the size facts -/
def Claim : Prop := E148.SizesS → E148.CertS

end R0008

namespace R0008

theorem core (m n T x1 x2 x3 r u r' w1 w2 v a b e f : ℕ)
    (hm : 0 < m) (hn : 0 < n)
    (H1 : 18432 * n ^ 6 ≤ m ^ 6 * T ^ 4)
    (H2 : 2304 * n ^ 6 ≤ (m * (m - r)) ^ 3 * T ^ 4)
    (hrm : r < m) (hw1 : u + r = m * w1) (hw1pos : 0 < w1) (hw1x : w1 ≤ x1)
    (hu : u + n = m * x1) (s2 : m * x1 ≤ 4 * n) (s4 : u * x2 ≤ 3 * n * x1)
    (hv : v + r' = u * w2) (hr' : r' < u) (hw2pos : 0 < w2)
    (s6 : v * x3 ≤ 2 * n * x1 * x2)
    (hx2 : x2 = e * f * a) (hx3 : x3 = e * f * b) (he : 0 < e) :
    a * b * e ≤ T ∨ w1 * f ≤ T ∨ w1 * w2 ≤ T := by
  have hx1pos : 0 < x1 := lt_of_lt_of_le hw1pos hw1x
  have hupos : 0 < u := lt_of_le_of_lt (Nat.zero_le _) hr'
  have hB : x2 * x3 * u ^ 2 * v ≤ 18 * n ^ 3 * x1 ^ 3 := by
    have h1 : x2 * x3 * u ^ 2 * v = (u * x2) * (v * x3) * u := by ring
    rw [h1]
    calc (u * x2) * (v * x3) * u ≤ (3 * n * x1) * (2 * n * x1 * x2) * u := by gcongr
      _ = 6 * n ^ 2 * x1 ^ 2 * (u * x2) := by ring
      _ ≤ 6 * n ^ 2 * x1 ^ 2 * (3 * n * x1) := by gcongr
      _ = 18 * n ^ 3 * x1 ^ 3 := by ring
  have hKey : a * b * e * (w1 * f) ^ 2 * (w1 * w2) * e = x2 * x3 * w1 ^ 3 * w2 := by
    subst hx2 hx3; ring
  by_contra hcon
  push Not at hcon
  obtain ⟨hA, hBB, hC⟩ := hcon
  have hT4 : (T + 1) ^ 4 ≤ x2 * x3 * w1 ^ 3 * w2 := by
    rw [← hKey]
    calc (T + 1) ^ 4 = (T + 1) * (T + 1) ^ 2 * (T + 1) * 1 := by ring
      _ ≤ a * b * e * (w1 * f) ^ 2 * (w1 * w2) * e := by gcongr <;> omega
  have hTlt : T ^ 4 < (T + 1) ^ 4 := Nat.pow_lt_pow_left (Nat.lt_succ_self T) (by norm_num)
  rcases Nat.lt_or_ge w2 2 with hw2 | hw2
  · have hw21 : w2 = 1 := by omega
    have hx1T : x1 ≤ T := by
      by_contra hlt
      push Not at hlt
      have hmT : m * T ≤ 4 * n := le_trans (Nat.mul_le_mul_left m hlt.le) s2
      have hm4 : m ≤ 4 * n := le_trans (Nat.le_mul_of_pos_right m hx1pos) s2
      have h6 : m ^ 6 * T ^ 4 ≤ 4096 * n ^ 6 := by
        calc m ^ 6 * T ^ 4 = m ^ 2 * (m * T) ^ 4 := by ring
          _ ≤ (4 * n) ^ 2 * (4 * n) ^ 4 := by gcongr
          _ = 4096 * n ^ 6 := by ring
      have : 0 < n ^ 6 := by positivity
      omega
    rw [hw21, mul_one] at hC
    omega
  · have huw2 : u * w2 ≤ 2 * v := by
      have := Nat.mul_le_mul_left u hw2
      omega
    rcases Nat.lt_or_ge w1 2 with hw1' | hw1'
    · have hw11 : w1 = 1 := by omega
      subst hw11
      have hum : m - r = u := by omega
      rw [hum] at H2
      have hmain : (m * u) ^ 3 * (x2 * x3 * w2) * u ≤ (m * u) ^ 3 * T ^ 4 * u := by
        calc (m * u) ^ 3 * (x2 * x3 * w2) * u = m ^ 3 * u ^ 3 * x2 * x3 * (u * w2) := by ring
          _ ≤ m ^ 3 * u ^ 3 * x2 * x3 * (2 * v) := by gcongr
          _ = 2 * m ^ 3 * u * (x2 * x3 * u ^ 2 * v) := by ring
          _ ≤ 2 * m ^ 3 * u * (18 * n ^ 3 * x1 ^ 3) := by gcongr
          _ = 36 * n ^ 3 * u * (m * x1) ^ 3 := by ring
          _ ≤ 36 * n ^ 3 * u * (4 * n) ^ 3 := by gcongr
          _ = 2304 * n ^ 6 * u := by ring
          _ ≤ (m * u) ^ 3 * T ^ 4 * u := by gcongr
      have hpos : 0 < (m * u) ^ 3 := by positivity
      have h1 := Nat.le_of_mul_le_mul_right hmain hupos
      have h2 := Nat.le_of_mul_le_mul_left h1 hpos
      have hZ : x2 * x3 * 1 ^ 3 * w2 = x2 * x3 * w2 := by ring
      rw [hZ] at hT4
      omega
    · have hmw1 : m * w1 ≤ 2 * u := by
        have := Nat.mul_le_mul_left m hw1'
        omega
      have hmain : m ^ 6 * (x2 * x3 * w1 ^ 3 * w2) * u ≤ m ^ 6 * T ^ 4 * u := by
        calc m ^ 6 * (x2 * x3 * w1 ^ 3 * w2) * u
            = m ^ 3 * x2 * x3 * (m * w1) ^ 3 * (u * w2) := by ring
          _ ≤ m ^ 3 * x2 * x3 * (2 * u) ^ 3 * (2 * v) := by gcongr
          _ = 16 * m ^ 3 * u * (x2 * x3 * u ^ 2 * v) := by ring
          _ ≤ 16 * m ^ 3 * u * (18 * n ^ 3 * x1 ^ 3) := by gcongr
          _ = 288 * n ^ 3 * u * (m * x1) ^ 3 := by ring
          _ ≤ 288 * n ^ 3 * u * (4 * n) ^ 3 := by gcongr
          _ = 18432 * n ^ 6 * u := by ring
          _ ≤ m ^ 6 * T ^ 4 * u := by gcongr
      have hpos : 0 < m ^ 6 := by positivity
      have h1 := Nat.le_of_mul_le_mul_right hmain hupos
      have h2 := Nat.le_of_mul_le_mul_left h1 hpos
      omega

end R0008

theorem R0008.proved : R0008.Claim := by
  intro hS m n T hm hn H1 H2 x hx
  obtain ⟨s1, s2, s3, s4, s5, s6, -⟩ := hS m n hn x hx
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨hx1, h12, h23, h34, -⟩ := hx
  simp only at s1 s2 s3 s4 s5 s6 hx1 h12 h23 h34
  have hx2pos : 0 < x2 := by omega
  have hdpos : 0 < Nat.gcd x2 x3 := Nat.gcd_pos_of_pos_left _ hx2pos
  have hepos : 0 < Nat.gcd x1 (Nat.gcd x2 x3) := Nat.gcd_pos_of_pos_left _ hx1
  have hed : Nat.gcd x1 (Nat.gcd x2 x3) ∣ Nat.gcd x2 x3 := Nat.gcd_dvd_right _ _
  have hq : n / m < x1 := by
    rw [Nat.div_lt_iff_lt_mul hm]
    rw [mul_comm] at s1
    exact s1
  have hqr : m * (n / m) + n % m = n := Nat.div_add_mod n m
  have hrm : n % m < m := Nat.mod_lt n hm
  have hupos : 0 < m * x1 - n := by omega
  have hq' : n * x1 / (m * x1 - n) < x2 := by
    rw [Nat.div_lt_iff_lt_mul hupos]
    exact s3.trans_eq (mul_comm _ _)
  have hqr' := Nat.div_add_mod (n * x1) (m * x1 - n)
  have hrm' := Nat.mod_lt (n * x1) hupos
  refine ⟨⟨Nat.sub_pos_of_lt hq, Nat.sub_pos_of_lt hq', hdpos, hepos, hed⟩, ?_⟩
  show (x2 / Nat.gcd x2 x3) * (x3 / Nat.gcd x2 x3) * Nat.gcd x1 (Nat.gcd x2 x3) ≤ T ∨
    (x1 - n / m) * (Nat.gcd x2 x3 / Nat.gcd x1 (Nat.gcd x2 x3)) ≤ T ∨
    (x1 - n / m) * (x2 - n * x1 / (m * x1 - n)) ≤ T
  have e1 : m * (x1 - n / m) + m * (n / m) = m * x1 := by
    rw [← mul_add, Nat.sub_add_cancel hq.le]
  have e2 : (m * x1 - n) * (x2 - n * x1 / (m * x1 - n)) + (m * x1 - n) * (n * x1 / (m * x1 - n))
      = (m * x1 - n) * x2 := by
    rw [← mul_add, Nat.sub_add_cancel hq'.le]
  have hef : Nat.gcd x1 (Nat.gcd x2 x3) * (Nat.gcd x2 x3 / Nat.gcd x1 (Nat.gcd x2 x3))
      = Nat.gcd x2 x3 := Nat.mul_div_cancel' hed
  have ha : Nat.gcd x2 x3 * (x2 / Nat.gcd x2 x3) = x2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : Nat.gcd x2 x3 * (x3 / Nat.gcd x2 x3) = x3 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  apply R0008.core m n T x1 x2 x3 (n % m) (m * x1 - n) (n * x1 % (m * x1 - n)) (x1 - n / m)
    (x2 - n * x1 / (m * x1 - n)) ((m * x1 - n) * x2 - n * x1) (x2 / Nat.gcd x2 x3)
    (x3 / Nat.gcd x2 x3) (Nat.gcd x1 (Nat.gcd x2 x3))
    (Nat.gcd x2 x3 / Nat.gcd x1 (Nat.gcd x2 x3)) hm hn H1 H2 hrm (by omega)
    (Nat.sub_pos_of_lt hq) (Nat.sub_le _ _) (by omega) s2 s4 (by omega) hrm'
    (Nat.sub_pos_of_lt hq') s6 (by rw [hef, ha]) (by rw [hef, hb]) hepos

module

public import Erdos148.Stmts2

@[expose] public section

open Erdos148

namespace R0003

/-- Certificate: one of the three key sizes is at most T.
Proof sketch. Let x in Quad m n, N = n x1, u = m x1 - n, v = u x2 - N, h = gcd(x1,n) (h ∣ u, so h ≤ u),
W1 = x1/h - ⌊n/(m h)⌋, w2 = x2 - ⌊N/u⌋, q = ⌊x4/(η π)⌋.
Facts: m h W1 < u + m h (so W1 ≥ 1, and m W1 ≤ 3n + m using u ≤ 3n);  u w2 < v + u;  (q+1) η π ≤ x4 + η π;
u ≥ m - n % m;  sizes (SizesS): m x1 ≤ 4n, u x2 ≤ 3N, v x3 ≤ 2 N x2, so u² v x2 x3 ≤ 18 N³;
IneqS: N x4 d ≤ h² η π x2 x3.
Cases. If v < u then w2 = 1 and QC = W1 ≤ T. If x4 < η π then q = 0 and QD = W1 ≤ T.
Otherwise u w2 ≤ 2v and (q+1) η π ≤ 2 x4.
 (a) u ≥ m h: m h W1 ≤ 2u, so (m h)³ u η π QB QC QD ≤ 32 u³ v d x4 (using d/e ≤ d), and by IneqS
     N m³ h QB QC QD ≤ 32 u² v x2 x3 ≤ 576 N³, so m⁵ QB QC QD ≤ 9216 n⁴ (x1 ≤ 4n/m).  As m - n%m ≤ m, if all three
     exceed T this contradicts 9216 n⁴ ≤ m² (m - n%m) T³.
 (b) u < m h: W1 = 1 and u η π QB QC QD ≤ 4 v d x4, so u³ N QB QC QD ≤ 4 h² u² v x2 x3 ≤ 72 h² N³, and with h ≤ u:
     u QB QC QD ≤ 72 N², so m² (m - n%m) QB QC QD ≤ 1152 n⁴, contradiction again.
For the corresponding prior proof (same style, different keys) see reading/prior-multi/Dev/P/Cert.lean. -/
def Claim : Prop := E148.SizesS → E148.IneqS → E148.CertS2

end R0003

theorem R0003.core (m n T a b c w u v h W D d w2 q P t : ℕ)
    (hm : 0 < m) (hn : 0 < n) (ha : 0 < a)
    (ht0 : 0 < t) (htm : t ≤ m) (htu : t ≤ u)
    (H1 : 9216 * n ^ 4 ≤ m ^ 2 * t * T ^ 3) (H2 : 3 * n + m ≤ m * T)
    (hu : m * a = u + n) (hma : m * a ≤ 4 * n) (hub : u * b ≤ 3 * n * a)
    (hvc : v * c ≤ 2 * n * a * b)
    (hh1 : 0 < h) (hhu : h ≤ u)
    (hW : m * h * W < u + m * h)
    (hw2 : u * w2 < v + u) (hw21 : 0 < w2)
    (hP : 0 < P) (hq : q * P ≤ w)
    (hD : D ≤ d)
    (hI : n * a * w * d ≤ h ^ 2 * P * (b * c)) :
    W * D ≤ T ∨ W * w2 ≤ T ∨ W * (q + 1) ≤ T := by
  have hu0 : 0 < u := lt_of_lt_of_le ht0 htu
  have hu3 : u ≤ 3 * n := by linarith
  have hWT : W ≤ T := by
    have e0 : 3 * n * 1 ≤ 3 * n * h := Nat.mul_le_mul_left (3 * n) hh1
    have h1 : h * (m * W) < h * (3 * n + m) := by nlinarith
    have h2 : m * W < 3 * n + m := Nat.lt_of_mul_lt_mul_left h1
    have h3 : m * W < m * T := by linarith
    exact (Nat.lt_of_mul_lt_mul_left h3).le
  by_cases hvu : v < u
  · right; left
    have e1 : u * w2 < u * 2 := by linarith
    have e2 : w2 < 2 := Nat.lt_of_mul_lt_mul_left e1
    have e3 : w2 = 1 := by omega
    subst e3
    simpa using hWT
  by_cases hwP : w < P
  · right; right
    have e1 : q * P < 1 * P := by linarith
    have e2 : q < 1 := Nat.lt_of_mul_lt_mul_right e1
    have e3 : q = 0 := by omega
    subst e3
    simpa using hWT
  push_neg at hvu hwP
  have hw2' : u * w2 ≤ 2 * v := by linarith
  have hQ' : P * (q + 1) ≤ 2 * w := by nlinarith
  have h7 : u ^ 2 * v * b * c ≤ 18 * n ^ 3 * a ^ 3 := by
    calc u ^ 2 * v * b * c = (u * b) * (v * c) * u := by ring
    _ ≤ (3 * n * a) * (2 * n * a * b) * u := Nat.mul_le_mul_right _ (Nat.mul_le_mul hub hvc)
    _ = 6 * n ^ 2 * a ^ 2 * (u * b) := by ring
    _ ≤ 6 * n ^ 2 * a ^ 2 * (3 * n * a) := Nat.mul_le_mul_left _ hub
    _ = 18 * n ^ 3 * a ^ 3 := by ring
  have h10 : (m * a) ^ 2 ≤ (4 * n) ^ 2 := Nat.pow_le_pow_left hma 2
  by_contra hcon
  push_neg at hcon
  obtain ⟨c1, c2, c3⟩ := hcon
  obtain ⟨X, hXdef⟩ : ∃ X, X = (W * D) * (W * w2) * (W * (q + 1)) := ⟨_, rfl⟩
  have hX : T ^ 3 < X := by
    rw [hXdef]
    calc T ^ 3 = T * T * T := by ring
    _ < _ := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' c1 c2) c3
  have hmain : m ^ 2 * t * X ≤ 9216 * n ^ 4 := by
    by_cases hcase : m * h ≤ u
    · have hsW : m * h * W ≤ 2 * u := by linarith
      have h1 : (m * h * W) ^ 3 ≤ (2 * u) ^ 3 := Nat.pow_le_pow_left hsW 3
      have h2 : (m * h * W) ^ 3 * (u * w2) * (P * (q + 1)) * D ≤ (2 * u) ^ 3 * (2 * v) * (2 * w) * d :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 hw2') hQ') hD
      have h3 : (m * h * W) ^ 3 * (u * w2) * (P * (q + 1)) * D * (n * a)
          ≤ (2 * u) ^ 3 * (2 * v) * (2 * w) * d * (n * a) := Nat.mul_le_mul_right _ h2
      have h4 : (2 * u) ^ 3 * (2 * v) * (2 * w) * d * (n * a) ≤ 32 * u ^ 3 * v * (h ^ 2 * P * (b * c)) := by
        calc (2 * u) ^ 3 * (2 * v) * (2 * w) * d * (n * a) = 32 * u ^ 3 * v * (n * a * w * d) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hI
      have h5 : (u * h ^ 2 * P) * (m ^ 3 * h * X * n * a) ≤ (u * h ^ 2 * P) * (32 * u ^ 2 * v * b * c) := by
        calc (u * h ^ 2 * P) * (m ^ 3 * h * X * n * a)
            = (m * h * W) ^ 3 * (u * w2) * (P * (q + 1)) * D * (n * a) := by rw [hXdef]; ring
        _ ≤ _ := h3.trans h4
        _ = _ := by ring
      have hK : 0 < u * h ^ 2 * P := Nat.mul_pos (Nat.mul_pos hu0 (pow_pos hh1 2)) hP
      have h6 : m ^ 3 * h * X * n * a ≤ 32 * u ^ 2 * v * b * c := Nat.le_of_mul_le_mul_left h5 hK
      have h8 : (n * a) * (m ^ 3 * h * X) ≤ (n * a) * (576 * n ^ 2 * a ^ 2) := by
        calc (n * a) * (m ^ 3 * h * X) = m ^ 3 * h * X * n * a := by ring
        _ ≤ 32 * u ^ 2 * v * b * c := h6
        _ = 32 * (u ^ 2 * v * b * c) := by ring
        _ ≤ 32 * (18 * n ^ 3 * a ^ 3) := Nat.mul_le_mul_left _ h7
        _ = (n * a) * (576 * n ^ 2 * a ^ 2) := by ring
      have h9 : m ^ 3 * h * X ≤ 576 * n ^ 2 * a ^ 2 :=
        Nat.le_of_mul_le_mul_left h8 (Nat.mul_pos hn ha)
      have ht3 : t ≤ m ^ 3 * h := by
        have e : m * 1 * 1 * 1 ≤ m * m * m * h := by
          gcongr <;> omega
        calc t ≤ m := htm
        _ = m * 1 * 1 * 1 := by ring
        _ ≤ m * m * m * h := e
        _ = m ^ 3 * h := by ring
      have e2 : t * X ≤ m ^ 3 * h * X := Nat.mul_le_mul_right _ ht3
      calc m ^ 2 * t * X = m ^ 2 * (t * X) := by ring
      _ ≤ m ^ 2 * (m ^ 3 * h * X) := Nat.mul_le_mul_left _ e2
      _ ≤ m ^ 2 * (576 * n ^ 2 * a ^ 2) := Nat.mul_le_mul_left _ h9
      _ = 576 * n ^ 2 * (m * a) ^ 2 := by ring
      _ ≤ 576 * n ^ 2 * (4 * n) ^ 2 := Nat.mul_le_mul_left _ h10
      _ = 9216 * n ^ 4 := by ring
    · push_neg at hcase
      have e1 : m * h * W < m * h * 2 := by linarith
      have hW2 : W < 2 := Nat.lt_of_mul_lt_mul_left e1
      have hW0 : 0 < W := by
        rcases Nat.eq_zero_or_pos W with h0 | h0
        · subst h0; simp at c1
        · exact h0
      have hW1 : W = 1 := by omega
      subst hW1
      have h2 : (u * w2) * (P * (q + 1)) * D ≤ (2 * v) * (2 * w) * d :=
        Nat.mul_le_mul (Nat.mul_le_mul hw2' hQ') hD
      have h3 : P * (u * X * n * a) ≤ P * (4 * h ^ 2 * v * b * c) := by
        calc P * (u * X * n * a) = (u * w2) * (P * (q + 1)) * D * (n * a) := by rw [hXdef]; ring
        _ ≤ (2 * v) * (2 * w) * d * (n * a) := Nat.mul_le_mul_right _ h2
        _ = 4 * v * (n * a * w * d) := by ring
        _ ≤ 4 * v * (h ^ 2 * P * (b * c)) := Nat.mul_le_mul_left _ hI
        _ = P * (4 * h ^ 2 * v * b * c) := by ring
      have h4 : u * X * n * a ≤ 4 * h ^ 2 * v * b * c := Nat.le_of_mul_le_mul_left h3 hP
      have hh2 : h ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hhu 2
      have h5 : (u ^ 2 * (n * a)) * (u * X) ≤ (u ^ 2 * (n * a)) * (72 * n ^ 2 * a ^ 2) := by
        calc (u ^ 2 * (n * a)) * (u * X) = u ^ 2 * (u * X * n * a) := by ring
        _ ≤ u ^ 2 * (4 * h ^ 2 * v * b * c) := Nat.mul_le_mul_left _ h4
        _ = 4 * h ^ 2 * (u ^ 2 * v * b * c) := by ring
        _ ≤ 4 * u ^ 2 * (18 * n ^ 3 * a ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hh2) h7
        _ = (u ^ 2 * (n * a)) * (72 * n ^ 2 * a ^ 2) := by ring
      have h6 : u * X ≤ 72 * n ^ 2 * a ^ 2 :=
        Nat.le_of_mul_le_mul_left h5 (Nat.mul_pos (pow_pos hu0 2) (Nat.mul_pos hn ha))
      calc m ^ 2 * t * X = m ^ 2 * (t * X) := by ring
      _ ≤ m ^ 2 * (u * X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ htu)
      _ ≤ m ^ 2 * (72 * n ^ 2 * a ^ 2) := Nat.mul_le_mul_left _ h6
      _ = 72 * n ^ 2 * (m * a) ^ 2 := by ring
      _ ≤ 72 * n ^ 2 * (4 * n) ^ 2 := Nat.mul_le_mul_left _ h10
      _ = 1152 * n ^ 4 := by ring
      _ ≤ 9216 * n ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
  have hpos : 0 < m ^ 2 * t := Nat.mul_pos (pow_pos hm 2) ht0
  have e : m ^ 2 * t * T ^ 3 < m ^ 2 * t * X := Nat.mul_lt_mul_of_pos_left hX hpos
  omega

theorem R0003.proved : R0003.Claim := by
  intro hS hI m n T hm hn hmn H1 H2 x hx
  obtain ⟨a, b, c, w⟩ := x
  have hS' := hS m n hn _ hx
  have hI' := hI m n hm hn hmn _ hx
  obtain ⟨ha, hab, hbc, hcw, -⟩ := hx
  obtain ⟨s1, s2, s3, s4, s5, s6, -⟩ := hS'
  dsimp only at s1 s2 s3 s4 s5 s6 hab hbc hcw ha
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hw : 0 < w := by omega
  obtain ⟨u, hu⟩ : ∃ u, u = m * a - n := ⟨_, rfl⟩
  rw [← hu] at s3 s4 s5 s6
  have hu' : m * a = u + n := by omega
  obtain ⟨v, hv⟩ : ∃ v, v = u * b - n * a := ⟨_, rfl⟩
  rw [← hv] at s5 s6
  -- t = m - n % m ≤ u
  have hk : n / m < a := (Nat.div_lt_iff_lt_mul hm).2 (by linarith)
  have hk2 : m * (n / m + 1) ≤ m * a := Nat.mul_le_mul_left m hk
  have hk3 : m * (n / m) + m ≤ m * a := by linarith
  have hmod := Nat.mod_add_div n m
  have hmodlt := Nat.mod_lt n hm
  have htu : m - n % m ≤ u := by omega
  have ht0 : 0 < m - n % m := by omega
  -- h
  have hh0 : 0 < Nat.gcd a n := Nat.gcd_pos_of_pos_left n ha
  have hu0 : 0 < u := by omega
  have hhu : Nat.gcd a n ≤ u := Nat.le_of_dvd hu0 (by
    rw [hu]
    exact Nat.dvd_sub (Dvd.dvd.mul_left (Nat.gcd_dvd_left a n) m) (Nat.gcd_dvd_right a n))
  have hWdef : E148.W1 m n (a, b, c, w) = a / Nat.gcd a n - n / (m * Nat.gcd a n) := rfl
  have hI2 : n * a * w * E148.dd (a, b, c, w)
      ≤ E148.hh n (a, b, c, w) ^ 2 * (E148.et n (a, b, c, w) * E148.pp (a, b, c, w)) * (b * c) := by
    rw [← mul_assoc (E148.hh n (a, b, c, w) ^ 2)]; exact hI'
  have hhh : E148.hh n (a, b, c, w) = Nat.gcd a n := rfl
  rw [hhh] at hI2
  have hga : Nat.gcd a n ∣ a := Nat.gcd_dvd_left a n
  obtain ⟨h, hhdef⟩ : ∃ h, h = Nat.gcd a n := ⟨_, rfl⟩
  rw [← hhdef] at hWdef hh0 hhu hI2 hga
  have hmh : 0 < m * h := Nat.mul_pos hm hh0
  have haA : h * (a / h) = a := Nat.mul_div_cancel' hga
  have hmA : m * h * (a / h) = m * a := by
    calc m * h * (a / h) = m * (h * (a / h)) := by ring
    _ = m * a := by rw [haA]
  have hkA : n / (m * h) < a / h := (Nat.div_lt_iff_lt_mul hmh).2 (by linarith)
  have hk1 : n / (m * h) * (m * h) ≤ n := Nat.div_mul_le_self n (m * h)
  have hk2' : n < m * h * (n / (m * h) + 1) := Nat.lt_mul_div_succ n hmh
  have hW0 : 0 < E148.W1 m n (a, b, c, w) := by rw [hWdef]; omega
  have hWlt : m * h * E148.W1 m n (a, b, c, w) < u + m * h := by
    rw [hWdef]
    have e1 : m * h * (a / h - n / (m * h)) + m * h * (n / (m * h)) = m * a := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hkA.le, hmA]
    linarith
  -- w2
  have hw2def : E148.w2 m n (a, b, c, w) = b - n * a / u := by
    show b - n * a / (m * a - n) = _
    rw [← hu]
  have hr : n * a / u < b := (Nat.div_lt_iff_lt_mul hu0).2 (by linarith)
  have hr1 : n * a / u * u ≤ n * a := Nat.div_mul_le_self _ _
  have hr2 : n * a < u * (n * a / u + 1) := Nat.lt_mul_div_succ _ hu0
  have e2 : u * (b - n * a / u) + u * (n * a / u) = u * b := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hr.le]
  have hv' : u * b = v + n * a := by omega
  have hw2lt : u * E148.w2 m n (a, b, c, w) < v + u := by
    rw [hw2def]; linarith
  have hw20 : 0 < E148.w2 m n (a, b, c, w) := by rw [hw2def]; omega
  -- P
  have het : 0 < E148.et n (a, b, c, w) := Nat.gcd_pos_of_pos_left _ hw
  have hpp : 0 < E148.pp (a, b, c, w) :=
    Nat.div_pos (Nat.le_of_dvd hw (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hw)
  have hP : 0 < E148.et n (a, b, c, w) * E148.pp (a, b, c, w) := Nat.mul_pos het hpp
  have hq : E148.qq n (a, b, c, w) * (E148.et n (a, b, c, w) * E148.pp (a, b, c, w)) ≤ w :=
    Nat.div_mul_le_self _ _
  have hdd : 0 < E148.dd (a, b, c, w) := Nat.gcd_pos_of_pos_left _ hb
  have hee : 0 < E148.ee (a, b, c, w) := Nat.gcd_pos_of_pos_left _ ha
  have hD : E148.dd (a, b, c, w) / E148.ee (a, b, c, w) ≤ E148.dd (a, b, c, w) := Nat.div_le_self _ _
  refine ⟨⟨hW0, hw20, hdd, hee, Nat.gcd_dvd_right _ _⟩, ?_⟩
  unfold E148.QB E148.QC E148.QD
  exact R0003.core m n T a b c w u v h _ _ _ _ _ _ (m - n % m) hm hn ha ht0 (Nat.sub_le _ _) htu
    H1 H2 hu' s2 s4 s6 hh0 hhu hWlt hw2lt hw20 hP hq hD hI2

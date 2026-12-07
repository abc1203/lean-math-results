module

public import Erdos148.Stmts2

@[expose] public section

open Erdos148

namespace R0004

/-- Fibers of key D have at most τ elements.
Proof sketch. All x in S have the same x1 (first component of the key) and, by FiberD1S, the same x4.
Then (x2, x3) satisfies the bilinear equation A x2 x3 = B x2 + C x3 + 0 with A = (m x1 - n) x4 - n x1 > 0 and
B = C = n x1 x4, so by BilinearS there are at most d((n x1 x4)²) solutions; x1 ≤ 4n, x2 ≤ 12 n², x3 ≤ 96 n⁴,
x4 ≤ 4608 n⁸ by SizesS, so (n x1 x4)² ≤ (100 n)^80 and DivLe applies.
For the analogous prior proof (key (x1,x2), bilinear in (x3,x4)) see reading/prior-multi/Dev/P/FiberC.lean. -/
def Claim : Prop := E148.BilinearS → E148.SizesS → E148.FiberD1S → E148.FiberDS

end R0004

namespace R0004

open E148

lemma quad_pos {m n : ℕ} {x : ℕ × ℕ × ℕ × ℕ} (hx : x ∈ Quad m n) :
    0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2.1 ∧ 0 < x.2.2.2 := by
  obtain ⟨h1, h2, h3, h4, _⟩ := hx
  refine ⟨h1, by omega, by omega, by omega⟩

lemma size_bound (hS : SizesS) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {x : ℕ × ℕ × ℕ × ℕ}
    (hx : x ∈ Quad m n) : (n * x.1 * x.2.2.2) ^ 2 ≤ (100 * n) ^ 80 := by
  obtain ⟨p1, p2, p3, p4⟩ := quad_pos hx
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hS m n hn x hx
  set a := x.1
  set b := x.2.1
  set e := x.2.2.1
  set d := x.2.2.2
  set u := m * a - n with hu
  set v := u * b - n * a with hv
  have ha : a ≤ 4 * n := le_trans (Nat.le_mul_of_pos_left a hm) s2
  have hu1 : 1 ≤ u := by omega
  have hb : b ≤ 12 * n ^ 2 := by
    have : b ≤ u * b := Nat.le_mul_of_pos_left b hu1
    have : n * a ≤ n * (4 * n) := Nat.mul_le_mul_left n ha
    nlinarith
  have he : e ≤ 2 * n * a * b := le_trans (Nat.le_mul_of_pos_left e s5) s6
  -- d ≤ n a b e
  set P := n * a * b with hP
  have hPpos : 0 < P := by positivity
  have hd : d ≤ P * e := by
    have key : v * e * d = P * e + P * d := by rw [s7]; ring
    have hgt : P + 1 ≤ v * e := by
      by_contra hc
      have : v * e * d ≤ P * d := Nat.mul_le_mul_right d (by omega)
      have : 0 < P * e := by positivity
      omega
    have : (P + 1) * d ≤ v * e * d := Nat.mul_le_mul_right d hgt
    nlinarith
  have he2 : e ≤ 96 * n ^ 4 := by
    have : 2 * n * a * b ≤ 2 * n * (4 * n) * (12 * n ^ 2) := by
      gcongr
    nlinarith
  have hd2 : d ≤ 4608 * n ^ 8 := by
    have : P * e ≤ n * (4 * n) * (12 * n ^ 2) * (96 * n ^ 4) := by
      rw [hP]; gcongr
    nlinarith
  have hfin : n * a * d ≤ 18432 * n ^ 10 := by
    have : n * a * d ≤ n * (4 * n) * (4608 * n ^ 8) := by gcongr
    nlinarith
  calc (n * a * d) ^ 2 ≤ (18432 * n ^ 10) ^ 2 := Nat.pow_le_pow_left hfin 2
    _ = 18432 ^ 2 * n ^ 20 := by ring
    _ ≤ 100 ^ 80 * n ^ 80 := by
      apply Nat.mul_le_mul (by norm_num)
      exact Nat.pow_le_pow_right hn (by norm_num)
    _ = (100 * n) ^ 80 := by ring

lemma bilin_eq {m n : ℕ} {x : ℕ × ℕ × ℕ × ℕ} (hx : x ∈ Quad m n) (hn : 0 < n) :
    n * x.2.2.2 + n * x.1 < m * x.1 * x.2.2.2 ∧
    (m * x.1 * x.2.2.2 - (n * x.2.2.2 + n * x.1)) * x.2.1 * x.2.2.1
      = n * x.1 * x.2.2.2 * x.2.1 + n * x.1 * x.2.2.2 * x.2.2.1 := by
  obtain ⟨p1, p2, p3, p4⟩ := quad_pos hx
  obtain ⟨_, _, _, _, heq⟩ := hx
  set a := x.1
  set b := x.2.1
  set e := x.2.2.1
  set c := x.2.2.2
  have hlt : n * c + n * a < m * a * c := by
    have hbe : 0 < b * e := by positivity
    apply Nat.lt_of_mul_lt_mul_right (a := b * e)
    have h1 : m * a * c * (b * e) = m * a * b * e * c := by ring
    rw [h1, heq]
    have : 0 < n * (a * e * c) := by positivity
    nlinarith
  refine ⟨hlt, ?_⟩
  zify [hlt.le]
  have heqz : ((m * a * b * e * c : ℕ) : ℤ) = ((n * (b * e * c + a * e * c + a * b * c + a * b * e) : ℕ) : ℤ) := by
    rw [heq]
  push_cast at heqz
  linear_combination heqz

theorem proved : Claim := by
  intro hB hS hD1 m n τ hm hn hτ k S hSk
  rcases S.eq_empty_or_nonempty with hE | ⟨x0, hx0⟩
  · simp [hE]
  obtain ⟨hq0, hk0⟩ := hSk x0 hx0
  -- every element shares x1 and x4 with x0
  have hsame : ∀ x ∈ S, x.1 = x0.1 ∧ x.2.2.2 = x0.2.2.2 := by
    intro x hx
    obtain ⟨hq, hk⟩ := hSk x hx
    have hkk : keyD n x = keyD n x0 := hk.trans hk0.symm
    refine ⟨?_, hD1 m n hn x hq x0 hq0 hkk⟩
    have := congrArg Prod.fst hkk
    simpa [keyD] using this
  set f : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ := fun x => (x.2.1, x.2.2.1) with hf
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    obtain ⟨hx1, hx4⟩ := hsame x hx
    obtain ⟨hy1, hy4⟩ := hsame y hy
    simp only [hf, Prod.mk.injEq] at hxy
    obtain ⟨h2, h3⟩ := hxy
    ext <;> simp_all
  rw [← Finset.card_image_of_injOn hinj]
  obtain ⟨p1, p2, p3, p4⟩ := quad_pos hq0
  obtain ⟨hlt0, _⟩ := bilin_eq hq0 hn
  set a := x0.1
  set c := x0.2.2.2
  have hApos : 0 < m * a * c - (n * c + n * a) := by omega
  have hNpos : 0 < (m * a * c - (n * c + n * a)) * 0 + (n * a * c) * (n * a * c) := by
    positivity
  have hcard := hB (m * a * c - (n * c + n * a)) (n * a * c) (n * a * c) 0 hApos hNpos (S.image f)
    (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hq, _⟩ := hSk x hx
      obtain ⟨hx1, hx4⟩ := hsame x hx
      obtain ⟨_, q2, q3, _⟩ := quad_pos hq
      obtain ⟨_, hbe⟩ := bilin_eq hq hn
      rw [hx1, hx4] at hbe
      refine ⟨q2, q3, ?_⟩
      simp only [hf, add_zero]
      exact hbe)
  refine le_trans hcard (hτ _ (by simpa using hNpos) ?_)
  have := size_bound hS hm hn hq0
  simp only [mul_zero, zero_add]
  calc n * a * c * (n * a * c) = (n * a * c) ^ 2 := by ring
    _ ≤ _ := this

end R0004

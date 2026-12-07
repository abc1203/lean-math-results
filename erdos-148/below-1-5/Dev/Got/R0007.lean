module

public import Dev.Stmts

@[expose] public section

namespace R0007

/-- fibers of key C are small, given the bilinear lemma and the size facts -/
def Claim : Prop := E148.BilinearS → E148.SizesS → E148.FiberCS

end R0007

theorem R0007.proved : R0007.Claim := by
  intro hBil hSz m n τ hm hn hDiv k S hS
  rcases S.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · simp [h]
  obtain ⟨hq0, hk0⟩ := hS x0 hx0
  obtain ⟨a, b, c, d⟩ := x0
  have hk : k = (a, b) := hk0.symm
  subst hk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hSz m n hn _ hq0
  dsimp only at h1 h2 h3 h4 h5 h6 h7
  have key : ∀ x ∈ S, x.1 = a ∧ x.2.1 = b := by
    intro x hx
    have := (hS x hx).2
    simp only [E148.keyC, Prod.mk.injEq] at this
    exact this
  have hinj : Set.InjOn (fun x : ℕ × ℕ × ℕ × ℕ => (x.2.2.1, x.2.2.2)) (S : Set (ℕ × ℕ × ℕ × ℕ)) := by
    intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := key x hx
    obtain ⟨hy1, hy2⟩ := key y hy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (hx1.trans hy1.symm) (Prod.ext (hx2.trans hy2.symm) (Prod.ext hxy.1 hxy.2))
  rw [← Finset.card_image_of_injOn hinj]
  have hapos : 0 < a := hq0.1
  have hab : a < b := hq0.2.1
  have hbpos : 0 < b := by omega
  have hNpos : 0 < n * a * b := by positivity
  have hpos2 : 0 < ((m * a - n) * b - n * a) * 0 + (n * a * b) * (n * a * b) := by
    simp only [Nat.mul_zero, Nat.zero_add]; positivity
  have hcard := hBil ((m * a - n) * b - n * a) (n * a * b) (n * a * b) 0 h5 hpos2
    (S.image (fun x : ℕ × ℕ × ℕ × ℕ => (x.2.2.1, x.2.2.2))) (by
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨hx1, hx2⟩ := key x hx
      have hq := (hS x hx).1
      have hs := hSz m n hn x hq
      rw [hx1, hx2] at hs
      obtain ⟨-, -, -, -, -, -, h7x⟩ := hs
      obtain ⟨q1, q2, q3, q4, -⟩ := hq
      refine ⟨?_, ?_, ?_⟩
      · show 0 < x.2.2.1
        omega
      · show 0 < x.2.2.2
        omega
      · show ((m * a - n) * b - n * a) * x.2.2.1 * x.2.2.2
          = n * a * b * x.2.2.1 + n * a * b * x.2.2.2 + 0
        rw [h7x]; ring)
  refine le_trans hcard (hDiv _ hpos2 ?_)
  simp only [Nat.mul_zero, Nat.zero_add]
  have ha4 : a ≤ 4 * n := by
    calc a ≤ m * a := Nat.le_mul_of_pos_left a hm
      _ ≤ 4 * n := h2
  have hu : 0 < m * a - n := Nat.sub_pos_of_lt h1
  have hb : b ≤ 3 * n * a := by
    calc b ≤ (m * a - n) * b := Nat.le_mul_of_pos_left b hu
      _ ≤ 3 * n * a := h4
  have hb12 : b ≤ 12 * n ^ 2 := by
    calc b ≤ 3 * n * a := hb
      _ ≤ 3 * n * (4 * n) := Nat.mul_le_mul_left _ ha4
      _ = 12 * n ^ 2 := by ring
  have hN : n * a * b ≤ 48 * n ^ 4 := by
    calc n * a * b ≤ n * (4 * n) * (12 * n ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ha4) hb12
      _ = 48 * n ^ 4 := by ring
  have hn8 : n ^ 8 ≤ n ^ 80 := Nat.pow_le_pow_right hn (by norm_num)
  calc n * a * b * (n * a * b) ≤ (48 * n ^ 4) * (48 * n ^ 4) := Nat.mul_le_mul hN hN
    _ = 2304 * n ^ 8 := by ring
    _ ≤ 100 ^ 80 * n ^ 80 := Nat.mul_le_mul (by norm_num) hn8
    _ = (100 * n) ^ 80 := by ring

module

public import Dev.Stmts

@[expose] public section

namespace R0006

/-- fibers of key B are small, given Lemma G and the size facts -/
def Claim : Prop := E148.LemmaGS → E148.SizesS → E148.FiberBS

end R0006

namespace R0006
open E148

lemma eqn (m n x1 x2 x3 x4 u d a b : ℕ) (hd : 0 < d) (hu : m * x1 = u + n)
    (h2 : x2 = a * d) (h3 : x3 = b * d)
    (h : m * x1 * x2 * x3 * x4 =
      n * (x2 * x3 * x4 + x1 * x3 * x4 + x1 * x2 * x4 + x1 * x2 * x3)) :
    (u * d) * a * b * x4 = (n * x1) * b * x4 + (n * x1) * a * x4 + (n * x1 * d) * a * b := by
  subst h2 h3
  rw [hu] at h
  apply Nat.eq_of_mul_eq_mul_left hd
  apply Nat.add_right_cancel (m := n * (a * d) * (b * d) * x4)
  calc d * (u * d * a * b * x4) + n * (a * d) * (b * d) * x4
        = (u + n) * (a * d) * (b * d) * x4 := by ring
    _ = _ := h
    _ = _ := by ring

lemma bound (n u d x1 : ℕ) (hn : 0 < n) (hu : u ≤ 4 * n) (hd : d ≤ 12 * n ^ 2)
    (hx : x1 ≤ 4 * n) :
    (u * d + 1) * (n * x1 * d) ^ 2 * (n * x1) ^ 4 * (n * x1) ^ 4 ≤ (100 * n) ^ 80 := by
  have h1 : u * d + 1 ≤ 49 * n ^ 3 := by
    have e1 : u * d ≤ 4 * n * (12 * n ^ 2) := Nat.mul_le_mul hu hd
    have e2 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
    have e3 : 4 * n * (12 * n ^ 2) = 48 * n ^ 3 := by ring
    omega
  have h2 : n * x1 * d ≤ 48 * n ^ 4 := by
    calc n * x1 * d ≤ n * (4 * n) * (12 * n ^ 2) := by gcongr
      _ = 48 * n ^ 4 := by ring
  have h3 : n * x1 ≤ 4 * n ^ 2 := by
    calc n * x1 ≤ n * (4 * n) := by gcongr
      _ = _ := by ring
  calc _ ≤ (49 * n ^ 3) * (48 * n ^ 4) ^ 2 * (4 * n ^ 2) ^ 4 * (4 * n ^ 2) ^ 4 := by gcongr
    _ = (49 * 48 ^ 2 * 4 ^ 8) * n ^ 27 := by ring
    _ ≤ 100 ^ 80 * n ^ 80 := by
        apply Nat.mul_le_mul
        · norm_num
        · exact Nat.pow_le_pow_right hn (by norm_num)
    _ = (100 * n) ^ 80 := by ring

lemma fiber (hG : LemmaGS) (hSz : SizesS) (m n τ : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hτ : DivLe ((100 * n) ^ 80) τ) (k1 d : ℕ) (T : Finset (ℕ × ℕ × ℕ × ℕ))
    (hT : ∀ x ∈ T, x ∈ Quad m n ∧ x.1 = k1 ∧ dd x = d) : T.card ≤ τ ^ 4 := by
  rcases T.eq_empty_or_nonempty with hE | ⟨x0, hx0⟩
  · simp [hE]
  obtain ⟨hq0, hk0, hd0⟩ := hT x0 hx0
  obtain ⟨s1, s2, s3, s4, -⟩ := hSz m n hn x0 hq0
  rw [hk0] at s1 s2 s3 s4
  have hx2pos : 0 < x0.2.1 := by have := hq0.2.1; omega
  have hdpos : 0 < d := by rw [← hd0]; exact Nat.gcd_pos_of_pos_left _ hx2pos
  have hdx2 : d ≤ x0.2.1 := by
    rw [← hd0]; exact Nat.le_of_dvd hx2pos (Nat.gcd_dvd_left _ _)
  have hk1pos : 0 < k1 := by rw [← hk0]; exact hq0.1
  have hk1 : k1 ≤ 4 * n := le_trans (Nat.le_mul_of_pos_left _ hm) s2
  have hupos : 0 < m * k1 - n := by omega
  have hx2 : x0.2.1 ≤ 12 * n ^ 2 := by
    calc x0.2.1 ≤ (m * k1 - n) * x0.2.1 := Nat.le_mul_of_pos_left _ hupos
      _ ≤ 3 * n * k1 := s4
      _ ≤ 3 * n * (4 * n) := Nat.mul_le_mul_left _ hk1
      _ = 12 * n ^ 2 := by ring
  have hu4 : m * k1 - n ≤ 4 * n := by omega
  let f : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun x => (x.2.1 / d, x.2.2.1 / d, x.2.2.2)
  have hinj : Set.InjOn f T := by
    intro x hx y hy hxy
    obtain ⟨-, hkx, hdx⟩ := hT x hx
    obtain ⟨-, hky, hdy⟩ := hT y hy
    simp only [f, Prod.mk.injEq] at hxy
    obtain ⟨e1, e2, e3⟩ := hxy
    have dx2 : d ∣ x.2.1 := hdx ▸ Nat.gcd_dvd_left _ _
    have dx3 : d ∣ x.2.2.1 := hdx ▸ Nat.gcd_dvd_right _ _
    have dy2 : d ∣ y.2.1 := hdy ▸ Nat.gcd_dvd_left _ _
    have dy3 : d ∣ y.2.2.1 := hdy ▸ Nat.gcd_dvd_right _ _
    have f2 : x.2.1 = y.2.1 := by
      rw [← Nat.div_mul_cancel dx2, ← Nat.div_mul_cancel dy2, e1]
    have f3 : x.2.2.1 = y.2.2.1 := by
      rw [← Nat.div_mul_cancel dx3, ← Nat.div_mul_cancel dy3, e2]
    exact Prod.ext (hkx.trans hky.symm) (Prod.ext f2 (Prod.ext f3 e3))
  rw [← Finset.card_image_of_injOn hinj]
  apply hG ((m * k1 - n) * d) (n * k1) (n * k1) (n * k1 * d) τ (Nat.mul_pos hupos hdpos)
    (Nat.mul_pos hn hk1pos) (Nat.mul_pos hn hk1pos) (Nat.mul_pos (Nat.mul_pos hn hk1pos) hdpos)
  · intro N hN hNle
    exact hτ N hN (hNle.trans (bound n _ d k1 hn hu4 (hdx2.trans hx2) hk1))
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hq, hkx, hdx⟩ := hT x hx
    have dx2 : d ∣ x.2.1 := hdx ▸ Nat.gcd_dvd_left _ _
    have dx3 : d ∣ x.2.2.1 := hdx ▸ Nat.gcd_dvd_right _ _
    have p2 : 0 < x.2.1 := by have := hq.2.1; omega
    have p3 : 0 < x.2.2.1 := by have := hq.2.2.1; omega
    have p4 : 0 < x.2.2.2 := by have := hq.2.2.2.1; omega
    have hcop : Nat.Coprime (x.2.1 / d) (x.2.2.1 / d) := by
      rw [← hdx]; exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ p2)
    have hmk : m * x.1 = (m * k1 - n) + n := by rw [hkx]; omega
    have heq := eqn m n x.1 x.2.1 x.2.2.1 x.2.2.2 (m * k1 - n) d (x.2.1 / d) (x.2.2.1 / d)
      hdpos hmk (Nat.div_mul_cancel dx2).symm (Nat.div_mul_cancel dx3).symm hq.2.2.2.2
    rw [hkx] at heq
    refine ⟨Nat.div_pos (Nat.le_of_dvd p2 dx2) hdpos, Nat.div_pos (Nat.le_of_dvd p3 dx3) hdpos,
      p4, hcop, heq⟩

end R0006

theorem R0006.proved : R0006.Claim := by
  intro hG hSz m n τ hm hn hτ k S hS
  obtain ⟨k1, k2⟩ := k
  rcases S.eq_empty_or_nonempty with hE | ⟨x0, hx0⟩
  · simp [hE]
  obtain ⟨hq0, hk0⟩ := hS x0 hx0
  have hx01 : x0.1 = k1 := congrArg Prod.fst hk0
  have hk1pos : 0 < k1 := by rw [← hx01]; exact hq0.1
  have hk1 : k1 ≤ 4 * n := by
    have := (hSz m n hn x0 hq0).2.1
    rw [hx01] at this
    exact le_trans (Nat.le_mul_of_pos_left _ hm) this
  have hbig : k1 ≤ (100 * n) ^ 80 :=
    calc k1 ≤ 4 * n := hk1
      _ ≤ 100 * n := by omega
      _ ≤ (100 * n) ^ 80 := Nat.le_self_pow (by norm_num) _
  calc S.card ≤ τ ^ 4 * k1.divisors.card := by
        apply Finset.card_le_mul_card_image_of_maps_to (f := E148.ee)
        · intro x hx
          obtain ⟨-, hk⟩ := hS x hx
          have h1 : x.1 = k1 := congrArg Prod.fst hk
          rw [Nat.mem_divisors]
          refine ⟨?_, hk1pos.ne'⟩
          rw [← h1]; exact Nat.gcd_dvd_left _ _
        · intro e _
          apply R0006.fiber hG hSz m n τ hm hn hτ k1 (k2 * e)
          intro x hx
          obtain ⟨hxS, hxe⟩ := Finset.mem_filter.mp hx
          obtain ⟨hq, hk⟩ := hS x hxS
          have h1 : x.1 = k1 := congrArg Prod.fst hk
          have h2 : E148.dd x / E148.ee x = k2 := congrArg Prod.snd hk
          have hdvd : E148.ee x ∣ E148.dd x := Nat.gcd_dvd_right _ _
          refine ⟨hq, h1, ?_⟩
          rw [← Nat.div_mul_cancel hdvd, h2, hxe]
    _ ≤ τ ^ 4 * τ := Nat.mul_le_mul_left _ (hτ k1 hk1pos hbig)
    _ = τ ^ 5 := by ring

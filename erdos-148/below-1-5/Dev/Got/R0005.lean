module

public import Dev.Stmts

@[expose] public section

namespace R0005

/-- fibers of key A are small, given Lemma G and the size facts -/
def Claim : Prop := E148.LemmaGS → E148.SizesS → E148.FiberAS

end R0005

lemma R0005_key (m n x1 x2 x3 x4 e t y a b : ℕ) (he : 0 < e) (ht : 0 < t)
    (hx1 : x1 = e * y) (hx2 : x2 = e * t * a) (hx3 : x3 = e * t * b)
    (hq : m * x1 * x2 * x3 * x4 = n * (x2 * x3 * x4 + x1 * x3 * x4 + x1 * x2 * x4 + x1 * x2 * x3)) :
    (m * e * a * b) * y * t * x4
      = (n * a * b) * t * x4 + (n * (a + b)) * y * x4 + (n * e * a * b) * y * t := by
  subst hx1 hx2 hx3
  apply Nat.eq_of_mul_eq_mul_left (show 0 < e * e * t by positivity)
  calc e * e * t * ((m * e * a * b) * y * t * x4)
        = m * (e * y) * (e * t * a) * (e * t * b) * x4 := by ring
    _ = n * ((e * t * a) * (e * t * b) * x4 + (e * y) * (e * t * b) * x4
          + (e * y) * (e * t * a) * x4 + (e * y) * (e * t * a) * (e * t * b)) := hq
    _ = e * e * t * ((n * a * b) * t * x4 + (n * (a + b)) * y * x4 + (n * e * a * b) * y * t) := by
          ring

lemma R0005_decomp (m n : ℕ) (x : ℕ × ℕ × ℕ × ℕ) (hx : x ∈ E148.Quad m n) :
    0 < E148.ee x ∧ 0 < E148.dd x / E148.ee x ∧ 0 < x.1 / E148.ee x ∧
    0 < x.2.1 / E148.dd x ∧ 0 < x.2.2.1 / E148.dd x ∧ 0 < x.2.2.2 ∧
    x.1 = E148.ee x * (x.1 / E148.ee x) ∧ E148.dd x = E148.ee x * (E148.dd x / E148.ee x) ∧
    x.2.1 = E148.dd x * (x.2.1 / E148.dd x) ∧ x.2.2.1 = E148.dd x * (x.2.2.1 / E148.dd x) := by
  obtain ⟨h0, h12, h23, h34, -⟩ := hx
  have hd : 0 < E148.dd x := Nat.gcd_pos_of_pos_left _ (by omega)
  have he : 0 < E148.ee x := Nat.gcd_pos_of_pos_left _ h0
  have he1 : E148.ee x ∣ x.1 := Nat.gcd_dvd_left _ _
  have he2 : E148.ee x ∣ E148.dd x := Nat.gcd_dvd_right _ _
  have hd2 : E148.dd x ∣ x.2.1 := Nat.gcd_dvd_left _ _
  have hd3 : E148.dd x ∣ x.2.2.1 := Nat.gcd_dvd_right _ _
  exact ⟨he, Nat.div_pos (Nat.le_of_dvd hd he2) he, Nat.div_pos (Nat.le_of_dvd h0 he1) he,
    Nat.div_pos (Nat.le_of_dvd (by omega) hd2) hd, Nat.div_pos (Nat.le_of_dvd (by omega) hd3) hd,
    by omega, (Nat.mul_div_cancel' he1).symm, (Nat.mul_div_cancel' he2).symm,
    (Nat.mul_div_cancel' hd2).symm, (Nat.mul_div_cancel' hd3).symm⟩

lemma R0005_sizes (m n x1 x2 x3 : ℕ) (h1 : n < m * x1) (h2 : m * x1 ≤ 4 * n)
    (h4 : (m * x1 - n) * x2 ≤ 3 * n * x1) (h5 : 0 < (m * x1 - n) * x2 - n * x1)
    (h6 : ((m * x1 - n) * x2 - n * x1) * x3 ≤ 2 * n * x1 * x2) (hm : 0 < m) :
    m ≤ 4 * n ∧ x1 ≤ 4 * n ∧ x2 ≤ 12 * n ^ 2 ∧ x3 ≤ 96 * n ^ 4 := by
  have hx1 : 1 ≤ x1 := by
    rcases Nat.eq_zero_or_pos x1 with h | h
    · subst h; simp at h1
    · exact h
  have hu1 : 1 ≤ m * x1 - n := by omega
  generalize hu : m * x1 - n = u at h4 h5 h6 hu1
  generalize hv : u * x2 - n * x1 = v at h5 h6
  have a1 : m ≤ 4 * n := by nlinarith
  have a2 : x1 ≤ 4 * n := by nlinarith
  have a3 : x2 ≤ 3 * n * x1 := by nlinarith
  have a4 : x2 ≤ 12 * n ^ 2 := by nlinarith
  have a5 : x3 ≤ 2 * n * x1 * x2 := by nlinarith
  have a6 : x3 ≤ 96 * n ^ 4 := by
    calc x3 ≤ 2 * n * x1 * x2 := a5
      _ ≤ 2 * n * (4 * n) * (12 * n ^ 2) := by gcongr
      _ = 96 * n ^ 4 := by ring
  exact ⟨a1, a2, a4, a6⟩

theorem R0005.proved : R0005.Claim := by
  intro hG hS m n τ hm hn hτ k S hSk
  rcases S.eq_empty_or_nonempty with hE | ⟨x0, hx0⟩
  · simp [hE]
  obtain ⟨a, b, e⟩ := k
  obtain ⟨hq0, hk0⟩ := hSk x0 hx0
  have ha0 : x0.2.1 / E148.dd x0 = a := congrArg (fun k => k.1) hk0
  have hb0 : x0.2.2.1 / E148.dd x0 = b := congrArg (fun k => k.2.1) hk0
  have he0 : E148.ee x0 = e := congrArg (fun k => k.2.2) hk0
  obtain ⟨pe, -, -, pa, pb, -, -, -, -, -⟩ := R0005_decomp m n x0 hq0
  rw [ha0] at pa
  rw [hb0] at pb
  rw [he0] at pe
  have hx01 : 0 < x0.1 := hq0.1
  obtain ⟨s1, s2, -, s4, s5, s6, -⟩ := hS m n hn x0 hq0
  obtain ⟨b1, b2, b3, b4⟩ := R0005_sizes m n x0.1 x0.2.1 x0.2.2.1 s1 s2 s4 s5 s6 hm
  have le_e : e ≤ x0.1 := by rw [← he0]; exact Nat.le_of_dvd hx01 (Nat.gcd_dvd_left _ _)
  have le_a : a ≤ x0.2.1 := by rw [← ha0]; exact Nat.div_le_self _ _
  have le_b : b ≤ x0.2.2.1 := by rw [← hb0]; exact Nat.div_le_self _ _
  obtain ⟨M, hM⟩ : ∃ M, M = 100 * n := ⟨_, rfl⟩
  have hM2 : 2 ≤ M := by omega
  have bm : m ≤ M := by omega
  have bn : n ≤ M := by omega
  have be : e ≤ M := by omega
  have ba : a ≤ M ^ 2 := by
    have : M ^ 2 = 10000 * n ^ 2 := by rw [hM]; ring
    rw [this]; linarith
  have bb : b ≤ M ^ 4 := by
    have : M ^ 4 = 100000000 * n ^ 4 := by rw [hM]; ring
    rw [this]; linarith
  have hα : m * e * a * b + 1 ≤ M ^ 9 := by
    have h1 : m * e * a * b ≤ M * M * M ^ 2 * M ^ 4 := by gcongr
    have h2 : M ^ 8 + 1 ≤ M ^ 9 := by
      have h9 : M ^ 9 = M * M ^ 8 := by ring
      have h8 : 1 ≤ M ^ 8 := Nat.one_le_pow 8 M (by omega)
      have h28 : 2 * M ^ 8 ≤ M * M ^ 8 := Nat.mul_le_mul_right (M ^ 8) hM2
      omega
    have h3 : M * M * M ^ 2 * M ^ 4 = M ^ 8 := by ring
    omega
  have hε : n * e * a * b ≤ M ^ 8 := by
    calc n * e * a * b ≤ M * M * M ^ 2 * M ^ 4 := by gcongr
      _ = M ^ 8 := by ring
  have hβ : n * a * b ≤ M ^ 7 := by
    calc n * a * b ≤ M * M ^ 2 * M ^ 4 := by gcongr
      _ = M ^ 7 := by ring
  have hγ : n * (a + b) ≤ M ^ 6 := by
    have h1 : M ^ 2 + M ^ 4 ≤ M ^ 5 := by
      have h5 : M ^ 5 = M * M ^ 4 := by ring
      have h24 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h25 : 2 * M ^ 4 ≤ M * M ^ 4 := Nat.mul_le_mul_right (M ^ 4) hM2
      omega
    calc n * (a + b) ≤ M * (M ^ 2 + M ^ 4) := by gcongr
      _ ≤ M * M ^ 5 := by gcongr
      _ = M ^ 6 := by ring
  have hbound : (m * e * a * b + 1) * (n * e * a * b) ^ 2 * (n * a * b) ^ 4 * (n * (a + b)) ^ 4
      ≤ (100 * n) ^ 80 := by
    rw [← hM]
    calc _ ≤ M ^ 9 * (M ^ 8) ^ 2 * (M ^ 7) ^ 4 * (M ^ 6) ^ 4 := by gcongr
      _ = M ^ 77 := by ring
      _ ≤ M ^ 80 := Nat.pow_le_pow_right (by omega) (by norm_num)
  let f : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun x => (x.1 / E148.ee x, E148.dd x / E148.ee x, x.2.2.2)
  have hinj : Set.InjOn f S := by
    intro x hx x' hx' hxx
    obtain ⟨hq, hk⟩ := hSk x hx
    obtain ⟨hq', hk'⟩ := hSk x' hx'
    obtain ⟨-, -, -, -, -, -, d1, d2, d3, d4⟩ := R0005_decomp m n x hq
    obtain ⟨-, -, -, -, -, -, d1', d2', d3', d4'⟩ := R0005_decomp m n x' hq'
    have hkk : E148.keyA x = E148.keyA x' := hk.trans hk'.symm
    simp only [E148.keyA, Prod.mk.injEq] at hkk
    obtain ⟨k1, k2, k3⟩ := hkk
    simp only [f, Prod.mk.injEq] at hxx
    obtain ⟨f1, f2, f3⟩ := hxx
    have hdd : E148.dd x = E148.dd x' := by
      calc E148.dd x = E148.ee x * (E148.dd x / E148.ee x) := d2
        _ = E148.ee x' * (E148.dd x' / E148.ee x') := by rw [f2, k3]
        _ = E148.dd x' := d2'.symm
    have e1 : x.1 = x'.1 := by
      calc x.1 = E148.ee x * (x.1 / E148.ee x) := d1
        _ = E148.ee x' * (x'.1 / E148.ee x') := by rw [f1, k3]
        _ = x'.1 := d1'.symm
    have e2 : x.2.1 = x'.2.1 := by
      calc x.2.1 = E148.dd x * (x.2.1 / E148.dd x) := d3
        _ = E148.dd x' * (x'.2.1 / E148.dd x') := by rw [k1, hdd]
        _ = x'.2.1 := d3'.symm
    have e3 : x.2.2.1 = x'.2.2.1 := by
      calc x.2.2.1 = E148.dd x * (x.2.2.1 / E148.dd x) := d4
        _ = E148.dd x' * (x'.2.2.1 / E148.dd x') := by rw [k2, hdd]
        _ = x'.2.2.1 := d4'.symm
    exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 f3))
  rw [← Finset.card_image_of_injOn hinj]
  refine hG (m * e * a * b) (n * a * b) (n * (a + b)) (n * e * a * b) τ
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hm pe) pa) pb)
    (Nat.mul_pos (Nat.mul_pos hn pa) pb)
    (Nat.mul_pos hn (by omega))
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hn pe) pa) pb) ?_ (S.image f) ?_
  · intro N hN hle
    exact hτ N hN (le_trans hle hbound)
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hq, hk⟩ := hSk x hx
    have ha : x.2.1 / E148.dd x = a := congrArg (fun k => k.1) hk
    have hb : x.2.2.1 / E148.dd x = b := congrArg (fun k => k.2.1) hk
    have he : E148.ee x = e := congrArg (fun k => k.2.2) hk
    obtain ⟨pe', pt, py, -, -, p4, d1, d2, d3, d4⟩ := R0005_decomp m n x hq
    have pe'' : 0 < e := he ▸ pe'
    refine ⟨py, pt, p4, Nat.coprime_div_gcd_div_gcd pe', ?_⟩
    obtain ⟨-, -, -, -, hqe⟩ := hq
    have hx1 : x.1 = e * (x.1 / E148.ee x) := by rw [← he]; exact d1
    have hx2 : x.2.1 = e * (E148.dd x / E148.ee x) * a := by
      rw [← he, ← ha, ← d2]; exact d3
    have hx3 : x.2.2.1 = e * (E148.dd x / E148.ee x) * b := by
      rw [← he, ← hb, ← d2]; exact d4
    exact R0005_key m n x.1 x.2.1 x.2.2.1 x.2.2.2 e (E148.dd x / E148.ee x) (x.1 / E148.ee x) a b
      pe'' pt hx1 hx2 hx3 hqe

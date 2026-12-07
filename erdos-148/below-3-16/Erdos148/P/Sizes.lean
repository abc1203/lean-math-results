module

public import Erdos148.Stmts

@[expose] public section

open Erdos148

/-! Size facts for nondecreasing quadruples (copied from the prior verified proof). -/

namespace PSz

theorem proved : E148.SizesS := by
  intro m n hn x hx
  obtain ⟨a, b, c, d⟩ := x
  simp only [E148.Quad, Set.mem_ofPred_eq] at hx
  obtain ⟨ha, hab, hbc, hcd, h⟩ := hx
  simp only
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hd : 0 < d := by omega
  have hbcd : 0 < b * c * d := by positivity
  have hcd' : 0 < c * d := by positivity
  -- (a)
  have h1 : n < m * a := by
    have hpos : 0 < n * (a * c * d + a * b * d + a * b * c) := by positivity
    have : n * (b * c * d) < (m * a) * (b * c * d) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right this
  -- (b)
  have h2 : m * a ≤ 4 * n := by
    have e1 : a * c * d ≤ b * c * d := by
      apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
    have e2 : a * b * d ≤ b * c * d := by
      have : a * b ≤ b * c := by nlinarith
      exact Nat.mul_le_mul_right d this
    have e3 : a * b * c ≤ b * c * d := by
      have : a * b * c ≤ b * c * d := by
        have h3 : a * (b * c) ≤ d * (b * c) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      exact this
    have : (m * a) * (b * c * d) ≤ (4 * n) * (b * c * d) := by nlinarith
    exact Nat.le_of_mul_le_mul_right this hbcd
  obtain ⟨u, hu⟩ : ∃ u, m * a = n + u := ⟨m * a - n, by omega⟩
  have hsub : m * a - n = u := by omega
  rw [hsub]
  have hU : u * (b * c * d) = n * a * (c * d + b * d + b * c) := by
    have : n * (b * c * d) + u * (b * c * d)
        = n * (b * c * d) + n * a * (c * d + b * d + b * c) := by
      rw [← add_mul, ← hu]; linarith [h]
    omega
  -- (c)
  have h3 : n * a < u * b := by
    have hpos : 0 < n * a * (b * d + b * c) := by positivity
    have : (n * a) * (c * d) < (u * b) * (c * d) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right this
  have h4 : u * b ≤ 3 * n * a := by
    have e1 : b * d ≤ c * d := Nat.mul_le_mul_right d (by omega)
    have e2 : b * c ≤ c * d := by
      have : b * c ≤ d * c := Nat.mul_le_mul_right c (by omega)
      linarith [Nat.mul_comm c d]
    have f1 := Nat.mul_le_mul_left (n * a) e1
    have f2 := Nat.mul_le_mul_left (n * a) e2
    have : (u * b) * (c * d) ≤ (3 * n * a) * (c * d) := by nlinarith
    exact Nat.le_of_mul_le_mul_right this hcd'
  obtain ⟨v, hv⟩ : ∃ v, u * b = n * a + v := ⟨u * b - n * a, by omega⟩
  have hsub2 : u * b - n * a = v := by omega
  rw [hsub2]
  have hV : v * c * d = n * a * b * (c + d) := by
    have : n * a * (c * d) + v * c * d = n * a * (c * d) + n * a * b * (c + d) := by
      have : (n * a + v) * (c * d) = n * a * (c * d + b * d + b * c) := by
        rw [← hv]; linarith [hU]
      linarith
    omega
  have h5 : v * c ≤ 2 * n * a * b := by
    have e : c ≤ d := by omega
    have f := Nat.mul_le_mul_left (n * a * b) e
    have : (v * c) * d ≤ (2 * n * a * b) * d := by nlinarith
    exact Nat.le_of_mul_le_mul_right this hd
  refine ⟨h1, h2, h3, h4, by omega, h5, hV⟩

end PSz

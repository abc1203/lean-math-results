module

public import Dev.Stmts2

@[expose] public section

namespace R0015

/-- the number of x with a given t is at most d(n^2 + m t) -/
def Claim : Prop := E148.FiberTS

end R0015

theorem R0015.proved : R0015.Claim := by
  intro m n t hn s hs
  have hpos : 0 < n ^ 2 + m * t := by positivity
  apply Finset.card_le_card_of_injOn (fun x => m * x - n)
  · intro x hx
    simp only [Finset.mem_coe, Nat.mem_divisors] at hx ⊢
    refine ⟨?_, hpos.ne'⟩
    obtain ⟨h1, h2⟩ := hs x hx
    have hdm := Nat.div_add_mod (n * x) (m * x - n)
    have hmod : (n * x) % (m * x - n) < m * x - n := Nat.mod_lt _ (by omega)
    generalize hu : m * x - n = u at hdm hmod h2 ⊢
    generalize hq : (n * x) / u = q at hdm
    generalize hr : (n * x) % u = r at hdm hmod h2
    have hmx : m * x = u + n := by omega
    have ht : n * x + t = u * (q + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have key : u ∣ n * u + (n ^ 2 + m * t) := by
      have e : n * u + (n ^ 2 + m * t) = u * (m * (q + 1)) := by
        calc n * u + (n ^ 2 + m * t) = n * (u + n) + m * t := by ring
          _ = n * (m * x) + m * t := by rw [hmx]
          _ = m * (n * x + t) := by ring
          _ = m * (u * (q + 1)) := by rw [ht]
          _ = u * (m * (q + 1)) := by ring
      rw [e]
      exact dvd_mul_right _ _
    exact (Nat.dvd_add_right (dvd_mul_left u n)).mp key
  · intro x1 hx1 x2 hx2 heq
    simp only [Finset.mem_coe] at hx1 hx2
    simp only at heq
    obtain ⟨a1, _⟩ := hs x1 hx1
    obtain ⟨a2, _⟩ := hs x2 hx2
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at a1
      · exact h
    have : m * x1 = m * x2 := by omega
    exact Nat.eq_of_mul_eq_mul_left hm this

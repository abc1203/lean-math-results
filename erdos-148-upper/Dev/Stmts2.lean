module

public import Dev.Stmts

@[expose] public section

/-! Further intermediate statements (analytic helpers for the lifting step). -/

namespace E148

/-- `∑ u^{-3/2} ≤ 3` over any finite set of positive integers. -/
def ZetaS : Prop :=
  ∀ s : Finset ℕ, (∀ u ∈ s, 0 < u) → ∑ u ∈ s, (u : ℝ) ^ (-(3 / 2) : ℝ) ≤ 3

/-- With `u = m x - n` and `t = u - (n x mod u)`, the number of `x` with a given `t` is at most
`d(n^2 + m t)`, since `u ∣ n^2 + m t`. -/
def FiberTS : Prop :=
  ∀ m n t : ℕ, 0 < n → ∀ s : Finset ℕ,
    (∀ x ∈ s, n < m * x ∧ (m * x - n) - (n * x) % (m * x - n) = t) →
    s.card ≤ (n ^ 2 + m * t).divisors.card

/-- the sum over the least element in the lift from four to five terms. -/
def SumS : Prop :=
  ∀ ε C : ℝ, 0 < ε → 0 < C →
    (∀ N : ℕ, 0 < N → (N.divisors.card : ℝ) ≤ C * (N : ℝ) ^ ε) →
    ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, 0 < m → 0 < n → ∀ s : Finset ℕ,
      (∀ x ∈ s, n < m * x ∧ m * x ≤ 5 * n) →
      ∑ x ∈ s, ((n * x : ℕ) : ℝ) ^ ε *
        ((((n * x : ℕ) : ℝ) / ((m * x - n : ℕ) : ℝ)) ^ (3 / 2 : ℝ)
          + ((n * x : ℕ) : ℝ) ^ (3 / 2 : ℝ) /
              (((m * x - n : ℕ) : ℝ) *
                (((m * x - n) - (n * x) % (m * x - n) : ℕ) : ℝ)) ^ (3 / 4 : ℝ)
          + 1)
        ≤ K * (n : ℝ) ^ (3 + 4 * ε) / (m : ℝ) ^ (3 / 2 : ℝ)

end E148

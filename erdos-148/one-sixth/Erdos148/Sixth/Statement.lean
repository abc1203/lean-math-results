module

public import Erdos148.Statement

@[expose] public section

/-! The 1/6 bound, as audited (problem erdos-148-sixth): every constant above (1/6)·log c₀ works. Since
`Real.log (u n) / 2^(n+1)` increases to log c₀, "c > (1/6)·log c₀" is written as
"c ≥ log (u n) / (6·2^(n+1)) + ε for every n, for some ε > 0". -/

open Filter

namespace SixthStatement

def Target : Prop :=
  ∀ c : ℝ, (∃ ε > 0, ∀ n : ℕ, Real.log (Erdos148.u n) / (6 * 2 ^ (n + 1)) + ε ≤ c) →
    ∀ᶠ k : ℕ in atTop, Real.log (Erdos148.f k) ≤ c * 2 ^ k

end SixthStatement

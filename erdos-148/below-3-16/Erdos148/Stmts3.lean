module

public import Erdos148.Stmts2

@[expose] public section

open Erdos148

/-! Two more intermediate statements: a harmonic sum bound, and the coprime real form of the
four-term bound. -/

namespace E148

/-- harmonic sums over subsets of `[1, M]` are `≪ M^ε`. -/
def HarmS : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H : ℝ, 0 < H ∧ ∀ (M : ℕ) (I : Finset ℕ),
    (∀ y ∈ I, 1 ≤ y ∧ y ≤ M) → ∑ y ∈ I, (y : ℝ)⁻¹ ≤ H * (M : ℝ) ^ ε

/-- four-term bound, real form, for coprime `m, n`. -/
def R4CopS : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n →
    QBd m n (K * (n : ℝ) ^ ε *
      ((n : ℝ) ^ (4 / 3 : ℝ) /
        ((m : ℝ) ^ (2 / 3 : ℝ) * ((m - n % m : ℕ) : ℝ) ^ (1 / 3 : ℝ)) + 1))

/-- the sum over the least element, with the harmonic bound as a hypothesis. -/
def SumS3 : Prop := HarmS → FiberTS → SumS2

end E148

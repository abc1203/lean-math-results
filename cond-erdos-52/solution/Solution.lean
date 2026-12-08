module

public import CondErdos52.Statement
import CondErdos52.Main

@[expose] public section

/-!
# Proof of the statement in `Challenge.lean`

The hypothesis `ErdosSzemeredi.Statement` and its parts come from `CondErdos52.Statement`, which repeats them
verbatim; Comparator checks that they and the theorem statement below agree with the Challenge. The proof is
`CondErdos52.solved : Target` in `CondErdos52.Main`, where `Target` is this statement with the hypothesis as
the premise of an implication.
-/

open scoped Pointwise

namespace CondErdos52

/-- **Main theorem.** Alpöge's sum-product statement implies Erdős Problem 52 as Formal Conjectures states it:
for every `ε ∈ (0, 1)` there is `C > 0` with `max(|A+A|, |AA|) ≥ C·|A|^(2−ε)` for every finite set `A` of
integers. -/
theorem erdos_52_of_alpoge (hS : ErdosSzemeredi.Statement) :
    ∀ (ε : ℝ), 0 < ε → ε < 1 → ∃ (C : ℝ), 0 < C ∧ ∀ (A : Finset ℤ),
      (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε) :=
  solved hS

end CondErdos52

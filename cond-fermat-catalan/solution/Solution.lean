module

public import FermatCatalan.Statement
import FermatCatalan.Main

@[expose] public section

/-!
# Proof of the statement in `Challenge.lean`

The definitions in `AbcInequalityRationals` come from `FermatCatalan.Statement`, which repeats them
verbatim; Comparator checks that they and the theorem statement below agree with the Challenge.
The proof is assembled in `FermatCatalan.Main`.
-/

namespace FermatCatalan

/-- **Main theorem.** Alpöge's abc inequality implies the Fermat–Catalan conjecture: only finitely
many values `(x^p, y^q, z^r)` with `x^p + y^q = z^r`, `x, y, z` positive, `x, y` coprime, `p, q, r`
positive and `1/p + 1/q + 1/r < 1`. -/
theorem finite_of_abcInequality :
    AbcInequalityRationals.Statement →
      {t : ℕ × ℕ × ℕ | ∃ x y z p q r : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧
        x.Coprime y ∧ (1 / (p : ℚ) + 1 / (q : ℚ) + 1 / (r : ℚ) < 1) ∧ x ^ p + y ^ q = z ^ r ∧
        t = (x ^ p, y ^ q, z ^ r)}.Finite :=
  FCMain.solved

end FermatCatalan

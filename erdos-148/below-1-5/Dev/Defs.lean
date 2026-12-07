module

public import Statement
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
Definitions for the development.

* `E148.Sols r q L`: the `r`-element sets of naturals, all elements `> L`, with reciprocal sum `q`.
* `E148.G r q L`: their number. `F k = G k 1 0`.
* `E148.Quad m n`: ordered quadruples `0 < x1 < x2 < x3 < x4` with `1/x1+1/x2+1/x3+1/x4 = m/n`
  (written as a polynomial identity in naturals).
-/

namespace E148

/-- `r`-element sets of naturals, all elements `> L`, with reciprocal sum `q`. -/
def Sols (r : ℕ) (q : ℚ) (L : ℕ) : Set (Finset ℕ) :=
  {S | S.card = r ∧ (∀ n ∈ S, L < n) ∧ ∑ n ∈ S, (1 : ℚ) / n = q}

/-- number of `r`-element sets of naturals, all elements `> L`, with reciprocal sum `q`. -/
noncomputable def G (r : ℕ) (q : ℚ) (L : ℕ) : ℕ := (Sols r q L).ncard

/-- ordered quadruples `0 < x1 < x2 < x3 < x4` with `1/x1+1/x2+1/x3+1/x4 = m/n`. -/
def Quad (m n : ℕ) : Set (ℕ × ℕ × ℕ × ℕ) :=
  {x | 0 < x.1 ∧ x.1 < x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧
    m * x.1 * x.2.1 * x.2.2.1 * x.2.2.2 =
      n * (x.2.1 * x.2.2.1 * x.2.2.2 + x.1 * x.2.2.1 * x.2.2.2 + x.1 * x.2.1 * x.2.2.2
        + x.1 * x.2.1 * x.2.2.1)}

end E148

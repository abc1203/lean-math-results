module

public import Erdos148.Statement
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Erdos148

/-!
Definitions for the development (multiset version: repeated denominators allowed).

* `E148.Sols r q L`: the size-`r` multisets of naturals, all elements `> L`, with reciprocal sum `q`.
* `E148.Quad m n`: ordered quadruples `0 < x1 ≤ x2 ≤ x3 ≤ x4` with `1/x1+1/x2+1/x3+1/x4 = m/n`
  (written as a polynomial identity in naturals).
-/

namespace E148

/-- size-`r` multisets of naturals, all elements `> L`, with reciprocal sum `q`. -/
def Sols (r : ℕ) (q : ℚ) (L : ℕ) : Set (Multiset ℕ) :=
  {S | Multiset.card S = r ∧ (∀ n ∈ S, L < n) ∧ (S.map fun n : ℕ => (1 : ℚ) / n).sum = q}

/-- ordered quadruples `0 < x1 ≤ x2 ≤ x3 ≤ x4` with `1/x1+1/x2+1/x3+1/x4 = m/n`. -/
def Quad (m n : ℕ) : Set (ℕ × ℕ × ℕ × ℕ) :=
  {x | 0 < x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
    m * x.1 * x.2.1 * x.2.2.1 * x.2.2.2 =
      n * (x.2.1 * x.2.2.1 * x.2.2.2 + x.1 * x.2.2.1 * x.2.2.2 + x.1 * x.2.1 * x.2.2.2
        + x.1 * x.2.1 * x.2.2.1)}

end E148

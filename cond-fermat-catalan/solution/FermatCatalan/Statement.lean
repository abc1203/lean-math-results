/-
Conditional problem: the Fermat–Catalan conjecture from Alpöge's abc inequality.
The hypothesis is copied from Levent Alpöge, alpoge-abc-vojta-statements-only (posted 2026-12-07;
statements only, proofs not released).
-/
module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Rat.Defs

@[expose] public section

/-!
The definitions of `Challenge.lean`, repeated verbatim for the proof development.
Comparator checks that they agree with the Challenge.
-/

namespace AbcInequalityRationals

namespace AbcStatement

def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

end AbcStatement

def Statement : Prop :=
  AbcStatement.AbcInequality

end AbcInequalityRationals

namespace FermatCatalan

/-- Internal form of the main claim, used by the proof development (the audited `Target`). -/
def Target : Prop :=
  AbcInequalityRationals.Statement →
    {t : ℕ × ℕ × ℕ | ∃ x y z p q r : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧ x.Coprime y ∧
      (1 / (p : ℚ) + 1 / (q : ℚ) + 1 / (r : ℚ) < 1) ∧ x ^ p + y ^ q = z ^ r ∧ t = (x ^ p, y ^ q, z ^ r)}.Finite

end FermatCatalan

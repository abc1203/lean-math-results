/-
Erdős Problem 52 (erdosproblems.com/52), conditional on Alpöge's sum-product theorem. The hypothesis is copied
from Levent Alpöge, alpoge-abc-vojta-statements-only (posted 2026-12-07; statements only, proofs not released).
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Erdős Problem 52 (sum-product), conditional on Alpöge's sum-product theorem

Erdős Problem 52, the Erdős–Szemerédi sum-product conjecture, is open: for every finite set `A` of integers and
every `ε > 0`, `max(|A+A|, |AA|) ≫_ε |A|^(2−ε)`.

The hypothesis `ErdosSzemeredi.Statement` below is copied verbatim (apart from `import Mathlib`) from
`ErdosSzemeredi.lean` in Levent Alpöge's statements-only release of 2026-12-07, where it is stated as
`theorem statement : Statement := sorry`: claimed, proof not public. It has two parts:
- `ThreeSets`: for every number field `F` of degree `≤ d`, every `n`, and finite nonempty `A, B, C ⊆ F` with
  `0 ∉ A`, `0 ∉ C` and `|A|, |B|, |C| ≤ N` where `N ≥ tower 9 (10^9 (n+1)^2 + d)`:
  `|A||B|·N^(−1/(n+1)) < |A + B|` or `|A||C|·N^(−1/(n+1)) < |A·C|`;
- `ManyTerms`: for `h ≥ 2`, every number field `F` of degree `≤ d`, every `n` and finite nonempty `A ⊆ F`:
  `|A|^(h − 1/(n+1)) ≤ tower 9 (10^9 h^4 (n+1)^2 + d + 1) · max(|hA|, |A^h|)`.

The main theorem, `CondErdos52.erdos_52_of_alpoge`, says that this hypothesis implies Erdős Problem 52 in the form
stated by the Formal Conjectures project (`erdos_52`): for every `ε ∈ (0, 1)` there is `C > 0` with
`max(|A+A|, |AA|) ≥ C·|A|^(2−ε)` for every finite set `A` of integers.
-/

/-! ## Hypothesis: Alpöge's sum-product theorem over number fields (verbatim) -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace ErdosSzemeredi

noncomputable section

namespace Corollaries.SumProduct

open Finset Module

open scoped Pointwise Classical

def sums {F : Type} [AddCommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∑ i, x i

def prods {F : Type} [CommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∏ i, x i

end Corollaries.SumProduct

end

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

noncomputable section

namespace Corollaries.SumProduct.ExplicitConstantsForm

open Finset Module AbcStatement

open scoped Pointwise Classical

def SumProductWith (N₀ : ℕ → ℕ → ℕ) : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    #A ≤ N → #B ≤ N → #C ≤ N → N₀ d n ≤ N →
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨ (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)

def ManyFoldWith (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
    (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤ c h d n * max (#(sums h A) : ℝ) (#(prods h A) : ℝ)

def ThreeSets : Prop := SumProductWith fun d n => tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)

def ManyTerms : Prop := ManyFoldWith fun h d n => tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

end Corollaries.SumProduct.ExplicitConstantsForm

end

def Statement : Prop :=
  Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets ∧ Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms

end ErdosSzemeredi

/-! ## Main theorem -/

open scoped Pointwise

namespace CondErdos52

/-- **Main theorem.** Alpöge's sum-product statement implies Erdős Problem 52 as Formal Conjectures states it:
for every `ε ∈ (0, 1)` there is `C > 0` with `max(|A+A|, |AA|) ≥ C·|A|^(2−ε)` for every finite set `A` of
integers. -/
theorem erdos_52_of_alpoge (hS : ErdosSzemeredi.Statement) :
    ∀ (ε : ℝ), 0 < ε → ε < 1 → ∃ (C : ℝ), 0 < C ∧ ∀ (A : Finset ℤ),
      (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε) := by
  sorry

end CondErdos52

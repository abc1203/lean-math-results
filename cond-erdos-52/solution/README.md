# Erdős Problem 52 (sum-product), conditional on Alpöge's sum-product theorem, in Lean

This folder is a standalone Lake project inside the [lean-math-results](https://github.com/abc1203/lean-math-results)
repository. Run the commands below from this folder.

Status: Lean-verified, **conditional**. Not refereed, and no specialist has read it yet. The proof was found and
formalized by an AI system (see "Provenance"). Lean checks correctness, not novelty.

**This is not a proof of Erdős Problem 52.** It shows in Lean that a claimed theorem, whose proof is not public,
implies Erdős Problem 52 as the Formal Conjectures project states it. Erdős Problem 52 stays open unless that
theorem is proved.

## Result

Erdős Problem 52 ([erdosproblems.com/52](https://www.erdosproblems.com/52), open), the Erdős–Szemerédi sum-product
conjecture: for every finite set A of integers and every ε > 0, max(|A+A|, |AA|) ≫_ε |A|^(2−ε).

The hypothesis `ErdosSzemeredi.Statement` is copied verbatim (apart from `import Mathlib`) from `ErdosSzemeredi.lean`
in Levent Alpöge's statements-only Lean release of 2026-12-07, where it appears as
`theorem statement : Statement := sorry`: claimed, proof not public. It has two parts. Below, tower 9 x is a tower
of nine 2s topped by x.
- `ThreeSets`: for every number field F of degree ≤ d, every n, and finite nonempty A, B, C ⊆ F with 0 ∉ A,
  0 ∉ C and |A|, |B|, |C| ≤ N where N ≥ tower 9 (10^9 (n+1)^2 + d):
  |A||B|·N^(−1/(n+1)) < |A + B| or |A||C|·N^(−1/(n+1)) < |A·C|.
- `ManyTerms`: for every h ≥ 2, every number field F of degree ≤ d, every n and finite nonempty A ⊆ F:
  |A|^(h − 1/(n+1)) ≤ tower 9 (10^9 h^4 (n+1)^2 + d + 1) · max(|hA|, |A^h|), where hA and A^h are the
  h-fold sum and product sets.

**Theorem (Lean), conditional.** If `ErdosSzemeredi.Statement` holds, then for every ε ∈ (0, 1) there is C > 0
with max(|A+A|, |AA|) ≥ C·|A|^(2−ε) for every finite set A of integers.

The proof is bookkeeping. It uses only `ManyTerms`, at h = 2, d = 1, F = ℚ, with n chosen so that
1/(n+1) < ε, and C = 1/tower 9 (10^9·2^4·(n+1)^2 + 2). For nonempty A it applies `ManyTerms` to the image B of A
in ℚ. The 2-fold sum and product sets of B are B + B and B·B, and they have the sizes of A + A and A·A because the
cast ℤ → ℚ is an injective ring map. Then |A|^(2−ε) ≤ |A|^(2−1/(n+1)) since |A| ≥ 1. The empty set is covered by
0^(2−ε) = 0. `ThreeSets` is not used. (The problem description suggested deriving the result from `ThreeSets`
with A = B = C. The session used `ManyTerms` instead, which needs no case split on |A| < N₀.)

## Files

- **`Challenge.lean`** is the statement to audit. It imports only Mathlib, repeats Alpöge's definitions verbatim
  (`sums`, `prods`, `tower`, `SumProductWith`, `ManyFoldWith`, `ThreeSets`, `ManyTerms`, `Statement`), and
  states one theorem with `sorry`:
  - `CondErdos52.erdos_52_of_alpoge`: the theorem above, with `ErdosSzemeredi.Statement` as a hypothesis and the
    conclusion of Formal Conjectures' `erdos_52`.
- **`Solution.lean`** proves the same declaration. `comparator.json` lists it for
  [Comparator](https://github.com/leanprover/comparator).
- **`CondErdos52/`** is the proof development:
  - `Statement.lean`: the session's statement file. It holds the same definitions and `Target`, the main theorem
    written as an implication.
  - `Sums.lean`: sums 2 B = B + B, prods 2 B = B·B, and the cardinalities under the cast ℤ → ℚ.
  - `Main.lean`: `CondErdos52.solved : Target`.
- **`formalization.yaml`** holds the provenance, sources, automation and review metadata.

## Check it

Lean `v4.36.0`, Mathlib `v4.36.0` (pinned in `lake-manifest.json`).

```bash
lake exe cache get
lake build
```

The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. In particular it does not depend on
`sorryAx`: Alpöge's claimed theorem is a hypothesis of the Lean theorem, not an axiom.

## Provenance

A human (abc1203) chose the problem, approved each step and is responsible for this repository. The proof was
produced by AI on 2026-12-08.
- One autonomous root session (problem `cond-erdos-52`, root-1) produced it. A Claude Opus 5.5 root (effort
  xhigh) wrote the two helper files and the proof itself, without delegating to prover workers. It took
  26 minutes of working time, and the session's total spend was $1.65.
- The session got the statement file, a short problem description and Alpöge's `ErdosSzemeredi.lean` as reading.
  It imported nothing from the lemma library of earlier sessions.
- Claude Opus 5.5 in Claude Code moved the session's files into this Lake project (adding the module-system
  headers and moving `solved` into the namespace `CondErdos52`), wrote the Challenge/Solution wrapper and the
  metadata, and rebuilt and rechecked the proof. No proof changes were needed between Lean v4.34.1 and v4.36.0.

No human expert has reviewed the mathematics.

## Caveats

- **Conditional.** The hypothesis is a claimed theorem whose proof has not been released. If it is false, the
  theorem here says nothing. Its consistency was not checked here.
- **The content is in the hypothesis.** `ManyTerms` at h = 2 over ℚ already contains the sum-product bound for
  finite sets of rationals with an explicit constant, so the Lean proof only specializes it to integers. Its value
  is to check that Alpöge's statement, as formalized, implies the Formal Conjectures statement (that it is not
  vacuous or mis-stated for this purpose). It does not add evidence that the hypothesis is true.
- The conclusion takes ε ∈ (0, 1), as Formal Conjectures' `erdos_52` does. The restriction loses nothing, because
  the bound for a smaller ε implies it for every larger ε. Note `|A|^(2−ε)` is a real power with 0^0 = 1, so
  the conclusion would fail at ε = 2 for A = ∅.
- The claim that the conclusion is Formal Conjectures' `erdos_52` verbatim comes from the problem description. It
  was not compared against the Formal Conjectures source while packaging.
- Alpöge's release has no licence header. Only the statement definitions are copied, with credit.

## Licence

Apache-2.0 (see `LICENSE` at the repository root), for the files written here. The definitions copied from
Alpöge's release are credited to him above.

## Sources

- L. Alpöge, alpoge-abc-vojta-statements-only, Lean statements-only release, posted 2026-12-07 (file
  `ErdosSzemeredi.lean`; claimed results, proofs not public).
- P. Erdős, E. Szemerédi, On sums and products of integers, Studies in Pure Mathematics (1983), 213–218.
- Erdős Problem #52, https://www.erdosproblems.com/52.
- Formal Conjectures, `FormalConjectures/ErdosProblems/52.lean`, https://github.com/google-deepmind/formal-conjectures.

# Erdős Problem 148: the upper-bound constant 1/6, in Lean

This folder is a standalone Lake project inside the [lean-math-results](https://github.com/abc1203/lean-math-results)
repository. Run the commands below from this folder.

Status: Lean-verified. Not refereed, and no specialist has read it yet. The proof was found and formalized by an
AI system (see "Provenance"). Lean checks correctness, not novelty.

## Result

Let f(k) be the number of solutions of 1 = 1/a_1 + ... + 1/a_k in positive integers a_1 ≤ ... ≤ a_k
(repetitions allowed). This is Elsholtz–Planitzer's f_k(1,1). It bounds the distinct count F(k) of
erdosproblems.com/148, since F(k) ≤ f(k). Let u_0 = 1, u_{n+1} = u_n(u_n + 1), and
c_0 = lim u_n^{1/2^{n+1}} = 1.26408... (Vardi's constant). The best published bound is

    log f(k) ≤ (1/5 + o(1))·2^k·log c_0    (Elsholtz–Planitzer 2021; earlier 5/24 and 7/34).

**Theorem (Lean).** log f(k) ≤ (1/6 + o(1))·2^k·log c_0. That is, every c > (1/6)·log c_0 has
log f(k) ≤ c·2^k for all large k.

The mathematics is that of [`../below-3-16`](../below-3-16) (see its README), whose Lean proof stops at the
constant 0.1826 and gives 1/6 only by hand. That proof has two inputs: a new four-term bound
f_4(m/n) ≪_ε n^ε·(n^{4/3}/(m^{2/3}·u*^{1/3}) + 1), u* = m − (n mod m), and from it a five-term bound
f_5(m/n) ≪_δ n^{8/3+δ}/m^{4/3}. Lifting adds a term by summing over the least denominator and doubles the
exponent, so with r terms the constant is 2^{1−r}·(1 + e_r) with e_r = (8/3 + δ)·2^{r−5}, plus the prefix's
share. This tends to (8/3)/16 = 1/6 as δ → 0 and r → ∞.

What this folder adds is that limit, in Lean (`Erdos148/Sixth/`):
- **`R0001`**: the divisor bound d(N) ≤ C_ε·N^ε for every ε > 0 (re-proved here; it feeds the five-term
  bound).
- **`R0002`**: the lift iterated any number of times, for any δ > 0: the (5 + j)-term count of a/N is
  ≪_{δ,j} N^{(8/3+δ)·2^j}. The Lean proof in `below-3-16` lifts three times with δ = 1/12.
- **`R0003`**: the prefix counting in log form for any number r of final terms:
  log f(k) ≤ log K + (1 + E)·(k log k + Σ_{l<k−r} log u_l) when every r-term count of a/N is ≤ K·N^E.
- **`R0004`**: the final estimate. Given c ≥ (1/6)·log u_n/2^{n+1} + ε for all n, it picks r and δ so that
  the bound above is ≤ c·2^k for large k. It bounds the prefix through log u_l ≤ 2^{l+1}·L, where L is the
  supremum, instead of the cruder log u_j ≤ 2^{j−3}·log 43 used for the explicit 0.1826.
- **`Chain`** and **`Final`** connect these to the `below-3-16` development.

## Files

- **`Challenge.lean`** is the statement to audit. It imports only Mathlib, defines `Erdos148.f` and
  `Erdos148.u`, and states two theorems with `sorry`:
  - `log_f_le_of_gt_one_sixth`: the theorem above. "c > (1/6)·log c_0" is written as
    "c ≥ log(u n)/(6·2^{n+1}) + ε for every n, for some ε > 0", which is equivalent because
    log(u n)/2^{n+1} increases strictly to log c_0;
  - `finite_solutions_eventually`: the sets counted by f(k) are finite for large k, so the bound is not
    vacuous.
- **`Solution.lean`** proves the same two declarations. `comparator.json` lists them for
  [Comparator](https://github.com/leanprover/comparator).
- **`Erdos148/`** is the proof development: the `below-3-16` modules unchanged, plus `Erdos148/Sixth/`.
- **`formalization.yaml`** holds the provenance, sources, automation and review metadata.

## Check it

Lean `v4.36.0`, Mathlib `v4.36.0` (pinned in `lake-manifest.json`).

```bash
lake exe cache get
lake build
```

Both theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, and
`lake env leanchecker --fresh Solution` replays every declaration in the kernel.

## Provenance

A human (abc1203) chose the problem, approved each step and is responsible for this repository. The proof
was produced by AI on 2026-12-06.
- One autonomous root session (problem `erdos-148-sixth`, root-1) produced it: a Claude Opus 5.5 root
  (effort xhigh) delegated the four lemmas above to Claude Opus 5.5 prover workers. It took 10 minutes and
  cost $3.13. The statement was first audited by two AI judges, who found it faithful.
- The session got the `below-3-16` write-up as reading, and could import that proof's Lean modules from a
  lemma library of earlier verified sessions. It imported them rather than reproving them.
- Claude Opus 5.5 in Claude Code moved the session's files into this Lake project (renaming the library
  modules to the `below-3-16` port's names and adding the module-system headers), wrote the
  Challenge/Solution wrapper and the metadata, and rebuilt and rechecked the proof.

The asymptotic constant 1/6 was first stated, with a proof by hand, in the `below-3-16` write-up
([commit 4373477](https://github.com/abc1203/lean-math-results/tree/437347714c651f4576c960c26033d817795a2cd6/erdos-148-316)).
This folder formalizes that limit. It contains no new mathematics beyond the uniform versions of the lifting,
prefix and final estimates listed above.

No human expert has reviewed the mathematics.

## Caveats

- This is a partial result. It changes the constant, not the order of growth.
- f counts multisets. The distinct count F of erdosproblems.com/148 is at most f, so the bound holds for F
  too, but that inequality is not stated in Lean.
- Normalization: the 2021 paper's Corollary 3 uses c_0² = 1.5979... with exponent (2/5)·2^{k−1}. We measure
  against the survey and erdosproblems.com form, c_0^{(1/5+o(1))2^k}.

## Licence

Apache-2.0 (see `LICENSE` at the repository root).

## Sources

- C. Elsholtz, S. Planitzer, Sums of four and more unit fractions and approximate parametrizations, Bull. LMS
  53 (2021), arXiv:2012.05984.
- C. Elsholtz, S. Planitzer, The number of solutions of the Erdős–Straus equation and sums of k unit
  fractions, Proc. Roy. Soc. Edinburgh A 150 (2020), arXiv:1805.02945.
- T. Browning, C. Elsholtz, The number of representations of rationals as a sum of unit fractions, Illinois J.
  Math. 55 (2011).
- T. Bloom, C. Elsholtz, Egyptian fractions, Nieuw Archief (2022), arXiv:2210.04496.

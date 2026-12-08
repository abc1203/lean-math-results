# Brocard's problem from Alpöge's abc inequality (conditional), in Lean

This folder is a standalone Lake project inside the [lean-math-results](https://github.com/abc1203/lean-math-results)
repository. Run the commands below from this folder.

Status: Lean-verified, conditional on an unproved hypothesis (below). Not refereed, and no specialist has read it.
The proof was found and formalized by an AI system (see "Provenance"). Lean checks correctness, not novelty.

## Result

Brocard's problem asks for all n with n! + 1 a perfect square. The known solutions are n = 4, 5, 7, and whether
there are finitely many is open. Overholt (1993) showed that finiteness follows from a weak form of the abc
conjecture.

The hypothesis is Levent Alpöge's explicit abc inequality, `AbcInequalityRationals.Statement`, copied verbatim
from his statements-only Lean release of 2026-12-07. For every n : ℕ, coprime a, b > 0 with a + b = c satisfy

    c ≤ K_n · rad(abc)^(1 + 1/(n+1)),    K_n = tower 3 (12n + 90),

where rad is the product of the distinct prime factors and tower 3 x = 2^2^2^x. That release states this with
`sorry`: it is claimed, and its proof is not public. **Everything here is conditional on it.**

**Theorem (Lean).** If Alpöge's inequality holds, then n! + 1 = m² has only finitely many solutions (n, m) in
natural numbers.

The proof is Overholt's argument and uses only the instance n = 1 of the hypothesis (ε = 1/2), with the constant
K treated as an arbitrary real number. Lean also checks this stronger form: the abc inequality with exponent
1 + 1/2 and any constant K already implies finiteness.

The argument (`Brocard/`):
- **`Rad.lean`**: for a solution, rad(1 · n! · m²) ≤ 4^n · m. This uses rad(xy) ≤ rad(x)·rad(y),
  rad(m²) = rad(m) ≤ m, and rad(n!) ≤ primorial(n) ≤ 4^n.
- **`Main.lean`**: apply the inequality to (1, n!, m²). This gives m² ≤ K·R^(3/2) with R ≤ 4^n·m. Squaring gives
  m⁴ ≤ K²·64^n·m³, so m ≤ K²·64^n and n! < m² ≤ K⁴·4096^n. Only finitely many n satisfy this, since n! outgrows
  C·4096^n. Then m ≤ m² = n! + 1 is bounded too.

## Files

- **`Challenge.lean`** is the statement to audit. It imports only Mathlib. It repeats Alpöge's definitions
  (`naturalRadical`, `NaturalInequalityAt`, `tower`, `AbcInequality`, `Statement`) verbatim, and states two
  theorems with `sorry`:
  - `Brocard.finite_solutions_of_abcInequality`: `AbcInequalityRationals.Statement →
    {nm : ℕ × ℕ | Nat.factorial nm.1 + 1 = nm.2 ^ 2}.Finite`, the main theorem;
  - `Brocard.finite_solutions_of_naturalInequalityAt_half`: the same conclusion from
    `NaturalInequalityAt (1 / 2) K` for any real K.
- **`Solution.lean`** proves the same two declarations. `comparator.json` lists them for
  [Comparator](https://github.com/leanprover/comparator).
- **`Brocard/`** is the proof development: `Statement.lean` (the definitions again, for the development), `Rad.lean`
  and `Main.lean`.
- **`formalization.yaml`** holds the provenance, sources, automation and review metadata.

## Check it

Lean `v4.36.0`, Mathlib `v4.36.0` (pinned in `lake-manifest.json`).

```bash
lake exe cache get
lake build
```

Both theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. Alpöge's inequality is a hypothesis
of the theorems, not an axiom. Alpöge's file was also elaborated in its original context (`import Mathlib`, its
`open`s and `set_option maxSynthPendingDepth 3`). The five copied definitions came out identical, as Lean terms,
to the ones in `Brocard/Statement.lean`, whose definitions are textually the same as those in `Challenge.lean`.

## Provenance

A human (abc1203) chose the problem, approved each step and is responsible for this repository. The proof was
produced by AI on 2026-12-08.
- One autonomous root session (problem `cond-brocard`, root-1) produced it. A Claude Opus 5.5 root (effort
  xhigh) wrote and compiled the development itself, without delegating to workers, in 28 working minutes. Total
  spend was $1.10. The session's own report itemizes $0.94 of this: $0.89 for the root and $0.05 for a
  literature survey made before the session. The runner's verifier accepted `Solution.lean`.
- The session got the problem statement, a literature survey and Alpöge's `AbcInequalityRationals.lean` as reading.
  It could import modules from a lemma library of earlier verified sessions, but imported none.
- Claude Opus 5.5 in Claude Code moved the session's files into this Lake project and ported them from Lean
  v4.34.1 to v4.36.0. It added module-system headers, renamed the modules, added one import
  (`Mathlib.Data.Nat.Prime.Factorial`, for `Nat.Prime.dvd_factorial`), and replaced the deprecated
  `Set.mem_setOf_eq` with `Set.mem_ofPred_eq`. It also wrote the Challenge/Solution wrapper and the metadata,
  then rebuilt and rechecked the proof.

The mathematics is Overholt's classical argument. This folder contains no new mathematics. What it adds is a
machine-checked derivation from one specific, explicit (and unproved) abc statement.

No human expert has reviewed the formalization.

## Caveats

- **Conditional.** The theorem is an implication. Alpöge's inequality is claimed in a statements-only release
  whose proofs are not public. If it were false, the main theorem would say nothing.
- Only the case n = 1 of the hypothesis (ε = 1/2) is used. The value K_1 = tower 3 102 plays no role.
- The conclusion is finiteness only. Lean does not identify the solutions (n = 4, 5, 7) or give an explicit bound
  on n.
- The solutions counted are pairs of natural numbers. Since m is determined by n, this is the same as finiteness
  of the set of n.

## Licence

Apache-2.0 (see `LICENSE` at the repository root). The definitions in namespace `AbcInequalityRationals` are copied
from Levent Alpöge's statements-only release, which has no licence header, and are credited in the file headers.

## Sources

- M. Overholt, The Diophantine equation n! + 1 = m², Bull. London Math. Soc. 25 (1993), 104.
- L. Alpöge, alpoge-abc-vojta-statements-only (Lean statements only, proofs not released), posted 2026-12-07; file
  `AbcInequalityRationals.lean`.
- Brocard's problem, Wikipedia, https://en.wikipedia.org/wiki/Brocard%27s_problem.

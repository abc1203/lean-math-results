# Erdős Problem 936 from Alpöge's abc inequality (conditional), in Lean

This folder is a standalone Lake project inside the [lean-math-results](https://github.com/abc1203/lean-math-results)
repository. Run the commands below from this folder.

Status: Lean-verified, conditional. The hypothesis is an explicit abc inequality that Levent Alpöge has stated
in Lean and claims to have proved; his proof is not public. Not refereed, and no specialist has read it. The
proof was found and formalized by an AI system (see "Provenance"). Lean checks correctness, not novelty. The
argument is the standard derivation from abc, so this is not new mathematics.

## Result

Erdős Problem 936 ([erdosproblems.com/936](https://www.erdosproblems.com/936), open) asks whether each of
2^n + 1, 2^n − 1, n! + 1 and n! − 1 is powerful (every prime factor divides it at least twice) for only
finitely many n. Formal Conjectures states the four variants with `EventuallyNotPowerful`.

The hypothesis, `AbcInequalityRationals.Statement`, is copied verbatim from Alpöge's statements-only Lean
release of 2026-12-07. It says that for every n ≥ 0, all coprime a, b > 0 with a + b = c satisfy

    c ≤ K_n · rad(abc)^(1 + 1/(n+1)),    K_n = tower 3 (12n + 90) = 2^2^2^(12n+90).

**Theorem (Lean).** This hypothesis implies all four variants: each of 2^n + 1, 2^n − 1, n! + 1 and n! − 1
is powerful for only finitely many n.

So the four variants become theorems if Alpöge's claimed proof is correct. It is well known that the abc
conjecture implies each of them (CrowdMath for 2^n ± 1, Cushing–Pascoe for n! ± 1). This folder carries the
argument out in Lean against these exact definitions.

The proof uses the hypothesis only at n = 1 (ε = 1/2) and puts b = 1 in each case (`Erdos936/Basic.lean`):
- `core`: c ≤ K·rad(abc)^(3/2) gives c^4 ≤ K^4·rad(abc)^6 in ℕ.
- `rad_sq_dvd`: if P is powerful then rad(P)^2 divides P.
- `bound`: if P·Q = abc, P is powerful and P ≤ c, then rad(abc)^6 ≤ rad(P)^6·rad(Q)^6 ≤ c^3·rad(Q)^6, so
  c ≤ K^4·rad(Q)^6.
- 2^n ± 1: take Q = 2^n, so rad(Q) ≤ 2 and 2^n ≤ 64·K^4, which fails for large n.
- n! ± 1: take Q = n!, so rad(Q) ≤ primorial(n) ≤ 4^n and n! ≤ K^4·4096^n, which fails for large n
  because n! outgrows every exponential.

The constant K_1 = tower 3 102 is replaced by a variable at once (`exists_K`), because Lean would otherwise
try to evaluate it. For 2^n ± 1 the proof covers every n > 64·K_1^4; for n! ± 1 the threshold is not made
explicit.

## Files

- **`Challenge.lean`** is the statement to audit. It imports only Mathlib. It repeats Alpöge's definitions
  verbatim (`AbcInequalityRationals.AbcStatement.naturalRadical`, `NaturalInequalityAt`, `tower`,
  `AbcInequality`, and `AbcInequalityRationals.Statement`), defines `Erdos936.Powerful`,
  `Erdos936.EventuallyNotPowerful` and `Erdos936.Target`, and states five theorems with `sorry`:
  - `abc_implies_all_four : Target`, where `Target` is "`Statement` implies the four
    `EventuallyNotPowerful` claims". This is the statement the session proved and two AI judges audited;
  - `two_pow_add_one_of_abc`, `two_pow_sub_one_of_abc`, `factorial_add_one_of_abc`,
    `factorial_sub_one_of_abc`: the four variants written out separately, each assuming `Statement`.
- **`Solution.lean`** proves the same five declarations. `comparator.json` lists them for
  [Comparator](https://github.com/leanprover/comparator).
- **`Erdos936/Statement.lean`** repeats the Challenge definitions for the development, and
  **`Erdos936/Basic.lean`** is the proof.
- **`formalization.yaml`** holds the provenance, sources, automation and review metadata.

## Check it

Lean `v4.36.0`, Mathlib `v4.36.0` (pinned in `lake-manifest.json`).

```bash
lake exe cache get
lake build
```

All five theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

A human (abc1203) chose the problem and is responsible for this repository. The proof was produced by AI on
2026-12-08.
- The statement was written from Alpöge's release and audited by two AI judges (Claude Opus 5.5 and Claude
  Sonnet 5.5), who both found it faithful.
- A literature survey (Claude Sonnet 5.5) found only abc-conditional results.
- One autonomous root session (problem `cond-erdos-936`, root-1) proved it: a Claude Opus 5.5 root (effort
  xhigh) wrote the whole proof itself, with no delegation, in 27 minutes of working time. An autopilot check of
  the result followed. The three steps cost $2.58 together.
- Claude Opus 5.5 in Claude Code moved the session's files into this Lake project, renamed the modules,
  added the module-system headers, put `Powerful`, `EventuallyNotPowerful` and `Target` in the namespace
  `Erdos936`, added one Mathlib import that Lean `v4.36.0` needs (`Mathlib.Data.Nat.Prime.Factorial`), wrote
  the Challenge/Solution wrapper and the metadata, and rebuilt and rechecked the proof. The proof itself is
  unchanged.

No human expert has reviewed the mathematics.

## Caveats

- This is a conditional result. If Alpöge's hypothesis is false, the theorems say nothing. His proof is not
  public, and this folder does not check it.
- The hypothesis is copied from Alpöge's file without its `import Mathlib`, its
  `set_option maxSynthPendingDepth 3`, its `section` wrappers, its `open NumberField Height IsDedekindDomain
  Real Module` (in the section that defines `naturalRadical` and `NaturalInequalityAt`), and his
  `theorem statement : Statement := sorry`. The definitions do not use any of these.
- By the definition used, 0 and 1 count as powerful, and natural-number subtraction gives 2^0 − 1 = 0,
  0! − 1 = 1! − 1 = 0. This affects only finitely many n, so "for all large n" absorbs it.
- `Powerful` and `EventuallyNotPowerful` are taken from the audited statement, which says they follow Formal
  Conjectures (ErdosProblems/936.lean). They were not compared against the Formal Conjectures source during
  packaging.

## Licence

Apache-2.0 (see `LICENSE` at the repository root). The hypothesis's definitions are copied from Alpöge's
release, which has no licence header, with credit.

## Sources

- L. Alpöge, statements-only Lean release `alpoge-abc-vojta-statements-only` (2026-12-07), file
  `AbcInequalityRationals.lean`. Statements only; proofs not released.
- Erdős Problem #936, https://www.erdosproblems.com/936.
- Cushing, Pascoe, Powerful numbers and the ABC-conjecture, arXiv:1611.01192 (2016): abc implies n! ± 1 is
  powerful for only finitely many n (as reported on a mirror of erdosproblems.com/936; not read directly).
- CrowdMath (2020): abc implies 2^n ± 1 is powerful for only finitely many n (as reported on the same mirror).

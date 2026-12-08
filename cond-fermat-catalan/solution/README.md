# The Fermat–Catalan conjecture from Alpöge's abc inequality (conditional), in Lean

This folder is a standalone Lake project inside the [lean-math-results](https://github.com/abc1203/lean-math-results)
repository. Run the commands below from this folder.

Status: Lean-verified. Not refereed, and no specialist has read it yet. The proof was found and formalized by an
AI system (see "Provenance"). Lean checks correctness, not novelty. **The result is conditional**: its hypothesis is
an explicit abc inequality that Levent Alpöge has claimed but whose proof is not public.

## Result

The Fermat–Catalan conjecture says that x^p + y^q = z^r, with x, y, z positive coprime integers and
1/p + 1/q + 1/r < 1, has only finitely many solutions, counting distinct values (x^p, y^q, z^r) (1^p is the same
for every p). Ten are known, e.g. 1 + 2³ = 3², 2⁵ + 7² = 3⁴, 7³ + 13² = 2⁹. It is open, and it is a standard
consequence of the abc conjecture.

The hypothesis is `AbcInequalityRationals.Statement`, copied verbatim from `AbcInequalityRationals.lean` in Levent
Alpöge's statements-only Lean release of 2026-12-07, where it is stated as `theorem statement : Statement := sorry`.
It says: for every n ≥ 0, coprime a, b > 0 with a + b = c satisfy

    c ≤ K_n · rad(abc)^(1 + 1/(n+1)),    K_n = tower 3 (12n + 90) = 2^2^2^(12n+90).

**Theorem (Lean).** If Alpöge's inequality holds, then the set of values (x^p, y^q, z^r) with x, y, z, p, q, r
positive, x and y coprime, 1/p + 1/q + 1/r < 1 and x^p + y^q = z^r is finite.

Only x, y coprime is assumed. With x^p + y^q = z^r this is equivalent to x, y, z pairwise coprime, and to
gcd(x, y, z) = 1.

## Proof

The standard reduction, kept in ℕ apart from one real-power step. Write C = z^r, M = pqr, T = qr + pr + pq.
- **`FermatCatalan/Gap.lean`**: 1/p + 1/q + 1/r < 1 gives T < M, and then 42·T ≤ 41·M, that is
  1/p + 1/q + 1/r ≤ 41/42 (= 1/2 + 1/3 + 1/7), by a case split on the smallest exponent.
- **`FermatCatalan/Abc.lean`**: the hypothesis at n = 41 (ε = 1/42), raised to the 42nd power:
  c^42 ≤ K^42·rad(abc)^43 with K = K_41 = tower 3 582.
- **`FermatCatalan/Rad.lean`**: rad(x^p y^q z^r) ≤ xyz.
- **`FermatCatalan/Bound.lean`**: (xyz)^M ≤ C^T since x^p, y^q ≤ C; with the two bounds above,
  C^(42M) ≤ K^(42M)·C^(43T), and 42·T ≤ 41·M gives C ≤ K^1764.
- **`FermatCatalan/Main.lean`**: so x^p, y^q, z^r ≤ K^1764, and the set lies in a finite box.

## Files

- **`Challenge.lean`** is the statement to audit. It imports only Mathlib, repeats Alpöge's definitions
  (`naturalRadical`, `NaturalInequalityAt`, `tower`, `AbcInequality`, `Statement`, in the namespace
  `AbcInequalityRationals`), and states one theorem with `sorry`:
  `FermatCatalan.finite_of_abcInequality : AbcInequalityRationals.Statement → {…}.Finite`.
- **`Solution.lean`** proves the same declaration. `comparator.json` lists it for
  [Comparator](https://github.com/leanprover/comparator).
- **`FermatCatalan/`** is the proof development: `Statement.lean` (the Challenge definitions repeated verbatim, plus
  the session's internal `Target`) and the five modules above.
- **`formalization.yaml`** holds the provenance, sources, automation and review metadata.

## Check it

Lean `v4.36.0`, Mathlib `v4.36.0` (pinned in `lake-manifest.json`).

```bash
lake exe cache get
lake build
```

The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

A human (abc1203) chose the problem, approved each step and is responsible for this repository. The proof was
produced by AI on 2026-12-08.
- The Lean statement was audited by two AI judges (Claude Opus 5.5 and Claude Sonnet 5.5), who found it faithful.
  A Claude Sonnet 5.5 literature survey (web search) was done before the session.
- One autonomous root session (problem `cond-fermat-catalan`, root-1) produced the proof: a Claude Opus 5.5 root
  (effort xhigh) wrote the four modules and the assembly itself, with no prover workers and no imports from the lemma
  library of earlier sessions. It took 38 working minutes. Its reading was the problem description, the literature
  survey and Alpöge's `AbcInequalityRationals.lean`.
- A Claude Opus 5.5 novelty check followed. Total spend $1.45 (root session $1.19, literature survey $0.03,
  novelty check $0.23).
- Claude Opus 5.5 in Claude Code moved the session's files into this Lake project (module-system headers, the
  `Dev.X` modules renamed to `FermatCatalan.X`, the session's `Solution.lean` moved to `FermatCatalan/Main.lean`,
  `Target` moved into the namespace `FermatCatalan`), wrote the Challenge/Solution wrapper and the metadata, and
  rebuilt and rechecked the proof. No proof needed changes between Lean v4.34.1 and v4.36.0.

The mathematics is the standard abc ⇒ Fermat–Catalan argument. Nothing in it is new. What is new is only the Lean
proof with Alpöge's explicit constants.

No human expert has reviewed the mathematics.

## Caveats

- **Conditional.** The theorem assumes Alpöge's inequality, which is claimed in a statements-only release and has no
  public proof. If the inequality is false, the theorem says nothing. The Fermat–Catalan conjecture itself is not
  proved.
- The hypothesis is copied verbatim from Alpöge's file, but the surrounding `open` lines, `section` wrappers and
  `set_option maxSynthPendingDepth 3` are dropped, and `import Mathlib` is narrowed to four Mathlib modules. None of
  these affect the definitions: a scratch file (not included) that elaborates Alpöge's file under `import Mathlib`
  proves each of its definitions equal to the Challenge's.
- The bound z^r ≤ K_41^1764 is proved in `FermatCatalan/Main.lean` but is not stated in `Challenge.lean`. It is
  astronomically large and gives no practical search bound.
- The Lean statement does not record that the set is nonempty or list the ten known solutions.

## Licence

Apache-2.0 (see `LICENSE` at the repository root). The definitions in `AbcInequalityRationals` are copied with credit
from Levent Alpöge's release, which has no licence header.

## Sources

- L. Alpöge, alpoge-abc-vojta-statements-only, Lean statements-only release (2026-12-07), file
  `AbcInequalityRationals.lean`.
- H. Darmon, A. Granville, On the equations z^m = F(x, y) and Ax^p + By^q = Cz^r, Bull. LMS 27 (1995), 513–543.
- Wikipedia, Fermat–Catalan conjecture, https://en.wikipedia.org/wiki/Fermat–Catalan_conjecture.

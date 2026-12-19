# Hybrid Jacobsthal covering: random small primes, adversarial large primes (θ > 1/e), in Lean

This folder is a standalone Lake project inside the [lean-math-results](https://github.com/abc1203/lean-math-results)
repository. Run the commands below from this folder.

Status: Lean-verified. Not refereed, and no specialist has read it yet. The informal proof and the Lean proof were
both produced by an AI system (see "Provenance"). Lean checks correctness, not novelty.

## The game

Fix a large z and an exponent θ with 1/e < θ < 1, and put w = z^θ.

1. Every prime p ≤ w gets a residue class a_p mod p, chosen uniformly at random and independently of the others.
2. An adversary sees all of these classes and then picks a class c_p mod p for every prime p in (w, z].
3. The adversary wins if every integer n in [1, Y] lies in the chosen class of at least one prime p ≤ z.

If the adversary chose all the classes, including those of the small primes, this is Jacobsthal's covering
problem. The longest interval the adversary can cover is j(P(z)) − 1, where j is Jacobsthal's function and P(z) is
the product of the primes ≤ z. Erdős Problem 687 ([erdosproblems.com/687](https://www.erdosproblems.com/687)) asks
for the true size of j(P(z)). The best lower bound is of order z·log z·log log log z/log log z (Ford, Green,
Konyagin, Maynard, Tao), and the classical upper bound is of order z²·log² z (Iwaniec). So when the adversary
controls every class, the proven upper bounds on the covering length are about z², far above z.

## Result

**Theorem (Lean).** For every θ in (1/e, 1) and every δ, ε > 0, for all large z, at most a proportion ε of the
small-prime class systems (a_p)_{p ≤ z^θ} let the adversary cover all of [1, z^(1+δ)].

So for each fixed δ > 0, with probability tending to one, the longest prefix [1, Y] (starting at 1) that the
adversary can cover is shorter than z^(1+δ): randomness below z^θ is enough to bring the covering length down to the trivial order z, whatever
the adversary does with the primes in (z^θ, z].

The starting point 1 is essential. If the interval could start anywhere, a translation chosen by the Chinese
remainder theorem would turn the random small-prime classes into any classes at all, so the maximum over all
starting points equals the fully adversarial maximum for every small-prime assignment.

**Why θ > 1/e.** The primes in (z^θ, z] have Σ 1/p = log(1/θ) + o(1) (Mertens). Each of them removes only about
a 1/p share of the integers that survive the small primes, so together they remove about a log(1/θ) share. If
log(1/θ) < 1, that is θ > 1/e, they cannot remove everything. For θ ≤ 1/e this one-step count fails, and the
theorem says nothing.

**What it does not say.** The fully adversarial problem (Jacobsthal's function, Erdős Problem 687) is untouched.
The theorem says nothing about j(P(z)) itself, nothing for θ ≤ 1/e, and nothing about any specific, non-random
choice of the small classes.

## Idea of the proof

The informal proof (lemmas L60, L61, L62 and L64 (a) of the AI system's Jacobsthal research program; unrefereed) is
in `reading/L64a_paper_proof.md` of the problem folder. It has four steps, and the Lean proof follows them.

1. **Exact factorisation (L60).** For independent uniform classes, the expected number of survivors in a window
   W is exactly |W|·V, where V = ∏_{p ≤ w}(1 − 1/p). The same holds conditionally: once some classes are revealed,
   the expected count given them is (current survivors)·(product over the unrevealed primes).
2. **Martingale concentration on every long window (L61).** Reveal the classes of the primes in (y, w] one by
   one. The conditional expectations form a martingale whose step at prime t is at most J/t + 1 for a window of J
   terms. An exponential-moment bound gives a sub-Gaussian tail. The primes ≤ y are handled by a deterministic sieve
   bound that works for any classes: Brun's pure sieve, valid for windows of length J ≥ exp((log y)³). The Lean
   proof takes y = (log z)⁴.
3. **Union bound (L62).** There are at most 1 + z² windows of interest: [1, Y] itself, and the classes mod each
   prime p in (w, z], cut down to [1, Y]. Each one is bad for at most a proportion z⁻³ of the systems. So for all
   but a proportion of about 1/z of the systems, every window is good: its survivor count is (1 ± η)·|W|·V.
4. **One Bonferroni step (L64 (a)).** Fix such a system. The survivors S of the small primes in [1, Y] number at
   least (1 − η)·Y·V. Each class mod a prime p in (w, z] contains at most (1 + η)(Y/p + 1)·V of them. So the large
   primes remove at most (1 + η)·Y·V·(log(1/θ) + o(1)) + (small error) points, which is less than |S| when
   log(1/θ) < 1 and η is small. Some n ≤ Y survives, so the adversary loses.

The Lean proof follows this plan with two simplifications. The fundamental lemma of the sieve is replaced by
Brun's pure sieve with explicit Bonferroni inequalities. The martingale bound is proved by a direct induction over
the primes, using finite sums over class systems instead of Mathlib's probability library.

## Companion results (not formalized)

These are informal results from the same AI research program. None is formalized, none has been refereed, and
each carries its status. They are here to place the theorem, not as claims of this submission.

- **Small θ (argued, given an earlier lemma of the program).** For θ at most a small absolute θ₀, the prefix [1, z^(2−δ)]
  is not covered, for almost every small-prime system. This uses the program's deterministic covering
  tree in place of the single Bonferroni step.
- **The range θ ≤ 1/e (method proved, values tested).** The same input, that every long window is good, can be
  fed into a Buchstab-type iteration with exact data at z^θ. This gives an explicit exponent function β(θ): the
  prefix [1, z^(β(θ)+o(1))] is not covered.
  - **Proved:** β(θ) = 1 for θ > 1/e, and the method's β is strictly above 1 just below 1/e (it tends to 3/e
    ≈ 1.10 as θ increases to 1/e).
  - **Tested numerically, not proved:** β(θ) ≈ 2 − 2.1θ for 0.125 ≤ θ ≤ 0.36 (for example 1.41 at θ = 0.30).
    The statement "β(θ) < 2 for every θ" rests on this computation and is not proved.
  - An AI audit (Claude Opus) found the iteration's proof valid with two easily fixed parameter slips.
- **A barrier for this kind of argument (argued, not audited).** For 1/3 < θ < 1/e, an argument that only uses
  counts on long windows cannot prove an exponent below 3θ: a weighted "counterfeit" set matches all such counts
  and is completely covered.
- **What simulations suggest (tested).** With random small classes and greedy adversaries, the longest covered
  prefix was about 0.6·z·log z for θ = 0.2, 0.3 and 0.5 (z = 3·10⁴ and 10⁵). That suggests exponent 1 for every
  θ, as the conjecture Y(z) = z^(1+o(1)) for the fully adversarial problem would imply.

## Files

- **`PAPER_PROOF.md`** is the informal proof (lemmas L60–L62 and L64 of the program) that the Lean proof follows.

- **`Challenge.lean`** is the statement to audit. It imports only Mathlib, defines `HybridJacobsthal.smallPrimes`,
  `systems`, `Completable` and `Target`, and states the main theorem with `sorry`:
  - `HybridJacobsthal.completable_proportion_small`: for `exp (-1) < θ < 1`, `δ > 0`, `ε > 0` there is `z₀` such
    that for `z ≥ z₀` the number of systems in `systems (z ^ θ)` that are `Completable (z ^ θ) z (z ^ (1 + δ))` is
    at most `ε` times the number of all systems.
  - `Target` is the same proposition as a `def`; the proof development is stated in terms of it.
- **`Solution.lean`** proves the same declaration. `comparator.json` lists it for
  [Comparator](https://github.com/leanprover/comparator).
- **`HybridJacobsthal/`** is the proof development:
  - `Statement.lean` repeats the Challenge definitions verbatim;
  - `Defs.lean` (sifted counts, V, progressions, class systems on a finite set of primes) and `Windows.lean` (the
    "every window is good" predicate);
  - `Mertens.lean`: Mertens-type inputs (V ≥ c/log y, Σ_{p ≤ y} 1/p ≤ log log y + C, and
    Σ_{z^θ < p ≤ z} 1/p ≤ log(1/θ) + η for large z), derived from Lean Pool's `IwaniecLinearSieve.PrimeSums`;
  - `Got/R0001`–`Got/R0014` (the proofs) with the re-exporting modules `R0001`–`R0014` and `R0009P`:
    class-system combinatorics (R0001), the martingale exponential-moment bound (R0002) and its sub-Gaussian tail
    (R0003), counting in progressions and CRT (R0004, R0005), Bonferroni inequalities (R0006), Brun's pure sieve
    (R0007, R0008), the Mertens inputs (R0009, R0009P), the fundamental-lemma corollary (R0010), one window
    (R0011, R0012), the Bonferroni step (R0013) and the final union bound and assembly (R0014).
- **`formalization.yaml`** holds the provenance, sources, automation and review metadata.

## Check it

Lean `v4.36.0`, Mathlib `v4.36.0`, Lean Pool at commit `3bd5a9a3fa55fc75099ac90a48da4cafe8e08151` (pinned in
`lake-manifest.json`).

```bash
lake exe cache get
lake build
```

The main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

A human (abc1203) chose the problem, approved each step and is responsible for this repository.

- The informal proof (L60–L62, L64 (a)) was written by the AI system (Claude, Anthropic) in its Jacobsthal research
  program; abc1203 chose the problem, supervised the work and takes responsibility, but did not write the proof.
  Its sieve bound for the primes ≤ y in L61 is Lemma 2.3, (2.6), of OpenAI's preprint "A quadratic bound for
  Jacobsthal's function" (September 25, 2026; [openai/math, preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026)),
  cited in `PAPER_PROOF.md` as `OPENAI_PAPER.txt`; its Theorem 1.2 (all classes arbitrary, of order z²/log² z) is
  quoted there only for comparison. The Lean proof does not use the preprint: it proves that step with Brun's pure
  sieve. An AI audit
  marked it valid. No human has refereed it.
- The statement `Statement.lean` was audited by two AI judges (Claude Opus 5.5 and Claude Sonnet 5.5), who found it
  faithful to the informal theorem.
- One autonomous root session (problem `hybrid-jacobsthal`, root-1) produced the Lean proof. A Claude Opus 5.5 root
  (effort high) split the paper proof into fourteen Lean claims and delegated them to prover workers. The root
  proved the Mertens inputs itself from Lean Pool when the worker for R0009 returned nothing. The session took 33
  working minutes and cost $12.94.
- Claude Opus 5.5 in Claude Code moved the session's files into this Lake project (renaming the modules, adding
  module-system headers, putting the statement's definitions in the `HybridJacobsthal` namespace), wrote the
  Challenge/Solution wrapper and the metadata, and rebuilt and rechecked the proof.

**Novelty.** Two literature searches by the AI system found no earlier statement of this hybrid kind (random
classes below z^θ, adversarial classes above). That is not a guarantee: the result is a fairly direct consequence of
standard concentration and sieve arguments, and it may be known or folklore. Please tell us if you know a source.

No human expert has reviewed the mathematics.

## Caveats

- "Proportion" is the counting measure on `systems w`: all class systems with one class `a p < p` for each prime
  `p ≤ w`. This is the uniform independent choice of the informal statement.
- The theorem is qualitative: it gives some `z₀` for each θ, δ, ε, with no explicit value and no explicit rate.
  The proof gives a failure proportion of order 1/z, but only this weaker statement is in Lean.
- The adversary must cover `[1, z^(1+δ)]` for a fixed δ > 0. The finer z·(log z)^C bound mentioned in the informal
  write-up is not formalized.
- The informal L64 (a) is stronger than the Lean theorem: its failure bound holds after the classes of the primes
  up to an auxiliary cutoff y = w^κ are fixed arbitrarily, with only the classes in (y, w] random. Lean proves the
  unconditional form, averaged over all small-prime class systems.
- Only prefixes starting at 1 are covered by the theorem (see "Result" for why other starting points are different).
- Covering uses residues: `n % p = a p` for small primes (with `a p < p`) and `n % p = c p % p` for large ones.

## Licence

Apache-2.0 (see `LICENSE` at the repository root).

## Acknowledgements

[Mathlib](https://github.com/leanprover-community/mathlib4) and [Lean Pool](https://github.com/LeanPool/lean-pool)
(Apache-2.0), whose `IwaniecLinearSieve` library supplies Mertens' theorems with the de la Vallée Poussin error term.

## Sources

- H. Iwaniec, On the problem of Jacobsthal, Demonstratio Math. 11 (1978). Upper bound of order z²·log² z for
  Jacobsthal's function of the primorial.
- K. Ford, B. Green, S. Konyagin, J. Maynard, T. Tao, Long gaps between primes, J. Amer. Math. Soc. 31 (2018).
  Lower bound for j(P(z)).
- W. Banks, K. Ford, T. Tao, Large prime gaps and probabilistic models, Invent. Math. 233 (2023), arXiv:1908.08613.
  The random sieve model, in which all classes are random.
- Erdős Problem 687, https://www.erdosproblems.com/687.

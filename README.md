# Lean math results

Mathematical results with machine-checked Lean proofs. Each result folder is a standalone Lake project with its own
pinned Lean and Mathlib versions (all currently Lean `v4.36.0`, Mathlib `v4.36.0`), a short trusted statement
file, the proof, and a write-up. All Lean files use the module system.

Results are grouped by problem: one folder per problem, one Lake project per result inside it.

### [Erdős Problem #148](erdos-148): the number of k-term unit-fraction representations of 1

All four are upper bounds of the form log F(k) ≤ c·2^k·log c₀ (or for the multiset count f(k) ≥ F(k)),
against the published record c = 1/5 (Elsholtz–Planitzer 2021).

| Folder | Result | Status |
|---|---|---|
| [`erdos-148/below-1-5`](erdos-148/below-1-5) | A constant below 1/5 for distinct denominators (3/16 asymptotically, by hand) | Lean-verified; not refereed |
| [`erdos-148/below-1-5-multisets`](erdos-148/below-1-5-multisets) | The same for repeated denominators allowed (Elsholtz–Planitzer's own count f_k(1,1)) | Lean-verified; not refereed |
| [`erdos-148/below-3-16`](erdos-148/below-3-16) | Repeated denominators allowed: a constant below 3/16 (explicitly 0.1826), from a new four-term bound. Comparator-ready | Lean-verified; not refereed; [PALOMAR-2026-12-06-000016](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000016&version=1) |
| [`erdos-148/one-sixth`](erdos-148/one-sixth) | Repeated denominators allowed: the constant 1/6, that is log f(k) ≤ (1/6 + o(1))·2^k·log c₀. Comparator-ready | Lean-verified; not refereed |

### [Brocard's problem](cond-brocard): n! + 1 = m²

| Folder | Result | Status |
|---|---|---|
| [`cond-brocard/solution`](cond-brocard/solution) | Conditional: Alpöge's explicit abc inequality (claimed, proof not public) implies finitely many solutions of n! + 1 = m² (Overholt's argument). Comparator-ready | Lean-verified, conditional; not refereed |

### [The Fermat–Catalan conjecture](cond-fermat-catalan) (conditional): finitely many x^p + y^q = z^r with 1/p + 1/q + 1/r < 1

| Folder | Result | Status |
|---|---|---|
| [`cond-fermat-catalan/solution`](cond-fermat-catalan/solution) | Conditional on Alpöge's explicit abc inequality (claimed in a statements-only release, 2026-12-07; no public proof): only finitely many values (x^p, y^q, z^r). Comparator-ready | Lean-verified; not refereed |

### [Erdős Problem #936](cond-erdos-936): are 2^n ± 1 and n! ± 1 powerful only finitely often?

| Folder | Result | Status |
|---|---|---|
| [`cond-erdos-936/solution`](cond-erdos-936/solution) | Conditional: Alpöge's explicit abc inequality (stated in his statements-only Lean release, proof not public) implies that each of 2^n + 1, 2^n − 1, n! + 1, n! − 1 is powerful for only finitely many n. Comparator-ready | Lean-verified (conditional); not refereed |

### [Erdős Problem #52](cond-erdos-52): the sum-product conjecture (conditional)

| Folder | Result | Status |
|---|---|---|
| [`cond-erdos-52/solution`](cond-erdos-52/solution) | Conditional, not a proof of the conjecture: Alpöge's claimed sum-product theorem (statement released 2026-12-07, proof not public) implies max(\|A+A\|, \|AA\|) ≫_ε \|A\|^(2−ε) for finite A ⊆ ℤ, as Formal Conjectures states it. Comparator-ready | Lean-verified (conditional); not refereed |

### [Jacobsthal's function](jacobsthal): covering intervals by one residue class per prime

| Folder | Result | Status |
|---|---|---|
| [`jacobsthal/hybrid-random-small-primes`](jacobsthal/hybrid-random-small-primes) | Hybrid game, θ > 1/e: random classes for the primes ≤ z^θ, adversarial classes for the primes in (z^θ, z]. For almost every choice of the small classes the adversary cannot cover [1, z^(1+δ)]. The fully adversarial problem (Erdős Problem 687) is untouched. Comparator-ready | Lean-verified; not refereed |

To check a result, enter its folder and run:

```bash
lake exe cache get
lake build
```

The proofs were produced by an AI system and verified by Lean; see each folder's README for provenance and
what has and has not been checked by people.

License: Apache-2.0 (see `LICENSE`). Files adapted from other projects keep their own attribution headers.

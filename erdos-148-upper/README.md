# Erdős Problem 148: a smaller constant in the upper bound for F(k), in Lean

F(k) is the number of k-element sets of positive integers whose reciprocals sum to 1
([erdosproblems.com/148](https://www.erdosproblems.com/148)). The best published upper bound is
log F(k) ≤ (1/5 + o(1))·2^k·log c₀, where c₀ = 1.26408… (Vardi's constant), due to Elsholtz and Planitzer,
Bull. LMS 53 (2021). This project proves in Lean that some constant c below (1/5)·log c₀ works:

```lean
theorem solved : Target
-- Target := ∃ c n, c < Real.log (u n) / (5 * 2 ^ (n + 1)) ∧ ∀ᶠ k in atTop, Real.log (F k) ≤ c * 2 ^ k
```

Here `u 0 = 1`, `u (n+1) = u n * (u n + 1)`, so `log (u n) / 2^(n+1)` increases to log c₀. The proof takes
n = 3 and c ≈ 0.04621 ≈ 0.197·log c₀. Asymptotically the same argument gives 3/16. The mathematical write-up
is in `WRITEUP.md`.

## What to trust

- **`Statement.lean`** is the only file you need to read. It defines `F`, `u` and `Target`. `F` is taken from
  the Formal Conjectures project (`ErdosProblems/148.lean`, Apache-2.0).
- **`Dev/`** and **`Solution.lean`** are the proof. They are checked by Lean and need not be read.
  `Dev/Stmts.lean` and `Dev/Stmts2.lean` state each intermediate step as a `Prop`. Each `Dev/Got/R00xx.lean`
  proves one step from earlier ones, and `Solution.lean` composes them.

## Check it

Toolchain `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0` (commit fc4f59e5, pinned in `lake-manifest.json`). The proof was first checked on Lean/Mathlib `v4.33.1` and later ported to `v4.36.0` and the module system (headers and imports only, plus Mathlib renames).

```bash
lake exe cache get
lake build
```

The build ends with the output of `Check.lean`:

```
solved : Target
'solved' depends on axioms: [propext, Classical.choice, Quot.sound]
```

To recheck the compiled files with the kernel checker shipped in the toolchain:

```bash
lake env leanchecker --fresh Solution
```

## Provenance

An AI system wrote the proof: a root agent (Claude Fable 5.2) that delegated the Lean lemmas to Claude Opus and
Sonnet workers, on 2026-12-05. A person has not yet refereed the mathematics. The Lean check certifies
correctness of `solved : Target` against `Statement.lean`. It does not say whether the result is new.

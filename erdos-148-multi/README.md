# Erdős Problem 148, repeated denominators allowed: a constant below 1/5, in Lean

f(k) is the number of solutions of 1 = 1/a_1 + ... + 1/a_k in positive integers a_1 ≤ ... ≤ a_k. Repeated
denominators are allowed, so f(k) counts size-k multisets. This is the count Elsholtz and Planitzer bound
(their f_k(1,1)), and it bounds the distinct count F(k) of
[erdosproblems.com/148](https://www.erdosproblems.com/148). This project proves the result of
[`erdos-148-upper`](../erdos-148-upper) for f in place of F:

```lean
theorem solved : Target
-- Target := ∃ c n, c < Real.log (u n) / (5 * 2 ^ (n + 1)) ∧ ∀ᶠ k in atTop, Real.log (f k) ≤ c * 2 ^ k
```

So some constant below Elsholtz–Planitzer's (1/5)·log c₀ works for f, with c₀ = 1.26408… (Vardi's constant).
The proof gives c = 25.3·log 43/2048 ≈ 0.198·log c₀, and asymptotically 3/16.

The mathematics is the argument in [`../erdos-148-upper/WRITEUP.md`](../erdos-148-upper/WRITEUP.md). None of
its counting steps uses distinctness. The port changes these definitions and steps:
- the solution sets become multisets, and the tuples become nondecreasing;
- the lifting step counts the remaining terms as at least the least term, not greater than it;
- Curtiss's bound is used in its multiset form.

The result for distinct denominators follows, since F(k) ≤ f(k). A stronger result for the same f is in
[`erdos-148-316`](../erdos-148-316).

## What to trust

- **`Statement.lean`** is the only file you need to read. It defines `f`, `u` and `Target`.
- **`Dev/`** and **`Solution.lean`** are the proof. Lean checks them, so you don't need to read them.
  - `Dev/Stmts.lean` states each intermediate step as a `Prop`.
  - `Dev/P/*.lean` and `Dev/Got/R00xx.lean` prove the steps.
  - `Solution.lean` composes them.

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

An AI system wrote the proof on 2026-12-05: a root agent (Claude Fable 5.2) ported the verified
distinct-denominator proof, with Claude Opus and Sonnet workers proving the Lean lemmas. No person has refereed
the mathematics yet. The Lean check certifies that `solved : Target` is correct against `Statement.lean`. It
does not say whether the result is new.

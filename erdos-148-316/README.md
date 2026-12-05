# Erdős Problem 148: the upper-bound constant below 3/16, in Lean

f(k) is the number of solutions of 1 = 1/a_1 + ... + 1/a_k in positive integers a_1 ≤ ... ≤ a_k. Repeated
denominators are allowed, so this is Elsholtz–Planitzer's f_k(1,1). It bounds the distinct count F(k) of
[erdosproblems.com/148](https://www.erdosproblems.com/148). The best published bound is
log f(k) ≤ (1/5 + o(1))·2^k·log c₀, with c₀ = 1.26408… (Vardi's constant), due to Elsholtz and Planitzer,
Bull. LMS 53 (2021). This project proves in Lean that some constant below (3/16)·log c₀ works:

```lean
theorem solved : Target
-- Target := ∃ c n, c < 3 * Real.log (u n) / (16 * 2 ^ (n + 1)) ∧ ∀ᶠ k in atTop, Real.log (f k) ≤ c * 2 ^ k
```

Here `u 0 = 1` and `u (n+1) = u n * (u n + 1)`, so `log (u n) / 2^(n+1)` increases to log c₀. The proof takes
n = 3 and c ≈ 0.04279 ≈ 0.1826·log c₀. Asymptotically the same argument gives 1/6.

The gain comes from a new bound on four-term representations,
f_4(m/n) ≪ n^ε(n^{4/3}/(m^{2/3}u*^{1/3}) + 1) with u* = m − (n mod m). For m ≪ n^{1/3} this is below every
published four-term bound; at m = 1 it gives n^{4/3} in place of n^{3/2}. From it the proof derives
f_5(m/n) ≪ (n²/m)^{4/3}·n^δ, where Elsholtz–Planitzer have (n²/m)^{8/5}. Both bounds are Lean theorems in
`Dev/` (`R4RealS2` and `R5S2`). The mathematical write-up, with the novelty check, is in `WRITEUP.md`.

## What to trust

- **`Statement.lean`** is the only file you need to read. It defines `f`, `u` and `Target`.
- **`Dev/`** and **`Solution.lean`** are the proof. Lean checks them, so you don't need to read them.
  - `Dev/Stmts.lean`, `Dev/Stmts2.lean` and `Dev/Stmts3.lean` state each intermediate step as a `Prop`.
  - `Dev/P/*.lean` and `Dev/Got/R00xx.lean` prove the steps.
  - `Solution.lean` composes them.
- The definitions used in the intermediate statements (`Quad`, `QBd`, `Bd`, `Sols` in `Dev/`) have not been
  audited. Only `Target` has been.

## Check it

Toolchain `leanprover/lean4:v4.33.1`, Mathlib `v4.33.1` (commit 0df444a3, pinned in `lake-manifest.json`).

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

An AI system wrote the proof on 2026-12-05. A root agent (Claude Fable 5.2) found the new four-term
argument and delegated Lean lemmas to Claude Opus and Sonnet workers. It started from the verified proofs in
[`erdos-148-upper`](../erdos-148-upper) and [`erdos-148-multi`](../erdos-148-multi). No person has refereed
the mathematics yet. The Lean check certifies that `solved : Target` is correct against `Statement.lean`. It
does not say whether the result is new.

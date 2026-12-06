# Lean math results

Mathematical results with machine-checked Lean proofs. Each folder is a standalone Lake project with its own
pinned Lean and Mathlib versions (all currently Lean `v4.36.0`, Mathlib `v4.36.0`), a short trusted statement
file, the proof, and a write-up. All Lean files use the module system.

| Folder | Result | Status |
|---|---|---|
| [`erdos-148-upper`](erdos-148-upper) | Erdős Problem #148: the constant 1/5 in the Elsholtz–Planitzer upper bound for the number of k-term unit-fraction representations of 1 is lowered (to 3/16 asymptotically) | Lean-verified; not refereed |
| [`erdos-148-multi`](erdos-148-multi) | The same constant below 1/5 for repeated denominators allowed (Elsholtz–Planitzer's own count f_k(1,1)) | Lean-verified; not refereed |
| [`erdos-148-316`](erdos-148-316) | Erdős Problem #148, repeated denominators allowed: the upper-bound constant below 3/16 (1/6 asymptotically), from a new four-term bound. Comparator-ready (`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`) | Lean-verified; not refereed |

To check a result, enter its folder and run:

```bash
lake exe cache get
lake build
```

The proofs were produced by an AI system and verified by Lean; see each folder's README for provenance and
what has and has not been checked by people.

License: Apache-2.0 (see `LICENSE`). Files adapted from other projects keep their own attribution headers.

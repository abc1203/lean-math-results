# Erdős Problem 148: an upper bound below 3/16, in Lean

This folder is a standalone Lake project inside the [lean-math-results](https://github.com/abc1203/lean-math-results)
repository. Run the commands below from this folder.

Status: Lean-verified. Not refereed, and no specialist has read it yet. The proof was found and formalized by an
AI system (see "Provenance"). Lean checks correctness, not novelty.

## Files

- **`Challenge.lean`** is the statement to audit. It imports only Mathlib, defines `Erdos148.f` and
  `Erdos148.u`, and states four theorems with `sorry`:
  - `log_f_le_of_lt_three_sixteenths`: some c < (3/16)·log c₀ has log f(k) ≤ c·2^k for all large k;
  - `log_f_le_explicit`: the same with c = 23.3·log 43/2048 ≈ 0.1826·log c₀;
  - `finite_solutions_eventually`: the sets counted by f(k) are finite for large k, so the bound is
    not vacuous;
  - `four_term_count_le`: the new four-term bound (★) below.
- **`Solution.lean`** proves the same four declarations. `comparator.json` lists them for
  [Comparator](https://github.com/leanprover/comparator).
- **`Erdos148/`** is the proof development. `Erdos148/Stmts*.lean` state each step as a `Prop`,
  `Erdos148/P/` and `Erdos148/Got/` prove them, and `Erdos148/Main.lean` composes them.
- **`formalization.yaml`** holds the provenance, sources, automation and review metadata.
- **`WRITEUP.md`** is the full mathematical write-up, with the checks and the novelty search.

## Check it

Lean `v4.36.0`, Mathlib `v4.36.0` (pinned in `lake-manifest.json`).

```bash
lake exe cache get
lake build
```

All four theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. The Lean 4.33 version of the
same proof (this folder at [commit 4373477](https://github.com/abc1203/lean-math-results/tree/437347714c651f4576c960c26033d817795a2cd6/erdos-148-316))
also passed `lake env leanchecker --fresh`.

## Result

Let f(k) be the number of solutions of 1 = 1/a_1 + ... + 1/a_k in positive integers a_1 ≤ ... ≤ a_k
(repetitions allowed). This is Elsholtz–Planitzer's f_k(1,1). It bounds the distinct count F(k) of
erdosproblems.com/148, since F(k) ≤ f(k). Let u_0 = 1, u_{n+1} = u_n(u_n + 1), and
c_0 = lim u_n^{1/2^{n+1}} = 1.26408... (Vardi's constant). The best published bound is

    log f(k) ≤ (1/5 + o(1))·2^k·log c_0    (Elsholtz–Planitzer 2021; earlier 5/24 and 7/34).

**Theorem (Lean).** There are c < (3/16)·log c_0 and k_0 with log f(k) ≤ c·2^k for all k ≥ k_0. The proof
gives c = 23.3·log 43/2048 ≈ 0.04279 ≈ 0.1826·log c_0. The Lean statement only needs
c < 3·log 42/256 ≈ 0.04380.

**Asymptotically (same proof, by hand):** log f(k) ≤ (1/6 + o(1))·2^k·log c_0.

The gain comes from a new four-term bound. Write f_r(m/n) for the number of nondecreasing r-tuples of
positive integers with reciprocal sum m/n. We prove

    f_4(m/n) ≪_ε n^ε·( n^{4/3} / (m^{2/3}·u*^{1/3}) + 1 ),   u* = m − (n mod m) ∈ [1, m],     (★)

and from it

    f_5(m/n) ≪_δ n^{8/3+δ}/m^{4/3} = (n²/m)^{4/3}·n^δ.

Elsholtz–Planitzer have (n²/m)^{8/5} for five terms. A previous verified proof of ours had (n²/m)^{3/2}, which
gives 3/16. Lifting doubles the exponent with each extra term, so the constant becomes (4/3)/8 = 1/6.

### How (★) compares with published four-term bounds

The published bounds (Elsholtz–Planitzer 2021, Corollaries 1–2) are the minimum of n^{3/2}/m^{3/4},
n^{8/5}/m, n^{4/3}/m^{2/3} + n^{28/17}/m^{8/5} (Elsholtz–Planitzer 2020), and
(n/m)^{5/3} + n^{4/3}/m^{2/3} (Browning–Elsholtz 2011), all times n^ε. Since u* ≥ 1, (★) is at most
n^{4/3}/m^{2/3} + 1, which is Browning–Elsholtz's second term without the (n/m)^{5/3} term.
Below, m = n^θ, and powers of n^ε are ignored. Solutions exist only for m ≤ 4n, and there the main term of (★)
is at least n^{4/3}/m ≥ n^{1/3}/4. So the "+1" matters only for bounded n.
- For θ < 1/3, (★) is smaller than every published bound by a positive power of n. At m = 1 it gives n^{4/3}
  in place of n^{3/2}.
- At θ = 1/3 with u* bounded, (★) and both terms of Browning–Elsholtz's bound all have order n^{10/9}. There
  is no gain over that bound.
- For 1/3 ≤ θ ≤ 4/5, the best published bound is n^{4/3}/m^{2/3}. (★) is at most that, and smaller by the
  factor u*^{1/3}.
- For θ ≥ 4/5, the best published bound is n^{8/5}/m. (★) is smaller exactly when u* > m/n^{4/5}, and larger
  when u* < m/n^{4/5}. For example, with u* = 1 it is larger for all θ > 4/5.

The factor u* is what lets the bound be summed in the lift to five terms (§3).

## Proof

Throughout, τ is a bound for the divisor function on the integers that occur, and τ ≪ n^ε.

### 1. Lemmas carried over from the previous proof

**Bilinear lemma.** For naturals A ≥ 1 and AD + BC ≥ 1, the equation AXY = BX + CY + D has at most
d(AD + BC) solutions in positive integers (X, Y), because (AX − C)(AY − B) = AD + BC.

**Lemma G.** Let α, β, γ, ε ≥ 1. The equation αstz = βtz + γsz + εst has at most τ⁴ solutions in positive
integers (s, t, z) with gcd(s, t) = 1.

### 2. Four terms

Take gcd(m, n) = 1 (the general case reduces to this; see the end of the section). Let x_1 ≤ x_2 ≤ x_3 ≤ x_4
with Σ 1/x_i = m/n. Put

    N = n·x_1,  u = m·x_1 − n ≥ 1,  v = u·x_2 − N,  h = gcd(x_1, n),
    d = gcd(x_2, x_3),  L = lcm(x_2, x_3),  η = gcd(x_4, N),  π = x_4 / gcd(x_4, L),
    W_1 = x_1/h − ⌊n/(m·h)⌋ ≥ 1,  w_2 = x_2 − ⌊N/u⌋,  q_4 = ⌊x_4/(η·π)⌋.

π is the part of x_4 not shared with x_2 or x_3. h divides u, and W_1 ≤ u/(m·h) + 1, with W_1 = 1 when u < m·h.

**Three keys, each with a divisor-bounded fiber.** In each key, x_1 = h·(W_1 + ⌊n/(m·h)⌋) is coded by
(h, W_1), and h | n gives τ choices for h.
- (B) Key (x_1, d/e) with e = gcd(x_1, d), as in the previous proof: Lemma G in (x_2/d, x_3/d, x_4). Its size
  is W_1·d/e ≤ W_1·d.
- (C) Key (x_1, x_2), as before: the rest is bilinear. Its size is W_1·w_2.
- (D) Key (x_1, η, π, q_4), which is new. From u/N = 1/x_2 + 1/x_3 + 1/x_4 one gets
  L'·(u·x_4 − N) = c·N·π with L' = L/gcd(x_4, L) and c = L/x_2 + L/x_3. Since gcd(π, L') = 1, π divides
  u·x_4 − N and hence divides N. Put y = x_4/η, g_0 = gcd(u, N/η), a = u/g_0 and b = (N/η)/g_0. Then
  a·y ≡ b (mod π), and gcd(a, π) = 1. So given x_1, η and π, y lies in one residue class modulo π, and
  q_4 = ⌊y/π⌋ fixes x_4. Both η and π divide N, so there are τ choices for each. Once (x_1, x_4) is fixed,
  (x_2, x_3) is bilinear.

**The key inequality.** n·x_1·x_4·d ≤ h²·η·π·x_2·x_3. It holds as a divisibility, N | h²·η·L', multiplied
by gcd(x_4, L). Proof: N divides u·x_4·L', so N/gcd(N, u) divides gcd(N, x_4·L'), which divides η·L'. Then
gcd(N, u) | h². To see this, write x_1 = h·x', n = h·n' and u = h·(m·x' − n'). The cofactor
gcd(m·x' − n', h²·n'·x') is coprime to n'·x' because gcd(m, n) = 1, so it divides h.

**Certificate.** The size facts are m·x_1 ≤ 4n, u·x_2 ≤ 3N and v·x_3 ≤ 2N·x_2, which give
x_2·x_3·u²·v ≤ 18·n³·x_1³. Let P_B = W_1·d, P_C = W_1·w_2 and P_D = W_1·(q_4 + 1).
- Main case (u ≥ m·h, v ≥ u, x_4 ≥ η·π): P_B·P_C·P_D ≤ 32·u²·v·d·x_4/(m³h³η·π) ≤ 576·n²x_1²/(m³h) ≤ 9216·n⁴/m⁵.
- Case W_1 = 1 (u < m·h), with v ≥ u and x_4 ≥ η·π: P_B·P_C·P_D ≤ 4·v·d·x_4/(u·η·π) ≤ 72·n²x_1²h²/u³
  ≤ 1152·n⁴/(m²·u*). This uses h ≤ u and u ≥ u*.
- If v < u, then P_C = W_1 ≤ 6n/m + 1. If x_4 < η·π, then P_D = W_1 ≤ 6n/m + 1.

So some key has size ≤ T whenever 9216·n⁴ ≤ m²·u*·T³ and 3n + m ≤ m·T. Counting keys of size ≤ T and
multiplying by the fiber sizes gives f_4 ≤ 3·τ⁷·T, which is (★). For general m/n, reduce by g = gcd(m, n).
Then u* scales by g, and the bound only grows.

### 3. Five terms

Sum over the least element x of a five-term solution, with n/m < x ≤ 5n/m. The remaining four terms
represent (mx − n)/(nx). Write N_x = nx ≤ 5n²/m and u = mx − n. Here u*_x = t_x := u − (nx mod u), so
u | nx + t_x. Then m·(nx + t_x) = n·(u + n) + m·t_x gives u | n² + m·t_x, and t_x ≤ u. Hence

    Σ_x N_x^{4/3}/(u^{2/3}·t_x^{1/3}) ≤ (5n²/m)^{4/3}·Σ_x 1/t_x ≤ (5n²/m)^{4/3}·Σ_t d(n² + m·t)/t ≪ n^{8/3+ε}/m^{4/3}.

The "+1" term contributes ≤ 5n/m. So f_5(m/n) ≪_δ n^{8/3+δ}/m^{4/3}.

### 4. Lifting and prefix counting

If f_r(m/n) ≤ K·n^e/m^p for all m, n, with p ≥ 4/3, then summing over the least element gives
f_{r+1}(m/n) ≤ 4K·(r+1)^e·n^{2e}/m^e. This uses Σ u^{−4/3} ≤ 4. From (e, p) = (8/3 + δ, 4/3) with δ = 1/12,
three lifts give f_8(a/N) ≪ N^{22}.

The prefix counting is unchanged from the previous proof. Curtiss's bound gives n_{i+1} ≤ k·u_i, so the first
k − 8 terms have at most W = Π_{l<k−8} k·u_l choices, and the remaining eight terms represent a fraction with
denominator ≤ W. So f(k) ≤ K·W^{23}. This gives log f(k) ≤ (23/128 + o(1))·2^k·log c_0 by hand. Lean uses
the cruder bound log u_j ≤ 2^{j−3}·log 43, which gives c = 23.3·log 43/2048. In general the constant is
2^{1−r}·(1 + e_r) with e_r = (8/3 + δ)·2^{r−5}, which tends to 1/6.

## Novelty

Searched on 2026-12-05, building on the check for the 1/5 result the same day.
- **Published four-term and five-term bounds.** I compared against the exact statements in
  Elsholtz–Planitzer 2021 (equations (3)–(8), Theorem 1, Corollaries 1–3, Theorem 2) and Elsholtz–Planitzer
  2020 (Theorem 2). (★) is not among them. Its m-free leading term at small m (n^{4/3} at m = 1) is below
  all of them.
- **Later work.** No four-term or k-term counting improvement was found after 2021: neither among papers
  citing either Elsholtz–Planitzer paper (OpenAlex, checked for the 1/5 result) nor in a fresh web search.
- **Bloom–van Doorn (arXiv:2611.33241, Nov 2026).** They prove log log F(k) ≫ k, a lower bound. For the
  constants in the upper bound, they say the best current bounds are Elsholtz–Planitzer's. Their Appendix A
  gives only log log F(k) ≪ k.
- **OpenAI "Short Egyptian fractions" (openai/math, Sep 2026).** It addresses #148 from below (the lower
  bound). The openai/math index has no upper-bound result for #148.
- **erdosproblems.com/148.** It still lists Elsholtz–Planitzer as the upper-bound record. The earlier check
  found no proof claims there.

Not searched: MathSciNet, zbMATH, Google Scholar and theses. The key-D argument (a residue class for x_4
modulo η·π) should be compared with Elsholtz–Planitzer's pattern method (2021, §2–4) by someone who knows
it. Their computer search over "defining sets" might contain an equivalent key, although their stated
bounds do not reach (★).

## Caveats

- This is a partial result. It changes the constant, not the order of growth.
- Normalization: the 2021 paper's Corollary 3 uses c_0² = 1.5979... with exponent (2/5)·2^{k−1}. We measure
  against the survey and erdosproblems.com form, c_0^{(1/5+o(1))2^k} with c_0 = 1.26408, which is the
  natural form of their lifting argument ((8/5)/8). Against the corollary as printed, the gain would look
  larger.
- f counts multisets, which is the same as Elsholtz–Planitzer's nondecreasing tuples. The distinct count F
  of erdosproblems.com/148 is at most f, so the bound holds for F too.
- The bound 1/6 needs r → ∞ in the lifting. Lean proves r = 8 only, which gives 0.1826.

## Provenance

A human (abc1203) chose the problem, approved each step and is responsible for this repository. The
mathematics and the Lean proof were produced by AI on 2026-12-05.
- Three autonomous root sessions produced the proof, in this order: a constant below 1/5 for distinct
  denominators, then the same for multisets, then this result. Each was run by Claude Fable 5.2, which
  delegated Lean lemmas to Claude Opus 5.5 and Claude Sonnet 5.5 workers. They cost $56.48 in total.
- Claude Opus 5.5 in Claude Code ported the proof to Lean 4.36 and the module system, wrote the
  Challenge/Solution wrapper and the metadata, and ran the literature search.

This folder is a port, not a new result. The results were first presented the same day in this folder at an earlier
commit, as a Lean 4.33 development:
[commit 4373477](https://github.com/abc1203/lean-math-results/tree/437347714c651f4576c960c26033d817795a2cd6/erdos-148-316).
This version adds three things:
- the port to Lean 4.36 and the module system;
- the Comparator statements, which give the four-term bound in rational-equation form and the explicit constant
  as a theorem of its own;
- the eventual-finiteness theorem.
None of these changes the mathematics.

No human expert has reviewed the mathematics.

## Licence

Apache-2.0 (see `LICENSE`).

## Sources

- C. Elsholtz, S. Planitzer, Sums of four and more unit fractions and approximate parametrizations, Bull. LMS
  53 (2021), arXiv:2012.05984.
- C. Elsholtz, S. Planitzer, The number of solutions of the Erdős–Straus equation and sums of k unit
  fractions, Proc. Roy. Soc. Edinburgh A 150 (2020), arXiv:1805.02945.
- T. Browning, C. Elsholtz, The number of representations of rationals as a sum of unit fractions, Illinois J.
  Math. 55 (2011).
- T. Bloom, W. van Doorn, Optimal bounds for the length and number of unit fraction representations,
  arXiv:2611.33241.
- T. Bloom, C. Elsholtz, Egyptian fractions, Nieuw Archief (2022), arXiv:2210.04496.

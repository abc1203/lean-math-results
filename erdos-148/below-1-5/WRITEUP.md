# A smaller constant in the upper bound for Erdős Problem #148

Status: proved in Lean on 2026-12-05 by an AI system (see "Provenance" in README.md). Not refereed and not yet
read by a specialist. Lean checks correctness, not novelty; see "Novelty" below.

## Result

Let F(k) be the number of k-element sets of positive integers whose reciprocals sum to 1. Let
u_0 = 1, u_{n+1} = u_n(u_n + 1), and let c_0 = lim u_n^{1/2^{n+1}} = 1.26408... (Vardi's constant). Here u_n is
about c_0^{2^{n+1}}. The trivial bound is log F(k) ≤ (1 + o(1))·2^k·log c_0. The best known bound is

    log F(k) ≤ (1/5 + o(1))·2^k·log c_0    (Elsholtz–Planitzer 2021; earlier constants 5/24 and 7/34).

**Theorem (Lean).** There are c < (1/5)·log c_0 and k_0 with log F(k) ≤ c·2^k for all k ≥ k_0. The proof gives
c = 25.16·log 43/2048 ≈ 0.04621 ≈ 0.197·log c_0. The Lean statement only needs c < log 42/80 ≈ 0.04672.

**Asymptotically (same proof, by hand):** log F(k) ≤ (3/16 + o(1))·2^k·log c_0.

The whole gain comes from one exponent. Write R_r(q) for the number of r-element sets of positive integers
with reciprocal sum q. We show

    R_5(m/n) ≪_δ n^{3+δ}/m^{3/2} = (n²/m)^{3/2} n^δ,

where Elsholtz–Planitzer have (n²/m)^{8/5}. Standard lifting doubles this exponent with each extra term, so
the final fraction becomes 3/16 = (3/2)/8 in place of 1/5 = (8/5)/8.

## Proof

Throughout, τ is a bound for the divisor function on the integers that occur, and τ ≪ n^ε.

### 1. Two divisor-counting lemmas

**Bilinear lemma.** For naturals A ≥ 1 and AD + BC ≥ 1, the equation AXY = BX + CY + D has at most
d(AD + BC) solutions in positive integers (X, Y). Proof: the equation is (AX − C)(AY − B) = AD + BC with both
factors positive, and AX − C determines the solution.

**Lemma G.** Let α, β, γ, ε ≥ 1. The equation αstz = βtz + γsz + εst has at most τ⁴ solutions in positive
integers (s, t, z) with gcd(s, t) = 1. Proof: s | βtz and gcd(s, t) = 1, so s | βz. Put s_2 = gcd(s, z) and
s_1 = s/s_2. Then gcd(s_1, z/s_2) = 1, so s_1 | β. In the same way t = t_1t_2 with t_2 = gcd(t, z) and
t_1 | γ. Now s_2, t_2 are coprime and both divide z, so z = s_2t_2ζ. Reducing the equation gives ζ | εs_1t_1.
For fixed (s_1, t_1, ζ) the equation is bilinear in (s_2, t_2). That gives τ choices each for s_1, t_1 and ζ,
then τ for the bilinear step.

### 2. Four terms: a bound that sees the first remainder

Let x_1 < x_2 < x_3 < x_4 with Σ 1/x_i = m/n. Put

    u = m·x_1 − n ≥ 1,   v = u·x_2 − n·x_1 ≥ 1,
    w_1 = x_1 − ⌊n/m⌋ ≥ 1,   w_2 = x_2 − ⌊n·x_1/u⌋ ≥ 1,
    d = gcd(x_2, x_3),   e = gcd(x_1, d),   a = x_2/d,   b = x_3/d.

The size facts are m·x_1 ≤ 4n, u·x_2 ≤ 3n·x_1 and v·x_3 ≤ 2n·x_1x_2. Together they give
x_2x_3·u²v ≤ 18n³x_1³.

**Three keys, each with a divisor-bounded fiber.**
- (C) Key (x_1, x_2). Then v·x_3x_4 = N(x_3 + x_4) with N = n·x_1x_2. The bilinear lemma leaves at most
  d(N²) solutions.
- (B) Key (x_1, d/e). Since e | x_1, d is known up to τ choices. Then 1/(da) + 1/(db) + 1/x_4 = u/(n·x_1)
  is Lemma G in (a, b, x_4), with α = ud, β = γ = n·x_1 and ε = n·x_1·d. That gives at most τ⁵ solutions.
- (A) Key (a, b, e). Write x_1 = ey and d = ed′, with gcd(y, d′) = 1. Then the equation is Lemma G in
  (y, d′, x_4), with α = m·e·ab, β = n·ab, γ = n(a + b) and ε = n·e·ab. That gives at most τ⁴ solutions.

**Certificate.** Put P_A = abe, P_B = w_1·d/e and P_C = w_1w_2. Then

    P_A · P_B² · P_C = x_2x_3·w_1³w_2 / e ≤ 18n³x_1³·w_1³w_2 / (u²v).

There are four cases:
- If u ≥ m and v ≥ u: then w_1 ≤ 2u/m and w_2 ≤ 2v/u. The product is ≤ 18432·(n/m)⁶, so some key has size
  ≪ (n/m)^{3/2}.
- If u < m: then w_1 = 1 and u is the least positive value of m·x_1 − n, that is u = u* := m − (n mod m).
  If also v ≥ u, the product is ≤ 2304·n⁶/(m·u*)³, so some key has size ≪ n^{3/2}/(m·u*)^{3/4}.
- If v < u: then w_2 = 1, and P_C = w_1 is small directly.

Count the keys of size ≤ T: there are at most T·τ² triples and T·τ pairs. Together with the fibers this gives

    R_4(m/n) ≪_ε n^ε · [ (n/m)^{3/2} + n^{3/2}/(m·u*)^{3/4} + 1 ],   u* = m − (n mod m).

Elsholtz–Planitzer's corresponding bound is n^{3/2}/m^{3/4}. It is the same up to the factor u*. That factor
is what makes the next step work. They remark that summing their n^{3/2}/m^{3/4} bound "leads to worse upper
bounds ... because the exponent of m is too small".

### 3. Five terms

Sum over the least element x of a 5-term solution, so n/m < x ≤ 5n/m. The rest is a 4-term representation of
(mx − n)/(nx). Write N = nx ≤ 5n²/m and u = mx − n. The values of u are distinct, and u ≤ 4n.

- First term: Σ_x (N/u)^{3/2} ≤ (5n²/m)^{3/2}·Σ_u u^{−3/2} ≪ n³/m^{3/2}.
- Second term: here u* = t_x := u − (nx mod u), so u | nx + t_x. Since m(nx + t_x) = n(u + n) + m·t_x, we
  get u | n² + m·t_x. Also t_x ≤ u. Hence
      Σ_x (u·t_x)^{−3/4} ≤ Σ_x t_x^{−3/2} ≤ Σ_t t^{−3/2}·#{x : t_x = t} ≤ Σ_t t^{−3/2}·d(n² + mt) ≪ n^ε.
  Multiplying by N^{3/2} ≤ (5n²/m)^{3/2} gives ≪ n^{3+ε}/m^{3/2}.
- The "+1" term contributes ≤ 5n/m.

So R_5(m/n) ≪_δ n^{3+δ}/m^{3/2}.

### 4. Lifting to r terms

If R_r(m/n) ≤ K·n^e/m^p for all m, n, with p ≥ 3/2, then summing over the least element exactly as above gives

    R_{r+1}(m/n) ≤ 3K·(r+1)^e·n^{2e}/m^e.

Starting from (e, p) = (3 + δ, 3/2), this gives R_8(a/N) ≪ N^{24.16}, using δ = 0.02. In general
R_r(a/N) ≪ N^{(3+δ)·2^{r−5}}.

### 5. Prefix counting

Sort a solution of F(k) as n_1 < ... < n_k. By Curtiss's theorem (in Soundararajan's form), the remainder after
i terms is at least 1/u_i. Hence n_{i+1} ≤ k·u_i. The first j = k − r terms therefore have at most
W = Π_{l<j} k·u_l possibilities, and their product is at most W. The last r terms represent a fraction whose
denominator is at most W. So

    F(k) ≤ W · max_{N ≤ W} R_r(a/N) ≤ K·W^{1 + (3+δ)·2^{r−5}}.

Since log W = log u_{k−r} + O(k log k) and log u_{k−r} ~ 2^{k−r+1}·log c_0, we get

    log F(k) ≤ (2^{1−r} + (3+δ)/16 + o(1))·2^k·log c_0.

With r = 8 this is ≈ 0.1966·2^k·log c_0. Letting r → ∞ gives 3/16. Lean uses r = 8 and the cruder bound
log u_j ≤ 2^{j−3}·log 43.

## Lean

`Solution.lean` proves `theorem solved : Target` against `Statement.lean`. `Dev/Stmts.lean` and
`Dev/Stmts2.lean` state every step as a Prop: DivBoundS, BilinearS, LemmaGS, SizesS, FiberA/B/CS, CertS,
CountS, R4NatS, R4RealS, BridgeS, RecS, ZetaS, FiberTS, SumS, R5S, LiftS, R8S, MajorS, CurtissS and PrefixS.
Each `Dev/Got/R00xx.lean` proves one step from earlier ones, and `Dev/R8.lean` and `Solution.lean` compose them.

Checks, all run on 2026-12-05 with Lean and Mathlib v4.33.1:
- `lake build` succeeds with no `sorry`. `#print axioms solved` gives propext, Classical.choice and Quot.sound.
- There is no native_decide, axiom, extern or unsafe anywhere in the proof.
- `lake env leanchecker` passes on all 29 project modules.
- `lake env leanchecker --fresh Solution` passes. It replays every declaration the proof depends on,
  Mathlib's included, through the kernel in an empty environment.
- Two model judges compared `Statement.lean` with the informal claim, and both found `Target` faithful.

## Novelty

Searched on 2026-12-05. Nothing found improves 1/5, or the exponent 8/5 for five terms.
- Every paper OpenAlex lists as citing Elsholtz–Planitzer 2021 (4) or the 2018 paper (8). None gives a new
  upper bound for these counts. The closest are Lebowitz-Lockard 2022/24, which counts numerators a with a/n a
  sum of k unit fractions (a different question), and van Doorn–Tang 2026 on v(k).
- arXiv listings for Elsholtz, Planitzer and Lebowitz-Lockard from 2020 on.
- arXiv keyword searches on unit and Egyptian fractions and counting, 2021–2026.
- The openai/math index (730 manuscripts). It has a lower bound for #148, not an upper bound.
- erdosproblems.com/148 and its forum, as of 2026-12-05. It still lists [ElPl21] as the record, and has no proof
  claims.
- Bloom–Elsholtz survey (2022) and Bloom–van Doorn (Nov 2026). Both call Elsholtz–Planitzer the record.

Not searched: MathSciNet, zbMATH, Google Scholar, theses, and work too recent to be indexed. A specialist,
for instance one of the authors above, would know of unpublished improvements.

## Caveats

- This is a partial result. It changes the constant, not the order: the truth is believed to be about
  exp(2^{k/2}).
- Our F counts distinct denominators. Elsholtz–Planitzer's bound also covers nondecreasing tuples. The
  argument looks like it adapts, since the size facts hold for nondecreasing tuples, but that is not checked.
- erdosproblems.com and the 2021 paper's Corollary 3 differ by a factor 2 in the exponent; the corollary uses
  the shifted constant 1.5979 = c_0². We measure against the survey's form, c_0^{(1/5+o(1))2^k} with
  c_0 = 1.26408, which matches erdosproblems.com. Against the corollary as printed, the gain would be larger.
- The 4-term bound and the divisor trick in step 3 are where any overlap with known work would be. They should
  be compared with Elsholtz–Planitzer §4–5 and Browning–Elsholtz (Illinois J. Math. 2011) by someone who knows
  those papers.

## Sources

- C. Elsholtz, S. Planitzer, Sums of four and more unit fractions and approximate parametrizations, Bull. LMS
  53 (2021), arXiv:2012.05984.
- C. Elsholtz, S. Planitzer, The number of solutions of the Erdős–Straus equation and sums of k unit
  fractions, Proc. Roy. Soc. Edinburgh A 150 (2020), arXiv:1805.02945.
- T. Browning, C. Elsholtz, The number of representations of rationals as a sum of unit fractions, Illinois J.
  Math. 55 (2011).
- T. Bloom, C. Elsholtz, Egyptian fractions, Nieuw Archief (2022), arXiv:2210.04496.
- T. Bloom, W. van Doorn, Optimal bounds for the length and number of unit fraction representations,
  arXiv:2611.33241.
- N. Lebowitz-Lockard, A note on the number of Egyptian fractions, arXiv:2210.07921.

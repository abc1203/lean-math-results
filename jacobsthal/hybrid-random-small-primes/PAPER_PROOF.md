# Paper proof of the hybrid Jacobsthal theorem (L64 (a)), extracted from the Jacobsthal program (CMI_AVG.md, audited VALID)

> Source note (added for publication): `OPENAI_PAPER.txt` below is OpenAI's preprint "A quadratic bound for Jacobsthal's function" (September 25, 2026), https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026. It is used for Lemma 2.3, (2.6) in L61 and quoted (Theorem 1.2) in the comparison. The Lean proof does not use it.

Target (Statement.lean) is L64 (a) with Y = z^(1+delta) (take a = delta/theta, so Y/z = w^a >= 2 w^a/2), the proportion bound weakened to any eps, and the eps of L64 renamed: pick eps_64 with log(1/theta) <= 1 - 4 eps_64.

## 0. Setting and notation

- w >= 3; primes t <= w; a class system X = (a_t). For a set T of primes and a finite set W of integers,
  N_T(W) = #{n in W : n != a_t mod t for all t in T}, V_T = prod over t in T of (1 - 1/t), V = V_{all t <= w},
  V_y = V_{all t <= y}. N(W) = N_{all t <= w}(W).
- A window is W = {h + d j : 0 <= j < J} with J >= 1 terms; its modulus d must be coprime to every prime of the
  sieve in question. For a real Y, calW(Y, J_0) is the set of windows {1 <= n <= Y : n = h mod d}, 1 <= h <= d,
  with at least J_0 terms. There are at most Y^2 of them (d <= Y, d choices of h).
- W is eps-good (for T) if |N_T(W) - |W| V_T| <= eps |W| V_T.
- Node d of the tree with classes (a_l): its window is {n <= Y : n = h_d mod d}, with J' terms,
  J' in (J_d - 1, J_d + 1), J_d = Y/d, mu_d = J_d V. In j-coordinates the forbidden class at t is
  c_t = (a_t - h_d) d^(-1) mod t: a bijection of Z/t, coordinate by coordinate.
- **(FL)** Fundamental lemma in the paper's form. There are absolute c_1, C_1 > 0, v_0 >= 1, u_0 such that for
  u >= u_0, T_0 = the set of all primes <= u, every choice of classes on T_0 and every window W with J terms and
  modulus coprime to T_0: if v = log J/log u >= v_0 then |N_{T_0}(W) - J V_u| <= C_1 e^(-c_1 v) J V_u.
  Source: OPENAI_PAPER.txt Lemma 2.3, (2.6) (read). Put v_1(eps) = max(v_0, c_1^(-1) log(2 C_1/eps)), so the error is
  <= eps/2 for v >= v_1(eps). (The same proof, Lemma 2.1 at level J^(1/2), works for any subset of the primes <= u;
  that extension is not used below.)
- Mertens (paper Lemma 2.2 (i)): V = e^(-gamma)/log w (1 + o(1)), so V >= 1/(2 log w) for w >= w_0;
  sum over t <= w of 1/t <= log log w + 1 for w >= 3; sum over w^beta < t <= w of 1/t = log(1/beta) + O(1/log w).


# L60: exact factorisation of rough-number correlations over uniform small-prime classes
Statement: Let T be a finite set of primes and let the classes a_t (t in T) be independent, a_t uniform on Z/t. (a) For every finite set M of integers, P(every n in M avoids a_t for all t in T) = prod over t in T of (1 - nu_t(M)/t), where nu_t(M) is the number of residues of M mod t. (b) For every finite W, E N_T(W) = |W| V_T, and for T' a subset of T, E[N_T(W) | (a_t)_{t in T'}] = N_{T'}(W) V_{T minus T'}. (c) For finite W_1, W_2: Cov(N_T(W_1), N_T(W_2)) = V_T^2 sum over n in W_1, n' in W_2 of (G_T(n - n') - 1), with G_T(m) = prod over t in T, t | m of (1 - 1/t)^(-1) times prod over t in T, t not| m of (1 - 2/t)(1 - 1/t)^(-2) = sum over squarefree q with all prime factors in T of c_q(m)/phi(q)^2 (c_q the Ramanujan sum; G_T(0) = 1/V_T).
Depends on: none
Proves:
Lean:
Status: proved
## Proof
1. (a) For fixed t the event is "a_t is none of the nu_t(M) residues", of probability 1 - nu_t(M)/t. The a_t are independent.
2. (b) Take M = {n} in (a) and sum over n in W. For the conditional form apply (a) to the primes of T minus T' and each n counted by N_{T'}(W).
3. (c) By (a) with M = {n, n'}: P = prod (1 - 1/t) over t | n - n' times prod (1 - 2/t) over the other t; divide by V_T^2. The expansion: at one prime t, 1 + c_t(m)/(t - 1)^2 equals 1 + 1/(t - 1) = (1 - 1/t)^(-1) if t | m and 1 - 1/(t - 1)^2 = (1 - 2/t)(1 - 1/t)^(-2) otherwise; multiply over t (c_q is multiplicative in q). QED.
## Remarks
- This is the "exact factorisation" of the brief. (b) is the only part the base theorem uses. (c) is Gallagher-type singular-series averaging (the paper's (9.12) is the case T = all t <= w); it gives L68.
- Tested: P0002 computes Var and Cov from (c) and matches Monte Carlo (Var 3.36 vs 3.36-3.40 at w = 31; 8.20 vs 8.13-8.32 at w = 61).

# L61: one window, classes random on the large small primes (reduction to the fixed primes, with sub-Gaussian error)
Statement: Let 3 <= y <= w, and let T be a set of primes <= w, split as T = T_fix + T_rand with every prime of T_rand > y. Fix any classes on T_fix; let the classes on T_rand be independent and uniform. Let W be a window with J >= y terms whose modulus is coprime to T_rand. Put Delta = N_T(W) - N_{T_fix}(W) V_{T_rand}, R = J/y + 1, sigma^2 = 2 J^2/y + J (log log w + 1). Then (a) E exp(s Delta) <= exp(s^2 sigma^2) for all real s with |s| <= 1/R; (b) for 0 < eta <= 1, P(|Delta| >= eta J) <= 2 exp(-eta^2 y/(4 (4 + log log w))); (c) for integers 1 <= r <= y/2, E Delta^(2r) <= 2 (4 e (3 + log log w) r/y)^r J^(2r). (d) If moreover T_fix is the set of all primes <= y, the modulus of W is coprime to all of T, y >= u_0, and log J/log y >= v_1(eps), then P(|N_T(W) - J V_T| > eps J V_T) <= 2 exp(-eps^2 V_T^2 y/(16 (4 + log log w))).
Depends on: L60 (and (FL) for part (d))
Proves:
Lean:
Status: proved
## Proof
1. Order T_rand as t_1 < ... < t_m. Let S_i be the set of n in W that avoid the classes of T_fix and of t_1, ..., t_i, and Pi_i = prod over i' > i of (1 - 1/t_i'). By L60 (b), M_i := E[N_T(W) | a_{t_1}, ..., a_{t_i}] = |S_i| Pi_i. So M_0 = N_{T_fix}(W) V_{T_rand}, M_m = N_T(W), and Delta = sum of D_i, D_i = M_i - M_{i-1}.
2. |S_i| = |S_{i-1}| - R_i with R_i = #{n in S_{i-1} : n = a_{t_i} mod t_i}. Hence D_i = -(R_i - |S_{i-1}|/t_i) Pi_i. The modulus of W is coprime to t_i, so each class mod t_i contains at most J/t_i + 1 terms of W. Thus 0 <= R_i <= J/t_i + 1 and 0 <= |S_{i-1}|/t_i <= J/t_i, so |D_i| <= J/t_i + 1 <= R.
3. Given the past, a_{t_i} is uniform, so E[R_i | past] = |S_{i-1}|/t_i (E[D_i | past] = 0) and E[D_i^2 | past] <= E[R_i^2 | past] <= (J/t_i + 1) E[R_i | past] <= (J/t_i + 1) J/t_i =: v_i. Sum over i: sum of v_i <= J^2 sum over t > y of t^(-2) + J sum over t <= w of 1/t <= 2 J^2/y + J (log log w + 1) = sigma^2 (sum over integers n > y of n^(-2) <= 1/floor(y) <= 2/y).
4. (a) For |x| <= 1, e^x <= 1 + x + x^2. For |s| <= 1/R, |s D_i| <= 1, so E[exp(s D_i) | past] <= 1 + s^2 v_i <= exp(s^2 v_i). Multiply out from i = m down to 1.
5. (b) By (a) and Markov, P(Delta >= lam) <= exp(-s lam + s^2 sigma^2) for 0 < s <= 1/R. With s = min(1/R, lam/(2 sigma^2)) this is <= exp(-min(lam^2/(4 sigma^2), lam/(2R))) <= exp(-lam^2/(4 sigma^2 + 2 R lam)). The same for -Delta. Put lam = eta J: 4 sigma^2 + 2 R lam <= (J^2/y)(8 + 4 (log log w + 1) y/J + 2 eta + 2 eta y/J) <= (J^2/y)(16 + 4 log log w), using y <= J and eta <= 1.
6. (c) (s Delta)^(2r)/(2r)! <= exp(s Delta) + exp(-s Delta), so E Delta^(2r) <= 2 (2r)! s^(-2r) exp(s^2 sigma_1^2) for any sigma_1^2 >= sigma^2 and |s| <= 1/R. Take sigma_1^2 = (J^2/y)(3 + log log w) (>= sigma^2 as y <= J) and s = r^(1/2)/sigma_1; then s <= 1/R because R <= 2J/y and r <= y/2 <= y (3 + log log w)/4. With (2r)! <= (2r)^(2r): E Delta^(2r) <= 2 (4 e r sigma_1^2)^r.
7. (d) By (FL) with u = y, |N_{T_fix}(W) - J V_{T_fix}| <= (eps/2) J V_{T_fix}; multiply by V_{T_rand}. So the event implies |Delta| > (eps/2) J V_T; apply (b) with eta = eps V_T/2. QED.
## Remarks
- The new step is step 1: under the average, the conditional mean given the classes so far is exact (no sieve error), because the classes not yet revealed are uniform. Everything adversarial is pushed into N_{T_fix}(W), a deterministic sieve count.
- (b) holds for ANY T_fix (also containing primes above y): the average over T_rand removes those primes from the problem and leaves the sieve by T_fix alone. This is the reduction used in L66, L67 and section 3.
- Moments (item 1 of the brief). (c) gives, for the relative deviation from the conditional mean, E (Delta/(J V))^(2r) <= 2 (C r log^3 w/y)^r: a power saving per order, enough because y = w^kappa. The sharp fixed-order bound for fully uniform classes is Montgomery-Vaughan: M_k(q; h) << q ((phi(q)/q) h + ((phi(q)/q) h)^(k/2)) with q = P(w), h = J (as restated by Bloom-Kuperberg, arXiv 2312.09021, Proc. LMS 131 (2025); the original, Montgomery-Vaughan, "On the distribution of reduced residues", Ann. of Math. 123 (1986), not read: memory for the journal data). It gives P(bad) <= C_k (eps^2 J V)^(-k/2), which with k about 10 B/a already beats z^(-4). It is not needed here, and it does not allow adversarial classes on t <= y.
- Tested (P0001): sd of N/(JV) over uniform classes is 0.36-0.41 (JV)^(-1/2) for w = 31 ... 2039 (a = 1.5); P(|dev| > 0.10) = 9.5e-2, 3.5e-2, 4e-4, 0 (of 10^4), 0, 0, 0 at w = 31, 61, 127, 251, 509, 1021, 2039. Fixing all classes on t <= w^0.34 or w^0.5 to 0 changes neither the mean (within 0.25 %, except 1.1 % at w = 31) nor the sd. (At these sizes the bound of (b) is vacuous; the test is of the mechanism, not of the constants.)

# L62: every window is good for almost every X_w (the base theorem)
Statement: Let a > 0, 0 < eps < 1, kappa = min(1, a/v_1(eps)), w >= max(w_0, u_0^(1/kappa)), y = w^kappa, Y >= 1. Fix arbitrary classes on the primes t <= y and let the classes on the primes in (y, w] be independent and uniform. Then with probability at least 1 - 2 Y^2 exp(-E), E = eps^2 V^2 w^kappa/(16 (4 + log log w)) >= eps^2 w^kappa/(64 log^2 w (4 + log log w)), every window of calW(Y, w^a) (modulus coprime to P(w)) is eps-good. The same holds with the uniform measure on all class systems (a_t)_{t <= w}.
Depends on: L61
Proves:
Lean:
Status: proved
## Proof
1. A window of calW(Y, w^a) has J >= w^a >= y terms (kappa <= a) and log J/log y >= a/kappa >= v_1(eps). By L61 (d) with T_fix = primes <= y it fails to be eps-good with probability <= 2 exp(-E).
2. There are at most Y^2 windows. Union bound. The bound on E uses V >= 1/(2 log w). Averaging over the classes on t <= y gives the last sentence. QED.
## Remarks
- Size. For w = z^theta and Y <= z^2 the failure probability is <= 2 z^4 exp(-eps^2 z^(kappa theta)/(64 theta^2 log^2 z (4 + log log z))). It tends to 0 as soon as w^kappa >= 320 eps^(-2) (4 + log log w) log^2 w log z, i.e. for w >= (log z)^(C(a, eps)).
- No upper limit on the window length and no restriction to tree nodes: all <= Y^2 progressions in [1, Y] with modulus coprime to P(w).
- kappa depends on a and eps only through the fundamental lemma: the primes below w^kappa are those whose classes cannot bias a window of length w^a by eps/2, whatever they are.
- Tested (P0004, box code zbox.py, random X_w and parent classes, a = 1.5): density of bad entries in the table {parent, child prime, class}: at eps = 0.10: 3.6e-2 (w = 61), 6.1e-4 (127), 0 of 2.3e6 (251), 0 of 1.5e6 (509); at eps = 0.05: 0.30, 8.7e-2, 8.7e-3, 4.1e-5.

# L63: the table is empty for almost every X_w; CMI, L38s, L25 and the conclusion of L16 follow, for every choice of the large primes' classes
# L64: Jacobsthal-type consequences for almost every small-prime class system
Statement: (a) Let 0 < eps <= 1/10, 0 < theta < 1 with log(1/theta) <= 1 - 4 eps, a > 0, kappa = min(1, a/v_1(eps)). For z >= z_0(theta, a, eps), w = z^theta, Y >= 2 z w^a: for all class systems X_w outside a set of proportion <= 2 Y^2 exp(-eps^2 V^2 w^kappa/(16 (4 + log log w))) (also conditionally on any classes for t <= w^kappa), and for every choice of classes a_p, w < p <= z, #{1 <= n <= Y : n != a_p mod p for all p <= z} >= eps Y V. (b) (given L5 of the theory and L4's proof) Let a, eps, K, eps_1, theta <= theta_0, z >= z_0(theta), w = z^theta, Y = z^2 w^(-(2 + Q0 - a) + eps) be as in L4, with K and eps_1 the values L5 requires. For all X_w in the set G of L63 (so outside a proportion <= 2 z^4 exp(-eps_1^2 V^2 w^kappa/(64 (4 + log log w)))) and every choice of the classes a_p, w < p <= z, the conclusion of L4 holds with S empty, and therefore (L5) the survivor count in [1, Y] is >= c Y V B^(-2) > 0.
Depends on: L62, L63; for (b): L4 (statement), L5
Proves: the root bound Y(z) << z^(2 - delta) for almost every X_w (given L5)
Lean:
Status: (a) proved; (b) proved given L5 (L5 is not in this folder; it is used as the per-class-system implication "L4's conclusion for a class system gives the root's lower bound for that class system", which is how the paper's (3.7) and section 11 are organised)
## Proof
1. (a) Take X_w such that every window of calW(Y, w^a) is eps-good (L62). The window d = 1 gives #S >= (1 - eps)(Y - 1) V for the set S of w-rough n <= Y. For a prime p in (w, z] and any class a_p, the window {n <= Y : n = a_p mod p} has between Y/p - 1 >= 2 w^a - 1 >= w^a and Y/p + 1 terms, so it contains <= (1 + eps)(Y/p + 1) V elements of S.
2. Survivors >= #S - sum over w < p <= z of #(S cap class of p) >= Y V ((1 - eps)(1 - 1/Y) - (1 + eps)(sum over w < p <= z of 1/p + pi(z)/Y)). By Mertens the sum of 1/p is log(1/theta) + O(1/log w) <= 1 - 4 eps + o(1), and pi(z)/Y <= w^(-a). So the bracket is >= (1 - eps) - (1 + eps)(1 - 4 eps) - o(1) = 2 eps + 4 eps^2 - o(1) >= eps for z large.
3. (b) For X_w in G no node with J_d in [w^a, w^K] is bad (L63 (b)), for any classes on (w, z]. So L4 (i) holds with S empty (mass 0) and L4 (ii) is the empty sum. L5 turns L4's conclusion into the root bound. QED.
## Remarks
- (a) is elementary: one Bonferroni step. For theta > 1/e it gives covering length <= 2 z^(1 + a theta) for every a > 0, i.e. z^(1 + o(1)); with a slowly decreasing a (windows of length polylog z) even z (log z)^C (not written out). So for theta > 1/e the hybrid problem is easy and the exponent is 1, not 2.
- (b) is the statement at small theta, where a single Bonferroni step fails (log(1/theta) > 1) and the tree is needed; the exponent is 2 - theta (2 + Q0 - a - eps), up to 2 - (1 + Q0 - 2 eps) theta. In the paper's identity (3.7) with S empty the retained errors are sum over compact d of |N_d - mu_d| <= eps_1 C_K B^(-2) Y V plus the fundamental-lemma tail, against the reference margin c_L B^(-2) Y V; nothing about L17, L18 or L14 is used.
- Intermediate theta (between theta_0 and 1/e) would follow from a few Buchstab iterations with all windows good; not done.
- Range of w. L62 holds down to w = (log z)^C. If the reference-tree estimates behind L5 hold uniformly for such w (they do at the paper's w = log z/(log log z)^2; not checked in between), (b) would give Y = z^2/(log z)^A for every A, for almost every X_w. The paper's own w is too small for L62 (w^kappa < log z).
- Comparison. All classes arbitrary: Y = z^2/log^2 z (OPENAI_PAPER.txt Theorem 1.2); before it Iwaniec's z^2 (cited there as [15]). All classes random: Banks-Ford-Tao, "Large prime gaps and probabilistic models", Invent. Math. 233 (2023) 1471-1518, arXiv 1908.08613, Theorem 1.1: for the random set R (n kept iff it avoids a uniform random class a_p for every p <= z(n), z(t) ~ t^(1/e^gamma)), with probability one g((xi - eps) log^2 x) <= G_R(x) <= g((xi + eps) log^2 x), xi = 2 e^(-gamma), where g(u) = max{y : W_y log y <= u} is defined by the interval-sieve extremum W_y and u <~ g(u) <~ u log u/(4 log log u) (statement read via ar5iv). So with all classes random the gaps are polylogarithmic in z. I found no statement of the hybrid type (random below z^theta, arbitrary above); as far as I know (a) and (b) are new, but they are corollaries of concentration plus the existing deterministic argument.



## Note on sources

The fundamental lemma of sieve theory (FL) and Mertens' estimates are standard. The Lean proof uses Brun's pure
sieve in place of (FL), and Mertens-type bounds derived from Lean Pool. This write-up is the AI program's informal
proof as given to the Lean session; lemma numbers refer to that program. It has been checked by an AI audit, not
by a human referee.

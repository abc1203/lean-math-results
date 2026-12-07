module

public import Erdos148.Stmts

@[expose] public section

open Erdos148

/-!
New statements: the four-term bound with exponent 4/3 (key D = (x1, x4) counted in a residue class),
its lift to five terms with exponent 8/3, and the rest of the chain.

Notation for a quadruple `x = (x1,x2,x3,x4)` solving `1/x1+1/x2+1/x3+1/x4 = m/n`:
`N = n x1`, `u = m x1 - n`, `v = u x2 - N`, `h = gcd(x1,n)`, `d = gcd(x2,x3)`, `L = lcm(x2,x3)`,
`η = gcd(x4,N)`, `π = x4 / gcd(x4,L)`.
-/

namespace E148

/-- `h = gcd(x1, n)` -/
def hh (n : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : ℕ := Nat.gcd x.1 n
/-- `W1 = x1/h - ⌊n/(m h)⌋`: the index of `x1` among the multiples of `h` exceeding `n/m` -/
def W1 (m n : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : ℕ := x.1 / hh n x - n / (m * hh n x)
/-- `η = gcd(x4, n x1)` -/
def et (n : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : ℕ := Nat.gcd x.2.2.2 (n * x.1)
/-- `π = x4 / gcd(x4, lcm(x2,x3))`: the part of `x4` private with respect to `x2, x3` -/
def pp (x : ℕ × ℕ × ℕ × ℕ) : ℕ := x.2.2.2 / Nat.gcd x.2.2.2 (Nat.lcm x.2.1 x.2.2.1)
/-- `⌊x4/(η π)⌋` -/
def qq (n : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : ℕ := x.2.2.2 / (et n x * pp x)
/-- key D: `(x1, η, π, ⌊x4/(η π)⌋)` -/
def keyD (n : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ := (x.1, et n x, pp x, qq n x)
/-- size of key B -/
def QB (m n : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : ℕ := W1 m n x * (dd x / ee x)
/-- size of key C -/
def QC (m n : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : ℕ := W1 m n x * w2 m n x
/-- size of key D -/
def QD (m n : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : ℕ := W1 m n x * (qq n x + 1)

/-- `π ∣ n x1`. -/
def PiDvdS : Prop :=
  ∀ m n : ℕ, 0 < n → ∀ x ∈ Quad m n, pp x ∣ n * x.1

/-- key D determines `x4`: with `a = u/g0`, `b = (N/η)/g0`, `g0 = gcd(u, N/η)`, `y = x4/η`
one has `a y ≡ b (mod π)` and `gcd(a, π) = 1`. -/
def FiberD1S : Prop :=
  ∀ m n : ℕ, 0 < n → ∀ x ∈ Quad m n, ∀ y ∈ Quad m n,
    keyD n x = keyD n y → x.2.2.2 = y.2.2.2

/-- fibers of key D have at most `τ` elements. -/
def FiberDS : Prop :=
  ∀ m n τ : ℕ, 0 < m → 0 < n → DivLe ((100 * n) ^ 80) τ →
    ∀ k : ℕ × ℕ × ℕ × ℕ, ∀ S : Finset (ℕ × ℕ × ℕ × ℕ),
      (∀ x ∈ S, x ∈ Quad m n ∧ keyD n x = k) → S.card ≤ τ

/-- the inequality `n x1 x4 d ≤ h² η π x2 x3` for a reduced fraction. -/
def IneqS : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → ∀ x ∈ Quad m n,
    n * x.1 * x.2.2.2 * dd x ≤ hh n x ^ 2 * et n x * pp x * (x.2.1 * x.2.2.1)

/-- certificate: one of the three keys is small. -/
def CertS2 : Prop :=
  ∀ m n T : ℕ, 0 < m → 0 < n → Nat.Coprime m n →
    9216 * n ^ 4 ≤ m ^ 2 * (m - n % m) * T ^ 3 →
    3 * n + m ≤ m * T →
    ∀ x ∈ Quad m n,
      (0 < W1 m n x ∧ 0 < w2 m n x ∧ 0 < dd x ∧ 0 < ee x ∧ ee x ∣ dd x) ∧
      (QB m n x ≤ T ∨ QC m n x ≤ T ∨ QD m n x ≤ T)

/-- four-term bound, natural number form (reduced fraction). -/
def R4NatS2 : Prop :=
  ∀ m n τ T : ℕ, 0 < m → 0 < n → Nat.Coprime m n → DivLe ((100 * n) ^ 80) τ →
    9216 * n ^ 4 ≤ m ^ 2 * (m - n % m) * T ^ 3 →
    3 * n + m ≤ m * T →
    T ≤ (100 * n) ^ 80 →
    ∀ S : Finset (ℕ × ℕ × ℕ × ℕ), (∀ x ∈ S, x ∈ Quad m n) → S.card ≤ 3 * τ ^ 7 * T

/-- four-term bound, real form (any fraction). -/
def R4RealS2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, 0 < m → 0 < n →
    QBd m n (K * (n : ℝ) ^ ε *
      ((n : ℝ) ^ (4 / 3 : ℝ) / ((m : ℝ) ^ (2 / 3 : ℝ) * ((m - n % m : ℕ) : ℝ) ^ (1 / 3 : ℝ)) + 1))

/-- `∑ u^{-4/3} ≤ 4` over any finite set of positive integers. -/
def ZetaS2 : Prop :=
  ∀ s : Finset ℕ, (∀ u ∈ s, 0 < u) → ∑ u ∈ s, (u : ℝ) ^ (-(4 / 3) : ℝ) ≤ 4

/-- the sum over the least element in the lift from four to five terms. -/
def SumS2 : Prop :=
  ∀ ε C : ℝ, 0 < ε → 0 < C →
    (∀ N : ℕ, 0 < N → (N.divisors.card : ℝ) ≤ C * (N : ℝ) ^ ε) →
    ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, 0 < m → 0 < n → ∀ s : Finset ℕ,
      (∀ x ∈ s, n < m * x ∧ m * x ≤ 5 * n) →
      ∑ x ∈ s, ((n * x : ℕ) : ℝ) ^ ε *
        (((n * x : ℕ) : ℝ) ^ (4 / 3 : ℝ) /
            (((m * x - n : ℕ) : ℝ) ^ (2 / 3 : ℝ) *
              (((m * x - n) - (n * x) % (m * x - n) : ℕ) : ℝ) ^ (1 / 3 : ℝ))
          + 1)
        ≤ K * (n : ℝ) ^ (8 / 3 + 5 * ε) / (m : ℝ) ^ (4 / 3 : ℝ)

/-- five-term bound. -/
def R5S2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, 0 < m → 0 < n →
    Bd 5 ((m : ℚ) / n) 0 (K * (n : ℝ) ^ (8 / 3 + δ) / (m : ℝ) ^ (4 / 3 : ℝ))

/-- generic lifting step, for `p ≥ 4/3`. -/
def LiftS2 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ K e p : ℝ, 0 ≤ K → 4 / 3 ≤ p → 0 ≤ e →
    (∀ m n : ℕ, 0 < m → 0 < n → Bd r ((m : ℚ) / n) 0 (K * (n : ℝ) ^ e / (m : ℝ) ^ p)) →
    ∀ m n : ℕ, 0 < m → 0 < n →
      Bd (r + 1) ((m : ℚ) / n) 0
        (4 * K * ((r : ℝ) + 1) ^ e * (n : ℝ) ^ (2 * e) / (m : ℝ) ^ e)

/-- eight-term bound. -/
def R8S2 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, 0 < m → 0 < n →
    Bd 8 ((m : ℚ) / n) 0 (K * (n : ℝ) ^ (22 : ℝ))

end E148

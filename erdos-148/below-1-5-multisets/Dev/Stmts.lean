module

public import Dev.Defs

@[expose] public section

/-!
Statements of all intermediate results, as `Prop`s, so that they can be proved independently
(each claim is an implication between these) and composed at the end.
Multiset version of reading/prior-distinct/Dev/Stmts.lean: `Quad` uses `≤`, `Sols` are multisets.
-/

namespace E148

/-- every finite family of solutions has at most `B` members -/
def Bd (r : ℕ) (q : ℚ) (L : ℕ) (B : ℝ) : Prop :=
  ∀ 𝒮 : Finset (Multiset ℕ), (∀ S ∈ 𝒮, S ∈ Sols r q L) → (𝒮.card : ℝ) ≤ B

/-- every finite set of ordered quadruple solutions has at most `B` members -/
def QBd (m n : ℕ) (B : ℝ) : Prop :=
  ∀ S : Finset (ℕ × ℕ × ℕ × ℕ), (∀ x ∈ S, x ∈ Quad m n) → (S.card : ℝ) ≤ B

/-- `τ` bounds the divisor function up to `X` -/
def DivLe (X τ : ℕ) : Prop := ∀ N : ℕ, 0 < N → N ≤ X → N.divisors.card ≤ τ

/-- `d = gcd(x2,x3)` -/
def dd (x : ℕ × ℕ × ℕ × ℕ) : ℕ := Nat.gcd x.2.1 x.2.2.1
/-- `e = gcd(x1,d)` -/
def ee (x : ℕ × ℕ × ℕ × ℕ) : ℕ := Nat.gcd x.1 (dd x)
/-- key A: `(x2/d, x3/d, e)` -/
def keyA (x : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (x.2.1 / dd x, x.2.2.1 / dd x, ee x)
/-- key B: `(x1, d/e)` -/
def keyB (x : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ := (x.1, dd x / ee x)
/-- key C: `(x1, x2)` -/
def keyC (x : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ := (x.1, x.2.1)
/-- `w1 = x1 - ⌊n/m⌋` -/
def w1 (m n : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : ℕ := x.1 - n / m
/-- `w2 = x2 - ⌊n x1/u⌋`, `u = m x1 - n` -/
def w2 (m n : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : ℕ := x.2.1 - (n * x.1) / (m * x.1 - n)
/-- size of key A -/
def PA (x : ℕ × ℕ × ℕ × ℕ) : ℕ := (x.2.1 / dd x) * (x.2.2.1 / dd x) * ee x
/-- size of key B -/
def PB (m n : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : ℕ := w1 m n x * (dd x / ee x)
/-- size of key C -/
def PC (m n : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : ℕ := w1 m n x * w2 m n x

/-- T1: divisor bound. -/
def DivBoundS : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
    (N.divisors.card : ℝ) ≤ C * (N : ℝ) ^ ε

/-- T2: bilinear lemma. -/
def BilinearS : Prop :=
  ∀ A B C D : ℕ, 0 < A → 0 < A * D + B * C →
    ∀ s : Finset (ℕ × ℕ),
      (∀ p ∈ s, 0 < p.1 ∧ 0 < p.2 ∧ A * p.1 * p.2 = B * p.1 + C * p.2 + D) →
      s.card ≤ (A * D + B * C).divisors.card

/-- T3: Lemma G. -/
def LemmaGS : Prop :=
  ∀ α β γ ε τ : ℕ, 0 < α → 0 < β → 0 < γ → 0 < ε →
    (∀ N : ℕ, 0 < N → N ≤ (α + 1) * ε ^ 2 * β ^ 4 * γ ^ 4 → N.divisors.card ≤ τ) →
    ∀ S : Finset (ℕ × ℕ × ℕ),
      (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ Nat.Coprime p.1 p.2.1 ∧
        α * p.1 * p.2.1 * p.2.2 = β * p.2.1 * p.2.2 + γ * p.1 * p.2.2 + ε * p.1 * p.2.1) →
      S.card ≤ τ ^ 4

/-- T7: size facts for an ordered quadruple solution; `u = m x1 - n`, `v = u x2 - n x1`. -/
def SizesS : Prop :=
  ∀ m n : ℕ, 0 < n → ∀ x ∈ Quad m n,
    n < m * x.1 ∧ m * x.1 ≤ 4 * n ∧
    n * x.1 < (m * x.1 - n) * x.2.1 ∧ (m * x.1 - n) * x.2.1 ≤ 3 * n * x.1 ∧
    0 < (m * x.1 - n) * x.2.1 - n * x.1 ∧
    ((m * x.1 - n) * x.2.1 - n * x.1) * x.2.2.1 ≤ 2 * n * x.1 * x.2.1 ∧
    ((m * x.1 - n) * x.2.1 - n * x.1) * x.2.2.1 * x.2.2.2
      = n * x.1 * x.2.1 * (x.2.2.1 + x.2.2.2)

/-- T4: fibers of key A have at most `τ^4` elements. -/
def FiberAS : Prop :=
  ∀ m n τ : ℕ, 0 < m → 0 < n → DivLe ((100 * n) ^ 80) τ →
    ∀ k : ℕ × ℕ × ℕ, ∀ S : Finset (ℕ × ℕ × ℕ × ℕ),
      (∀ x ∈ S, x ∈ Quad m n ∧ keyA x = k) → S.card ≤ τ ^ 4

/-- T5: fibers of key B have at most `τ^5` elements. -/
def FiberBS : Prop :=
  ∀ m n τ : ℕ, 0 < m → 0 < n → DivLe ((100 * n) ^ 80) τ →
    ∀ k : ℕ × ℕ, ∀ S : Finset (ℕ × ℕ × ℕ × ℕ),
      (∀ x ∈ S, x ∈ Quad m n ∧ keyB x = k) → S.card ≤ τ ^ 5

/-- T6: fibers of key C have at most `τ` elements. -/
def FiberCS : Prop :=
  ∀ m n τ : ℕ, 0 < m → 0 < n → DivLe ((100 * n) ^ 80) τ →
    ∀ k : ℕ × ℕ, ∀ S : Finset (ℕ × ℕ × ℕ × ℕ),
      (∀ x ∈ S, x ∈ Quad m n ∧ keyC x = k) → S.card ≤ τ

/-- certificate: one of the three keys is small. -/
def CertS : Prop :=
  ∀ m n T : ℕ, 0 < m → 0 < n →
    18432 * n ^ 6 ≤ m ^ 6 * T ^ 4 →
    2304 * n ^ 6 ≤ (m * (m - n % m)) ^ 3 * T ^ 4 →
    ∀ x ∈ Quad m n,
      (0 < w1 m n x ∧ 0 < w2 m n x ∧ 0 < dd x ∧ 0 < ee x ∧ ee x ∣ dd x) ∧
      (PA x ≤ T ∨ PB m n x ≤ T ∨ PC m n x ≤ T)

/-- number of positive pairs / triples with product at most `T`. -/
def CountS : Prop :=
  ∀ T τ : ℕ, DivLe T τ →
    (∀ S : Finset (ℕ × ℕ), (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 ≤ T) → S.card ≤ T * τ) ∧
    (∀ S : Finset (ℕ × ℕ × ℕ),
      (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 * p.2.1 * p.2.2 ≤ T) →
        S.card ≤ T * τ ^ 2)

/-- T8: four-term bound, natural number form. -/
def R4NatS : Prop :=
  ∀ m n τ T : ℕ, 0 < m → 0 < n → DivLe ((100 * n) ^ 80) τ →
    18432 * n ^ 6 ≤ m ^ 6 * T ^ 4 →
    2304 * n ^ 6 ≤ (m * (m - n % m)) ^ 3 * T ^ 4 →
    T ≤ (100 * n) ^ 80 →
    ∀ S : Finset (ℕ × ℕ × ℕ × ℕ), (∀ x ∈ S, x ∈ Quad m n) → S.card ≤ 3 * τ ^ 6 * T

/-- T8r: four-term bound, real form. -/
def R4RealS : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, 0 < m → 0 < n →
    QBd m n (K * (n : ℝ) ^ ε *
      (((n : ℝ) / m) ^ (3 / 2 : ℝ)
        + (n : ℝ) ^ (3 / 2 : ℝ) / ((m : ℝ) * ((m - n % m : ℕ) : ℝ)) ^ (3 / 4 : ℝ) + 1))

/-- bridge from ordered quadruples to size-4 multisets. -/
def BridgeS : Prop :=
  ∀ m n : ℕ, 0 < n → ∀ B : ℝ, QBd m n B → Bd 4 ((m : ℚ) / n) 0 B

/-- recursion on the least element `x`: the other `r` elements are `≥ x`, that is `> x - 1`. -/
def RecS : Prop :=
  ∀ (r : ℕ) (q : ℚ) (L : ℕ) (B : ℕ → ℝ), 0 < q →
    (∀ x : ℕ, L < x → (x : ℚ) ≤ ((r : ℚ) + 1) / q → Bd r (q - 1 / x) (x - 1) (B x)) →
    Bd (r + 1) q L (∑ x ∈ Finset.Ioc L ⌊((r : ℚ) + 1) / q⌋₊, B x)

/-- T9: five-term bound. -/
def R5S : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, 0 < m → 0 < n →
    Bd 5 ((m : ℚ) / n) 0 (K * (n : ℝ) ^ (3 + δ) / (m : ℝ) ^ (3 / 2 : ℝ))

/-- T10: generic lifting step. -/
def LiftS : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ K e p : ℝ, 0 ≤ K → 3 / 2 ≤ p → 0 ≤ e →
    (∀ m n : ℕ, 0 < m → 0 < n → Bd r ((m : ℚ) / n) 0 (K * (n : ℝ) ^ e / (m : ℝ) ^ p)) →
    ∀ m n : ℕ, 0 < m → 0 < n →
      Bd (r + 1) ((m : ℚ) / n) 0
        (3 * K * ((r : ℝ) + 1) ^ e * (n : ℝ) ^ (2 * e) / (m : ℝ) ^ e)

/-- eight-term bound. -/
def R8S : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, 0 < m → 0 < n →
    Bd 8 ((m : ℚ) / n) 0 (K * (n : ℝ) ^ (24.16 : ℝ))

/-- majorization lemma. -/
def MajorS : Prop :=
  ∀ (n : ℕ) (w z : ℕ → ℝ), (∀ l < n, 0 < w l) → (∀ l < n, 0 < z l) →
    (∀ l, l + 1 < n → w l ≤ w (l + 1)) →
    (∀ k ≤ n, ∑ l ∈ Finset.range k, z l ≤ ∑ l ∈ Finset.range k, w l) →
    ∏ l ∈ Finset.range n, z l ≤ ∏ l ∈ Finset.range n, w l

/-- Curtiss' theorem (Soundararajan's form), for multisets. -/
def CurtissS : Prop :=
  ∀ P : Multiset ℕ, (∀ n ∈ P, 0 < n) → (P.map fun n : ℕ => (1 : ℚ) / n).sum < 1 →
    1 / (u (Multiset.card P) : ℚ) ≤ 1 - (P.map fun n : ℕ => (1 : ℚ) / n).sum

/-- T11: prefix counting. -/
def PrefixS : Prop :=
  ∀ r j : ℕ, 1 ≤ r → ∀ M : ℝ, 0 ≤ M →
    (∀ a N : ℕ, 0 < a → 0 < N → N ≤ ∏ l ∈ Finset.range j, ((j + r) * u l) →
      Bd r ((a : ℚ) / N) 0 M) →
    Bd (j + r) 1 0 (((∏ l ∈ Finset.range j, ((j + r) * u l) : ℕ) : ℝ) * M)

/-- `∑ u^{-3/2} ≤ 3` over any finite set of positive integers. -/
def ZetaS : Prop :=
  ∀ s : Finset ℕ, (∀ u ∈ s, 0 < u) → ∑ u ∈ s, (u : ℝ) ^ (-(3 / 2) : ℝ) ≤ 3

/-- With `u = m x - n` and `t = u - (n x mod u)`, the number of `x` with a given `t` is at most
`d(n^2 + m t)`, since `u ∣ n^2 + m t`. -/
def FiberTS : Prop :=
  ∀ m n t : ℕ, 0 < n → ∀ s : Finset ℕ,
    (∀ x ∈ s, n < m * x ∧ (m * x - n) - (n * x) % (m * x - n) = t) →
    s.card ≤ (n ^ 2 + m * t).divisors.card

/-- the sum over the least element in the lift from four to five terms. -/
def SumS : Prop :=
  ∀ ε C : ℝ, 0 < ε → 0 < C →
    (∀ N : ℕ, 0 < N → (N.divisors.card : ℝ) ≤ C * (N : ℝ) ^ ε) →
    ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, 0 < m → 0 < n → ∀ s : Finset ℕ,
      (∀ x ∈ s, n < m * x ∧ m * x ≤ 5 * n) →
      ∑ x ∈ s, ((n * x : ℕ) : ℝ) ^ ε *
        ((((n * x : ℕ) : ℝ) / ((m * x - n : ℕ) : ℝ)) ^ (3 / 2 : ℝ)
          + ((n * x : ℕ) : ℝ) ^ (3 / 2 : ℝ) /
              (((m * x - n : ℕ) : ℝ) *
                (((m * x - n) - (n * x) % (m * x - n) : ℕ) : ℝ)) ^ (3 / 4 : ℝ)
          + 1)
        ≤ K * (n : ℝ) ^ (3 + 4 * ε) / (m : ℝ) ^ (3 / 2 : ℝ)

end E148

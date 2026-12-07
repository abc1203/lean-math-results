module

public import Erdos148.Defs

@[expose] public section

open Erdos148

/-!
Statements of the intermediate results that are reused from the prior 3/16 development
(reading/prior-multi/Dev/Stmts.lean), as `Prop`s, so that they can be proved independently and composed.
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
/-- key B: `(x1, d/e)` -/
def keyB (x : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ := (x.1, dd x / ee x)
/-- key C: `(x1, x2)` -/
def keyC (x : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ := (x.1, x.2.1)
/-- `w2 = x2 - ⌊n x1/u⌋`, `u = m x1 - n` -/
def w2 (m n : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : ℕ := x.2.1 - (n * x.1) / (m * x.1 - n)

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

/-- number of positive pairs / triples with product at most `T`. -/
def CountS : Prop :=
  ∀ T τ : ℕ, DivLe T τ →
    (∀ S : Finset (ℕ × ℕ), (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 ≤ T) → S.card ≤ T * τ) ∧
    (∀ S : Finset (ℕ × ℕ × ℕ),
      (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 * p.2.1 * p.2.2 ≤ T) →
        S.card ≤ T * τ ^ 2)

/-- bridge from ordered quadruples to size-4 multisets. -/
def BridgeS : Prop :=
  ∀ m n : ℕ, 0 < n → ∀ B : ℝ, QBd m n B → Bd 4 ((m : ℚ) / n) 0 B

/-- recursion on the least element `x`: the other `r` elements are `≥ x`, that is `> x - 1`. -/
def RecS : Prop :=
  ∀ (r : ℕ) (q : ℚ) (L : ℕ) (B : ℕ → ℝ), 0 < q →
    (∀ x : ℕ, L < x → (x : ℚ) ≤ ((r : ℚ) + 1) / q → Bd r (q - 1 / x) (x - 1) (B x)) →
    Bd (r + 1) q L (∑ x ∈ Finset.Ioc L ⌊((r : ℚ) + 1) / q⌋₊, B x)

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

/-- With `u = m x - n` and `t = u - (n x mod u)`, the number of `x` with a given `t` is at most
`d(n^2 + m t)`, since `u ∣ n^2 + m t`. -/
def FiberTS : Prop :=
  ∀ m n t : ℕ, 0 < n → ∀ s : Finset ℕ,
    (∀ x ∈ s, n < m * x ∧ (m * x - n) - (n * x) % (m * x - n) = t) →
    s.card ≤ (n ^ 2 + m * t).divisors.card

end E148

module

public import Mathlib.Tactic

@[expose] public section

/-!
The core bound in `ℕ`. With `C = z^r`, `M = pqr`, `T = qr + pr + pq`: `(xyz)^M ≤ C^T` since
`x^p, y^q ≤ C`; combined with `C^42 ≤ K^42 (xyz)^43` and `42 T ≤ 41 M` this gives `C ≤ K^1764`.
-/

namespace FCBound

theorem pow_prod_le (x y z p q r : ℕ) (hsum : x ^ p + y ^ q = z ^ r) :
    (x * y * z) ^ (p * q * r) ≤ (z ^ r) ^ (q * r + p * r + p * q) := by
  have hA : x ^ p ≤ z ^ r := by omega
  have hB : y ^ q ≤ z ^ r := by omega
  have e : (x * y * z) ^ (p * q * r) = (x ^ p) ^ (q * r) * (y ^ q) ^ (p * r) * (z ^ r) ^ (p * q) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 2 <;> ring
  rw [e, pow_add, pow_add]
  gcongr

theorem bound (K x y z p q r : ℕ) (hz : 0 < z) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hsum : x ^ p + y ^ q = z ^ r)
    (habc : (z ^ r) ^ 42 ≤ K ^ 42 * (x * y * z) ^ 43)
    (hgap : 42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r)) : z ^ r ≤ K ^ 1764 := by
  have hP : (x * y * z) ^ (p * q * r) ≤ (z ^ r) ^ (q * r + p * r + p * q) :=
    pow_prod_le x y z p q r hsum
  have hC1 : 0 < z ^ r := by positivity
  have hM0 : 0 < p * q * r := by positivity
  generalize z ^ r = C at hP hC1 habc ⊢
  generalize x * y * z = W at hP habc
  generalize p * q * r = M at hP hM0 hgap ⊢
  generalize q * r + p * r + p * q = T at hP hgap
  have h1 : C ^ (42 * M) ≤ K ^ (42 * M) * C ^ (43 * T) := by
    calc C ^ (42 * M) = (C ^ 42) ^ M := by rw [pow_mul]
      _ ≤ (K ^ 42 * W ^ 43) ^ M := Nat.pow_le_pow_left habc M
      _ = K ^ (42 * M) * (W ^ M) ^ 43 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 43 M]
      _ ≤ K ^ (42 * M) * (C ^ T) ^ 43 := by gcongr
      _ = K ^ (42 * M) * C ^ (43 * T) := by rw [← pow_mul, mul_comm T 43]
  have h43 : 43 * T ≤ 42 * M := by omega
  have h2 : C ^ (42 * M - 43 * T) ≤ K ^ (42 * M) := by
    have hs : C ^ (42 * M) = C ^ (43 * T) * C ^ (42 * M - 43 * T) := by
      rw [← pow_add]; congr 1; omega
    rw [hs, mul_comm (K ^ (42 * M))] at h1
    exact Nat.le_of_mul_le_mul_left h1 (pow_pos hC1 _)
  have hMe : M ≤ 42 * (42 * M - 43 * T) := by omega
  have h3 : C ^ M ≤ (K ^ 1764) ^ M := by
    calc C ^ M ≤ C ^ (42 * (42 * M - 43 * T)) := Nat.pow_le_pow_right hC1 hMe
      _ = (C ^ (42 * M - 43 * T)) ^ 42 := by rw [mul_comm, pow_mul]
      _ ≤ (K ^ (42 * M)) ^ 42 := Nat.pow_le_pow_left h2 42
      _ = (K ^ 1764) ^ M := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  exact (Nat.pow_le_pow_iff_left (by omega)).mp h3

end FCBound

module

public import FermatCatalan.Statement
public import FermatCatalan.Gap
public import FermatCatalan.Rad
public import FermatCatalan.Abc
public import FermatCatalan.Bound

@[expose] public section

/-!
The composed result (the session's `Solution.lean`). `Solution.lean` restates it under the name
compared with `Challenge.lean`.

Every value `(x^p, y^q, z^r)` lies in the box `[0, K0^1764]^3`: the gap gives `42 T ≤ 41 M`, the
hypothesis at `n = 41` and the radical bound give `(z^r)^42 ≤ K0^42 (xyz)^43`, and `FCBound.bound`
gives `z^r ≤ K0^1764`; `x^p, y^q ≤ z^r` from the equation.
-/

open AbcInequalityRationals.AbcStatement

namespace FCMain

theorem solved : FermatCatalan.Target := by
  intro hS
  apply Set.Finite.subset (Set.Finite.prod (Set.finite_Iic (FCAbc.K0 ^ 1764))
    (Set.Finite.prod (Set.finite_Iic (FCAbc.K0 ^ 1764)) (Set.finite_Iic (FCAbc.K0 ^ 1764))))
  rintro t ⟨x, y, z, p, q, r, hx, hy, hz, hp, hq, hr, hxy, hrat, hsum, rfl⟩
  have hT := FCGap.lt_of_rat p q r hp hq hr hrat
  have hgap := FCGap.gap p q r hp hq hr hT
  have hcop : (x ^ p).Coprime (y ^ q) := Nat.Coprime.pow p q hxy
  have habc := FCAbc.abc42 hS (x ^ p) (y ^ q) (z ^ r) (pow_pos hx p) (pow_pos hy q) hcop hsum
  have hrad := FCRad.rad_le x y z p q r hx hy hz hp hq hr
  have habc' : (z ^ r) ^ 42 ≤ FCAbc.K0 ^ 42 * (x * y * z) ^ 43 :=
    le_trans habc (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad 43))
  have hC := FCBound.bound FCAbc.K0 x y z p q r hz hp hq hr hsum habc' hgap
  simp only [Set.mem_prod, Set.mem_Iic]
  refine ⟨?_, ?_, hC⟩ <;> omega

end FCMain

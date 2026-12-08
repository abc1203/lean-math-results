module

public import CondErdos52.Statement

@[expose] public section

/-!
# Two-fold sums and products, and the cast `ℤ → ℚ`

`sums 2 B = B + B` and `prods 2 B = B * B`, and for `B` the image of `A : Finset ℤ` in `ℚ` their cardinalities
are those of `A + A` and `A * A`.
-/

open scoped Pointwise
open ErdosSzemeredi.Corollaries.SumProduct

namespace DevSums

theorem sums_two {F : Type} [AddCommMonoid F] [DecidableEq F] (B : Finset F) :
    sums 2 B = B + B := by
  ext x
  simp only [sums, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_add, Fin.sum_univ_two]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f 0, hf 0, f 1, hf 1, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨![a, b], ?_, by simp⟩
    intro i
    fin_cases i <;> simp [ha, hb]

theorem prods_two {F : Type} [CommMonoid F] [DecidableEq F] (B : Finset F) :
    prods 2 B = B * B := by
  ext x
  simp only [prods, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_mul, Fin.prod_univ_two]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f 0, hf 0, f 1, hf 1, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨![a, b], ?_, by simp⟩
    intro i
    fin_cases i <;> simp [ha, hb]

theorem card_add_cast (A : Finset ℤ) :
    ((A.image (Int.cast : ℤ → ℚ)) + (A.image (Int.cast : ℤ → ℚ))).card = (A + A).card := by
  have h : (A + A).image (Int.castRingHom ℚ) =
      (A.image (Int.castRingHom ℚ)) + (A.image (Int.castRingHom ℚ)) :=
    Finset.image_add (Int.castRingHom ℚ)
  rw [Int.coe_castRingHom] at h
  rw [← h]
  exact Finset.card_image_of_injective _ Int.cast_injective

theorem card_mul_cast (A : Finset ℤ) :
    ((A.image (Int.cast : ℤ → ℚ)) * (A.image (Int.cast : ℤ → ℚ))).card = (A * A).card := by
  have h : (A * A).image (Int.castRingHom ℚ) =
      (A.image (Int.castRingHom ℚ)) * (A.image (Int.castRingHom ℚ)) :=
    Finset.image_mul (Int.castRingHom ℚ)
  rw [Int.coe_castRingHom] at h
  rw [← h]
  exact Finset.card_image_of_injective _ Int.cast_injective

theorem card_sums_cast (A : Finset ℤ) :
    (sums 2 (A.image (Int.cast : ℤ → ℚ))).card = (A + A).card := by
  rw [sums_two, card_add_cast]

theorem card_prods_cast (A : Finset ℤ) :
    (prods 2 (A.image (Int.cast : ℤ → ℚ))).card = (A * A).card := by
  rw [prods_two, card_mul_cast]

end DevSums

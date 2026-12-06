module

public import Dev.Stmts

@[expose] public section

namespace R0012

/-- bridge from ordered quadruples to 4-element sets -/
def Claim : Prop := E148.BridgeS

end R0012

namespace R0012Aux

noncomputable def toQ (S : Finset ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if h : S.card = 4 then
    (S.orderEmbOfFin h 0, S.orderEmbOfFin h 1, S.orderEmbOfFin h 2, S.orderEmbOfFin h 3)
  else (0, 0, 0, 0)

lemma sorted4 (S : Finset ℕ) (h : S.card = 4) :
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ S = {a, b, c, d} ∧ toQ S = (a, b, c, d) := by
  refine ⟨S.orderEmbOfFin h 0, S.orderEmbOfFin h 1, S.orderEmbOfFin h 2,
    S.orderEmbOfFin h 3, (S.orderEmbOfFin h).strictMono (by decide),
    (S.orderEmbOfFin h).strictMono (by decide), (S.orderEmbOfFin h).strictMono (by decide),
    ?_, by simp [toQ, h]⟩
  ext x
  constructor
  · intro hx
    have hx' : x ∈ Set.range (S.orderEmbOfFin h) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, rfl⟩ := hx'
    fin_cases i <;> simp
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem _ _ _

end R0012Aux

open R0012Aux in
theorem R0012.proved : R0012.Claim := by
  intro m n hn B hQ FS hFS
  have hinj : Set.InjOn toQ (FS : Set (Finset ℕ)) := by
    intro S hS T hT hST
    obtain ⟨a, b, c, d, -, -, -, rfl, hS'⟩ := sorted4 S (hFS S hS).1
    obtain ⟨a', b', c', d', -, -, -, rfl, hT'⟩ := sorted4 T (hFS T hT).1
    rw [hS', hT'] at hST
    simp only [Prod.mk.injEq] at hST
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hST
    rfl
  rw [← Finset.card_image_of_injOn hinj]
  apply hQ
  intro x hx
  rw [Finset.mem_image] at hx
  obtain ⟨S, hS, rfl⟩ := hx
  obtain ⟨hc, hpos, hsum⟩ := hFS S hS
  obtain ⟨a, b, c, d, hab, hbc, hcd, rfl, he⟩ := sorted4 S hc
  rw [he]
  have ha : 0 < a := hpos a (by simp)
  have hsum' : (1 : ℚ) / a + 1 / b + 1 / c + 1 / d = (m : ℚ) / n := by
    rw [← hsum]
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · ring
    · simp; omega
    · simp; omega
    · simp; omega
  refine ⟨ha, hab, hbc, hcd, ?_⟩
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [eq_div_iff hn'] at hsum'
  have key : (m : ℚ) * a * b * c * d = n * (b * c * d + a * c * d + a * b * d + a * b * c) := by
    rw [← hsum']
    field_simp
  exact_mod_cast key

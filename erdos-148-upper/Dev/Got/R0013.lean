module

public import Dev.Stmts

@[expose] public section

namespace R0013

/-- recursion on the least element -/
def Claim : Prop := E148.RecS

end R0013

open E148 in
theorem R0013.proved : R0013.Claim := by
  intro r q L B hq hB 𝒮 h𝒮
  classical
  set N := ⌊((r : ℚ) + 1) / q⌋₊ with hN
  let f : Finset ℕ → ℕ := fun S => if h : S.Nonempty then S.min' h else 0
  have hne : ∀ S ∈ 𝒮, S.Nonempty := by
    intro S hS
    rw [← Finset.card_pos, (h𝒮 S hS).1]; omega
  have hf : ∀ S (hS : S ∈ 𝒮), f S = S.min' (hne S hS) := by
    intro S hS; simp only [f, dif_pos (hne S hS)]
  have hmem : ∀ S ∈ 𝒮, f S ∈ S := by
    intro S hS; rw [hf S hS]; exact Finset.min'_mem _ _
  have hle : ∀ S ∈ 𝒮, ∀ n ∈ S, f S ≤ n := by
    intro S hS n hn; rw [hf S hS]; exact Finset.min'_le _ _ hn
  have hmaps : ∀ S ∈ 𝒮, f S ∈ Finset.Ioc L N := by
    intro S hS
    obtain ⟨hc, hL, hsum⟩ := h𝒮 S hS
    have h1 : L < f S := hL _ (hmem S hS)
    have hpos : (0:ℚ) < f S := by exact_mod_cast (by omega : 0 < f S)
    have h2 : q ≤ ((r:ℚ)+1) / f S := by
      rw [← hsum]
      calc ∑ n ∈ S, (1:ℚ) / n ≤ ∑ n ∈ S, (1:ℚ) / f S := by
            apply Finset.sum_le_sum
            intro n hn
            apply one_div_le_one_div_of_le hpos
            exact_mod_cast hle S hS n hn
        _ = ((r:ℚ)+1) / f S := by
            rw [Finset.sum_const, hc, nsmul_eq_mul]; push_cast; ring
    have h3 : (f S : ℚ) ≤ ((r:ℚ)+1) / q := by
      rw [le_div_iff₀ hq]
      rw [le_div_iff₀ hpos] at h2
      linarith
    exact Finset.mem_Ioc.2 ⟨h1, Nat.le_floor h3⟩
  rw [Finset.card_eq_sum_card_fiberwise (fun S hS => hmaps S hS)]
  push_cast
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨hLx, hxN⟩ := Finset.mem_Ioc.1 hx
  have hxq : (x:ℚ) ≤ ((r:ℚ)+1)/q :=
    (Nat.le_floor_iff (div_nonneg (by positivity) hq.le)).1 hxN
  have hBd := hB x hLx hxq
  have hinj : Set.InjOn (fun S : Finset ℕ => S.erase x)
      ((𝒮.filter (fun S => f S = x) : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro S hS T hT hST
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hS hT
    have hxS : x ∈ S := hS.2 ▸ hmem S hS.1
    have hxT : x ∈ T := hT.2 ▸ hmem T hT.1
    simp only at hST
    rw [← Finset.insert_erase hxS, ← Finset.insert_erase hxT, hST]
  rw [← Finset.card_image_of_injOn hinj]
  apply hBd
  intro S' hS'
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hS'
  obtain ⟨hS𝒮, hfx⟩ := Finset.mem_filter.1 hS
  obtain ⟨hc, hL, hsum⟩ := h𝒮 S hS𝒮
  have hxS : x ∈ S := hfx ▸ hmem S hS𝒮
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem hxS, hc]; rfl
  · intro n hn
    obtain ⟨hnx, hnS⟩ := Finset.mem_erase.1 hn
    have := hle S hS𝒮 n hnS
    rw [hfx] at this
    omega
  · have := Finset.add_sum_erase S (fun n : ℕ => (1:ℚ) / n) hxS
    rw [hsum] at this
    linarith

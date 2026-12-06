module

public import Dev.Stmts

@[expose] public section

namespace R0001

/-- recursion on the least element, multiset version -/
def Claim : Prop := E148.RecS

end R0001

namespace R0001

open Classical in
/-- least element of a multiset of naturals (0 if empty). -/
noncomputable def leastM (S : Multiset ℕ) : ℕ :=
  if h : S.toFinset.Nonempty then S.toFinset.min' h else 0

theorem leastM_mem {S : Multiset ℕ} (h : S ≠ 0) : leastM S ∈ S := by
  classical
  have hne : S.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]; exact h
  unfold leastM
  rw [dif_pos hne]
  exact Multiset.mem_toFinset.mp (Finset.min'_mem _ _)

theorem leastM_le {S : Multiset ℕ} {n : ℕ} (hn : n ∈ S) : leastM S ≤ n := by
  classical
  have hne : S.toFinset.Nonempty := ⟨n, Multiset.mem_toFinset.mpr hn⟩
  unfold leastM
  rw [dif_pos hne]
  exact Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hn)

theorem sum_cons_erase {S : Multiset ℕ} {x : ℕ} (hx : x ∈ S) :
    (S.map fun n : ℕ => (1 : ℚ) / n).sum
      = 1 / (x : ℚ) + ((S.erase x).map fun n : ℕ => (1 : ℚ) / n).sum := by
  conv_lhs => rw [← Multiset.cons_erase hx]
  rw [Multiset.map_cons, Multiset.sum_cons]

end R0001

theorem R0001.proved : R0001.Claim := by
  intro r q L B hq hB 𝒮 h𝒮
  classical
  -- properties of the least element of each member
  have hkey : ∀ S ∈ 𝒮, R0001.leastM S ∈ S ∧ L < R0001.leastM S ∧
      ((R0001.leastM S : ℕ) : ℚ) ≤ ((r : ℚ) + 1) / q := by
    intro S hS
    obtain ⟨hcard, hL, hsum⟩ := h𝒮 S hS
    have hS0 : S ≠ 0 := by
      intro h0; rw [h0] at hcard; simp at hcard
    have hmem := R0001.leastM_mem hS0
    refine ⟨hmem, hL _ hmem, ?_⟩
    set m := R0001.leastM S with hm
    have hmpos : (0 : ℚ) < (m : ℚ) := by
      have := hL _ hmem
      exact_mod_cast (show 0 < m by omega)
    have hle : ∀ y ∈ S.map (fun n : ℕ => (1 : ℚ) / n), y ≤ 1 / (m : ℚ) := by
      intro y hy
      rw [Multiset.mem_map] at hy
      obtain ⟨n, hn, rfl⟩ := hy
      have hmn : m ≤ n := R0001.leastM_le hn
      have hmn' : (m : ℚ) ≤ (n : ℚ) := by exact_mod_cast hmn
      exact one_div_le_one_div_of_le hmpos hmn'
    have hb := Multiset.sum_le_card_nsmul _ _ hle
    rw [Multiset.card_map, hcard, hsum, nsmul_eq_mul] at hb
    push_cast at hb
    rw [le_div_iff₀ hq]
    have : q * m ≤ ((r : ℚ) + 1) * (1 / (m : ℚ)) * m :=
      mul_le_mul_of_nonneg_right hb hmpos.le
    rw [mul_assoc, one_div_mul_cancel hmpos.ne', mul_one] at this
    linarith
  have hmaps : ∀ S ∈ 𝒮, R0001.leastM S ∈ Finset.Ioc L ⌊((r : ℚ) + 1) / q⌋₊ := by
    intro S hS
    obtain ⟨_, hL, hq'⟩ := hkey S hS
    rw [Finset.mem_Ioc]
    exact ⟨hL, Nat.le_floor hq'⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := R0001.leastM) (fun S hS => hmaps S hS)]
  push_cast
  apply Finset.sum_le_sum
  intro x hx
  rw [Finset.mem_Ioc] at hx
  have hxq : (x : ℚ) ≤ ((r : ℚ) + 1) / q := by
    have h0 : (0 : ℚ) ≤ ((r : ℚ) + 1) / q := by positivity
    calc (x : ℚ) ≤ (⌊((r : ℚ) + 1) / q⌋₊ : ℚ) := by exact_mod_cast hx.2
      _ ≤ ((r : ℚ) + 1) / q := Nat.floor_le h0
  set F := 𝒮.filter (fun S => R0001.leastM S = x) with hF
  have hinj : Set.InjOn (fun S : Multiset ℕ => S.erase x) (F : Set (Multiset ℕ)) := by
    intro S hS T hT hST
    simp only [hF, Finset.coe_filter, Set.mem_ofPred_eq] at hS hT
    have hSx : x ∈ S := by rw [← hS.2]; exact (hkey S hS.1).1
    have hTx : x ∈ T := by rw [← hT.2]; exact (hkey T hT.1).1
    simp only at hST
    rw [← Multiset.cons_erase hSx, ← Multiset.cons_erase hTx, hST]
  rw [← Finset.card_image_of_injOn hinj]
  apply hB x hx.1 hxq
  intro S' hS'
  rw [Finset.mem_image] at hS'
  obtain ⟨S, hS, rfl⟩ := hS'
  rw [hF, Finset.mem_filter] at hS
  obtain ⟨hS𝒮, hSx⟩ := hS
  obtain ⟨hmem, _, _⟩ := hkey S hS𝒮
  rw [hSx] at hmem
  obtain ⟨hcard, hL, hsum⟩ := h𝒮 S hS𝒮
  refine ⟨?_, ?_, ?_⟩
  · rw [Multiset.card_erase_of_mem hmem, hcard]; rfl
  · intro n hn
    have hn' := Multiset.mem_of_mem_erase hn
    have := R0001.leastM_le hn'
    rw [hSx] at this
    omega
  · have := R0001.sum_cons_erase hmem
    rw [hsum] at this
    linarith

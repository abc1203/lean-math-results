module

public import Erdos148.Stmts

@[expose] public section

open Erdos148

/-! Small helpers about `Bd` for multisets. -/

namespace E148

theorem bd_mono {r : ℕ} {q : ℚ} {L : ℕ} {B B' : ℝ} (h : Bd r q L B) (hB : B ≤ B') :
    Bd r q L B' :=
  fun 𝒮 h𝒮 => (h 𝒮 h𝒮).trans hB

theorem bd_L {r : ℕ} {q : ℚ} {L : ℕ} {B : ℝ} (h : Bd r q 0 B) : Bd r q L B := by
  intro 𝒮 h𝒮
  apply h 𝒮
  intro S hS
  obtain ⟨h1, h2, h3⟩ := h𝒮 S hS
  exact ⟨h1, fun n hn => lt_of_le_of_lt (Nat.zero_le _) (h2 n hn), h3⟩

theorem recip_sum_pos {S : Multiset ℕ} (hne : S ≠ 0) (h : ∀ n ∈ S, 0 < n) :
    0 < (S.map fun n : ℕ => (1 : ℚ) / n).sum := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.map_cons, Multiset.sum_cons]
  have ha0 : 0 < a := h a (Multiset.mem_cons_self a t)
  have h1 : (0 : ℚ) < 1 / (a : ℚ) := by positivity
  have h2 : 0 ≤ (t.map fun n : ℕ => (1 : ℚ) / n).sum := by
    apply Multiset.sum_nonneg
    intro x hx
    obtain ⟨n, _, rfl⟩ := Multiset.mem_map.1 hx
    positivity
  linarith

theorem sols_empty {r : ℕ} {q : ℚ} {L : ℕ} (hr : 0 < r) (hq : q ≤ 0) (S : Multiset ℕ) :
    S ∉ Sols r q L := by
  rintro ⟨h1, h2, h3⟩
  have hne : S ≠ 0 := by
    rintro rfl
    simp at h1
    omega
  have := recip_sum_pos hne (fun n hn => lt_of_le_of_lt (Nat.zero_le _) (h2 n hn))
  linarith

theorem bd_empty {r : ℕ} {q : ℚ} {L : ℕ} {B : ℝ} (hr : 0 < r) (hq : q ≤ 0) (hB : 0 ≤ B) :
    Bd r q L B := by
  intro 𝒮 h𝒮
  have : 𝒮 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    exact sols_empty hr hq S (h𝒮 S hS)
  simp [this, hB]

end E148

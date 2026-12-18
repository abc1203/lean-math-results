module

public import HybridJacobsthal.Defs

@[expose] public section

open Classical

namespace R0001

/-- Structure of the class-system sets `sysT`: cardinality, membership, peeling one coordinate,
and splitting along a disjoint union. -/
def Claim : Prop :=
  (∀ T : Finset ℕ, ((HJ.sysT T).card : ℝ) = ∏ t ∈ T, (t : ℝ)) ∧
  (∀ T : Finset ℕ, ∀ a ∈ HJ.sysT T, (∀ t ∈ T, a t < t) ∧ ∀ n, n ∉ T → a n = 0) ∧
  (∀ (T : Finset ℕ) (t : ℕ), t ∉ T → ∀ F : (ℕ → ℕ) → ℝ,
    ∑ a ∈ HJ.sysT (insert t T), F a =
      ∑ c ∈ Finset.range t, ∑ a ∈ HJ.sysT T, F (Function.update a t c)) ∧
  (∀ T1 T2 : Finset ℕ, Disjoint T1 T2 → ∀ F : (ℕ → ℕ) → ℝ,
    ∑ a ∈ HJ.sysT (T1 ∪ T2), F a =
      ∑ a1 ∈ HJ.sysT T1, ∑ a2 ∈ HJ.sysT T2, F (fun n => if n ∈ T1 then a1 n else a2 n))

end R0001

namespace R0001

theorem mem_sysT (T : Finset ℕ) (a : ℕ → ℕ) :
    a ∈ HJ.sysT T ↔ (∀ t ∈ T, a t < t) ∧ ∀ n, n ∉ T → a n = 0 := by
  unfold HJ.sysT
  simp only [Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun t ht => ?_, fun n hn => ?_⟩
    · simp only [HJ.extend, dif_pos ht]
      exact hf ⟨t, ht⟩
    · simp only [HJ.extend, dif_neg hn]
  · rintro ⟨h1, h2⟩
    refine ⟨fun p => a p.1, fun p => h1 p.1 p.2, ?_⟩
    funext n
    by_cases hn : n ∈ T
    · simp only [HJ.extend, dif_pos hn]
    · simp only [HJ.extend, dif_neg hn]
      exact (h2 n hn).symm

theorem extend_injective (T : Finset ℕ) : Function.Injective (HJ.extend T) := by
  intro f g h
  funext p
  have := congrFun h p.1
  simpa [HJ.extend, p.2] using this

theorem card_sysT (T : Finset ℕ) : ((HJ.sysT T).card : ℝ) = ∏ t ∈ T, (t : ℝ) := by
  unfold HJ.sysT
  rw [Finset.card_image_of_injective _ (extend_injective T), Fintype.card_piFinset]
  simp only [Finset.card_range]
  rw [Nat.cast_prod]
  exact Finset.prod_coe_sort T (fun t => (t : ℝ))

theorem sum_insert_sysT (T : Finset ℕ) (t : ℕ) (ht : t ∉ T) (F : (ℕ → ℕ) → ℝ) :
    ∑ a ∈ HJ.sysT (insert t T), F a =
      ∑ c ∈ Finset.range t, ∑ a ∈ HJ.sysT T, F (Function.update a t c) := by
  rw [← Finset.sum_product' (f := fun c a => F (Function.update a t c))]
  refine Finset.sum_nbij' (fun b => (b t, Function.update b t 0))
    (fun x => Function.update x.2 t x.1) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    rw [mem_sysT] at hb
    simp only [Finset.mem_product, Finset.mem_range, mem_sysT]
    refine ⟨hb.1 t (Finset.mem_insert_self t T), fun s hs => ?_, fun n hn => ?_⟩
    · have hst : s ≠ t := fun h => ht (h ▸ hs)
      rw [Function.update_of_ne hst]
      exact hb.1 s (Finset.mem_insert_of_mem hs)
    · by_cases hnt : n = t
      · subst hnt; simp
      · rw [Function.update_of_ne hnt]
        exact hb.2 n (by simp [hnt, hn])
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_range, mem_sysT] at hx
    rw [mem_sysT]
    refine ⟨fun s hs => ?_, fun n hn => ?_⟩
    · by_cases hst : s = t
      · subst hst; simpa using hx.1
      · rw [Function.update_of_ne hst]
        exact hx.2.1 s (by simpa [hst] using hs)
    · have hnt : n ≠ t := fun h => hn (h ▸ Finset.mem_insert_self _ _)
      rw [Function.update_of_ne hnt]
      exact hx.2.2 n (fun h => hn (Finset.mem_insert_of_mem h))
  · intro b _
    simp
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_range, mem_sysT] at hx
    have h0 : x.2 t = 0 := hx.2.2 t ht
    ext
    · simp
    · simp only [Function.update_idem]
      rw [← h0, Function.update_eq_self]
  · intro b _
    simp

theorem sum_union_sysT (T1 T2 : Finset ℕ) (hd : Disjoint T1 T2) (F : (ℕ → ℕ) → ℝ) :
    ∑ a ∈ HJ.sysT (T1 ∪ T2), F a =
      ∑ a1 ∈ HJ.sysT T1, ∑ a2 ∈ HJ.sysT T2, F (fun n => if n ∈ T1 then a1 n else a2 n) := by
  rw [← Finset.sum_product'
    (f := fun (a1 a2 : ℕ → ℕ) => F (fun n => if n ∈ T1 then a1 n else a2 n))]
  refine Finset.sum_nbij'
    (fun b => ((fun n => if n ∈ T1 then b n else 0), (fun n => if n ∈ T2 then b n else 0)))
    (fun x => fun n => if n ∈ T1 then x.1 n else x.2 n) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    rw [mem_sysT] at hb
    simp only [Finset.mem_product, mem_sysT]
    refine ⟨⟨fun s hs => ?_, fun n hn => ?_⟩, ⟨fun s hs => ?_, fun n hn => ?_⟩⟩
    · rw [if_pos hs]; exact hb.1 s (Finset.mem_union_left _ hs)
    · rw [if_neg hn]
    · rw [if_pos hs]; exact hb.1 s (Finset.mem_union_right _ hs)
    · rw [if_neg hn]
  · intro x hx
    simp only [Finset.mem_product, mem_sysT] at hx
    rw [mem_sysT]
    refine ⟨fun s hs => ?_, fun n hn => ?_⟩
    · by_cases h1 : s ∈ T1
      · simp only [if_pos h1]; exact hx.1.1 s h1
      · simp only [if_neg h1]
        have h2 : s ∈ T2 := by
          rcases Finset.mem_union.mp hs with h | h
          · exact absurd h h1
          · exact h
        exact hx.2.1 s h2
    · have h1 : n ∉ T1 := fun h => hn (Finset.mem_union_left _ h)
      have h2 : n ∉ T2 := fun h => hn (Finset.mem_union_right _ h)
      simp only [if_neg h1]
      exact hx.2.2 n h2
  · intro b hb
    rw [mem_sysT] at hb
    funext n
    by_cases h1 : n ∈ T1
    · simp [h1]
    · by_cases h2 : n ∈ T2
      · simp [h1, h2]
      · simp only [h1, h2, if_false]
        exact (hb.2 n (by simp [h1, h2])).symm
  · intro x hx
    simp only [Finset.mem_product, mem_sysT] at hx
    ext n
    · by_cases h1 : n ∈ T1
      · simp [h1]
      · simp only [h1, if_false]
        exact (hx.1.2 n h1).symm
    · by_cases h2 : n ∈ T2
      · have h1 : n ∉ T1 := Finset.disjoint_right.mp hd h2
        simp [h1, h2]
      · simp only [h2, if_false]
        exact (hx.2.2 n h2).symm
  · intro b hb
    rw [mem_sysT] at hb
    congr 1
    funext n
    by_cases h1 : n ∈ T1
    · simp [h1]
    · by_cases h2 : n ∈ T2
      · simp [h1, h2]
      · simp only [h1, h2, if_false]
        exact hb.2 n (by simp [h1, h2])

theorem proved : Claim :=
  ⟨card_sysT, fun T a ha => (mem_sysT T a).mp ha, sum_insert_sysT, sum_union_sysT⟩

end R0001

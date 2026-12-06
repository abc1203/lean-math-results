module

public import Dev.Stmts

@[expose] public section

namespace R0003

/-- bridge from nondecreasing quadruples to size-4 multisets -/
def Claim : Prop := E148.BridgeS

end R0003

namespace R0003

/-- the sorted quadruple of a multiset (junk if the card is not 4) -/
def toQ (S : Multiset ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match S.sort (· ≤ ·) with
  | [a, b, c, d] => (a, b, c, d)
  | _ => (0, 0, 0, 0)

lemma sort_four (S : Multiset ℕ) (h : Multiset.card S = 4) :
    ∃ a b c d : ℕ, S.sort (· ≤ ·) = [a, b, c, d] := by
  have hlen := Multiset.length_sort (s := S) (r := (· ≤ ·))
  rw [h] at hlen
  generalize S.sort (· ≤ ·) = l at hlen ⊢
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> simp at hlen
  exact ⟨a, b, c, d, rfl⟩

lemma toQ_eq (S : Multiset ℕ) (a b c d : ℕ) (hs : S.sort (· ≤ ·) = [a, b, c, d]) :
    toQ S = (a, b, c, d) := by
  unfold toQ
  rw [hs]

lemma eq_of_sort (S : Multiset ℕ) (a b c d : ℕ) (hs : S.sort (· ≤ ·) = [a, b, c, d]) :
    S = ((([a, b, c, d] : List ℕ)) : Multiset ℕ) := by
  rw [← hs, Multiset.sort_eq]

lemma toQ_mem (m n : ℕ) (hn : 0 < n) (S : Multiset ℕ)
    (hS : S ∈ E148.Sols 4 ((m : ℚ) / n) 0) : toQ S ∈ E148.Quad m n := by
  obtain ⟨hc, hpos, hsum⟩ := hS
  obtain ⟨a, b, c, d, hs⟩ := sort_four S hc
  have hp := Multiset.pairwise_sort S (· ≤ ·)
  rw [hs] at hp
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp,
    List.not_mem_nil, List.Pairwise.nil] at hp
  have hSe := eq_of_sort S a b c d hs
  rw [toQ_eq S a b c d hs]
  have ha : 0 < a := hpos a (by rw [hSe]; simp)
  have hb : 0 < b := hpos b (by rw [hSe]; simp)
  have hc' : 0 < c := hpos c (by rw [hSe]; simp)
  have hd : 0 < d := hpos d (by rw [hSe]; simp)
  rw [hSe] at hsum
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero] at hsum
  refine ⟨ha, hp.1.1, hp.2.1.1, hp.2.2.1.1, ?_⟩
  have ha' : (a : ℚ) ≠ 0 := by positivity
  have hb' : (b : ℚ) ≠ 0 := by positivity
  have hc'' : (c : ℚ) ≠ 0 := by positivity
  have hd' : (d : ℚ) ≠ 0 := by positivity
  have hn' : (n : ℚ) ≠ 0 := by positivity
  field_simp at hsum
  have : ((m * a * b * c * d : ℕ) : ℚ) =
      ((n * (b * c * d + a * c * d + a * b * d + a * b * c) : ℕ) : ℚ) := by
    push_cast
    linear_combination -hsum
  exact_mod_cast this

theorem proved : Claim := by
  intro m n hn B hQ 𝒮 h𝒮
  have hinj : Set.InjOn toQ (𝒮 : Set (Multiset ℕ)) := by
    intro S hS T hT hST
    obtain ⟨a, b, c, d, hs⟩ := sort_four S (h𝒮 S hS).1
    obtain ⟨a', b', c', d', ht⟩ := sort_four T (h𝒮 T hT).1
    rw [toQ_eq S a b c d hs, toQ_eq T a' b' c' d' ht] at hST
    simp only [Prod.mk.injEq] at hST
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hST
    rw [eq_of_sort S a b c d hs, eq_of_sort T a b c d ht]
  rw [← Finset.card_image_of_injOn hinj]
  apply hQ
  intro x hx
  rw [Finset.mem_image] at hx
  obtain ⟨S, hS, rfl⟩ := hx
  exact toQ_mem m n hn S (h𝒮 S hS)

end R0003

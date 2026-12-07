module

public import Erdos148.P.Bilinear
public import Erdos148.P.Sizes
public import Erdos148.P.Count
public import Erdos148.P.LemmaG
public import Erdos148.P.FiberB
public import Erdos148.P.FiberC
public import Erdos148.P.DivBound
public import Erdos148.P.FiberT
public import Erdos148.P.Major
public import Erdos148.P.Rec
public import Erdos148.P.Bridge
public import Erdos148.P.Curtiss
public import Erdos148.P.Prefix
public import Erdos148.P.Lift2
public import Erdos148.P.R82
public import Erdos148.P.Final2
public import Erdos148.P.R4Nat2
public import Erdos148.P.R4Real2
public import Erdos148.P.Sum2
public import Erdos148.P.R52
public import Erdos148.Got.R0001
public import Erdos148.Got.R0002
public import Erdos148.Got.R0003
public import Erdos148.Got.R0004
public import Erdos148.Got.R0005
public import Erdos148.Got.R0007

@[expose] public section

open Erdos148

/-!
The composed results. `Solution.lean` restates these under the names compared with
`Challenge.lean`.

Chain: a four-term bound with three keys (key D counts `x₄` in a residue class modulo `η·π`),
lifted to five terms (exponent 8/3 + δ in `n`, decay `m^(4/3)`), then to eight terms
(exponent 22), then Curtiss' bound for the prefix.
-/

open Filter

namespace E148Main

theorem hR8 : E148.R8S2 := by
  have hSz : E148.SizesS := PSz.proved
  have hBil : E148.BilinearS := PBil.proved
  have hFB : E148.FiberBS := PFB.proved PG.proved hSz
  have hFC : E148.FiberCS := PFC.proved hBil hSz
  have hFD : E148.FiberDS := R0004.proved hBil hSz R0001.proved.2
  have hCert : E148.CertS2 := R0003.proved hSz R0002.proved
  have hR4N : E148.R4NatS2 :=
    PR4N2.proved hFB hFC hFD R0001.proved.1 hSz hCert PCount.proved
  have hR4R : E148.R4RealS2 := PR4R2.proved hR4N PDiv.proved
  have hSum : E148.SumS2 := PSum2.proved R0007.proved PFT.proved
  have hR5 : E148.R5S2 := PR52.proved hR4R PBr.proved PRec.proved PDiv.proved hSum
  have hLift : E148.LiftS2 := PLift2.proved PRec.proved R0005.proved
  exact E148.R8_of2 hR5 hLift

theorem hR4R : E148.R4RealS2 := by
  have hSz : E148.SizesS := PSz.proved
  have hBil : E148.BilinearS := PBil.proved
  have hFB : E148.FiberBS := PFB.proved PG.proved hSz
  have hFC : E148.FiberCS := PFC.proved hBil hSz
  have hFD : E148.FiberDS := R0004.proved hBil hSz R0001.proved.2
  have hCert : E148.CertS2 := R0003.proved hSz R0002.proved
  have hR4N : E148.R4NatS2 :=
    PR4N2.proved hFB hFC hFD R0001.proved.1 hSz hCert PCount.proved
  exact PR4R2.proved hR4N PDiv.proved

theorem hPre : E148.PrefixS := PPre.proved (PCur.proved PMaj.proved) PRec.proved

theorem target : Target := PFin2.proved hR8 hPre

theorem explicit :
    ∀ᶠ k : ℕ in atTop, Real.log (f k) ≤ 23.3 * Real.log 43 / 2048 * 2 ^ k :=
  PFin2.explicit hR8 hPre

theorem finite_eventually :
    ∀ᶠ k : ℕ in atTop,
      {s : Multiset ℕ | Multiset.card s = k ∧ 0 ∉ s ∧
        (s.map fun n : ℕ => (1 : ℚ) / n).sum = 1}.Finite := by
  filter_upwards [PFin2.finite_eventually hR8 hPre] with k hk
  rw [PFin2.sols_eq]; exact hk

/-- the rational equation implies the polynomial identity defining `Quad`. -/
lemma mem_quad {m n : ℕ} (hn : 0 < n) (x : ℕ × ℕ × ℕ × ℕ)
    (hx : 0 < x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
      (1 : ℚ) / x.1 + 1 / x.2.1 + 1 / x.2.2.1 + 1 / x.2.2.2 = (m : ℚ) / n) :
    x ∈ E148.Quad m n := by
  obtain ⟨a, b, c, d⟩ := x
  obtain ⟨ha, hab, hbc, hcd, h⟩ := hx
  simp only at ha hab hbc hcd h
  refine ⟨ha, hab, hbc, hcd, ?_⟩
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  have ha' : (a : ℚ) ≠ 0 := by positivity
  have hb' : (b : ℚ) ≠ 0 := by positivity
  have hc' : (c : ℚ) ≠ 0 := by positivity
  have hd' : (d : ℚ) ≠ 0 := by positivity
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have key : (m : ℚ) * a * b * c * d = n * (b * c * d + a * c * d + a * b * d + a * b * c) := by
    field_simp at h
    linear_combination -h
  exact_mod_cast key

theorem four_term :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, 0 < m → 0 < n →
      let S : Set (ℕ × ℕ × ℕ × ℕ) :=
        {x | 0 < x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
          (1 : ℚ) / x.1 + 1 / x.2.1 + 1 / x.2.2.1 + 1 / x.2.2.2 = (m : ℚ) / n}
      S.Finite ∧
        (S.ncard : ℝ) ≤ K * (n : ℝ) ^ ε *
          ((n : ℝ) ^ (4 / 3 : ℝ) /
            ((m : ℝ) ^ (2 / 3 : ℝ) * ((m - n % m : ℕ) : ℝ) ^ (1 / 3 : ℝ)) + 1) := by
  intro ε hε
  obtain ⟨K, hK, hQ⟩ := hR4R ε hε
  refine ⟨K, hK, fun m n hm hn => ?_⟩
  intro S
  set B : ℝ := K * (n : ℝ) ^ ε *
    ((n : ℝ) ^ (4 / 3 : ℝ) / ((m : ℝ) ^ (2 / 3 : ℝ) * ((m - n % m : ℕ) : ℝ) ^ (1 / 3 : ℝ)) + 1)
    with hBdef
  have hsub : ∀ x ∈ S, x ∈ E148.Quad m n := fun x hx => mem_quad hn x hx
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨T, hT, hTc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈B⌉₊ + 1)
    have h1 := hQ m n hm hn T (fun x hx => hsub x (hT hx))
    rw [hTc] at h1
    push_cast at h1
    linarith [Nat.le_ceil B]
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact hQ m n hm hn _ (fun x hx => hsub x (by simpa using hx))

end E148Main

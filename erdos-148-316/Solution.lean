import Statement
import Dev.P.Bilinear
import Dev.P.Sizes
import Dev.P.Count
import Dev.P.LemmaG
import Dev.P.FiberB
import Dev.P.FiberC
import Dev.P.DivBound
import Dev.P.FiberT
import Dev.P.Major
import Dev.P.Rec
import Dev.P.Bridge
import Dev.P.Curtiss
import Dev.P.Prefix
import Dev.P.Lift2
import Dev.P.R82
import Dev.P.Final2
import Dev.P.R4Nat2
import Dev.P.R4Real2
import Dev.P.Sum2
import Dev.P.R52
import Dev.Got.R0001
import Dev.Got.R0002
import Dev.Got.R0003
import Dev.Got.R0004
import Dev.Got.R0005
import Dev.Got.R0007

/-!
`Target`: log f(k) ≤ c·2^k eventually, with c < (3/16)·log c₀.

Chain: a new four-term bound R_4(m/n) ≪ n^ε (n^{4/3}/(m^{2/3} u*^{1/3}) + 1), u* = m − (n mod m)
(three keys B, C, D; key D counts x4 in a residue class modulo η·π), lifted to
R_5(m/n) ≪ n^{8/3+δ}/m^{4/3}, then to R_8(m/n) ≪ n^{22}, then Curtiss' bound for the prefix.
-/

theorem solved : Target := by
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
  have hR8 : E148.R8S2 := E148.R8_of2 hR5 hLift
  have hPre : E148.PrefixS := PPre.proved (PCur.proved PMaj.proved) PRec.proved
  exact PFin2.proved hR8 hPre

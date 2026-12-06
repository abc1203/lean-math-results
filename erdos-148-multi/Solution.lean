module

public import Statement
public import Dev.Stmts
public import Dev.P.BdLemmas
public import Dev.P.DivBound
public import Dev.P.Bilinear
public import Dev.P.LemmaG
public import Dev.P.Sizes
public import Dev.P.FiberA
public import Dev.P.FiberB
public import Dev.P.FiberC
public import Dev.P.Cert
public import Dev.P.Count
public import Dev.P.R4Nat
public import Dev.P.R4Real
public import Dev.P.Zeta
public import Dev.P.FiberT
public import Dev.P.Sum
public import Dev.P.R5
public import Dev.P.Lift
public import Dev.P.R8
public import Dev.P.Major
public import Dev.P.Final
public import Dev.Got.R0001
public import Dev.Got.R0002
public import Dev.Got.R0003
public import Dev.Got.R0004

@[expose] public section

/-! Erdős 148, multiset version: log f(k) ≤ c · 2^k eventually, with c < log(u 3) / 80. -/

theorem solved : Target := by
  have hDiv : E148.DivBoundS := PDiv.proved
  have hBil : E148.BilinearS := PBil.proved
  have hG : E148.LemmaGS := PG.proved
  have hSizes : E148.SizesS := PSz.proved
  have hFA : E148.FiberAS := PFA.proved hG hSizes
  have hFB : E148.FiberBS := PFB.proved hG hSizes
  have hFC : E148.FiberCS := PFC.proved hBil hSizes
  have hCert : E148.CertS := PCert.proved hSizes
  have hCount : E148.CountS := PCount.proved
  have hR4N : E148.R4NatS := PR4N.proved hFA hFB hFC hCert hCount
  have hR4R : E148.R4RealS := PR4R.proved hR4N hDiv
  have hBr : E148.BridgeS := R0003.proved
  have hRec : E148.RecS := R0001.proved
  have hZeta : E148.ZetaS := PZeta.proved
  have hFT : E148.FiberTS := PFT.proved
  have hSum : E148.SumS := PSum.proved hZeta hFT
  have hR5 : E148.R5S := PR5.proved hR4R hBr hRec hDiv hSum
  have hLift : E148.LiftS := PLift.proved hRec hZeta
  have hR8 : E148.R8S := E148.R8_of hR5 hLift
  have hMaj : E148.MajorS := PMaj.proved
  have hCur : E148.CurtissS := R0002.proved hMaj
  have hPre : E148.PrefixS := R0004.proved hCur hRec
  exact PFin.proved hR8 hPre

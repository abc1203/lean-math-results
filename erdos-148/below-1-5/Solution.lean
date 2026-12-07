module

public import Statement
public import Dev.Stmts
public import Dev.Stmts2
public import Dev.R8
public import Dev.Got.R0001
public import Dev.Got.R0002
public import Dev.Got.R0003
public import Dev.Got.R0004
public import Dev.Got.R0005
public import Dev.Got.R0006
public import Dev.Got.R0007
public import Dev.Got.R0008
public import Dev.Got.R0009
public import Dev.Got.R0010
public import Dev.Got.R0011
public import Dev.Got.R0012
public import Dev.Got.R0013
public import Dev.Got.R0014
public import Dev.Got.R0015
public import Dev.Got.R0016
public import Dev.Got.R0017
public import Dev.Got.R0018
public import Dev.Got.R0019
public import Dev.Got.R0020
public import Dev.Got.R0021
public import Dev.Got.R0022

@[expose] public section

/-!
Erdős problem 148, upper bound: `log F(k) ≤ c 2^k` eventually, with `c < (1/5) log c₀`-type
constant (`c < log (u 3) / 80`).  The proof gives the fraction `3/16 + o(1)` in place of `1/5`:

* four-term bound `R₄(m/n) ≪ n^ε ((n/m)^{3/2} + n^{3/2}/(m u*)^{3/4} + 1)` from three
  "determining" parametrisations and a product certificate (`R4NatS`, `R4RealS`);
* lift to five terms `R₅(m/n) ≪ n^{3+δ}/m^{3/2}` (`R5S`), then generic lifts to eight terms;
* prefix counting with Curtiss' theorem (`PrefixS`).
-/

open E148

theorem solved : Target := by
  have hDiv : DivBoundS := R0001.proved
  have hBil : BilinearS := R0002.proved
  have hG : LemmaGS := R0003.proved
  have hSizes : SizesS := R0004.proved
  have hFA : FiberAS := R0005.proved hG hSizes
  have hFB : FiberBS := R0006.proved hG hSizes
  have hFC : FiberCS := R0007.proved hBil hSizes
  have hCert : CertS := R0008.proved hSizes
  have hCount : CountS := R0009.proved
  have hR4N : R4NatS := R0010.proved hFA hFB hFC hCert hCount
  have hR4R : R4RealS := R0011.proved hR4N hDiv
  have hBr : BridgeS := R0012.proved
  have hRec : RecS := R0013.proved
  have hZeta : ZetaS := R0014.proved
  have hFT : FiberTS := R0015.proved
  have hSum : SumS := R0016.proved hZeta hFT
  have hR5 : R5S := R0017.proved hR4R hBr hRec hDiv hSum
  have hLift : LiftS := R0018.proved hRec hZeta
  have hR8 : R8S := R8_of hR5 hLift
  have hMaj : MajorS := R0019.proved
  have hCur : CurtissS := R0020.proved hMaj
  have hPre : PrefixS := R0021.proved hCur hRec
  exact R0022.proved hR8 hPre

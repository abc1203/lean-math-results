module

public import Erdos148.Statement
public import Erdos148.P.Bilinear
public import Erdos148.P.Bridge
public import Erdos148.P.Count
public import Erdos148.P.Curtiss
public import Erdos148.P.FiberB
public import Erdos148.P.FiberC
public import Erdos148.P.FiberT
public import Erdos148.P.LemmaG
public import Erdos148.P.Major
public import Erdos148.P.Prefix
public import Erdos148.P.Rec
public import Erdos148.P.Sizes
public import Erdos148.Got.R0001
public import Erdos148.Got.R0002
public import Erdos148.Got.R0003
public import Erdos148.Got.R0004
public import Erdos148.Got.R0005
public import Erdos148.Got.R0007
public import Erdos148.P.Lift2
public import Erdos148.P.R4Nat2
public import Erdos148.P.R52
public import Erdos148.P.R4Real2
public import Erdos148.P.Sum2
public import Erdos148.P.Final2

@[expose] public section

open Erdos148

/-! Chain the library results of the prior session (family Erdos148316R1). -/

namespace SixthChain
open Erdos148

/-- The session's `u` and `f` were its own copies of the library's; here they are the same definitions. -/
theorem u_eq (n : ℕ) : u n = Erdos148.u n := rfl

theorem f_eq (k : ℕ) : f k = Erdos148.f k := rfl


theorem rec : E148.RecS := PRec.proved

theorem lift : E148.LiftS2 := PLift2.proved PRec.proved R0005.proved

theorem prefix' : E148.PrefixS := PPre.proved (PCur.proved PMaj.proved) PRec.proved

theorem sizes : E148.SizesS := PSz.proved

theorem r4nat : E148.R4NatS2 :=
  PR4N2.proved (PFB.proved PG.proved PSz.proved) (PFC.proved PBil.proved PSz.proved)
    (R0004.proved PBil.proved PSz.proved R0001.proved.2) R0001.proved.1 PSz.proved
    (R0003.proved PSz.proved R0002.proved) PCount.proved

theorem sum2 : E148.SumS2 := PSum2.proved R0007.proved PFT.proved

theorem r5_of_div (hD : E148.DivBoundS) : E148.R5S2 :=
  PR52.proved (PR4R2.proved r4nat hD) PBr.proved PRec.proved hD sum2

end SixthChain

module

public import HybridJacobsthal.R0009
public import HybridJacobsthal.Mertens

@[expose] public section

theorem R0009.proved : R0009.Claim :=
  ⟨HJ.mertens_V_lower, HJ.mertens_sum_upper, fun θ h0 h1 η hη => HJ.mertens_tail θ h0 h1 η hη⟩

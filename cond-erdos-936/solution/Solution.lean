module

public import Erdos936.Statement
import Erdos936.Basic

@[expose] public section

/-!
# Proofs of the statements in `Challenge.lean`

The definitions (`AbcInequalityRationals.Statement` and its parts, `Erdos936.Powerful`,
`Erdos936.EventuallyNotPowerful`, `Erdos936.Target`) come from `Erdos936.Statement`, which repeats
them verbatim; Comparator checks that they and the theorem statements below agree with the Challenge.
The proofs are in `Erdos936.Basic`.
-/

open Filter Nat

namespace Erdos936

/-- **Main theorem.** Alpöge's abc inequality implies all four variants of Erdős Problem 936. -/
theorem abc_implies_all_four : Target :=
  Dev.main

/-- Assuming Alpöge's abc inequality, `2^n + 1` is powerful for only finitely many `n`. -/
theorem two_pow_add_one_of_abc (h : AbcInequalityRationals.Statement) :
    EventuallyNotPowerful (2 ^ · + 1) :=
  (Dev.main h).1

/-- Assuming Alpöge's abc inequality, `2^n - 1` is powerful for only finitely many `n`. -/
theorem two_pow_sub_one_of_abc (h : AbcInequalityRationals.Statement) :
    EventuallyNotPowerful (2 ^ · - 1) :=
  (Dev.main h).2.1

/-- Assuming Alpöge's abc inequality, `n! + 1` is powerful for only finitely many `n`. -/
theorem factorial_add_one_of_abc (h : AbcInequalityRationals.Statement) :
    EventuallyNotPowerful (fun n => Nat.factorial n + 1) :=
  (Dev.main h).2.2.1

/-- Assuming Alpöge's abc inequality, `n! - 1` is powerful for only finitely many `n`. -/
theorem factorial_sub_one_of_abc (h : AbcInequalityRationals.Statement) :
    EventuallyNotPowerful (fun n => Nat.factorial n - 1) :=
  (Dev.main h).2.2.2

end Erdos936

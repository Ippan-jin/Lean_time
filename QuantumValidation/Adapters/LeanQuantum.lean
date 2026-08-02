import Quantum.QuantumEntropy.SandwichedRenyiNonNeg

set_option autoImplicit false

namespace QuantumValidation.LeanQuantumAdapter

open QuantumState QuantumChannel SandwichedRenyiRelativeEntropy

universe u

/--
Recheck the public data-processing theorem at its full non-negative-operator
boundary.  The codomain is `EReal`, not a complex pseudo entropy.
-/
theorem sandwichedRenyi_dataProcessing
    {HilbertOut HilbertIn : Type u}
    [Qudit HilbertIn] [Nontrivial HilbertIn]
    [Qudit HilbertOut] [Nontrivial HilbertOut]
    (channel : CPTP HilbertIn HilbertOut) {alpha : ℝ}
    (halpha_ge : (1 : ℝ) / 2 ≤ alpha) (halpha_ne_one : alpha ≠ 1)
    {rho sigma : L HilbertIn} (hrho : 0 ≤ rho) (hsigma : 0 ≤ sigma) :
    sandwichedRenyiDivNN alpha (channel.toFun rho) (channel.toFun sigma) ≤
      sandwichedRenyiDivNN alpha rho sigma :=
  sandwichedRenyiDivNN_monotone channel halpha_ge halpha_ne_one hrho hsigma

#print axioms SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN_monotone
#print axioms SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv_unitary_conj

end QuantumValidation.LeanQuantumAdapter

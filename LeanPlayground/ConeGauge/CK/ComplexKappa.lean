/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.CK.Kappa
import LeanPlayground.ConeGauge.Cone.ComplexVelocity

/-!
# Complex effective Cayley-Klein parameter candidates

This file records a scalar complex candidate `κ₂ = -1 / v_eff^2` for a complex
effective velocity.  Unlike the real negative parameters in `Kappa.lean`, this
complex-valued candidate is not fed into the finite normalized CK
classification.
-/

namespace LeanPlayground
namespace ConeGauge

/--
Scalar complex effective signature parameter candidate.

This is a bookkeeping definition for `v_eff = v_R + i v_I`; it does not assign
a normalized CK sign.
-/
noncomputable def complexKappaTwoScalar (v : ComplexVelocity) : ℂ :=
  -1 / v.value ^ 2

/--
When the scalar complex velocity has zero imaginary part, the complex candidate
reduces to the real formula embedded in `ℂ`.
-/
theorem complexKappaTwoScalar_mkParts_real (re : ℝ) :
    complexKappaTwoScalar (ComplexVelocity.mkParts re 0) =
      ((-1 / re ^ 2 : ℝ) : ℂ) := by
  rw [complexKappaTwoScalar, ComplexVelocity.mkParts]
  change -1 / (re : ℂ) ^ 2 = ((-1 / re ^ 2 : ℝ) : ℂ)
  rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_pow]

/--
The real negative CK signature parameter is still the one used for normalized
relativistic classification.
-/
theorem complexKappa_does_not_change_relativistic_row (k1 : CK.CKSign) :
    CK.metricKind (CKBridge.relativisticParams k1) = CK.MetricKind.lorentzian :=
  rfl

end ConeGauge
end LeanPlayground

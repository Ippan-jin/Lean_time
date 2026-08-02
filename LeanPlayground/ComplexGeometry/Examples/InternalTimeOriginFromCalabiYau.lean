/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ComplexGeometry.ConeGaugeBridge
import LeanPlayground.ComplexGeometry.Examples.FlatEllipticCurveLike
import LeanPlayground.ConeGauge.Entropy.Constructors

/-!
# The internal-time origin is preserved by Calabi-Yau background data

These examples make the bridge guardrail concrete: if pseudo entropy is real,
adding complex, Kähler, Calabi-Yau, Ricci-flat, or elliptic-curve-like
background data leaves the internal-time reading at its origin.  This is not a
claim that an internal-time coordinate is absent.
-/

namespace LeanPlayground
namespace ComplexGeometry
namespace Examples

open ConeGauge

/-- A real pseudo-entropy transition used to test the geometry guardrails. -/
def realPseudoEntropyTransition : TransitionState :=
  TransitionState.realPseudoEntropy False 0

example : IsRealPseudoEntropy realPseudoEntropyTransition :=
  TransitionState.realPseudoEntropy_isReal False 0

example : AtInternalTimeOrigin realPseudoEntropyTransition :=
  calabiYau_atInternalTimeOrigin_of_realPseudoEntropy flatCalabiYau
    (TransitionState.realPseudoEntropy_isReal False 0)

example : AtInternalTimeOrigin realPseudoEntropyTransition :=
  integrable_atInternalTimeOrigin_of_realPseudoEntropy flatIntegrableComplex
    (TransitionState.realPseudoEntropy_isReal False 0)

example : AtInternalTimeOrigin realPseudoEntropyTransition :=
  kahler_atInternalTimeOrigin_of_realPseudoEntropy flatKahler
    (TransitionState.realPseudoEntropy_isReal False 0)

example : AtInternalTimeOrigin realPseudoEntropyTransition :=
  ricciFlatKahler_atInternalTimeOrigin_of_realPseudoEntropy flatRicciFlatMetric
    (TransitionState.realPseudoEntropy_isReal False 0)

example : AtInternalTimeOrigin realPseudoEntropyTransition :=
  ellipticCurveLike_atInternalTimeOrigin_of_realPseudoEntropy
    flatEllipticCurveLike
    (TransitionState.realPseudoEntropy_isReal False 0)

example :
    HasNonzeroInternalTimeReading realPseudoEntropyTransition ↔
      realPseudoEntropyTransition.pseudoEntropy.im ≠ 0 :=
  hasNonzeroInternalTimeReading_iff_pseudoEntropy_im_ne_zero
    realPseudoEntropyTransition

end Examples
end ComplexGeometry
end LeanPlayground

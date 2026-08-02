/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ComplexGeometry.Basic
import LeanPlayground.ConeGauge.Entropy.Reality

/-!
# Bridge guardrails between complex geometry and ConeGauge transitions

The geometric structures in `ComplexGeometry.Basic` provide background
geometry only.  They do not imply a nonzero internal-time reading.  This file
records that separation explicitly.
-/

namespace LeanPlayground
namespace ComplexGeometry

open ConeGauge

/--
A future assumption shape for models where geometry contributes to a nonzero
internal-time reading.

The Level 0 bridge does not provide any theorem from this proposition to
`HasNonzeroInternalTimeReading`; such a theorem would require an explicit
later contribution package.
-/
def MayGeometricallyContributeToNonzeroInternalTimeReading
    (_X : GeometricSpace) (_τ : TransitionState) : Prop :=
  True

/-- Complex integrability alone does not override real pseudo entropy. -/
theorem integrable_atInternalTimeOrigin_of_realPseudoEntropy {X : GeometricSpace}
    (_I : IntegrableComplexStructure X) {τ : TransitionState}
    (hreal : IsRealPseudoEntropy τ) : AtInternalTimeOrigin τ :=
  isRealPseudoEntropy_atInternalTimeOrigin hreal

/-- The Kähler condition alone does not override real pseudo entropy. -/
theorem kahler_atInternalTimeOrigin_of_realPseudoEntropy {X : GeometricSpace}
    (_K : KahlerStructure X) {τ : TransitionState}
    (hreal : IsRealPseudoEntropy τ) : AtInternalTimeOrigin τ :=
  isRealPseudoEntropy_atInternalTimeOrigin hreal

/-- The Calabi-Yau condition alone does not override real pseudo entropy. -/
theorem calabiYau_atInternalTimeOrigin_of_realPseudoEntropy {X : GeometricSpace}
    (_CY : CalabiYauCondition X) {τ : TransitionState}
    (hreal : IsRealPseudoEntropy τ) : AtInternalTimeOrigin τ :=
  isRealPseudoEntropy_atInternalTimeOrigin hreal

/-- A Ricci-flat Kähler metric alone does not override real pseudo entropy. -/
theorem ricciFlatKahler_atInternalTimeOrigin_of_realPseudoEntropy
    {X : GeometricSpace}
    (_g : RicciFlatKahlerMetric X) {τ : TransitionState}
    (hreal : IsRealPseudoEntropy τ) : AtInternalTimeOrigin τ :=
  isRealPseudoEntropy_atInternalTimeOrigin hreal

/-- An elliptic-curve-like background alone does not override real pseudo entropy. -/
theorem ellipticCurveLike_atInternalTimeOrigin_of_realPseudoEntropy
    {X : GeometricSpace}
    (_E : EllipticCurveLike X) {τ : TransitionState}
    (hreal : IsRealPseudoEntropy τ) : AtInternalTimeOrigin τ :=
  isRealPseudoEntropy_atInternalTimeOrigin hreal

/-- The bridge reuses the existing ConeGauge nonzero-reading criterion. -/
theorem hasNonzeroInternalTimeReading_iff_pseudoEntropy_im_ne_zero
    (τ : TransitionState) :
    HasNonzeroInternalTimeReading τ ↔ τ.pseudoEntropy.im ≠ 0 :=
  ConeGauge.hasNonzeroInternalTimeReading_iff_pseudoEntropy_im_ne_zero τ

@[deprecated MayGeometricallyContributeToNonzeroInternalTimeReading
    (since := "2026-07-22")]
abbrev MayGeometricallyContributeToInternalTime :=
  MayGeometricallyContributeToNonzeroInternalTimeReading

@[deprecated integrable_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem integrable_noInternalTime_of_realPseudoEntropy {X : GeometricSpace}
    (I : IntegrableComplexStructure X) {τ : TransitionState}
    (hreal : IsRealPseudoEntropy τ) : AtInternalTimeOrigin τ :=
  integrable_atInternalTimeOrigin_of_realPseudoEntropy I hreal

@[deprecated kahler_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem kahler_noInternalTime_of_realPseudoEntropy {X : GeometricSpace}
    (K : KahlerStructure X) {τ : TransitionState}
    (hreal : IsRealPseudoEntropy τ) : AtInternalTimeOrigin τ :=
  kahler_atInternalTimeOrigin_of_realPseudoEntropy K hreal

@[deprecated calabiYau_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem calabiYau_noInternalTime_of_realPseudoEntropy {X : GeometricSpace}
    (CY : CalabiYauCondition X) {τ : TransitionState}
    (hreal : IsRealPseudoEntropy τ) : AtInternalTimeOrigin τ :=
  calabiYau_atInternalTimeOrigin_of_realPseudoEntropy CY hreal

@[deprecated ricciFlatKahler_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem ricciFlatKahler_noInternalTime_of_realPseudoEntropy {X : GeometricSpace}
    (g : RicciFlatKahlerMetric X) {τ : TransitionState}
    (hreal : IsRealPseudoEntropy τ) : AtInternalTimeOrigin τ :=
  ricciFlatKahler_atInternalTimeOrigin_of_realPseudoEntropy g hreal

@[deprecated ellipticCurveLike_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem ellipticCurveLike_noInternalTime_of_realPseudoEntropy
    {X : GeometricSpace}
    (E : EllipticCurveLike X) {τ : TransitionState}
    (hreal : IsRealPseudoEntropy τ) : AtInternalTimeOrigin τ :=
  ellipticCurveLike_atInternalTimeOrigin_of_realPseudoEntropy E hreal

@[deprecated hasNonzeroInternalTimeReading_iff_pseudoEntropy_im_ne_zero
    (since := "2026-07-22")]
theorem hasInternalTime_iff_pseudoEntropy_im_ne_zero
    (τ : TransitionState) :
    HasNonzeroInternalTimeReading τ ↔ τ.pseudoEntropy.im ≠ 0 :=
  hasNonzeroInternalTimeReading_iff_pseudoEntropy_im_ne_zero τ

end ComplexGeometry
end LeanPlayground

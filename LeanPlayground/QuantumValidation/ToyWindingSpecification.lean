/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.QuantumValidation.ToyWindingSpectrum
import LeanPlayground.QuantumValidation.ToySpectrumMonodromy

/-!
# Public specifications for the complex winding toy model

These theorem bundles expose the matrix spectrum, exact entropy formula,
atlas compensation, integer-time dynamics, and continuous common-log
monodromy without identifying winding alone with monotone dynamics.
-/

namespace LeanPlayground
namespace QuantumValidation
namespace ToyWindingSpecification

noncomputable section

open ConeGauge
open ToyWindingSpectrum
open EnclosingOrbitRadius

/-- The diagonal operator is trace one and its two displayed values exhaust
all eigenvalues. -/
theorem specification_matrixSpectrum
    (point : ComplexToyPoint) (z : ℂ) :
    (complexToyOperator point).trace = 1 ∧
      ((SpectrumWitness2.matrixEnd (complexToyOperator point)).HasEigenvalue z ↔
        z = point.first ∨ z = point.second) :=
  ⟨complexToyOperator_trace point,
    complexToyOperator_hasEigenvalue_iff point z⟩

/-- The right-half-plane hypotheses are exactly enough for both logarithms. -/
theorem specification_rightHalfPlaneDomain
    (point : RightHalfPlaneToyPoint) :
    point.toComplexToyPoint.spectrum.InDomain LogBranch.rightHalfPlane :=
  point.spectrum_inDomain

/-- Integer history gives the exact complex closed form. -/
theorem specification_complexClosedForm
    (point : ComplexToyPoint) (w : ℤ) :
    windingPseudoEntropy point w =
      complexBinaryEntropy point + (w : ℂ) * LogBranch.twoPiI :=
  windingPseudoEntropy_eq point w

/-- On the real subfamily the fixed part is binary Shannon entropy and the
imaginary part is exactly one full turn per unit winding. -/
theorem specification_realClosedForm
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (w : ℤ) :
    windingPseudoEntropy ⟨p, 0⟩ w =
        (binaryEntropy p : ℂ) + (w : ℂ) * LogBranch.twoPiI ∧
      (windingPseudoEntropy ⟨p, 0⟩ w).re = binaryEntropy p ∧
      (windingPseudoEntropy ⟨p, 0⟩ w).im =
        phaseFullTurn * (w : ℝ) :=
  ⟨windingPseudoEntropy_real_eq hp hp1 w,
    windingPseudoEntropy_real_re hp hp1 w,
    windingPseudoEntropy_real_im hp hp1 w⟩

/-- Simultaneous reversal of `b` and winding conjugates entropy, making its
real part even and imaginary part odd. -/
theorem specification_reversalParity
    (point : RightHalfPlaneToyPoint) (w : ℤ) :
    windingPseudoEntropy point.toComplexToyPoint.reverse (-w) =
        star (windingPseudoEntropy point.toComplexToyPoint w) ∧
      (windingPseudoEntropy point.toComplexToyPoint.reverse (-w)).re =
        (windingPseudoEntropy point.toComplexToyPoint w).re ∧
      (windingPseudoEntropy point.toComplexToyPoint.reverse (-w)).im =
        -(windingPseudoEntropy point.toComplexToyPoint w).im :=
  ⟨windingPseudoEntropy_reverse point w,
    windingPseudoEntropy_reverse_re point w,
    windingPseudoEntropy_reverse_im point w⟩

/-- The nonzero patch transition changes local coordinates but leaves the
selected branch, phase-cover point, unwrapped time, and entropy unchanged. -/
theorem specification_patchCompensation
    (point : RightHalfPlaneToyPoint) :
    toyPhaseAtlas.transition false true point = -1 ∧
      (truePatchState point).winding = 1 ∧
      (∀ z : ℂ,
        (toyPhaseAtlasRealization.selectedBranch
            (truePatchState point)).value z =
          (toyPhaseAtlasRealization.selectedBranch
            (falsePatchState point)).value z) ∧
      (truePatchState point).toPhaseCover =
        (falsePatchState point).toPhaseCover ∧
      (truePatchState point).unwrappedTime =
        (falsePatchState point).unwrappedTime ∧
      toyPhaseAtlasRealization.pseudoEntropy (truePatchState point) =
        toyPhaseAtlasRealization.pseudoEntropy (falsePatchState point) :=
  ⟨toyPhaseAtlas_transition_false_true point,
    truePatchState_winding point,
    truePatchState_selectedBranch_value point,
    truePatchState_phaseCover point,
    truePatchState_unwrappedTime point,
    truePatchState_pseudoEntropy point⟩

/-- Unit physical duration per full turn. -/
def unitTimeScale : ToyTimeScale where
  turnTime := 1
  turnTime_pos := by norm_num

/-- A concrete real-spectrum history with one positive sheet per integer tick. -/
def unitStepDynamics : DiscreteToyDynamics where
  base :=
    { a := 1 / 3
      b := 0
      a_pos := by norm_num
      a_lt_one := by norm_num }
  initialWinding := 0
  windingStep := 1
  scale := unitTimeScale

/-- The base spectrum is periodic while both dimensionless and physical
lifted time progress strictly. -/
theorem specification_unitStepDynamics (n : ℤ) :
    unitStepDynamics.unwrappedTime (n + 1) =
        unitStepDynamics.unwrappedTime n + phaseFullTurn ∧
      unitStepDynamics.physicalTime (n + 1) =
        unitStepDynamics.physicalTime n + 1 ∧
      StrictMono unitStepDynamics.unwrappedTime ∧
      StrictMono unitStepDynamics.physicalTime ∧
      unitStepDynamics.periodicPhaseLift.coverState (n + 1) ≠
        unitStepDynamics.periodicPhaseLift.coverState n := by
  refine ⟨?_, ?_,
    unitStepDynamics.unwrappedTime_strictMono (by
      norm_num [unitStepDynamics]),
    unitStepDynamics.physicalTime_strictMono (by
      norm_num [unitStepDynamics]),
    unitStepDynamics.periodicPhaseLift_not_closed n (by
      norm_num [unitStepDynamics])⟩
  · simp [unitStepDynamics]
  · simp [unitStepDynamics, unitTimeScale]

/-- The explicit positively oriented eigenvalue orbit has common logarithm
shift `+1`, entropy winding `-1`, and the reversed orbit has winding `+1`. -/
theorem specification_radiusOneMonodromy :
    unitRadiusMonodromy.commonShift = 1 ∧
      unitRadiusMonodromy.entropyWinding = -1 ∧
      unitRadiusMonodromy.liftedPseudoEntropyPath 1 =
        unitRadiusMonodromy.liftedPseudoEntropyPath 0 -
          LogBranch.twoPiI ∧
      identityWrappedPhase.loopWinding
          (.mk unitRadiusMonodromy.entropyPhaseLoop)
          unitRadiusMonodromy.entropyPhaseStart rfl = -1 ∧
      unitRadiusMonodromy.reverse.entropyWinding = 1 ∧
      CommonBranchMonodromy.physicalEntropyTime
          unitTimeScale unitRadiusMonodromy 1 =
        CommonBranchMonodromy.physicalEntropyTime
            unitTimeScale unitRadiusMonodromy 0 - 1 ∧
      CommonBranchMonodromy.physicalEntropyTime
          unitTimeScale unitRadiusMonodromy.reverse 1 =
        CommonBranchMonodromy.physicalEntropyTime
            unitTimeScale unitRadiusMonodromy.reverse 0 + 1 :=
  ⟨unitRadiusMonodromy_commonShift,
    unitRadiusMonodromy_entropyWinding,
    unitRadiusMonodromy_entropy_endpoint,
    unitRadiusMonodromy_phase_winding,
    by rfl,
    by simpa [unitTimeScale] using
      unitRadiusMonodromy_physicalTime_endpoint unitTimeScale,
    by simpa [unitTimeScale] using
      unitRadiusMonodromy_reverse_physicalTime_endpoint unitTimeScale⟩

/-- Each explicit eigenvalue logarithm independently gains `+2πi`; their
common endpoint shift is the concrete replacement for an unproved global
logarithm on the closed orbit. -/
theorem specification_radiusOneEigenvalueLogShifts :
    unitRadius.firstLogLift 1 =
        unitRadius.firstLogLift 0 + (1 : ℂ) * LogBranch.twoPiI ∧
      unitRadius.secondLogLift 1 =
        unitRadius.secondLogLift 0 + (1 : ℂ) * LogBranch.twoPiI :=
  ⟨unitRadius.firstLogLift_endpoint, unitRadius.secondLogLift_endpoint⟩

#print axioms specification_matrixSpectrum
#print axioms specification_complexClosedForm
#print axioms specification_realClosedForm
#print axioms specification_reversalParity
#print axioms specification_patchCompensation
#print axioms specification_unitStepDynamics
#print axioms specification_radiusOneMonodromy
#print axioms specification_radiusOneEigenvalueLogShifts

end


end ToyWindingSpecification
end QuantumValidation
end LeanPlayground

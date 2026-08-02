/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.QuantumValidation.ToyWindingSpectrum
import LeanPlayground.ConeGauge.Entropy.PhaseCover
import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic

/-!
# Common logarithm monodromy for a two-value toy spectrum

The logarithms are stored as continuous lifts along a cut-open unit-interval
path.  At the glued endpoint both logarithms acquire the same integral
multiple of `2πi`.  Trace one then forces the pseudo entropy to acquire the
opposite common shift.
-/

namespace LeanPlayground
namespace QuantumValidation

noncomputable section

open ConeGauge
open Set
open unitInterval

/-- A closed trace-one two-value spectral path with continuous logarithm
lifts and a common endpoint branch shift. -/
structure CommonBranchMonodromy where
  first : C(I, ℂ)
  second : C(I, ℂ)
  logFirst : C(I, ℂ)
  logSecond : C(I, ℂ)
  trace_one : ∀ s, first s + second s = 1
  exp_logFirst : ∀ s, Complex.exp (logFirst s) = first s
  exp_logSecond : ∀ s, Complex.exp (logSecond s) = second s
  first_closed : first 1 = first 0
  second_closed : second 1 = second 0
  commonShift : ℤ
  logFirst_endpoint :
    logFirst 1 = logFirst 0 + (commonShift : ℂ) * LogBranch.twoPiI
  logSecond_endpoint :
    logSecond 1 = logSecond 0 + (commonShift : ℂ) * LogBranch.twoPiI

namespace CommonBranchMonodromy

/-- The trace-one spectrum at one point of the cut-open path. -/
def spectrumAt (monodromy : CommonBranchMonodromy) (s : I) : ReducedSpectrum2 where
  first := monodromy.first s
  second := monodromy.second s
  trace_one := monodromy.trace_one s

@[simp]
theorem spectrumAt_first (monodromy : CommonBranchMonodromy) (s : I) :
    (monodromy.spectrumAt s).first = monodromy.first s :=
  rfl

@[simp]
theorem spectrumAt_second (monodromy : CommonBranchMonodromy) (s : I) :
    (monodromy.spectrumAt s).second = monodromy.second s :=
  rfl

/-- Pseudo entropy evaluated with the continuous logarithm lifts rather than
with one globally fixed branch. -/
def liftedPseudoEntropyPath
    (monodromy : CommonBranchMonodromy) : C(I, ℂ) :=
  -(monodromy.first * monodromy.logFirst +
    monodromy.second * monodromy.logSecond)

@[simp]
theorem liftedPseudoEntropyPath_apply
    (monodromy : CommonBranchMonodromy) (s : I) :
    monodromy.liftedPseudoEntropyPath s =
      -(monodromy.first s * monodromy.logFirst s +
        monodromy.second s * monodromy.logSecond s) :=
  rfl

/-- A common logarithm shift changes a trace-one pseudo entropy by the
opposite shift. -/
theorem liftedPseudoEntropy_endpoint
    (monodromy : CommonBranchMonodromy) :
    monodromy.liftedPseudoEntropyPath 1 =
      monodromy.liftedPseudoEntropyPath 0 -
        (monodromy.commonShift : ℂ) * LogBranch.twoPiI := by
  rw [liftedPseudoEntropyPath_apply, liftedPseudoEntropyPath_apply,
    monodromy.first_closed, monodromy.second_closed,
    monodromy.logFirst_endpoint, monodromy.logSecond_endpoint]
  have htrace := monodromy.trace_one 0
  ring_nf at htrace ⊢
  linear_combination
    -((monodromy.commonShift : ℂ) * LogBranch.twoPiI) * htrace

/-- The induced entropy winding has the opposite sign to the common logarithm
branch shift. -/
def entropyWinding (monodromy : CommonBranchMonodromy) : ℤ :=
  -monodromy.commonShift

@[simp]
theorem entropyWinding_eq (monodromy : CommonBranchMonodromy) :
    monodromy.entropyWinding = -monodromy.commonShift :=
  rfl

/-- Imaginary pseudo entropy changes by one full phase turn times the induced
entropy winding. -/
theorem liftedPseudoEntropy_endpoint_im
    (monodromy : CommonBranchMonodromy) :
    (monodromy.liftedPseudoEntropyPath 1).im =
      (monodromy.liftedPseudoEntropyPath 0).im +
        phaseFullTurn * (monodromy.entropyWinding : ℝ) := by
  rw [monodromy.liftedPseudoEntropy_endpoint]
  simp [LogBranch.twoPiI, phaseFullTurn, entropyWinding]
  ring

/-- Wrapped imaginary pseudo entropy is a genuine loop even though its real
lift need not close. -/
def entropyPhaseLoop (monodromy : CommonBranchMonodromy) :
    Path
      (canonicalLift (monodromy.liftedPseudoEntropyPath 0).im)
      (canonicalLift (monodromy.liftedPseudoEntropyPath 0).im) where
  toFun s := canonicalLift (monodromy.liftedPseudoEntropyPath s).im
  continuous_toFun := continuous_canonicalLift.comp
    (Complex.continuous_im.comp monodromy.liftedPseudoEntropyPath.continuous)
  source' := rfl
  target' := by
    rw [monodromy.liftedPseudoEntropy_endpoint_im]
    exact canonicalLift_add_fullTurn_mul_int _ _

/-- The lift selected by the entropy at the beginning of the loop. -/
def entropyPhaseStart (monodromy : CommonBranchMonodromy) :
    PhaseCoverState identityWrappedPhase where
  base := canonicalLift (monodromy.liftedPseudoEntropyPath 0).im
  unwrappedTime := (monodromy.liftedPseudoEntropyPath 0).im
  projects := rfl

private def entropyImaginaryLift
    (monodromy : CommonBranchMonodromy) : C(I, ℝ) where
  toFun s := (monodromy.liftedPseudoEntropyPath s).im
  continuous_toFun :=
    Complex.continuous_im.comp monodromy.liftedPseudoEntropyPath.continuous

private theorem entropyImaginaryLift_eq_pathLift
    (monodromy : CommonBranchMonodromy) :
    monodromy.entropyImaginaryLift =
      identityWrappedPhase.pathLift monodromy.entropyPhaseLoop
        monodromy.entropyPhaseStart rfl := by
  unfold ContinuousWrappedPhase.pathLift
  apply (canonicalLift_isCoveringMap.eq_liftPath_iff'
    (p := canonicalLift) _).2
  constructor
  · rfl
  · rfl

/-- The phase-cover transport winding is exactly the entropy winding, and
hence the negative of the common logarithm shift. -/
theorem entropyPhaseLoop_winding
    (monodromy : CommonBranchMonodromy) :
    identityWrappedPhase.loopWinding (.mk monodromy.entropyPhaseLoop)
      monodromy.entropyPhaseStart rfl = monodromy.entropyWinding := by
  have htransport :
      identityWrappedPhase.transport (.mk monodromy.entropyPhaseLoop)
          monodromy.entropyPhaseStart rfl =
        PhaseCoverState.deckShift monodromy.entropyWinding
          monodromy.entropyPhaseStart := by
    rw [identityWrappedPhase.transport_mk_eq_pathTransport]
    apply PhaseCoverState.ext
    · change monodromy.entropyPhaseLoop 1 =
          monodromy.entropyPhaseStart.base
      exact monodromy.entropyPhaseLoop.target
    · change
        identityWrappedPhase.pathLift monodromy.entropyPhaseLoop
            monodromy.entropyPhaseStart _ 1 =
          (monodromy.liftedPseudoEntropyPath 0).im +
            phaseFullTurn * (monodromy.entropyWinding : ℝ)
      rw [← monodromy.entropyImaginaryLift_eq_pathLift]
      exact monodromy.liftedPseudoEntropy_endpoint_im
  unfold ContinuousWrappedPhase.loopWinding
  rw [htransport, PhaseCoverState.sheetNumber_deckShift]
  omega

/-- Physical clock reading obtained from the imaginary lifted entropy using a
positive time per full turn. -/
def physicalEntropyTime
    (scale : ToyWindingSpectrum.ToyTimeScale)
    (monodromy : CommonBranchMonodromy) (s : I) : ℝ :=
  scale.physicalTime (monodromy.liftedPseudoEntropyPath s).im

/-- One spectral period changes physical time by `turnTime` times the entropy
winding. -/
theorem physicalEntropyTime_endpoint
    (scale : ToyWindingSpectrum.ToyTimeScale)
    (monodromy : CommonBranchMonodromy) :
    physicalEntropyTime scale monodromy 1 =
      physicalEntropyTime scale monodromy 0 +
        scale.turnTime * (monodromy.entropyWinding : ℝ) := by
  unfold physicalEntropyTime
  rw [monodromy.liftedPseudoEntropy_endpoint_im]
  exact scale.physicalTime_add_fullTurn _ _

/-- Reversal of a common monodromy.  The spectral and logarithm paths are
traversed backwards and the common branch integer changes sign. -/
def reverse (monodromy : CommonBranchMonodromy) : CommonBranchMonodromy where
  first := monodromy.first.comp
    ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  second := monodromy.second.comp
    ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  logFirst := monodromy.logFirst.comp
    ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  logSecond := monodromy.logSecond.comp
    ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  trace_one := fun s ↦ monodromy.trace_one (unitInterval.symm s)
  exp_logFirst := fun s ↦ monodromy.exp_logFirst (unitInterval.symm s)
  exp_logSecond := fun s ↦ monodromy.exp_logSecond (unitInterval.symm s)
  first_closed := by simp [monodromy.first_closed]
  second_closed := by simp [monodromy.second_closed]
  commonShift := -monodromy.commonShift
  logFirst_endpoint := by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      unitInterval.symm_one, unitInterval.symm_zero, Int.cast_neg]
    rw [monodromy.logFirst_endpoint]
    ring
  logSecond_endpoint := by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      unitInterval.symm_one, unitInterval.symm_zero, Int.cast_neg]
    rw [monodromy.logSecond_endpoint]
    ring

@[simp]
theorem reverse_commonShift (monodromy : CommonBranchMonodromy) :
    monodromy.reverse.commonShift = -monodromy.commonShift :=
  rfl

@[simp]
theorem reverse_entropyWinding (monodromy : CommonBranchMonodromy) :
    monodromy.reverse.entropyWinding = -monodromy.entropyWinding := by
  simp [entropyWinding]

end CommonBranchMonodromy

/-! ## A concrete orbit with common monodromy one -/

/-- A radius large enough that both circles centered at `1/2` enclose the
origin.  The strict inequality also keeps the auxiliary logarithm factors in
the open right half-plane. -/
structure EnclosingOrbitRadius where
  radius : ℝ
  half_lt : (1 / 2 : ℝ) < radius

namespace EnclosingOrbitRadius

/-- Angular parameter `2πs` on the unit interval. -/
def angle (s : I) : ℝ :=
  phaseFullTurn * (s : ℝ)

/-- The positively oriented unit-circle factor. -/
def unitFactor (s : I) : ℂ :=
  Complex.exp ((angle s : ℂ) * Complex.I)

/-- Its inverse factor, written in a form convenient for logarithm lifts. -/
def inverseUnitFactor (s : I) : ℂ :=
  Complex.exp (-((angle s : ℂ) * Complex.I))

@[fun_prop]
theorem continuous_angle : Continuous angle := by
  exact continuous_const.mul continuous_subtype_val

@[fun_prop]
theorem continuous_unitFactor : Continuous unitFactor := by
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp continuous_angle).mul continuous_const)

@[fun_prop]
theorem continuous_inverseUnitFactor : Continuous inverseUnitFactor := by
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp continuous_angle).mul continuous_const).neg

/-- First eigenvalue `1/2 + r exp(iθ)`. -/
def firstPath (parameter : EnclosingOrbitRadius) : C(I, ℂ) where
  toFun s := (1 / 2 : ℂ) + (parameter.radius : ℂ) * unitFactor s
  continuous_toFun := by
    fun_prop

/-- Second eigenvalue `1/2 - r exp(iθ)`. -/
def secondPath (parameter : EnclosingOrbitRadius) : C(I, ℂ) where
  toFun s := (1 / 2 : ℂ) - (parameter.radius : ℂ) * unitFactor s
  continuous_toFun := by
    fun_prop

/-- Right-half-plane factor used to lift the first logarithm. -/
def firstLogFactor (parameter : EnclosingOrbitRadius) : C(I, ℂ) where
  toFun s := (parameter.radius : ℂ) +
    (1 / 2 : ℂ) * inverseUnitFactor s
  continuous_toFun := by
    fun_prop

/-- Right-half-plane factor used to lift the second logarithm. -/
def secondLogFactor (parameter : EnclosingOrbitRadius) : C(I, ℂ) where
  toFun s := (parameter.radius : ℂ) -
    (1 / 2 : ℂ) * inverseUnitFactor s
  continuous_toFun := by
    fun_prop

theorem firstLogFactor_re_pos
    (parameter : EnclosingOrbitRadius) (s : I) :
    0 < (parameter.firstLogFactor s).re := by
  have hcos := Real.neg_one_le_cos (angle s)
  change 0 < parameter.radius + ((1 / 2 : ℂ).re *
      (inverseUnitFactor s).re -
        (1 / 2 : ℂ).im * (inverseUnitFactor s).im)
  norm_num
  simp [inverseUnitFactor, Complex.exp_re]
  nlinarith [parameter.half_lt]

theorem secondLogFactor_re_pos
    (parameter : EnclosingOrbitRadius) (s : I) :
    0 < (parameter.secondLogFactor s).re := by
  have hcos := Real.cos_le_one (angle s)
  change 0 < parameter.radius - ((1 / 2 : ℂ).re *
      (inverseUnitFactor s).re -
        (1 / 2 : ℂ).im * (inverseUnitFactor s).im)
  norm_num
  simp [inverseUnitFactor, Complex.exp_re]
  nlinarith [parameter.half_lt]

theorem firstLogFactor_mem_rightHalfPlane
    (parameter : EnclosingOrbitRadius) (s : I) :
    parameter.firstLogFactor s ∈ LogBranch.rightHalfPlane.domain :=
  parameter.firstLogFactor_re_pos s

theorem secondLogFactor_mem_rightHalfPlane
    (parameter : EnclosingOrbitRadius) (s : I) :
    parameter.secondLogFactor s ∈ LogBranch.rightHalfPlane.domain :=
  parameter.secondLogFactor_re_pos s

/-- Continuous logarithm lift of the first eigenvalue. -/
def firstLogLift (parameter : EnclosingOrbitRadius) : C(I, ℂ) where
  toFun s := LogBranch.rightHalfPlane.value (parameter.firstLogFactor s) +
    (angle s : ℂ) * Complex.I
  continuous_toFun :=
    (LogBranch.rightHalfPlane.continuousOn.comp_continuous
      parameter.firstLogFactor.continuous
      parameter.firstLogFactor_mem_rightHalfPlane).add (by fun_prop)

/-- Continuous logarithm lift of the second eigenvalue. -/
def secondLogLift (parameter : EnclosingOrbitRadius) : C(I, ℂ) where
  toFun s := LogBranch.rightHalfPlane.value (parameter.secondLogFactor s) +
    ((angle s + Real.pi : ℝ) : ℂ) * Complex.I
  continuous_toFun :=
    (LogBranch.rightHalfPlane.continuousOn.comp_continuous
      parameter.secondLogFactor.continuous
      parameter.secondLogFactor_mem_rightHalfPlane).add (by fun_prop)

private theorem inverse_mul_unit (s : I) :
    inverseUnitFactor s * unitFactor s = 1 := by
  change
    Complex.exp (-((angle s : ℂ) * Complex.I)) *
      Complex.exp ((angle s : ℂ) * Complex.I) = 1
  rw [← Complex.exp_add]
  rw [show -((angle s : ℂ) * Complex.I) +
      (angle s : ℂ) * Complex.I = 0 by ring]
  exact Complex.exp_zero

private theorem exp_angle_add_pi (s : I) :
    Complex.exp (((angle s + Real.pi : ℝ) : ℂ) * Complex.I) =
      -unitFactor s := by
  have harg :
      (((angle s + Real.pi : ℝ) : ℂ) * Complex.I) =
        (angle s : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
  simp [unitFactor]

theorem exp_firstLogLift
    (parameter : EnclosingOrbitRadius) (s : I) :
    Complex.exp (parameter.firstLogLift s) = parameter.firstPath s := by
  rw [show parameter.firstLogLift s =
      LogBranch.rightHalfPlane.value (parameter.firstLogFactor s) +
        (angle s : ℂ) * Complex.I from rfl,
    Complex.exp_add,
    LogBranch.rightHalfPlane.exp_value
      (parameter.firstLogFactor_mem_rightHalfPlane s)]
  change
    ((parameter.radius : ℂ) + (1 / 2 : ℂ) * inverseUnitFactor s) *
        unitFactor s =
      (1 / 2 : ℂ) + (parameter.radius : ℂ) * unitFactor s
  rw [add_mul, mul_assoc, inverse_mul_unit]
  ring

theorem exp_secondLogLift
    (parameter : EnclosingOrbitRadius) (s : I) :
    Complex.exp (parameter.secondLogLift s) = parameter.secondPath s := by
  rw [show parameter.secondLogLift s =
      LogBranch.rightHalfPlane.value (parameter.secondLogFactor s) +
        ((angle s + Real.pi : ℝ) : ℂ) * Complex.I from rfl,
    Complex.exp_add,
    LogBranch.rightHalfPlane.exp_value
      (parameter.secondLogFactor_mem_rightHalfPlane s),
    exp_angle_add_pi]
  change
    ((parameter.radius : ℂ) - (1 / 2 : ℂ) * inverseUnitFactor s) *
        (-unitFactor s) =
      (1 / 2 : ℂ) - (parameter.radius : ℂ) * unitFactor s
  rw [mul_neg, sub_mul, mul_assoc, inverse_mul_unit]
  ring

theorem trace_one (parameter : EnclosingOrbitRadius) (s : I) :
    parameter.firstPath s + parameter.secondPath s = 1 := by
  change
    ((1 / 2 : ℂ) + (parameter.radius : ℂ) * unitFactor s) +
      ((1 / 2 : ℂ) - (parameter.radius : ℂ) * unitFactor s) = 1
  ring

@[simp]
theorem angle_zero : angle (0 : I) = 0 := by
  simp [angle]

@[simp]
theorem angle_one : angle (1 : I) = phaseFullTurn := by
  simp [angle]

@[simp]
theorem unitFactor_zero : unitFactor (0 : I) = 1 := by
  simp [unitFactor]

@[simp]
theorem unitFactor_one : unitFactor (1 : I) = 1 := by
  simp [unitFactor, phaseFullTurn]

@[simp]
theorem inverseUnitFactor_zero : inverseUnitFactor (0 : I) = 1 := by
  simp [inverseUnitFactor]

@[simp]
theorem inverseUnitFactor_one : inverseUnitFactor (1 : I) = 1 := by
  rw [show inverseUnitFactor (1 : I) = (unitFactor (1 : I))⁻¹ by
    simp [inverseUnitFactor, unitFactor, Complex.exp_neg]]
  simp

@[simp]
theorem firstPath_one (parameter : EnclosingOrbitRadius) :
    parameter.firstPath 1 = parameter.firstPath 0 := by
  simp [firstPath]

@[simp]
theorem secondPath_one (parameter : EnclosingOrbitRadius) :
    parameter.secondPath 1 = parameter.secondPath 0 := by
  simp [secondPath]

@[simp]
theorem firstLogFactor_one (parameter : EnclosingOrbitRadius) :
    parameter.firstLogFactor 1 = parameter.firstLogFactor 0 := by
  simp [firstLogFactor]

@[simp]
theorem secondLogFactor_one (parameter : EnclosingOrbitRadius) :
    parameter.secondLogFactor 1 = parameter.secondLogFactor 0 := by
  simp [secondLogFactor]

theorem firstLogLift_endpoint (parameter : EnclosingOrbitRadius) :
    parameter.firstLogLift 1 = parameter.firstLogLift 0 +
      (1 : ℂ) * LogBranch.twoPiI := by
  change
    LogBranch.rightHalfPlane.value (parameter.firstLogFactor 1) +
        (angle 1 : ℂ) * Complex.I =
      (LogBranch.rightHalfPlane.value (parameter.firstLogFactor 0) +
        (angle 0 : ℂ) * Complex.I) +
          (1 : ℂ) * LogBranch.twoPiI
  rw [parameter.firstLogFactor_one, angle_zero, angle_one]
  simp [LogBranch.twoPiI, phaseFullTurn]

theorem secondLogLift_endpoint (parameter : EnclosingOrbitRadius) :
    parameter.secondLogLift 1 = parameter.secondLogLift 0 +
      (1 : ℂ) * LogBranch.twoPiI := by
  change
    LogBranch.rightHalfPlane.value (parameter.secondLogFactor 1) +
        ((angle 1 + Real.pi : ℝ) : ℂ) * Complex.I =
      (LogBranch.rightHalfPlane.value (parameter.secondLogFactor 0) +
        ((angle 0 + Real.pi : ℝ) : ℂ) * Complex.I) +
          (1 : ℂ) * LogBranch.twoPiI
  rw [parameter.secondLogFactor_one, angle_zero, angle_one]
  simp [LogBranch.twoPiI, phaseFullTurn]
  ring

/-- The explicit radius-`r` orbit as a common-branch monodromy with common
logarithm shift `+1`. -/
def commonBranchMonodromy
    (parameter : EnclosingOrbitRadius) : CommonBranchMonodromy where
  first := parameter.firstPath
  second := parameter.secondPath
  logFirst := parameter.firstLogLift
  logSecond := parameter.secondLogLift
  trace_one := parameter.trace_one
  exp_logFirst := parameter.exp_firstLogLift
  exp_logSecond := parameter.exp_secondLogLift
  first_closed := parameter.firstPath_one
  second_closed := parameter.secondPath_one
  commonShift := 1
  logFirst_endpoint := by
    simpa using parameter.firstLogLift_endpoint
  logSecond_endpoint := by
    simpa using parameter.secondLogLift_endpoint

@[simp]
theorem commonBranchMonodromy_commonShift
    (parameter : EnclosingOrbitRadius) :
    parameter.commonBranchMonodromy.commonShift = 1 :=
  rfl

@[simp]
theorem commonBranchMonodromy_entropyWinding
    (parameter : EnclosingOrbitRadius) :
    parameter.commonBranchMonodromy.entropyWinding = -1 := by
  rfl

/-- The explicit positively oriented spectral orbit lowers pseudo entropy by
exactly `2πi` after one turn. -/
theorem liftedPseudoEntropy_endpoint_explicit
    (parameter : EnclosingOrbitRadius) :
    parameter.commonBranchMonodromy.liftedPseudoEntropyPath 1 =
      parameter.commonBranchMonodromy.liftedPseudoEntropyPath 0 -
        LogBranch.twoPiI := by
  simpa using parameter.commonBranchMonodromy.liftedPseudoEntropy_endpoint

/-- Its wrapped entropy phase has winding `-1`. -/
theorem entropyPhaseLoop_winding_explicit
    (parameter : EnclosingOrbitRadius) :
    identityWrappedPhase.loopWinding
        (.mk parameter.commonBranchMonodromy.entropyPhaseLoop)
        parameter.commonBranchMonodromy.entropyPhaseStart rfl = -1 := by
  simpa using parameter.commonBranchMonodromy.entropyPhaseLoop_winding

/-- Reversing the explicit orbit changes its common log shift to `-1`. -/
@[simp]
theorem reverse_commonShift_explicit
    (parameter : EnclosingOrbitRadius) :
    parameter.commonBranchMonodromy.reverse.commonShift = -1 := by
  rfl

/-- Reversing the explicit orbit changes its entropy winding to `+1`. -/
@[simp]
theorem reverse_entropyWinding_explicit
    (parameter : EnclosingOrbitRadius) :
    parameter.commonBranchMonodromy.reverse.entropyWinding = 1 := by
  rfl

/-! ### The named radius-one example -/

/-- The concrete parameter `r = 1`, used by the specification tests. -/
def unitRadius : EnclosingOrbitRadius where
  radius := 1
  half_lt := by norm_num

/-- The concrete `r = 1` common-branch monodromy. -/
def unitRadiusMonodromy : CommonBranchMonodromy :=
  unitRadius.commonBranchMonodromy

@[simp]
theorem unitRadiusMonodromy_commonShift :
    unitRadiusMonodromy.commonShift = 1 :=
  rfl

@[simp]
theorem unitRadiusMonodromy_entropyWinding :
    unitRadiusMonodromy.entropyWinding = -1 :=
  rfl

theorem unitRadiusMonodromy_entropy_endpoint :
    unitRadiusMonodromy.liftedPseudoEntropyPath 1 =
      unitRadiusMonodromy.liftedPseudoEntropyPath 0 -
        LogBranch.twoPiI :=
  unitRadius.liftedPseudoEntropy_endpoint_explicit

theorem unitRadiusMonodromy_phase_winding :
    identityWrappedPhase.loopWinding
        (.mk unitRadiusMonodromy.entropyPhaseLoop)
        unitRadiusMonodromy.entropyPhaseStart rfl = -1 :=
  unitRadius.entropyPhaseLoop_winding_explicit

/-- The positively oriented radius-one spectral orbit lowers physical time by
one `turnTime`. -/
theorem unitRadiusMonodromy_physicalTime_endpoint
    (scale : ToyWindingSpectrum.ToyTimeScale) :
    CommonBranchMonodromy.physicalEntropyTime scale unitRadiusMonodromy 1 =
      CommonBranchMonodromy.physicalEntropyTime scale unitRadiusMonodromy 0 -
        scale.turnTime := by
  have h := CommonBranchMonodromy.physicalEntropyTime_endpoint
    scale unitRadiusMonodromy
  simpa using h

/-- Reversing the radius-one orbit gives winding `+1` and raises physical
time by one `turnTime`. -/
theorem unitRadiusMonodromy_reverse_physicalTime_endpoint
    (scale : ToyWindingSpectrum.ToyTimeScale) :
    CommonBranchMonodromy.physicalEntropyTime scale
        unitRadiusMonodromy.reverse 1 =
      CommonBranchMonodromy.physicalEntropyTime scale
          unitRadiusMonodromy.reverse 0 + scale.turnTime := by
  have h := CommonBranchMonodromy.physicalEntropyTime_endpoint
    scale unitRadiusMonodromy.reverse
  simpa [CommonBranchMonodromy.entropyWinding] using h

end EnclosingOrbitRadius

end

end QuantumValidation
end LeanPlayground

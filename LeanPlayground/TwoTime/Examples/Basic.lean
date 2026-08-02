/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.ConeGaugeBridge
import LeanPlayground.TwoTime.TransitionSpectrumBridge

/-!
# Basic two-time examples

Concrete `Sp2R` elements exercise the public action, and one-state conditional
clock bridges exercise both the origin and nonzero-reading cases.
-/

namespace LeanPlayground
namespace TwoTime
namespace Examples

open Matrix MatrixGroups
open ConeGauge
open Concrete

/-- Upper-triangular shear in `Sp(2, ℝ)`. -/
def shear (s : ℝ) : Sp2R :=
  ⟨!![1, s; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- The standard quarter-turn symplectic matrix. -/
def quarterTurn : Sp2R :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

@[simp]
theorem shear_smul_position (s : ℝ) (z : PhasePoint V) :
    (shear s • z).position = z.position + s • z.momentum := by
  simp [shear, sp2_smul_position]

@[simp]
theorem shear_smul_momentum (s : ℝ) (z : PhasePoint V) :
    (shear s • z).momentum = z.momentum := by
  simp [shear, sp2_smul_momentum]

@[simp]
theorem quarterTurn_smul_position (z : PhasePoint V) :
    (quarterTurn • z).position = -z.momentum := by
  simp [quarterTurn, sp2_smul_position]

@[simp]
theorem quarterTurn_smul_momentum (z : PhasePoint V) :
    (quarterTurn • z).momentum = z.position := by
  simp [quarterTurn, sp2_smul_momentum]

theorem shear_preserves_quartic
    (η : TwoTimeMetric V) (s : ℝ) (z : PhasePoint V) :
    quarticInvariant η (shear s • z) = quarticInvariant η z :=
  quarticInvariant_sp2_smul η (shear s) z

theorem quarterTurn_preserves_symplectic
    (η : TwoTimeMetric V) (z w : PhasePoint V) :
    symplecticForm η (quarterTurn • z) (quarterTurn • w) =
      symplecticForm η z w :=
  symplecticForm_sp2_smul η quarterTurn z w

theorem shear_preserves_constraints
    (η : TwoTimeMetric V) (s : ℝ) (z : PhasePoint V) :
    SatisfiesSp2Constraints η (shear s • z) ↔
      SatisfiesSp2Constraints η z :=
  satisfiesSp2Constraints_sp2_smul η (shear s) z

theorem quarterTurn_preserves_angularMomentum
    {d : ℕ} (z : PhasePoint (ExtendedVector d)) (i j : ExtendedIndex d) :
    angularMomentum (quarterTurn • z) i j = angularMomentum z i j :=
  angularMomentum_sp2_smul quarterTurn z i j

theorem sp2_identity_action (z : PhasePoint V) :
    (1 : Sp2R) • z = z :=
  one_smul _ _

theorem sp2_composite_action (g h : Sp2R) (z : PhasePoint V) :
    (g * h) • z = g • h • z :=
  mul_smul _ _ _

theorem sp2_inverse_action (g : Sp2R) (z : PhasePoint V) :
    g⁻¹ • g • z = z := by
  simp

theorem constrained_sp2_identity_action
    {η : TwoTimeMetric V} (z : ConstrainedPhasePoint η) :
    (1 : Sp2R) • z = z :=
  one_smul _ _

theorem constrained_sp2_composite_action
    {η : TwoTimeMetric V} (g h : Sp2R) (z : ConstrainedPhasePoint η) :
    (g * h) • z = g • h • z :=
  mul_smul _ _ _

theorem constrained_sp2_inverse_action
    {η : TwoTimeMetric V} (g : Sp2R) (z : ConstrainedPhasePoint η) :
    g⁻¹ • g • z = z := by
  simp

namespace Clock

/-- The one-state constrained slice through the explicit `(2, 2)` example. -/
def unitSlice : ConstrainedGaugeSlice (metric 2) Unit where
  representative := fun _ ↦ Example22.examplePhase
  constrained := fun _ ↦ Example22.examplePhase_constraints
  injective := fun _ _ _ ↦ Subsingleton.elim _ _

/-- Conditional bridge whose relational clock is at its origin. -/
def zeroBridge : PseudoEntropyClockBridge (metric 2) Unit where
  slice := unitSlice
  observable := fun _ ↦ 0
  clock := fun _ ↦ 0
  separates := fun _ _ _ ↦ Subsingleton.elim _ _
  transition := fun _ ↦
    { nonHermitian := False
      pseudoEntropy := 0 }
  transition_injective := fun _ _ _ ↦ Subsingleton.elim _ _
  reading_eq := fun _ ↦ rfl

/-- Conditional bridge whose relational clock has the reading `1`. -/
def nonzeroBridge : PseudoEntropyClockBridge (metric 2) Unit where
  slice := unitSlice
  observable := fun _ ↦ 0
  clock := fun _ ↦ 1
  separates := fun _ _ _ ↦ Subsingleton.elim _ _
  transition := fun _ ↦
    { nonHermitian := False
      pseudoEntropy := ⟨0, 1⟩ }
  transition_injective := fun _ _ _ ↦ Subsingleton.elim _ _
  reading_eq := fun _ ↦ rfl

theorem zeroBridge_atInternalTimeOrigin :
    AtInternalTimeOrigin (zeroBridge.transition ()) :=
  (zeroBridge.clock_eq_zero_iff_atInternalTimeOrigin ()).mp rfl

theorem nonzeroBridge_hasNonzeroInternalTimeReading :
    HasNonzeroInternalTimeReading (nonzeroBridge.transition ()) :=
  (nonzeroBridge.clock_ne_zero_iff_hasNonzeroInternalTimeReading ()).mp one_ne_zero

end Clock

namespace Holonomy

/-- Unit vector in the first positive direction of the `(2, 2)` model. -/
def positiveUnit : ExtendedVector 2 :=
  fun
    | .inl _ => 0
    | .inr i => if i = 0 then 1 else 0

/-- A phase point built from multiples of the selected positive unit vector. -/
def positivePhasePoint (x p : ℝ) : PhasePoint (ExtendedVector 2) :=
  ![x • positiveUnit, p • positiveUnit]

/-- The chosen positive unit has norm square one. -/
theorem positiveUnit_normSq :
    extendedForm 2 positiveUnit positiveUnit = 1 := by
  norm_num [extendedForm_apply, positiveUnit, signatureWeight,
    Fin.sum_univ_two, Fintype.sum_sum_type]

theorem positiveEdgeAction (x p y q : ℝ) :
    edgeAction (metric 2) (positivePhasePoint x p) (positivePhasePoint y q) =
      (1 / 2 : ℝ) * (p + q) * (y - x) := by
  change
    (1 / 2 : ℝ) *
        (metric 2).form
          (p • positiveUnit + q • positiveUnit)
          (y • positiveUnit - x • positiveUnit) =
      (1 / 2 : ℝ) * (p + q) * (y - x)
  rw [← add_smul, ← sub_smul]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hunit : (metric 2).form positiveUnit positiveUnit = 1 := by
    exact positiveUnit_normSq
  rw [hunit]
  ring

/-- A rectangular ambient phase-space loop with signed area `-scale`. -/
def rectanglePath (scale : ℝ) :
    DiscretePhasePath (ExtendedVector 2) 4 where
  vertex :=
    ![positivePhasePoint 0 0,
      positivePhasePoint 1 0,
      positivePhasePoint 1 scale,
      positivePhasePoint 0 scale,
      positivePhasePoint 0 0]

theorem rectanglePath_action (scale : ℝ) :
    discreteAction (metric 2) (rectanglePath scale) = -scale := by
  simp [discreteAction, rectanglePath, Fin.sum_univ_succ,
    positiveEdgeAction]
  ring

/-- The constant arm and rectangle arm form an ambient two-path interference loop. -/
def rectangleInterference (scale : ℝ) :
    DiscreteInterference (ExtendedVector 2) 0 4 where
  arm₀ := DiscretePhasePath.constant (positivePhasePoint 0 0)
  arm₁ := rectanglePath scale
  sameStart := rfl
  sameFinish := rfl

@[simp]
theorem rectangleInterference_relativePhase (scale : ℝ) :
    (rectangleInterference scale).relativePhase (metric 2) = -scale := by
  rw [DiscreteInterference.relativePhase]
  change discreteAction (metric 2) (rectanglePath scale) -
    discreteAction (metric 2)
      (DiscretePhasePath.constant (positivePhasePoint 0 0)) = -scale
  rw [rectanglePath_action, discreteAction_constant]
  ring

theorem rectangleInterference_nonzero :
    (rectangleInterference 1).relativePhase (metric 2) ≠ 0 := by
  norm_num

/-- A two-edge path through one chosen gauge transform and back to the base. -/
def pureGaugeArm (middle : PhasePoint (ExtendedVector 2)) :
    DiscretePhasePath (ExtendedVector 2) 2 where
  vertex := ![Example22.examplePhase, middle, Example22.examplePhase]

@[simp]
theorem pureGaugeArm_start (middle : PhasePoint (ExtendedVector 2)) :
    (pureGaugeArm middle).start = Example22.examplePhase :=
  rfl

@[simp]
theorem pureGaugeArm_finish (middle : PhasePoint (ExtendedVector 2)) :
    (pureGaugeArm middle).finish = Example22.examplePhase :=
  rfl

/-- Two different paths entirely contained in the orbit of `examplePhase`. -/
def pureGaugeInterference :
    DiscreteInterference (ExtendedVector 2) 2 2 where
  arm₀ := pureGaugeArm (shear 1 • Example22.examplePhase)
  arm₁ := pureGaugeArm (quarterTurn • Example22.examplePhase)
  sameStart := by simp only [pureGaugeArm_start]
  sameFinish := by simp only [pureGaugeArm_finish]

theorem pureGaugeInterference_isPureGauge :
    pureGaugeInterference.IsPureGauge (metric 2) := by
  refine ⟨Example22.examplePhase, Example22.examplePhase_constraints, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact GaugeEquivalent.refl _
    · exact ⟨shear 1, rfl⟩
    · exact GaugeEquivalent.refl _
  · intro i
    fin_cases i
    · exact GaugeEquivalent.refl _
    · exact ⟨quarterTurn, rfl⟩
    · exact GaugeEquivalent.refl _

theorem pureGaugeInterference_phase_eq_zero :
    pureGaugeInterference.relativePhase (metric 2) = 0 :=
  relativePhase_eq_zero_of_pureGauge pureGaugeInterference_isPureGauge

theorem pureGaugeInterference_holonomy_eq_one :
    pureGaugeInterference.quantumHolonomy (metric 2) 1 = 1 :=
  quantumHolonomy_eq_one_of_pureGauge 1 pureGaugeInterference_isPureGauge

/-- A branch-resolved natural winding realization using scaled rectangle loops. -/
noncomputable def naturalWindingHolonomyClock :
    SymplecticHolonomyClockRealization (metric 2) ℕ 4 0 where
  interference tick := (rectangleInterference (phaseFullTurn * (tick : ℝ))).swap
  hbar := 1
  hbar_pos := zero_lt_one
  clock := InternalPhaseClock.naturalWinding
  unwrapped_eq tick := by
    simp [rectangleInterference_relativePhase, phaseFullTurn]

theorem naturalWindingHolonomyClock_exp_agrees (tick : ℕ) :
    (naturalWindingHolonomyClock.interference tick).quantumHolonomy
        (metric 2) naturalWindingHolonomyClock.hbar =
      Complex.exp
        (Complex.I *
          ((naturalWindingHolonomyClock.clock.unwrappedTime tick : ℝ) : ℂ)) :=
  naturalWindingHolonomyClock.quantumHolonomy_eq_exp_unwrapped tick

end Holonomy

namespace Spectrum

open QuantumValidation

/-- The toy spectrum is trace one for every branch-resolved phase. -/
theorem phaseResolvedSpectrum_trace_one (p κ τ : ℝ) :
    (phaseResolvedSpectrum p κ τ).first +
        (phaseResolvedSpectrum p κ τ).second = 1 :=
  (phaseResolvedSpectrum p κ τ).trace_one

/-- Reversal conjugates the toy pseudo entropy on the shared branch. -/
theorem phaseResolvedPseudoEntropy_im_odd (κ τ : ℝ) :
    (spectralPseudoEntropy LogBranch.rightHalfPlane
        (phaseResolvedSpectrum (1 / 3) κ (-τ))).im =
      -(spectralPseudoEntropy LogBranch.rightHalfPlane
        (phaseResolvedSpectrum (1 / 3) κ τ)).im := by
  have hconj :
      spectralPseudoEntropy LogBranch.rightHalfPlane
          (phaseResolvedSpectrum (1 / 3) κ (-τ)) =
        star
          (spectralPseudoEntropy LogBranch.rightHalfPlane
            (phaseResolvedSpectrum (1 / 3) κ τ)) := by
    apply spectralPseudoEntropy_conj_up_to_swap
    · exact Or.inl (phaseResolvedSpectrum_reverse (1 / 3) κ τ)
    · exact (phaseResolvedSpectrum_rightHalfPlane_compatible
        (by norm_num) (by norm_num) κ τ).1
    · exact (phaseResolvedSpectrum_rightHalfPlane_compatible
        (by norm_num) (by norm_num) κ τ).2
  have h := congrArg Complex.im hconj
  simpa using h

theorem phaseResolvedPseudoEntropy_origin (κ : ℝ) :
    (spectralPseudoEntropy LogBranch.rightHalfPlane
      (phaseResolvedSpectrum (1 / 3) κ 0)).im = 0 := by
  have h := phaseResolvedPseudoEntropy_im_odd κ 0
  norm_num at h ⊢
  linarith

end Spectrum

end Examples
end TwoTime
end LeanPlayground

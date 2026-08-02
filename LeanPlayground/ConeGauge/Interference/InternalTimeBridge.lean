/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Entropy.TransitionState
import LeanPlayground.ConeGauge.Interference.QuotientTower

/-!
# Cross correlation and the internal-time origin

This file makes the model-dependent bridge
`InternalTimeReading = Im(crossCorrelation)` explicit.  Under this bridge,
both a nonzero phase-zero correlation and an absent correlation lie on the
same scalar origin section.  A zero internal-time reading alone therefore
does not distinguish correlation absence from a nonzero phase origin.

The signed reading survives the common-phase quotient.  Arm exchange sends
it to its negative, so only its zero locus descends through the subsequent
arm-label quotient without choosing an orientation.
-/

namespace LeanPlayground
namespace ConeGauge

noncomputable section

open scoped ComplexConjugate

/--
An explicit model witness identifying pseudo entropy's internal-time reading
with the imaginary part of a two-path cross correlation.
-/
structure InterferenceInternalTimeRealization (State : Type*) where
  interferometer : State → TwoPathInterferometer
  transition : State → TransitionState
  reading_eq_crossCorrelation_im : ∀ state,
    InternalTimeReading (transition state) =
      (interferometer state).crossCorrelation.im

namespace InterferenceInternalTimeRealization

theorem atInternalTimeOrigin_iff_atCorrelationImaginaryOrigin
    {State : Type*} (R : InterferenceInternalTimeRealization State)
    (state : State) :
    AtInternalTimeOrigin (R.transition state) ↔
      (R.interferometer state).AtCorrelationImaginaryOrigin := by
  rw [AtInternalTimeOrigin, TwoPathInterferometer.AtCorrelationImaginaryOrigin,
    R.reading_eq_crossCorrelation_im]

theorem phaseOrigin_atInternalTimeOrigin
    {State : Type*} (R : InterferenceInternalTimeRealization State)
    {state : State}
    (h : (R.interferometer state).AtCorrelationPhaseOrigin) :
    AtInternalTimeOrigin (R.transition state) := by
  rw [R.atInternalTimeOrigin_iff_atCorrelationImaginaryOrigin state]
  exact TwoPathInterferometer.atCorrelationPhaseOrigin_imaginaryOrigin h

theorem correlationAbsent_atInternalTimeOrigin
    {State : Type*} (R : InterferenceInternalTimeRealization State)
    {state : State}
    (h : (R.interferometer state).CorrelationAbsent) :
    AtInternalTimeOrigin (R.transition state) := by
  rw [R.atInternalTimeOrigin_iff_atCorrelationImaginaryOrigin state]
  exact TwoPathInterferometer.correlationAbsent_imaginaryOrigin h

end InterferenceInternalTimeRealization

/-- Realize a cross correlation itself as pseudo entropy. -/
def crossCorrelationTransition (I : TwoPathInterferometer) : TransitionState where
  nonHermitian := False
  pseudoEntropy := I.crossCorrelation

@[simp]
theorem internalTimeReading_crossCorrelationTransition
    (I : TwoPathInterferometer) :
    InternalTimeReading (crossCorrelationTransition I) = I.crossCorrelation.im :=
  rfl

/-- The canonical realization used for concrete separation examples. -/
def canonicalInterferenceInternalTimeRealization :
    InterferenceInternalTimeRealization TwoPathInterferometer where
  interferometer := id
  transition := crossCorrelationTransition
  reading_eq_crossCorrelation_im := fun _ ↦ rfl

theorem crossCorrelationTransition_atInternalTimeOrigin_iff
    (I : TwoPathInterferometer) :
    AtInternalTimeOrigin (crossCorrelationTransition I) ↔
      I.AtCorrelationImaginaryOrigin :=
  canonicalInterferenceInternalTimeRealization
    |>.atInternalTimeOrigin_iff_atCorrelationImaginaryOrigin I

/-- `arg 0 = 0` does not turn an absent correlation into a phase origin. -/
theorem arg_zero_convention_requires_nonzero_guard :
    Complex.arg TwoPathInterferometer.absentExample.crossCorrelation = 0 ∧
      ¬ TwoPathInterferometer.absentExample.AtCorrelationPhaseOrigin := by
  constructor
  · rw [TwoPathInterferometer.absentExample_absent]
    exact Complex.arg_zero
  · exact TwoPathInterferometer.absentExample_not_phaseOrigin

/-- An absent correlation is on the internal-time origin but has no phase origin. -/
theorem absentCorrelation_lies_at_internalTimeOrigin :
    AtInternalTimeOrigin
        (crossCorrelationTransition TwoPathInterferometer.absentExample) ∧
      ¬ TwoPathInterferometer.absentExample.AtCorrelationPhaseOrigin := by
  constructor
  · exact canonicalInterferenceInternalTimeRealization
      |>.correlationAbsent_atInternalTimeOrigin
        TwoPathInterferometer.absentExample_absent
  · exact TwoPathInterferometer.absentExample_not_phaseOrigin

/-- A nonzero phase-zero correlation is also on the internal-time origin. -/
theorem phaseOrigin_lies_at_internalTimeOrigin_without_absence :
    AtInternalTimeOrigin
        (crossCorrelationTransition TwoPathInterferometer.phaseOriginExample) ∧
      ¬ TwoPathInterferometer.phaseOriginExample.CorrelationAbsent := by
  constructor
  · exact canonicalInterferenceInternalTimeRealization
      |>.phaseOrigin_atInternalTimeOrigin
        TwoPathInterferometer.phaseOriginExample_at_phaseOrigin
  · exact TwoPathInterferometer.atCorrelationPhaseOrigin_not_absent
      TwoPathInterferometer.phaseOriginExample_at_phaseOrigin

/--
Even after excluding `C = 0`, the scalar time origin does not imply phase
zero: a correlation at phase `π` is a counterexample to that converse.
-/
theorem internalTimeOrigin_does_not_imply_phaseOrigin :
    ∃ I : TwoPathInterferometer,
      AtInternalTimeOrigin (crossCorrelationTransition I) ∧
        ¬ I.AtCorrelationPhaseOrigin ∧ ¬ I.CorrelationAbsent := by
  refine ⟨TwoPathInterferometer.oppositePhaseExample, ?_,
    TwoPathInterferometer.oppositePhaseExample_not_phaseOrigin, ?_⟩
  · exact (crossCorrelationTransition_atInternalTimeOrigin_iff _).2
      TwoPathInterferometer.oppositePhaseExample_imaginaryOrigin
  · norm_num [TwoPathInterferometer.CorrelationAbsent,
      TwoPathInterferometer.crossCorrelation,
      TwoPathInterferometer.oppositePhaseExample]

/-- The signed internal-time reading on the common-phase quotient. -/
def phaseReducedInternalTimeReading (x : PhaseReducedTwoPath) : ℝ :=
  (phaseReducedCorrelation x).im

@[simp]
theorem phaseReducedInternalTimeReading_projection
    (I : TwoPathInterferometer) :
    phaseReducedInternalTimeReading (phaseProjection I) =
      InternalTimeReading (crossCorrelationTransition I) :=
  rfl

/-- Arm exchange reverses the signed reading. -/
@[simp]
theorem phaseReducedInternalTimeReading_swap (x : PhaseReducedTwoPath) :
    phaseReducedInternalTimeReading (phaseReducedSwap x) =
      -phaseReducedInternalTimeReading x := by
  rw [phaseReducedInternalTimeReading, phaseReducedCorrelation_swap]
  simp [phaseReducedInternalTimeReading]

/-- The origin section on the phase-reduced space. -/
def PhaseReducedAtInternalTimeOrigin (x : PhaseReducedTwoPath) : Prop :=
  phaseReducedInternalTimeReading x = 0

@[simp]
theorem phaseReducedAtInternalTimeOrigin_swap (x : PhaseReducedTwoPath) :
    PhaseReducedAtInternalTimeOrigin (phaseReducedSwap x) ↔
      PhaseReducedAtInternalTimeOrigin x := by
  simp [PhaseReducedAtInternalTimeOrigin]

/--
Unlike the signed reading, its zero locus is invariant and therefore descends
to the quotient that also forgets the arm label.
-/
def ArmAndPhaseReducedAtInternalTimeOrigin :
    ArmAndPhaseReducedTwoPath → Prop :=
  Quotient.lift PhaseReducedAtInternalTimeOrigin (by
    intro x y h
    apply propext
    rcases h with h | h
    · rw [h]
    · rw [h, phaseReducedAtInternalTimeOrigin_swap])

@[simp]
theorem armAndPhaseReducedAtInternalTimeOrigin_projection
    (I : TwoPathInterferometer) :
    ArmAndPhaseReducedAtInternalTimeOrigin (armAndPhaseProjection I) ↔
      AtInternalTimeOrigin (crossCorrelationTransition I) :=
  Iff.rfl

/-- A quadrature state whose arm exchange reverses a nonzero reading. -/
def quadratureExample : TwoPathInterferometer :=
  ⟨1, Complex.I⟩

theorem quadratureExample_same_unoriented_state_opposite_readings :
    armAndPhaseProjection quadratureExample.swap =
        armAndPhaseProjection quadratureExample ∧
      InternalTimeReading (crossCorrelationTransition quadratureExample) = 1 ∧
      InternalTimeReading (crossCorrelationTransition quadratureExample.swap) = -1 := by
  constructor
  · exact armAndPhaseProjection_swap quadratureExample
  · norm_num [quadratureExample, crossCorrelationTransition,
      TwoPathInterferometer.crossCorrelation, InternalTimeReading,
      TwoPathInterferometer.swap]

end


end ConeGauge
end LeanPlayground

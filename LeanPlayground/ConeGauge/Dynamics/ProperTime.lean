/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Entropy.Reality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Proper-time signatures and nonzero internal-time readings

This file records a conservative bridge from proper-time clock dynamics to the
existing candidate-internal-time layer.

The intended reading follows the optical-ion-clock setting where clock phase
evolves with proper time, while frequency shifts such as SODS/vSODS can still
be reproduced by an averaged proper-time parameter.  Stronger quantum proper
time signatures are represented as witnesses, and their connection to a
nonzero internal-time reading remains an explicit model assumption.
-/

namespace LeanPlayground
namespace ConeGauge

noncomputable section

/--
Dimensionless and low-order parameters for trapped-clock proper-time effects.

No positivity or small-parameter assumptions are baked into the structure; they
can be supplied by later model layers when needed.
-/
structure ClockTrapParameters where
  epsilonM : ℝ
  epsilonC : ℝ
  omegaC : ℝ
  time : ℝ
  meanOccupation : ℝ
  squeezeR : ℝ

/--
An abstract qSODS witness.  It has no constructors here because the concrete
signal depends on additional control and postselection protocol data.
-/
inductive ClockTrapParameters.QSodsWitness
    (_P : ClockTrapParameters) : Prop

namespace ClockTrapParameters

/--
The semiclassical proper-time factor
`⟨τ⟩ / t ≃ 1 - ⟨v²⟩ / (2 c²)`.
-/
def averagedProperTimeFactor
    (_P : ClockTrapParameters) (meanVelocitySq c : ℝ) : ℝ :=
  1 - meanVelocitySq / (2 * c ^ 2)

/-- Lowest-order one-dimensional SODS fractional frequency shift. -/
def sodsShift (P : ClockTrapParameters) : ℝ :=
  -P.epsilonM * (2 * P.meanOccupation + 1) / 4

/-- Vacuum SODS fractional frequency shift for the motional ground state. -/
def vacuumSodsShift (P : ClockTrapParameters) : ℝ :=
  -P.epsilonM / 4

/-- Squeezed-state SODS fractional frequency shift. -/
def squeezedSodsShift (P : ClockTrapParameters) : ℝ :=
  -P.epsilonM * Real.cosh (2 * P.squeezeR) / 4

/-- Low-order squeezed-state visibility approximation. -/
def squeezedVisibilityApprox (P : ClockTrapParameters) : ℝ :=
  1 - (P.epsilonM * P.omegaC * P.time) ^ 2 *
      Real.sinh (2 * P.squeezeR) ^ 2 / 16

/--
The clock frequency-shift description is compatible with an averaged proper
time model.  This is deliberately weaker than a quantum proper-time witness.
-/
def AveragedProperTimeModel (_P : ClockTrapParameters) : Prop :=
  True

/--
SODS-like frequency shifts can be read through an averaged proper-time model.
-/
def FrequencyShiftCompatibleWithAveragedProperTime
    (P : ClockTrapParameters) : Prop :=
  P.AveragedProperTimeModel

/--
A visibility drop in the squeezed protocol, used as a witness candidate for
clock-motion entanglement from quantum proper-time dynamics.
-/
def VisibilityLossWitness (P : ClockTrapParameters) : Prop :=
  P.squeezedVisibilityApprox < 1

/--
Quantum proper-time witnesses are the signatures that go beyond a single
averaged proper-time parameter at this layer.
-/
def QuantumProperTimeWitness (P : ClockTrapParameters) : Prop :=
  P.VisibilityLossWitness ∨ P.QSodsWitness

@[simp]
theorem averagedProperTimeModel (P : ClockTrapParameters) :
    P.AveragedProperTimeModel :=
  trivial

@[simp]
theorem frequencyShiftCompatibleWithAveragedProperTime
    (P : ClockTrapParameters) :
    P.FrequencyShiftCompatibleWithAveragedProperTime :=
  trivial

theorem visibilityLoss_quantumProperTimeWitness
    {P : ClockTrapParameters} (h : P.VisibilityLossWitness) :
    P.QuantumProperTimeWitness :=
  Or.inl h

theorem qSods_quantumProperTimeWitness
    {P : ClockTrapParameters} (h : P.QSodsWitness) :
    P.QuantumProperTimeWitness :=
  Or.inr h

theorem sodsShift_eq_vacuumSodsShift_of_zeroMeanOccupation
    {P : ClockTrapParameters} (h : P.meanOccupation = 0) :
    P.sodsShift = P.vacuumSodsShift := by
  rw [sodsShift, vacuumSodsShift, h]
  ring

theorem squeezedSodsShift_eq_vacuumSodsShift_of_zeroSqueeze
    {P : ClockTrapParameters} (h : P.squeezeR = 0) :
    P.squeezedSodsShift = P.vacuumSodsShift := by
  rw [squeezedSodsShift, vacuumSodsShift, h]
  norm_num

/--
If the squeezed visibility is below one, the visibility deficit is positive.
-/
theorem visibilityDeficit_pos_of_visibilityLoss
    {P : ClockTrapParameters} (h : P.VisibilityLossWitness) :
    0 < 1 - P.squeezedVisibilityApprox := by
  rw [VisibilityLossWitness] at h
  linarith

end ClockTrapParameters

/--
Model relation: quantum proper-time witnesses may be postulated to induce a
nonzero internal-time reading in a transition state.
-/
def MayInduceNonzeroInternalTimeReading
    (P : ClockTrapParameters) (τ : TransitionState) : Prop :=
  P.QuantumProperTimeWitness → HasNonzeroInternalTimeReading τ

/--
Explicit model package connecting a quantum proper-time witness to a nonzero
internal-time reading.
-/
structure ProperTimeNonzeroInternalTimeReadingContribution
    (P : ClockTrapParameters) (τ : TransitionState) where
  quantumWitness : P.QuantumProperTimeWitness
  contributes : MayInduceNonzeroInternalTimeReading P τ

theorem ProperTimeNonzeroInternalTimeReadingContribution.hasNonzeroInternalTimeReading
    {P : ClockTrapParameters} {τ : TransitionState}
    (h : ProperTimeNonzeroInternalTimeReadingContribution P τ) :
    HasNonzeroInternalTimeReading τ :=
  h.contributes h.quantumWitness

/--
Frequency-shift compatibility with averaged proper time does not override the
existing real-pseudo-entropy guardrail.
-/
theorem frequencyShiftCompatible_atInternalTimeOrigin_of_realPseudoEntropy
    {P : ClockTrapParameters} {τ : TransitionState}
    (_hfreq : P.FrequencyShiftCompatibleWithAveragedProperTime)
    (hreal : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  isRealPseudoEntropy_atInternalTimeOrigin hreal

/--
A visibility witness alone does not override the real-pseudo-entropy guardrail;
an explicit `MayInduceNonzeroInternalTimeReading` assumption is still needed.
-/
theorem visibilityLoss_atInternalTimeOrigin_of_realPseudoEntropy
    {P : ClockTrapParameters} {τ : TransitionState}
    (_hvis : P.VisibilityLossWitness)
    (hreal : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  isRealPseudoEntropy_atInternalTimeOrigin hreal

@[deprecated MayInduceNonzeroInternalTimeReading (since := "2026-07-22")]
abbrev MayInduceInternalTime
    (P : ClockTrapParameters) (τ : TransitionState) : Prop :=
  MayInduceNonzeroInternalTimeReading P τ

@[deprecated ProperTimeNonzeroInternalTimeReadingContribution
    (since := "2026-07-22")]
abbrev ProperTimeInternalTimeContribution :=
  ProperTimeNonzeroInternalTimeReadingContribution

@[deprecated
    ProperTimeNonzeroInternalTimeReadingContribution.hasNonzeroInternalTimeReading
    (since := "2026-07-22")]
theorem ProperTimeInternalTimeContribution.hasInternalTime
    {P : ClockTrapParameters} {τ : TransitionState}
    (h : ProperTimeNonzeroInternalTimeReadingContribution P τ) :
    HasNonzeroInternalTimeReading τ :=
  h.hasNonzeroInternalTimeReading

@[deprecated frequencyShiftCompatible_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem frequencyShiftCompatible_noInternalTime_of_realPseudoEntropy
    {P : ClockTrapParameters} {τ : TransitionState}
    (hfreq : P.FrequencyShiftCompatibleWithAveragedProperTime)
    (hreal : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  frequencyShiftCompatible_atInternalTimeOrigin_of_realPseudoEntropy hfreq hreal

@[deprecated visibilityLoss_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem visibilityLoss_noInternalTime_of_realPseudoEntropy
    {P : ClockTrapParameters} {τ : TransitionState}
    (hvis : P.VisibilityLossWitness)
    (hreal : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  visibilityLoss_atInternalTimeOrigin_of_realPseudoEntropy hvis hreal

end

end ConeGauge
end LeanPlayground

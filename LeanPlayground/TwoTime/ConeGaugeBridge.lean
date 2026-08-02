/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.Concrete
import LeanPlayground.TwoTime.GaugeOrbit
import LeanPlayground.ConeGauge.Entropy.InternalTimeCoordinate

/-!
# Conditional bridge to ConeGauge internal-time coordinates

This file does not identify an `Sp(2, ℝ)` gauge parameter with physical time.
Instead, a caller supplies a constrained slice, a separating relational clock,
and, when desired, an explicit equality between that clock and the designated
pseudo-entropy reading.
-/

namespace LeanPlayground
namespace TwoTime

open ConeGauge

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/--
An injective parameterization of selected constrained representatives.

It does not assert that every `Sp2R` orbit is represented or that an orbit
meets the image exactly once.
-/
structure ConstrainedGaugeSlice (η : TwoTimeMetric V) (State : Type v) where
  representative : State → PhasePoint V
  constrained : ∀ state, SatisfiesSp2Constraints η (representative state)
  injective : Function.Injective representative

namespace ConstrainedGaugeSlice

/-- View every representative as a proof-carrying point on the constraint surface. -/
def constrainedRepresentative
    {η : TwoTimeMetric V} {State : Type v}
    (slice : ConstrainedGaugeSlice η State) (state : State) :
    ConstrainedPhasePoint η :=
  ⟨slice.representative state, slice.constrained state⟩

@[simp]
theorem constrainedRepresentative_coe
    {η : TwoTimeMetric V} {State : Type v}
    (slice : ConstrainedGaugeSlice η State) (state : State) :
    (slice.constrainedRepresentative state : PhasePoint V) =
      slice.representative state :=
  rfl

end ConstrainedGaugeSlice

/--
A relational clock on a supplied constrained slice.  The observable-clock pair
must separate states, matching `ConeGauge.InternalTimeCoordinate`.
-/
structure RelationalClockRealization (η : TwoTimeMetric V) (State : Type v) where
  slice : ConstrainedGaugeSlice η State
  observable : State → ℝ
  clock : PhasePoint V → ℝ
  separates :
    Function.Injective
      (fun state ↦ (observable state, clock (slice.representative state)))

namespace RelationalClockRealization

/-- Forget the two-time realization while retaining its internal-time chart. -/
def toInternalTimeCoordinate
    {η : TwoTimeMetric V} {State : Type v}
    (R : RelationalClockRealization η State) :
    InternalTimeCoordinate State where
  observable := R.observable
  reading := fun state ↦ R.clock (R.slice.representative state)
  separates := R.separates

@[simp]
theorem toInternalTimeCoordinate_observable
    {η : TwoTimeMetric V} {State : Type v}
    (R : RelationalClockRealization η State) (state : State) :
    R.toInternalTimeCoordinate.observable state = R.observable state :=
  rfl

@[simp]
theorem toInternalTimeCoordinate_reading
    {η : TwoTimeMetric V} {State : Type v}
    (R : RelationalClockRealization η State) (state : State) :
    R.toInternalTimeCoordinate.reading state =
      R.clock (R.slice.representative state) :=
  rfl

end RelationalClockRealization

/--
Explicit compatibility data between a relational two-time clock and
ConeGauge's pseudo-entropy reading.
-/
structure PseudoEntropyClockBridge (η : TwoTimeMetric V) (State : Type v)
    extends RelationalClockRealization η State where
  transition : State → TransitionState
  transition_injective : Function.Injective transition
  reading_eq : ∀ state,
    clock (slice.representative state) = InternalTimeReading (transition state)

namespace PseudoEntropyClockBridge

/-- Convert supplied compatibility data to the existing ConeGauge realization. -/
def toPseudoEntropyCoordinateRealization
    {η : TwoTimeMetric V} {State : Type v}
    (B : PseudoEntropyClockBridge η State) :
    PseudoEntropyCoordinateRealization State where
  coordinate := B.toRelationalClockRealization.toInternalTimeCoordinate
  transition := B.transition
  transition_injective := B.transition_injective
  reading_eq := B.reading_eq

theorem clock_eq_zero_iff_atInternalTimeOrigin
    {η : TwoTimeMetric V} {State : Type v}
    (B : PseudoEntropyClockBridge η State) (state : State) :
    B.clock (B.slice.representative state) = 0 ↔
      AtInternalTimeOrigin (B.transition state) := by
  simpa using
    (PseudoEntropyCoordinateRealization.coordinateReading_eq_zero_iff_atInternalTimeOrigin
      B.toPseudoEntropyCoordinateRealization state)

theorem clock_ne_zero_iff_hasNonzeroInternalTimeReading
    {η : TwoTimeMetric V} {State : Type v}
    (B : PseudoEntropyClockBridge η State) (state : State) :
    B.clock (B.slice.representative state) ≠ 0 ↔
      HasNonzeroInternalTimeReading (B.transition state) := by
  simpa using
    (PseudoEntropyCoordinateRealization.coordinateReading_ne_zero_iff_hasNonzeroInternalTimeReading
      B.toPseudoEntropyCoordinateRealization state)

end PseudoEntropyClockBridge

end TwoTime
end LeanPlayground

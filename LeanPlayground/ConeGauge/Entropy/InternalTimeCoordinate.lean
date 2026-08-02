/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Entropy.TransitionState

/-!
# Internal-time coordinates

An internal-time coordinate is structure on an entire state space.  Its time
reading need not be injective by itself: an auxiliary observable and the time
reading together must separate states.  In particular, a reading of zero is a
valid point on the origin section.
-/

namespace LeanPlayground
namespace ConeGauge

/-- A two-coordinate chart in which the second coordinate is internal time. -/
structure InternalTimeCoordinate (State : Type*) where
  observable : State → ℝ
  reading : State → ℝ
  separates : Function.Injective (fun state ↦ (observable state, reading state))

/-- A state space has an internal-time coordinate when such a chart exists. -/
def HasInternalTimeCoordinate (State : Type*) : Prop :=
  Nonempty (InternalTimeCoordinate State)

namespace InternalTimeCoordinate

/-- The coordinate pair associated with an internal-time chart. -/
def coordinateMap {State : Type*} (C : InternalTimeCoordinate State) :
    State → ℝ × ℝ :=
  fun state ↦ (C.observable state, C.reading state)

theorem coordinateMap_injective {State : Type*}
    (C : InternalTimeCoordinate State) : Function.Injective C.coordinateMap :=
  C.separates

/-- The standard coordinate chart on a pair of real coordinates. -/
def realPair : InternalTimeCoordinate (ℝ × ℝ) where
  observable := Prod.fst
  reading := Prod.snd
  separates := by
    intro p q h
    exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

@[simp]
theorem realPair_observable (p : ℝ × ℝ) :
    realPair.observable p = p.1 :=
  rfl

@[simp]
theorem realPair_reading (p : ℝ × ℝ) :
    realPair.reading p = p.2 :=
  rfl

theorem realPair_hasInternalTimeCoordinate :
    HasInternalTimeCoordinate (ℝ × ℝ) :=
  ⟨realPair⟩

/--
Two distinct states may both have reading zero while their observable
coordinates still separate them.
-/
theorem realPair_zero_readings_are_separated {a b : ℝ} (h : a ≠ b) :
    realPair.reading (a, 0) = 0 ∧
      realPair.reading (b, 0) = 0 ∧
      realPair.coordinateMap (a, 0) ≠ realPair.coordinateMap (b, 0) := by
  refine ⟨rfl, rfl, ?_⟩
  intro hp
  exact h (congrArg Prod.fst hp)

end InternalTimeCoordinate

/--
A realization ties an abstract internal-time coordinate to transition states.
The injective state map makes the relationship explicit, while `reading_eq`
identifies the coordinate reading with pseudo entropy's designated reading.
-/
structure PseudoEntropyCoordinateRealization (State : Type*) where
  coordinate : InternalTimeCoordinate State
  transition : State → TransitionState
  transition_injective : Function.Injective transition
  reading_eq : ∀ state,
    coordinate.reading state = InternalTimeReading (transition state)

namespace PseudoEntropyCoordinateRealization

theorem coordinateReading_eq_zero_iff_atInternalTimeOrigin
    {State : Type*} (R : PseudoEntropyCoordinateRealization State)
    (state : State) :
    R.coordinate.reading state = 0 ↔
      AtInternalTimeOrigin (R.transition state) := by
  rw [R.reading_eq state]
  rfl

theorem coordinateReading_ne_zero_iff_hasNonzeroInternalTimeReading
    {State : Type*} (R : PseudoEntropyCoordinateRealization State)
    (state : State) :
    R.coordinate.reading state ≠ 0 ↔
      HasNonzeroInternalTimeReading (R.transition state) := by
  rw [R.reading_eq state]
  rfl

end PseudoEntropyCoordinateRealization

/-- Embed the real coordinate plane into transition states. -/
def entropyPlaneTransition (p : ℝ × ℝ) : TransitionState where
  nonHermitian := False
  pseudoEntropy := ⟨p.1, p.2⟩

@[simp]
theorem internalTimeReading_entropyPlaneTransition (p : ℝ × ℝ) :
    InternalTimeReading (entropyPlaneTransition p) = p.2 :=
  rfl

/-- The real-pair coordinate realized by pseudo-entropy transition states. -/
def entropyPlaneCoordinateRealization :
    PseudoEntropyCoordinateRealization (ℝ × ℝ) where
  coordinate := InternalTimeCoordinate.realPair
  transition := entropyPlaneTransition
  transition_injective := by
    intro p q h
    apply Prod.ext
    · exact congrArg (fun τ : TransitionState ↦ τ.pseudoEntropy.re) h
    · exact congrArg (fun τ : TransitionState ↦ τ.pseudoEntropy.im) h
  reading_eq := fun _ ↦ rfl

/--
The concrete realization exists at a zero coordinate reading, and that reading
corresponds to the designated pseudo-entropy origin.
-/
theorem entropyPlane_zero_reading_has_coordinate_realization (a : ℝ) :
    ∃ R : PseudoEntropyCoordinateRealization (ℝ × ℝ),
      R.coordinate.reading (a, 0) = 0 ∧
        AtInternalTimeOrigin (R.transition (a, 0)) := by
  refine ⟨entropyPlaneCoordinateRealization, rfl, ?_⟩
  exact
    (PseudoEntropyCoordinateRealization.coordinateReading_eq_zero_iff_atInternalTimeOrigin
      entropyPlaneCoordinateRealization (a, 0)).mp rfl

/--
A concrete state can lie at reading zero while its state space still carries
an internal-time coordinate.
-/
theorem entropyPlane_origin_has_internal_time_coordinate (a : ℝ) :
    AtInternalTimeOrigin (entropyPlaneTransition (a, 0)) ∧
      HasInternalTimeCoordinate (ℝ × ℝ) := by
  constructor
  · exact
      (PseudoEntropyCoordinateRealization.coordinateReading_eq_zero_iff_atInternalTimeOrigin
        entropyPlaneCoordinateRealization (a, 0)).mp rfl
  · exact ⟨entropyPlaneCoordinateRealization.coordinate⟩

end ConeGauge
end LeanPlayground

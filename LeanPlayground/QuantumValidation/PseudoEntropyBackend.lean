/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Entropy.InternalTimeCoordinate
import LeanPlayground.ConeGauge.Entropy.InternalPhaseClock

/-!
# A backend-neutral pseudo-entropy validation contract

This module records the mathematical interface an external quantum library
must supply before the imaginary part of pseudo entropy can be evaluated.
It deliberately separates:

1. a normalized transition operator and its nonzero-overlap domain,
2. reduction to a subsystem and evaluation of `-Tr (τ log τ)`,
3. the resulting scalar reading,
4. an injective coordinate realization, and
5. a strictly progressing clock realization.

The last two layers are additional witnesses.  They are not consequences of a
single nonzero imaginary pseudo-entropy value.
-/

namespace LeanPlayground
namespace QuantumValidation

open ConeGauge

/--
Backend-neutral operations needed to evaluate pseudo entropy.

`normalizedTransition initial final h` represents
`|initial⟩⟨final| / ⟨final|initial⟩`; the proof `h` makes the nonzero-overlap
domain explicit.  `negTraceMulLog` is the backend operation representing
`-Tr (τ log τ)`, including whatever logarithm branch convention the backend
chooses.
-/
structure PseudoEntropyBackend (BoundaryState Operator : Type*) where
  overlap : BoundaryState → BoundaryState → ℂ
  normalizedTransition :
    (initial final : BoundaryState) →
      overlap initial final ≠ 0 → Operator
  reduced : Operator → Operator
  negTraceMulLog : Operator → ℂ
  nonHermitian : Operator → Prop

namespace PseudoEntropyBackend

variable {BoundaryState Operator : Type*}

/-- The reduced transition operator on which pseudo entropy is evaluated. -/
def reducedTransition (B : PseudoEntropyBackend BoundaryState Operator)
    (initial final : BoundaryState) (hOverlap : B.overlap initial final ≠ 0) :
    Operator :=
  B.reduced (B.normalizedTransition initial final hOverlap)

/-- The computed pseudo entropy `-Tr (τ_A log τ_A)`. -/
def pseudoEntropy (B : PseudoEntropyBackend BoundaryState Operator)
    (initial final : BoundaryState) (hOverlap : B.overlap initial final ≠ 0) :
    ℂ :=
  B.negTraceMulLog (B.reducedTransition initial final hOverlap)

/-- Export a backend computation to the conservative ConeGauge scalar layer. -/
def transitionState (B : PseudoEntropyBackend BoundaryState Operator)
    (initial final : BoundaryState) (hOverlap : B.overlap initial final ≠ 0) :
    TransitionState where
  nonHermitian := B.nonHermitian (B.reducedTransition initial final hOverlap)
  pseudoEntropy := B.pseudoEntropy initial final hOverlap

@[simp]
theorem transitionState_pseudoEntropy
    (B : PseudoEntropyBackend BoundaryState Operator)
    (initial final : BoundaryState) (hOverlap : B.overlap initial final ≠ 0) :
    (B.transitionState initial final hOverlap).pseudoEntropy =
      B.pseudoEntropy initial final hOverlap :=
  rfl

/--
The backend reading is exactly the imaginary part of its computed pseudo
entropy.  This establishes a scalar reading, not a coordinate or a clock.
-/
theorem internalTimeReading_eq_pseudoEntropy_im
    (B : PseudoEntropyBackend BoundaryState Operator)
    (initial final : BoundaryState) (hOverlap : B.overlap initial final ≠ 0) :
    InternalTimeReading (B.transitionState initial final hOverlap) =
      (B.pseudoEntropy initial final hOverlap).im :=
  rfl

theorem hasNonzeroInternalTimeReading_iff
    (B : PseudoEntropyBackend BoundaryState Operator)
    (initial final : BoundaryState) (hOverlap : B.overlap initial final ≠ 0) :
    HasNonzeroInternalTimeReading
        (B.transitionState initial final hOverlap) ↔
      (B.pseudoEntropy initial final hOverlap).im ≠ 0 :=
  Iff.rfl

theorem atInternalTimeOrigin_iff
    (B : PseudoEntropyBackend BoundaryState Operator)
    (initial final : BoundaryState) (hOverlap : B.overlap initial final ≠ 0) :
    AtInternalTimeOrigin (B.transitionState initial final hOverlap) ↔
      (B.pseudoEntropy initial final hOverlap).im = 0 :=
  Iff.rfl

end PseudoEntropyBackend

/-- Input data for one pseudo-entropy evaluation. -/
structure PseudoEntropySample {BoundaryState Operator : Type*}
    (B : PseudoEntropyBackend BoundaryState Operator) where
  initial : BoundaryState
  final : BoundaryState
  overlap_ne : B.overlap initial final ≠ 0

namespace PseudoEntropySample

variable {BoundaryState Operator : Type*}
variable {B : PseudoEntropyBackend BoundaryState Operator}

/-- Evaluate a sample as a conservative scalar transition state. -/
def transitionState (sample : PseudoEntropySample B) : TransitionState :=
  B.transitionState sample.initial sample.final sample.overlap_ne

end PseudoEntropySample

/--
A backend realization of a global internal-time coordinate.

Injectivity and the reading equation are explicit fields.  Merely evaluating
one sample, even with a nonzero imaginary part, does not construct this
structure.
-/
structure BackendCoordinateRealization
    {BoundaryState Operator : Type*}
    (B : PseudoEntropyBackend BoundaryState Operator) (Parameter : Type*) where
  coordinate : InternalTimeCoordinate Parameter
  sample : Parameter → PseudoEntropySample B
  transition_injective :
    Function.Injective (fun parameter ↦ (sample parameter).transitionState)
  reading_eq : ∀ parameter,
    coordinate.reading parameter =
      InternalTimeReading ((sample parameter).transitionState)

namespace BackendCoordinateRealization

variable {BoundaryState Operator Parameter : Type*}
variable {B : PseudoEntropyBackend BoundaryState Operator}

/-- Forget the backend data and obtain the core coordinate realization. -/
def toPseudoEntropyCoordinateRealization
    (R : BackendCoordinateRealization B Parameter) :
    PseudoEntropyCoordinateRealization Parameter where
  coordinate := R.coordinate
  transition := fun parameter ↦ (R.sample parameter).transitionState
  transition_injective := R.transition_injective
  reading_eq := R.reading_eq

end BackendCoordinateRealization

/--
A backend realization of a globally progressing phase clock.

The strictly monotone unwrapped clock is supplied as data; it is not inferred
from wrapped phase or from the imaginary part at one sample.
-/
structure BackendClockRealization
    {BoundaryState Operator : Type*}
    (B : PseudoEntropyBackend BoundaryState Operator)
    (Tick : Type*) [Preorder Tick] where
  clock : InternalPhaseClock Tick
  sample : Tick → PseudoEntropySample B
  reading_eq_unwrappedTime : ∀ tick,
    InternalTimeReading ((sample tick).transitionState) =
      clock.unwrappedTime tick

namespace BackendClockRealization

variable {BoundaryState Operator Tick : Type*}
variable {B : PseudoEntropyBackend BoundaryState Operator}
variable [Preorder Tick]

/-- Forget the backend data and obtain the core phase-clock realization. -/
def toPseudoEntropyClockRealization (R : BackendClockRealization B Tick) :
    PseudoEntropyClockRealization Tick where
  clock := R.clock
  trajectory := fun tick ↦ (R.sample tick).transitionState
  reading_eq_unwrappedTime := R.reading_eq_unwrappedTime

/-- Backend clock readings are strictly increasing because this was required. -/
theorem reading_strictMono (R : BackendClockRealization B Tick) :
    StrictMono
      (fun tick ↦ InternalTimeReading ((R.sample tick).transitionState)) :=
  R.toPseudoEntropyClockRealization.reading_strictMono

end BackendClockRealization

/--
Embedding an ordinary real-valued entropy into the complex scalar layer always
gives an origin reading.  In particular, a real von Neumann entropy cannot by
itself witness the imaginary pseudo-entropy proposal.
-/
def realEntropyTransition (nonHermitian : Prop) (entropy : ℝ) :
    TransitionState where
  nonHermitian := nonHermitian
  pseudoEntropy := entropy

@[simp]
theorem realEntropyTransition_atInternalTimeOrigin
    (nonHermitian : Prop) (entropy : ℝ) :
    AtInternalTimeOrigin (realEntropyTransition nonHermitian entropy) :=
  rfl

end QuantumValidation
end LeanPlayground

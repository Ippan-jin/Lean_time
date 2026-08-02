/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Entropy.PhaseCover

/-!
# Orientation reversal on the phase pullback cover

An odd wrapped phase satisfies `phase (transform x) = -phase x` under an
involution of its state space.  This file lifts that involution to the phase
pullback cover by negating real unwrapped time.

The lift conjugates the integer deck action by `k -> -k`.  This is the robust
orientation statement for loops and lifted trajectories.  No corresponding
formula is asserted for `PhaseCoverState.sheetNumber`: that coordinate uses a
normalized representative in `[0, phaseFullTurn)`, whose behavior under
negation includes a boundary-dependent offset.
-/

namespace LeanPlayground
namespace ConeGauge

noncomputable section

universe u v

/-- An involution of a state space under which a circle-valued phase is odd. -/
structure OddWrappedPhaseInvolution (State : Type u) where
  transform : State → State
  involutive : Function.Involutive transform
  wrappedPhase : State → PhaseCircle
  phase_odd : ∀ state, wrappedPhase (transform state) = -wrappedPhase state

namespace OddWrappedPhaseInvolution

variable {State : Type u}

/-- Projection to the additive phase circle commutes with real negation. -/
@[simp]
theorem canonicalLift_neg_real (time : ℝ) :
    canonicalLift (-time) = -canonicalLift time := by
  change (((-time : ℝ) : PhaseCircle)) = -((time : ℝ) : PhaseCircle)
  exact AddCircle.coe_neg (p := phaseFullTurn)

/-- Lift the odd state involution to the phase pullback cover. -/
def liftTransform (involution : OddWrappedPhaseInvolution State)
    (state : PhaseCoverState involution.wrappedPhase) :
    PhaseCoverState involution.wrappedPhase where
  base := involution.transform state.base
  unwrappedTime := -state.unwrappedTime
  projects := by
    rw [canonicalLift_neg_real, state.projects, involution.phase_odd]

@[simp]
theorem liftTransform_base (involution : OddWrappedPhaseInvolution State)
    (state : PhaseCoverState involution.wrappedPhase) :
    (involution.liftTransform state).base =
      involution.transform state.base :=
  rfl

@[simp]
theorem liftTransform_unwrappedTime
    (involution : OddWrappedPhaseInvolution State)
    (state : PhaseCoverState involution.wrappedPhase) :
    (involution.liftTransform state).unwrappedTime =
      -state.unwrappedTime :=
  rfl

/-- Applying the lifted orientation reversal twice restores the cover state. -/
@[simp]
theorem liftTransform_liftTransform
    (involution : OddWrappedPhaseInvolution State)
    (state : PhaseCoverState involution.wrappedPhase) :
    involution.liftTransform (involution.liftTransform state) = state := by
  apply PhaseCoverState.ext
  · exact involution.involutive state.base
  · simp

/-- The lifted transformation is itself an involution. -/
theorem liftTransform_involutive
    (involution : OddWrappedPhaseInvolution State) :
    Function.Involutive involution.liftTransform :=
  involution.liftTransform_liftTransform

/-- Orientation reversal conjugates a deck shift by `k` to a deck shift by
`-k`. -/
@[simp]
theorem liftTransform_deckShift
    (involution : OddWrappedPhaseInvolution State) (k : ℤ)
    (state : PhaseCoverState involution.wrappedPhase) :
    involution.liftTransform (PhaseCoverState.deckShift k state) =
      PhaseCoverState.deckShift (-k) (involution.liftTransform state) := by
  apply PhaseCoverState.ext
  · rfl
  · simp only [liftTransform_unwrappedTime,
      PhaseCoverState.deckShift_unwrappedTime, Int.cast_neg]
    ring

/-- An involution-fixed lifted state necessarily has zero unwrapped time. -/
theorem unwrappedTime_eq_zero_of_liftTransform_eq_self
    (involution : OddWrappedPhaseInvolution State)
    (state : PhaseCoverState involution.wrappedPhase)
    (hfixed : involution.liftTransform state = state) :
    state.unwrappedTime = 0 := by
  have htime := congrArg PhaseCoverState.unwrappedTime hfixed
  simp only [liftTransform_unwrappedTime] at htime
  linarith

/-! ## Endpoint and loop rules -/

/-- A deck displacement between two lifted endpoints changes sign after
orientation reversal.  In particular, this is the algebraic rule used for a
lifted loop endpoint with winding `k`. -/
theorem liftTransform_deckEndpoint
    (involution : OddWrappedPhaseInvolution State)
    (start finish : PhaseCoverState involution.wrappedPhase) (k : ℤ)
    (hfinish : finish = PhaseCoverState.deckShift k start) :
    involution.liftTransform finish =
      PhaseCoverState.deckShift (-k) (involution.liftTransform start) := by
  rw [hfinish, involution.liftTransform_deckShift]

/-- The signed endpoint rule is an equivalence, not merely a forward
implication. -/
theorem deckEndpoint_iff_liftTransform
    (involution : OddWrappedPhaseInvolution State)
    (start finish : PhaseCoverState involution.wrappedPhase) (k : ℤ) :
    finish = PhaseCoverState.deckShift k start ↔
      involution.liftTransform finish =
        PhaseCoverState.deckShift (-k) (involution.liftTransform start) := by
  constructor
  · exact involution.liftTransform_deckEndpoint start finish k
  · intro htransformed
    have h := congrArg involution.liftTransform htransformed
    simpa using h

/-! ## Pointwise rules for lifted trajectories -/

/-- Apply orientation reversal pointwise to an arbitrary lifted trajectory. -/
def trajectoryTransform (involution : OddWrappedPhaseInvolution State)
    {Tick : Type v}
    (trajectory : Tick → PhaseCoverState involution.wrappedPhase) :
    Tick → PhaseCoverState involution.wrappedPhase :=
  fun tick => involution.liftTransform (trajectory tick)

@[simp]
theorem trajectoryTransform_apply
    (involution : OddWrappedPhaseInvolution State) {Tick : Type v}
    (trajectory : Tick → PhaseCoverState involution.wrappedPhase)
    (tick : Tick) :
    involution.trajectoryTransform trajectory tick =
      involution.liftTransform (trajectory tick) :=
  rfl

@[simp]
theorem trajectoryTransform_base
    (involution : OddWrappedPhaseInvolution State) {Tick : Type v}
    (trajectory : Tick → PhaseCoverState involution.wrappedPhase)
    (tick : Tick) :
    (involution.trajectoryTransform trajectory tick).base =
      involution.transform (trajectory tick).base :=
  rfl

@[simp]
theorem trajectoryTransform_unwrappedTime
    (involution : OddWrappedPhaseInvolution State) {Tick : Type v}
    (trajectory : Tick → PhaseCoverState involution.wrappedPhase)
    (tick : Tick) :
    (involution.trajectoryTransform trajectory tick).unwrappedTime =
      -(trajectory tick).unwrappedTime :=
  rfl

/-- Pointwise transformation of trajectories is involutive. -/
@[simp]
theorem trajectoryTransform_trajectoryTransform
    (involution : OddWrappedPhaseInvolution State) {Tick : Type v}
    (trajectory : Tick → PhaseCoverState involution.wrappedPhase) :
    involution.trajectoryTransform
        (involution.trajectoryTransform trajectory) = trajectory := by
  funext tick
  simp [trajectoryTransform]

/-- Pointwise deck shifts along a trajectory acquire the opposite sheet
integer after orientation reversal. -/
theorem trajectoryTransform_deckShift
    (involution : OddWrappedPhaseInvolution State) {Tick : Type v}
    (trajectory : Tick → PhaseCoverState involution.wrappedPhase)
    (sheets : Tick → ℤ) :
    involution.trajectoryTransform
        (fun tick => PhaseCoverState.deckShift (sheets tick) (trajectory tick)) =
      fun tick => PhaseCoverState.deckShift (-sheets tick)
        (involution.trajectoryTransform trajectory tick) := by
  funext tick
  exact involution.liftTransform_deckShift (sheets tick) (trajectory tick)

/-- Negating unwrapped time converts a strictly increasing lifted trajectory
into a strictly decreasing one. -/
theorem trajectoryTransform_strictAnti_unwrappedTime
    (involution : OddWrappedPhaseInvolution State) {Tick : Type v}
    [Preorder Tick]
    (trajectory : Tick → PhaseCoverState involution.wrappedPhase)
    (hprogresses : StrictMono (fun tick => (trajectory tick).unwrappedTime)) :
    StrictAnti
      (fun tick =>
        (involution.trajectoryTransform trajectory tick).unwrappedTime) := by
  intro first second hlt
  simp only [trajectoryTransform_unwrappedTime]
  exact neg_lt_neg (hprogresses hlt)

end OddWrappedPhaseInvolution

/-! ## Reversal of an explicitly lifted loop -/

/--
Endpoint data for a concrete lifted loop.

The base path and its real lift are stored explicitly, together with the
pointwise projection equation and the integer deck displacement between the
lifted endpoints.  This avoids assuming that an arbitrary odd state
involution is continuous, while still providing the exact object needed to
reverse a lifted loop.
-/
structure OrientedLiftedLoop {State : Type u} [TopologicalSpace State]
    (orientation : OddWrappedPhaseInvolution State) where
  start : PhaseCoverState orientation.wrappedPhase
  finish : PhaseCoverState orientation.wrappedPhase
  basePath : Path start.base finish.base
  liftedPath : Path start.unwrappedTime finish.unwrappedTime
  projects : ∀ t,
    canonicalLift (liftedPath t) = orientation.wrappedPhase (basePath t)
  winding : ℤ
  endpoint_deck : finish = PhaseCoverState.deckShift winding start

namespace OrientedLiftedLoop

variable {State : Type u} [TopologicalSpace State]
  {orientation : OddWrappedPhaseInvolution State}

/-- The deck endpoint equation makes the stored base path a loop. -/
theorem finish_base_eq_start_base (loop : OrientedLiftedLoop orientation) :
    loop.finish.base = loop.start.base := by
  have hbase := congrArg PhaseCoverState.base loop.endpoint_deck
  simpa using hbase

/-- Real displacement between the two endpoints of the lifted path. -/
def unwrappedIncrement (loop : OrientedLiftedLoop orientation) : ℝ :=
  loop.finish.unwrappedTime - loop.start.unwrappedTime

/-- Endpoint deck displacement and real-time displacement carry the same
integer winding information. -/
theorem unwrappedIncrement_eq_fullTurn_mul
    (loop : OrientedLiftedLoop orientation) :
    loop.unwrappedIncrement = phaseFullTurn * (loop.winding : ℝ) := by
  have htime := congrArg PhaseCoverState.unwrappedTime loop.endpoint_deck
  simp only [PhaseCoverState.deckShift_unwrappedTime] at htime
  unfold unwrappedIncrement
  linarith

/-- Reverse both the base path and its real lift.  The endpoint deck integer
must consequently be negated. -/
def reverse (loop : OrientedLiftedLoop orientation) :
    OrientedLiftedLoop orientation where
  start := loop.finish
  finish := loop.start
  basePath := loop.basePath.symm
  liftedPath := loop.liftedPath.symm
  projects := fun t => loop.projects (unitInterval.symm t)
  winding := -loop.winding
  endpoint_deck := by
    calc
      loop.start = PhaseCoverState.deckShift 0 loop.start :=
        (PhaseCoverState.deckShift_zero loop.start).symm
      _ = PhaseCoverState.deckShift ((-loop.winding) + loop.winding)
          loop.start := by simp
      _ = PhaseCoverState.deckShift (-loop.winding)
          (PhaseCoverState.deckShift loop.winding loop.start) :=
        PhaseCoverState.deckShift_add (-loop.winding) loop.winding loop.start
      _ = PhaseCoverState.deckShift (-loop.winding) loop.finish :=
        congrArg (PhaseCoverState.deckShift (-loop.winding))
          loop.endpoint_deck.symm

@[simp]
theorem reverse_start (loop : OrientedLiftedLoop orientation) :
    loop.reverse.start = loop.finish :=
  rfl

@[simp]
theorem reverse_finish (loop : OrientedLiftedLoop orientation) :
    loop.reverse.finish = loop.start :=
  rfl

@[simp]
theorem reverse_basePath (loop : OrientedLiftedLoop orientation) :
    loop.reverse.basePath = loop.basePath.symm :=
  rfl

@[simp]
theorem reverse_liftedPath (loop : OrientedLiftedLoop orientation) :
    loop.reverse.liftedPath = loop.liftedPath.symm :=
  rfl

/-- Reversing a lifted loop negates its winding. -/
@[simp]
theorem reverse_winding (loop : OrientedLiftedLoop orientation) :
    loop.reverse.winding = -loop.winding :=
  rfl

/-- Reversing a lifted loop negates its real unwrapped-time increment. -/
@[simp]
theorem reverse_unwrappedIncrement
    (loop : OrientedLiftedLoop orientation) :
    loop.reverse.unwrappedIncrement = -loop.unwrappedIncrement := by
  simp [unwrappedIncrement, reverse]

/-- The reversed loop remains compatible with the full-turn normalization of
its (now negated) winding. -/
theorem reverse_unwrappedIncrement_eq_fullTurn_mul
    (loop : OrientedLiftedLoop orientation) :
    loop.reverse.unwrappedIncrement =
      phaseFullTurn * (loop.reverse.winding : ℝ) :=
  loop.reverse.unwrappedIncrement_eq_fullTurn_mul

end OrientedLiftedLoop

/-- Reversal of an actual path homotopy class negates its transport winding.
This specializes the general phase-cover theorem under the terminology used
for oriented phase reversal. -/
theorem loopWinding_reverse {State : Type u} [TopologicalSpace State]
    (phase : ContinuousWrappedPhase State) {base : State}
    (loop : Path.Homotopic.Quotient base base)
    (start : PhaseCoverState phase) (hbase : start.base = base) :
    phase.loopWinding loop.symm start hbase =
      -phase.loopWinding loop start hbase :=
  phase.loopWinding_symm loop start hbase

end

end ConeGauge
end LeanPlayground

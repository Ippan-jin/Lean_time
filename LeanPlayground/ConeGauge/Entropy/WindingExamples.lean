/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Entropy.LocalPhaseAtlas

/-!
# Concrete winding examples

Small models exercising the phase pullback cover and local phase atlas APIs.
The two-chart example makes the atlas sign convention explicit:

`theta_true = theta_false + phaseFullTurn * (-1)`

and therefore a change from `false` to `true` changes winding from `0` to
`1`, leaving unwrapped time fixed.
-/

namespace LeanPlayground
namespace ConeGauge
namespace WindingExamples

noncomputable section

/-! ## A nontrivial deck shift -/

/-- The constant wrapped phase at zero on a one-point state space. -/
def unitWrappedPhase : Unit → PhaseCircle :=
  fun _ => canonicalLift 0

/-- The zero-time point over the constant unit phase. -/
def unitPhaseOrigin : PhaseCoverState unitWrappedPhase where
  base := ()
  unwrappedTime := 0
  projects := rfl

/-- One positive turn in the fiber over `unitPhaseOrigin`. -/
def oneDeckShift : PhaseCoverState unitWrappedPhase :=
  PhaseCoverState.deckShift 1 unitPhaseOrigin

@[simp]
theorem oneDeckShift_base : oneDeckShift.base = unitPhaseOrigin.base :=
  rfl

/-- The deck action leaves the wrapped phase unchanged. -/
@[simp]
theorem oneDeckShift_wrapped :
    canonicalLift oneDeckShift.unwrappedTime =
      canonicalLift unitPhaseOrigin.unwrappedTime := by
  change canonicalLift (0 + phaseFullTurn * ((1 : ℤ) : ℝ)) =
    canonicalLift 0
  rw [canonicalLift_add_fullTurn_mul_int]

/-- One deck step adds exactly one full turn to real unwrapped time. -/
@[simp]
theorem oneDeckShift_unwrappedTime :
    oneDeckShift.unwrappedTime =
      unitPhaseOrigin.unwrappedTime + phaseFullTurn := by
  norm_num [oneDeckShift, unitPhaseOrigin]

/-- Although its base and wrapped phase agree, the one-step deck shift is a
different point of the pullback cover. -/
theorem oneDeckShift_ne_origin : oneDeckShift ≠ unitPhaseOrigin := by
  intro h
  have hone : (1 : ℤ) = 0 :=
    (PhaseCoverState.deckShift_eq_self_iff 1 unitPhaseOrigin).mp h
  norm_num at hone

/-! ## A two-patch local phase atlas -/

/-- A representative at `3*pi/2`. -/
def twoPatchBaseLift : ℝ :=
  3 * Real.pi / 2

/-- The `true` chart uses the representative one turn below the `false`
chart. -/
def twoPatchOffset : Bool → ℤ
  | false => 0
  | true => -1

/-- A two-chart atlas on a one-point state space.  Both charts cover the
point, but select the representatives `3*pi/2` and `-pi/2`. -/
def twoPatchAtlas : LocalPhaseAtlas Unit Bool where
  domain := fun _ => Set.univ
  covers := fun _ => ⟨false, Set.mem_univ ()⟩
  wrappedPhase := fun _ => canonicalLift twoPatchBaseLift
  localLift := fun patch _ =>
    twoPatchBaseLift + phaseFullTurn * (twoPatchOffset patch : ℝ)
  localLift_projects := by
    intro patch state
    rw [canonicalLift_add_fullTurn_mul_int]
  transition := fun i j _ => twoPatchOffset j - twoPatchOffset i
  lift_change := by
    intro i j state hi hj
    push_cast
    ring

/-- The unique point belongs to either chart. -/
def twoPatchMem (patch : Bool) : () ∈ twoPatchAtlas.domain patch := by
  simp [twoPatchAtlas]

@[simp]
theorem twoPatch_transition_false_true :
    twoPatchAtlas.transition false true () = -1 := by
  norm_num [twoPatchAtlas, twoPatchOffset]

@[simp]
theorem twoPatch_false_localLift :
    twoPatchAtlas.localLift false ⟨(), twoPatchMem false⟩ =
      3 * Real.pi / 2 := by
  simp [twoPatchAtlas, twoPatchOffset, twoPatchBaseLift]

@[simp]
theorem twoPatch_true_localLift :
    twoPatchAtlas.localLift true ⟨(), twoPatchMem true⟩ =
      -Real.pi / 2 := by
  simp [twoPatchAtlas, twoPatchOffset, twoPatchBaseLift, phaseFullTurn]
  ring

/-- Atlas coordinates in the `false` chart with winding zero. -/
def falsePatchState : AtlasLiftedState twoPatchAtlas where
  base := ()
  patch := false
  mem_domain := twoPatchMem false
  winding := 0

/-- Change the preceding state to the `true` chart. -/
def truePatchState : AtlasLiftedState twoPatchAtlas :=
  falsePatchState.changePatch true (twoPatchMem true)

@[simp]
theorem falsePatchState_winding : falsePatchState.winding = 0 :=
  rfl

@[simp]
theorem truePatchState_winding : truePatchState.winding = 1 := by
  norm_num [truePatchState, falsePatchState, AtlasLiftedState.changePatch,
    twoPatchAtlas, twoPatchOffset]

/-- The representative changes by one turn and winding compensates it, so the
real unwrapped time is unchanged. -/
@[simp]
theorem twoPatch_unwrappedTime_agrees :
    truePatchState.unwrappedTime = falsePatchState.unwrappedTime := by
  exact falsePatchState.unwrappedTime_changePatch true (twoPatchMem true)

/-- The local product description really is equivalent to the appropriate
fiber of the phase pullback cover. -/
def falsePatchPhaseCoverEquiv :
    twoPatchAtlas.PatchCoordinates false ≃
      twoPatchAtlas.PatchPhaseCoverFiber false :=
  twoPatchAtlas.patchPhaseCoverEquiv false

/-- The same fiber equivalence is available in the second chart. -/
def truePatchPhaseCoverEquiv :
    twoPatchAtlas.PatchCoordinates true ≃
      twoPatchAtlas.PatchPhaseCoverFiber true :=
  twoPatchAtlas.patchPhaseCoverEquiv true

/-! ## Natural winding as a lifted trajectory -/

/-- The elementary natural winding trajectory over the one-point state space.
At tick `n` it is the `n`-fold deck shift of the origin. -/
def naturalWindingLiftedTrajectory (tick : ℕ) :
    PhaseCoverState unitWrappedPhase :=
  PhaseCoverState.deckShift (tick : ℤ) unitPhaseOrigin

/-- The deck integer used by the lifted trajectory is exactly the winding
stored by `InternalPhaseClock.naturalWinding`. -/
theorem naturalWindingLiftedTrajectory_eq_clockDeckShift (tick : ℕ) :
    naturalWindingLiftedTrajectory tick =
      PhaseCoverState.deckShift
        (InternalPhaseClock.naturalWinding.winding tick) unitPhaseOrigin :=
  rfl

/-- The lifted trajectory's real time agrees pointwise with the existing
natural-winding internal clock. -/
@[simp]
theorem naturalWindingLiftedTrajectory_unwrappedTime (tick : ℕ) :
    (naturalWindingLiftedTrajectory tick).unwrappedTime =
      InternalPhaseClock.naturalWinding.unwrappedTime tick := by
  simp [naturalWindingLiftedTrajectory, unitPhaseOrigin,
    InternalPhaseClock.naturalWinding]

/-- Zero is already the normalized representative of the zero wrapped
phase. -/
@[simp]
theorem normalizedRepresentative_canonicalLift_zero :
    PhaseCoverState.normalizedRepresentative (canonicalLift 0) = 0 := by
  unfold PhaseCoverState.normalizedRepresentative canonicalLift
  rw [AddCircle.equivIco_coe_eq]
  exact ⟨le_rfl, by simpa using phaseFullTurn_pos⟩

/-- The natural winding samples also form a certified progressing phase
trajectory. -/
def naturalWindingProgressingTrajectory :
    ProgressingPhaseTrajectory unitWrappedPhase ℕ where
  liftedState := naturalWindingLiftedTrajectory
  progresses := by
    simpa only [ProgressingPhaseTrajectory.unwrappedTime,
      naturalWindingLiftedTrajectory_unwrappedTime] using
      InternalPhaseClock.naturalWinding.progresses

/-- The progressing trajectory recovers the normalized phase of the existing
natural-winding clock. -/
@[simp]
theorem naturalWindingProgressingTrajectory_normalizedPhase (tick : ℕ) :
    naturalWindingProgressingTrajectory.toInternalPhaseClock.normalizedPhase
        tick =
      InternalPhaseClock.naturalWinding.normalizedPhase tick := by
  change
    PhaseCoverState.normalizedRepresentative
        (unitWrappedPhase (naturalWindingLiftedTrajectory tick).base) = 0
  simp [unitWrappedPhase]

/-- The sheet coordinate of the progressing trajectory is the natural-number
winding stored by the existing clock. -/
@[simp]
theorem naturalWindingProgressingTrajectory_winding (tick : ℕ) :
    naturalWindingProgressingTrajectory.toInternalPhaseClock.winding tick =
      InternalPhaseClock.naturalWinding.winding tick := by
  rw [ProgressingPhaseTrajectory.toInternalPhaseClock_winding]
  change
    (naturalWindingProgressingTrajectory.coverState tick).sheetNumber =
      (tick : ℤ)
  symm
  apply PhaseCoverState.sheetNumber_unique
  simp [ProgressingPhaseTrajectory.coverState,
    naturalWindingProgressingTrajectory, naturalWindingLiftedTrajectory,
    unitPhaseOrigin, unitWrappedPhase]

/-- The progressing trajectory also recovers the existing clock's unwrapped
time pointwise. -/
@[simp]
theorem naturalWindingProgressingTrajectory_time (tick : ℕ) :
    naturalWindingProgressingTrajectory.toInternalPhaseClock.unwrappedTime
        tick =
      InternalPhaseClock.naturalWinding.unwrappedTime tick :=
  naturalWindingLiftedTrajectory_unwrappedTime tick

/-! ## A periodic lift with one unit of winding per period -/

/-- A toy periodic phase lift: every successor tick has the same wrapped
phase and one additional full turn of unwrapped time. -/
def naturalWindingPeriodicLift : PeriodicPhaseLift Unit ℕ where
  wrappedPhase := unitWrappedPhase
  baseTrajectory := fun _ => ()
  unwrappedTime := fun tick => phaseFullTurn * (tick : ℝ)
  periodShift := Nat.succ
  windingPerPeriod := 1
  projects := by
    intro tick
    simpa using canonicalLift_add_fullTurn_mul_int 0 (tick : ℤ)
  base_periodic := fun _ => rfl
  unwrapped_periodic := by
    intro tick
    norm_num [Nat.cast_succ]
    ring

@[simp]
theorem naturalWindingPeriodicLift_windingPerPeriod :
    naturalWindingPeriodicLift.windingPerPeriod = 1 :=
  rfl

/-- The base wrapped phase is periodic under the selected successor shift. -/
@[simp]
theorem naturalWindingPeriodicLift_wrapped_periodic (tick : ℕ) :
    naturalWindingPeriodicLift.wrappedSample
        (naturalWindingPeriodicLift.periodShift tick) =
      naturalWindingPeriodicLift.wrappedSample tick :=
  naturalWindingPeriodicLift.wrappedSample_periodShift tick

/-- The underlying state really returns to the same base point. -/
@[simp]
theorem naturalWindingPeriodicLift_base_periodic (tick : ℕ) :
    naturalWindingPeriodicLift.baseTrajectory
        (naturalWindingPeriodicLift.periodShift tick) =
      naturalWindingPeriodicLift.baseTrajectory tick :=
  naturalWindingPeriodicLift.base_periodic tick

/-- Every selected period increases unwrapped time by exactly one full turn. -/
@[simp]
theorem naturalWindingPeriodicLift_time_increment (tick : ℕ) :
    naturalWindingPeriodicLift.unwrappedTime
        (naturalWindingPeriodicLift.periodShift tick) =
      naturalWindingPeriodicLift.unwrappedTime tick + phaseFullTurn := by
  simpa using naturalWindingPeriodicLift.unwrapped_periodic tick

/-- At cover-state level, period advance is exactly one deck shift over the
same base state. -/
theorem naturalWindingPeriodicLift_cover_deckShift (tick : ℕ) :
    naturalWindingPeriodicLift.coverState
        (naturalWindingPeriodicLift.periodShift tick) =
      PhaseCoverState.deckShift 1
        (naturalWindingPeriodicLift.coverState tick) :=
  naturalWindingPeriodicLift.coverState_periodShift tick

/-- The base is periodic, but the history-resolving cover state does not
close after one positive-winding period. -/
theorem naturalWindingPeriodicLift_cover_ne (tick : ℕ) :
    naturalWindingPeriodicLift.coverState
        (naturalWindingPeriodicLift.periodShift tick) ≠
      naturalWindingPeriodicLift.coverState tick := by
  apply naturalWindingPeriodicLift.coverState_periodShift_ne tick
  norm_num

/-- One positive winding per period strictly advances internal time. -/
theorem naturalWindingPeriodicLift_time_progresses (tick : ℕ) :
    naturalWindingPeriodicLift.unwrappedTime tick <
      naturalWindingPeriodicLift.unwrappedTime
        (naturalWindingPeriodicLift.periodShift tick) := by
  apply naturalWindingPeriodicLift.unwrappedTime_lt_periodShift tick
  norm_num

end

end WindingExamples
end ConeGauge
end LeanPlayground

/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Entropy.WindingExamples

/-!
# Public specifications for winding-resolved internal time

These statements collect the guardrails exercised by the phase pullback
cover, local atlas, and progressing-clock examples.  In particular, the
algebraic failure to descend through wrapped phase and the topological
obstruction from a nonzero loop winding remain distinct theorems.
-/

namespace LeanPlayground
namespace ConeGauge

noncomputable section

open WindingExamples

/-- The normalized `[0, 2π)` representative selects the zero sheet over any
base state. -/
theorem specification_normalizedLift_zeroSheet
    {State : Type*} (phase : State → PhaseCircle) (base : State) :
    (PhaseCoverState.normalizedLift phase base).unwrappedTime =
        PhaseCoverState.normalizedRepresentative (phase base) ∧
      (PhaseCoverState.normalizedLift phase base).sheetNumber = 0 :=
  ⟨PhaseCoverState.normalizedLift_unwrappedTime phase base,
    PhaseCoverState.sheetNumber_normalizedLift phase base⟩

/-- One deck step preserves the base and wrapped phase but changes real time. -/
theorem specification_oneDeckShift_keeps_base_not_time :
    oneDeckShift.base = unitPhaseOrigin.base ∧
      canonicalLift oneDeckShift.unwrappedTime =
        canonicalLift unitPhaseOrigin.unwrappedTime ∧
      oneDeckShift.unwrappedTime =
        unitPhaseOrigin.unwrappedTime + phaseFullTurn ∧
      oneDeckShift ≠ unitPhaseOrigin :=
  ⟨oneDeckShift_base, oneDeckShift_wrapped,
    oneDeckShift_unwrappedTime, oneDeckShift_ne_origin⟩

/-- The explicit two-patch model realizes the transition/winding sign
convention and gives one patch-independent unwrapped time. -/
theorem specification_twoPatch_winding_compensation :
    twoPatchAtlas.transition false true () = -1 ∧
      twoPatchAtlas.localLift false ⟨(), twoPatchMem false⟩ =
        3 * Real.pi / 2 ∧
      twoPatchAtlas.localLift true ⟨(), twoPatchMem true⟩ =
        -Real.pi / 2 ∧
      truePatchState.winding = 1 ∧
      truePatchState.unwrappedTime = falsePatchState.unwrappedTime :=
  ⟨twoPatch_transition_false_true, twoPatch_false_localLift,
    twoPatch_true_localLift, truePatchState_winding,
    twoPatch_unwrappedTime_agrees⟩

/-- The natural lifted trajectory reconstructs the existing internal phase
clock's winding and real time. -/
theorem specification_naturalWinding_recovers_clock (tick : ℕ) :
    naturalWindingProgressingTrajectory.toInternalPhaseClock.winding tick =
        InternalPhaseClock.naturalWinding.winding tick ∧
      naturalWindingProgressingTrajectory.toInternalPhaseClock.unwrappedTime tick =
        InternalPhaseClock.naturalWinding.unwrappedTime tick :=
  ⟨naturalWindingProgressingTrajectory_winding tick,
    naturalWindingProgressingTrajectory_time tick⟩

/-- The underlying state and wrapped phase are periodic, while one nonzero
deck step keeps the history-resolving state open and advances real time. -/
theorem specification_periodicWrapped_progressingLift (tick : ℕ) :
    naturalWindingPeriodicLift.baseTrajectory
          (naturalWindingPeriodicLift.periodShift tick) =
        naturalWindingPeriodicLift.baseTrajectory tick ∧
      naturalWindingPeriodicLift.wrappedSample
          (naturalWindingPeriodicLift.periodShift tick) =
        naturalWindingPeriodicLift.wrappedSample tick ∧
      naturalWindingPeriodicLift.coverState
          (naturalWindingPeriodicLift.periodShift tick) ≠
        naturalWindingPeriodicLift.coverState tick ∧
      naturalWindingPeriodicLift.unwrappedTime
          (naturalWindingPeriodicLift.periodShift tick) =
        naturalWindingPeriodicLift.unwrappedTime tick + phaseFullTurn :=
  ⟨naturalWindingPeriodicLift_base_periodic tick,
    naturalWindingPeriodicLift_wrapped_periodic tick,
    naturalWindingPeriodicLift_cover_ne tick,
    naturalWindingPeriodicLift_time_increment tick⟩

/-- Real unwrapped time cannot be reconstructed as an observable of wrapped
phase alone. -/
theorem specification_unwrappedTime_does_not_descend
    {State : Type*} {phase : State → PhaseCircle}
    (state : PhaseCoverState phase) :
    ¬ FactorsThroughWrappedPhase
      (fun lifted : PhaseCoverState phase ↦ lifted.unwrappedTime) :=
  unwrappedTime_not_factorsThroughWrappedPhase state

/-- More strongly, unwrapped time cannot factor through the base-state
projection: different history sheets over the same state have different real
times. -/
theorem specification_unwrappedTime_does_not_factorThroughBase
    {State : Type*} {phase : State → PhaseCircle}
    (state : PhaseCoverState phase) :
    ¬ FactorsThroughBase
      (fun lifted : PhaseCoverState phase ↦ lifted.unwrappedTime) :=
  unwrappedTime_not_factorsThroughBase state

/-- Reversing a loop reverses its integer history winding. -/
theorem specification_loop_reversal_negates_winding
    {State : Type*} [TopologicalSpace State]
    (phase : ContinuousWrappedPhase State) {base : State}
    (loop : Path.Homotopic.Quotient base base)
    (start : PhaseCoverState phase) (hbase : start.base = base) :
    phase.loopWinding loop.symm start hbase =
      -phase.loopWinding loop start hbase :=
  phase.loopWinding_symm loop start hbase

/-- Concatenated loop histories add using one fixed initial sheet. -/
theorem specification_loopWinding_additive
    {State : Type*} [TopologicalSpace State]
    (phase : ContinuousWrappedPhase State) {base : State}
    (first second : Path.Homotopic.Quotient base base)
    (start : PhaseCoverState phase) (hbase : start.base = base) :
    phase.loopWinding (first.trans second) start hbase =
      phase.loopWinding first start hbase +
        phase.loopWinding second start hbase :=
  phase.loopWinding_trans_sameStart first second start hbase

/-- Any certified nonzero loop winding rules out a continuous global lift. -/
theorem specification_nonzeroWinding_no_continuousGlobalLift
    {State : Type*} [TopologicalSpace State]
    (phase : ContinuousWrappedPhase State) {base : State}
    (loop : Path.Homotopic.Quotient base base)
    (start : PhaseCoverState phase) (hbase : start.base = base)
    (hwinding : phase.loopWinding loop start hbase ≠ 0) :
    ¬ Nonempty (ContinuousGlobalPhaseLift phase) :=
  ContinuousGlobalPhaseLift.not_nonempty_of_loopWinding_ne_zero
    phase loop start hbase hwinding

/-- On a connected, locally path-connected state space, a continuous real
lift exists exactly when one (equivalently every) initial sheet has zero
winding on every based loop. -/
theorem specification_globalLift_iff_zeroWinding
    {State : Type*} [TopologicalSpace State]
    [PathConnectedSpace State] [LocPathConnectedSpace State]
    (phase : ContinuousWrappedPhase State) :
    Nonempty (ContinuousGlobalPhaseLift phase) ↔
      ∃ start : PhaseCoverState phase,
        ∀ loop : Path.Homotopic.Quotient start.base start.base,
          phase.loopWinding loop start rfl = 0 :=
  phase.nonempty_globalLift_iff_exists_zeroWinding

/-- With a prescribed initial sheet, based global lifting is equivalent to
zero winding for every loop based at that exact lifted point. -/
theorem specification_basedGlobalLift_iff_zeroWinding
    {State : Type*} [TopologicalSpace State]
    [PathConnectedSpace State] [LocPathConnectedSpace State]
    (phase : ContinuousWrappedPhase State) (start : PhaseCoverState phase) :
    Nonempty (BasedContinuousGlobalPhaseLift phase start) ↔
      ∀ loop : Path.Homotopic.Quotient start.base start.base,
        phase.loopWinding loop start rfl = 0 :=
  phase.nonempty_basedGlobalLift_iff_zeroWinding start

/-- Integer chart transitions obey the additive three-chart cocycle law. -/
theorem specification_atlas_transition_cocycle
    {State Patch : Type*} (atlas : LocalPhaseAtlas State Patch)
    (i j k : Patch) (state : State)
    (hi : state ∈ atlas.domain i) (hj : state ∈ atlas.domain j)
    (hk : state ∈ atlas.domain k) :
    atlas.transition i k state =
      atlas.transition i j state + atlas.transition j k state :=
  atlas.transition_cocycle i j k state hi hj hk

/-- Successive compensated patch changes compose to the direct change. -/
theorem specification_atlas_patchChanges_compose
    {State Patch : Type*} {atlas : LocalPhaseAtlas State Patch}
    (lifted : AtlasLiftedState atlas) (middle final : Patch)
    (hmiddle : lifted.base ∈ atlas.domain middle)
    (hfinal : lifted.base ∈ atlas.domain final) :
    (lifted.changePatch middle hmiddle).changePatch final hfinal =
      lifted.changePatch final hfinal :=
  lifted.changePatch_changePatch middle final hmiddle hfinal

/-- Integer retrivialization preserves both real time and the represented
point of the phase pullback cover. -/
theorem specification_atlas_gauge_invariant
    {State Patch : Type*} {atlas : LocalPhaseAtlas State Patch}
    (shift : Patch → State → ℤ) (lifted : AtlasLiftedState atlas) :
    (lifted.gaugeChange shift).unwrappedTime = lifted.unwrappedTime ∧
      (lifted.gaugeChange shift).toPhaseCover = lifted.toPhaseCover :=
  ⟨lifted.unwrappedTime_gaugeChange shift,
    lifted.toPhaseCover_gaugeChange shift⟩

/-- The standard positively oriented loop on the phase circle has winding
exactly one. -/
theorem specification_phaseCircle_generator_winding :
    identityWrappedPhase.loopWinding
      (.mk phaseCircleGeneratorLoop) phaseCircleGeneratorStart rfl = 1 :=
  phaseCircleGeneratorLoop_winding

/-- Reversing the standard generator produces winding minus one. -/
theorem specification_phaseCircle_generator_reverse_winding :
    identityWrappedPhase.loopWinding
      (Path.Homotopic.Quotient.mk phaseCircleGeneratorLoop).symm
        phaseCircleGeneratorStart rfl = -1 := by
  rw [identityWrappedPhase.loopWinding_symm,
    phaseCircleGeneratorLoop_winding]

/-- The generator obstruction rules out a continuous real lift of the
identity phase observable on the circle. -/
theorem specification_identityWrappedPhase_no_globalLift :
    ¬ Nonempty (ContinuousGlobalPhaseLift identityWrappedPhase) :=
  identityWrappedPhase_no_globalLift

#print axioms specification_oneDeckShift_keeps_base_not_time
#print axioms specification_normalizedLift_zeroSheet
#print axioms specification_twoPatch_winding_compensation
#print axioms specification_naturalWinding_recovers_clock
#print axioms specification_periodicWrapped_progressingLift
#print axioms specification_unwrappedTime_does_not_descend
#print axioms specification_unwrappedTime_does_not_factorThroughBase
#print axioms specification_loop_reversal_negates_winding
#print axioms specification_loopWinding_additive
#print axioms specification_nonzeroWinding_no_continuousGlobalLift
#print axioms specification_globalLift_iff_zeroWinding
#print axioms specification_basedGlobalLift_iff_zeroWinding
#print axioms specification_atlas_transition_cocycle
#print axioms specification_atlas_patchChanges_compose
#print axioms specification_atlas_gauge_invariant
#print axioms specification_phaseCircle_generator_winding
#print axioms specification_phaseCircle_generator_reverse_winding
#print axioms specification_identityWrappedPhase_no_globalLift

end

end ConeGauge
end LeanPlayground

/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.QuantumValidation.WindingPseudoEntropyBridge
import LeanPlayground.QuantumValidation.PhotonicImaginaryGaugeBridge

/-!
# A one-chart winding pseudo-entropy example

The local atlas in this file has one state, one chart, zero wrapped phase,
zero local lift, and zero transition function.  Its nontrivial information is
the integral winding.  The coalesced photonic spectrum starts with real pseudo
entropy on the right-half-plane branch; moving to winding one selects branch
`shift (-1)` and raises the unwrapped imaginary reading by one full turn.
-/

namespace LeanPlayground
namespace QuantumValidation
namespace WindingExamples

noncomputable section

open ConeGauge
open PhotonicImaginaryGaugeBridge

/-- The one-state, one-patch atlas with identically zero local phase data. -/
def zeroLocalAtlas : LocalPhaseAtlas Unit Unit where
  domain := fun _ ↦ Set.univ
  covers := fun state ↦ ⟨(), Set.mem_univ state⟩
  wrappedPhase := fun _ ↦ 0
  localLift := fun _ _ ↦ 0
  localLift_projects := by
    intro patch state
    simp [canonicalLift]
  transition := fun _ _ _ ↦ 0
  lift_change := by
    intro i j state hi hj
    simp

/-- Zero-sheet presentation of the unique base state. -/
def windingZero : AtlasLiftedState zeroLocalAtlas where
  base := ()
  patch := ()
  mem_domain := Set.mem_univ ()
  winding := 0

/-- One-sheet presentation of the same wrapped base state. -/
def windingOne : AtlasLiftedState zeroLocalAtlas where
  base := ()
  patch := ()
  mem_domain := Set.mem_univ ()
  winding := 1

/-- The coalesced photonic spectrum lies in the open right half-plane. -/
theorem coalescedSpectrum_in_rightHalfPlane :
    coalescedSpectrum.InDomain rightHalfPlaneLogBranch := by
  constructor <;>
    norm_num [ReducedSpectrum2.InDomain, coalescedSpectrum,
      rightHalfPlaneLogBranch, LogBranch.rightHalfPlane]

/-- Realize the zero local phase by the coalesced photonic spectrum. -/
def coalescedAtlasRealization :
    PseudoEntropyPhaseAtlasRealization zeroLocalAtlas where
  spectrum := fun _ ↦ coalescedSpectrum
  branch := fun _ ↦ rightHalfPlaneLogBranch
  inDomain := by
    intro patch state hstate
    exact coalescedSpectrum_in_rightHalfPlane
  localLift_eq_entropy_im := by
    intro patch state hstate
    change 0 =
      (spectralPseudoEntropy rightHalfPlaneLogBranch coalescedSpectrum).im
    have h := coalescedSpectrum_atInternalTimeOrigin
    change
      (spectralPseudoEntropy rightHalfPlaneLogBranch coalescedSpectrum).im = 0 at h
    exact h.symm
  branch_change_first := by
    intro i j state hi hj
    simp [zeroLocalAtlas]
  branch_change_second := by
    intro i j state hi hj
    simp [zeroLocalAtlas]

/-- Winding one selects the logarithm branch shifted by `-1`. -/
@[simp]
theorem selectedBranch_windingOne :
    coalescedAtlasRealization.selectedBranch windingOne =
      rightHalfPlaneLogBranch.shift (-1) :=
  rfl

/-- Winding zero retains the unshifted chart branch up to its explicit
zero-shift presentation. -/
@[simp]
theorem selectedBranch_windingZero :
    coalescedAtlasRealization.selectedBranch windingZero =
      rightHalfPlaneLogBranch.shift 0 :=
  rfl

/-- The winding-one pseudo-entropy imaginary part is one full phase turn. -/
@[simp]
theorem pseudoEntropy_windingOne_im :
    (coalescedAtlasRealization.pseudoEntropy windingOne).im =
      phaseFullTurn := by
  rw [coalescedAtlasRealization.pseudoEntropy_im_eq_unwrappedTime]
  simp [AtlasLiftedState.unwrappedTime, windingOne, zeroLocalAtlas]

/-- The conservative transition-state reading sees the same unwrapped turn. -/
@[simp]
theorem transitionState_windingOne_reading :
    InternalTimeReading
        (coalescedAtlasRealization.transitionState True windingOne) =
      phaseFullTurn := by
  rw [coalescedAtlasRealization.transitionState_reading]
  simp [AtlasLiftedState.unwrappedTime, windingOne, zeroLocalAtlas]

/-- Moving from winding zero to winding one adds exactly `2πi` to pseudo
entropy. -/
theorem pseudoEntropy_windingOne_sub_windingZero :
    coalescedAtlasRealization.pseudoEntropy windingOne -
        coalescedAtlasRealization.pseudoEntropy windingZero =
      LogBranch.twoPiI := by
  simp only [PseudoEntropyPhaseAtlasRealization.pseudoEntropy,
    selectedBranch_windingOne, selectedBranch_windingZero]
  rw [spectralPseudoEntropy_shift, spectralPseudoEntropy_shift]
  norm_num

/-- Even the explicit same-chart operation leaves global pseudo entropy
unchanged. -/
theorem pseudoEntropy_samePatch_invariant :
    coalescedAtlasRealization.pseudoEntropy
        (windingOne.changePatch () (Set.mem_univ ())) =
      coalescedAtlasRealization.pseudoEntropy windingOne :=
  coalescedAtlasRealization.pseudoEntropy_changePatch
    windingOne () (Set.mem_univ ())

/-! ## A nonzero two-patch transition

The geometric two-patch example in `ConeGauge.WindingExamples` uses local
representatives `3π/2` and `-π/2`.  The coalesced spectrum on the unshifted
right-half-plane branch instead has imaginary pseudo entropy zero.  The atlas
below retains the same nonzero transition convention `false → true = -1`
while choosing the naturally compatible representatives `0` and `-2π`.
-/

/-- Integral local-lift labels for the coalesced two-patch model. -/
def coalescedTwoPatchOffset : Bool → ℤ
  | false => 0
  | true => -1

/-- Two charts for the same zero wrapped phase, separated by one negative
turn. -/
def coalescedTwoPatchAtlas : LocalPhaseAtlas Unit Bool where
  domain := fun _ ↦ Set.univ
  covers := fun _ ↦ ⟨false, Set.mem_univ ()⟩
  wrappedPhase := fun _ ↦ canonicalLift 0
  localLift := fun patch _ ↦
    0 + phaseFullTurn * (coalescedTwoPatchOffset patch : ℝ)
  localLift_projects := by
    intro patch state
    exact canonicalLift_add_fullTurn_mul_int 0
      (coalescedTwoPatchOffset patch)
  transition := fun i j _ ↦
    coalescedTwoPatchOffset j - coalescedTwoPatchOffset i
  lift_change := by
    intro i j state hi hj
    push_cast
    ring

/-- The unique base point belongs to either coalesced chart. -/
def coalescedTwoPatchMem (patch : Bool) :
    () ∈ coalescedTwoPatchAtlas.domain patch := by
  simp [coalescedTwoPatchAtlas]

@[simp]
theorem coalescedTwoPatch_transition_false_true :
    coalescedTwoPatchAtlas.transition false true () = -1 := by
  norm_num [coalescedTwoPatchAtlas, coalescedTwoPatchOffset]

@[simp]
theorem coalescedTwoPatch_false_localLift :
    coalescedTwoPatchAtlas.localLift false
        ⟨(), coalescedTwoPatchMem false⟩ = 0 := by
  simp [coalescedTwoPatchAtlas, coalescedTwoPatchOffset]

@[simp]
theorem coalescedTwoPatch_true_localLift :
    coalescedTwoPatchAtlas.localLift true
        ⟨(), coalescedTwoPatchMem true⟩ = -phaseFullTurn := by
  simp [coalescedTwoPatchAtlas, coalescedTwoPatchOffset]

/-- Chart `p` uses branch shift `-offset p`; this is the sign forced by the
atlas transition law. -/
def coalescedTwoPatchBranch (patch : Bool) : LogBranch :=
  rightHalfPlaneLogBranch.shift (-coalescedTwoPatchOffset patch)

/-- Coalesced pseudo entropy realizes both local lifts of the nontrivial
two-patch atlas. -/
def coalescedTwoPatchRealization :
    PseudoEntropyPhaseAtlasRealization coalescedTwoPatchAtlas where
  spectrum := fun _ ↦ coalescedSpectrum
  branch := coalescedTwoPatchBranch
  inDomain := by
    intro patch state hstate
    exact (ReducedSpectrum2.inDomain_shift_iff
      rightHalfPlaneLogBranch (-coalescedTwoPatchOffset patch)
      coalescedSpectrum).2 coalescedSpectrum_in_rightHalfPlane
  localLift_eq_entropy_im := by
    intro patch state hstate
    have hbase := coalescedSpectrum_atInternalTimeOrigin
    change
      (spectralPseudoEntropy rightHalfPlaneLogBranch coalescedSpectrum).im = 0
        at hbase
    cases patch <;>
      simp [coalescedTwoPatchAtlas, coalescedTwoPatchBranch,
        coalescedTwoPatchOffset, spectralPseudoEntropy_shift_im, hbase,
        phaseFullTurn]
  branch_change_first := by
    intro i j state hi hj
    simp only [coalescedTwoPatchBranch, LogBranch.shift_value,
      coalescedTwoPatchAtlas]
    push_cast
    ring
  branch_change_second := by
    intro i j state hi hj
    simp only [coalescedTwoPatchBranch, LogBranch.shift_value,
      coalescedTwoPatchAtlas]
    push_cast
    ring

/-- Start in the `false` chart on sheet zero. -/
def coalescedFalsePatchState : AtlasLiftedState coalescedTwoPatchAtlas where
  base := ()
  patch := false
  mem_domain := coalescedTwoPatchMem false
  winding := 0

/-- Reexpress the preceding state in the chart one local turn below. -/
def coalescedTruePatchState : AtlasLiftedState coalescedTwoPatchAtlas :=
  coalescedFalsePatchState.changePatch true (coalescedTwoPatchMem true)

/-- The nonzero transition is compensated by changing winding from zero to
one. -/
@[simp]
theorem coalescedTruePatchState_winding :
    coalescedTruePatchState.winding = 1 := by
  norm_num [coalescedTruePatchState, coalescedFalsePatchState,
    AtlasLiftedState.changePatch, coalescedTwoPatchAtlas,
    coalescedTwoPatchOffset]

/-- After patch and winding compensation, the selected logarithm values agree
pointwise.  Equality is stated only for `value`, avoiding proof-field
irrelevance in the `LogBranch` structures themselves. -/
theorem coalesced_selectedBranch_value_changePatch (z : ℂ) :
    (coalescedTwoPatchRealization.selectedBranch
        coalescedTruePatchState).value z =
      (coalescedTwoPatchRealization.selectedBranch
        coalescedFalsePatchState).value z := by
  simp [PseudoEntropyPhaseAtlasRealization.selectedBranch,
    coalescedTruePatchState, coalescedFalsePatchState,
    AtlasLiftedState.changePatch, coalescedTwoPatchRealization,
    coalescedTwoPatchBranch, coalescedTwoPatchAtlas,
    coalescedTwoPatchOffset]

/-- The full complex pseudo entropy is independent of the nontrivial patch
change. -/
theorem coalesced_pseudoEntropy_changePatch :
    coalescedTwoPatchRealization.pseudoEntropy coalescedTruePatchState =
      coalescedTwoPatchRealization.pseudoEntropy
        coalescedFalsePatchState :=
  coalescedTwoPatchRealization.pseudoEntropy_changePatch
    coalescedFalsePatchState true (coalescedTwoPatchMem true)

/-- The local lift drops by one turn while winding rises by one, so unwrapped
time is unchanged. -/
theorem coalesced_unwrappedTime_changePatch :
    coalescedTruePatchState.unwrappedTime =
      coalescedFalsePatchState.unwrappedTime :=
  coalescedFalsePatchState.unwrappedTime_changePatch
    true (coalescedTwoPatchMem true)

end

end WindingExamples
end QuantumValidation
end LeanPlayground

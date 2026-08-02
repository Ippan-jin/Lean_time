/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.QuantumValidation.WindingExamples

/-!
# Public specifications for winding-resolved pseudo entropy

These theorems expose the branch-shift convention, atlas invariance, and the
conditional reversal parity without identifying a fixed logarithm branch
with a globally unwrapped base-state observable.
-/

namespace LeanPlayground
namespace QuantumValidation

open ConeGauge

noncomputable section

universe u v

/-- A common integer logarithm-branch shift changes pseudo entropy by
`-2π i k`. -/
theorem specification_pseudoEntropy_branchShift
    (branch : LogBranch) (k : ℤ) (spectrum : ReducedSpectrum2) :
    spectralPseudoEntropy (branch.shift k) spectrum =
      spectralPseudoEntropy branch spectrum -
        (k : ℂ) * LogBranch.twoPiI :=
  spectralPseudoEntropy_shift branch k spectrum

/-- The sheet-corrected imaginary part is the atlas's unwrapped real time. -/
theorem specification_atlasPseudoEntropy_unwrappedTime
    {State : Type u} {Patch : Type v}
    {atlas : LocalPhaseAtlas State Patch}
    (R : PseudoEntropyPhaseAtlasRealization atlas)
    (state : AtlasLiftedState atlas) :
    (R.pseudoEntropy state).im = state.unwrappedTime :=
  R.pseudoEntropy_im_eq_unwrappedTime state

/-- The concrete nonzero chart transition is exactly compensated by the
winding update: the selected complex pseudo entropy and real time agree. -/
theorem specification_nonzeroPatchTransition_compensated :
    WindingExamples.coalescedTwoPatchAtlas.transition false true () = -1 ∧
      WindingExamples.coalescedTruePatchState.winding = 1 ∧
      WindingExamples.coalescedTwoPatchRealization.pseudoEntropy
          WindingExamples.coalescedTruePatchState =
        WindingExamples.coalescedTwoPatchRealization.pseudoEntropy
          WindingExamples.coalescedFalsePatchState ∧
      WindingExamples.coalescedTruePatchState.unwrappedTime =
        WindingExamples.coalescedFalsePatchState.unwrappedTime :=
  ⟨WindingExamples.coalescedTwoPatch_transition_false_true,
    WindingExamples.coalescedTruePatchState_winding,
    WindingExamples.coalesced_pseudoEntropy_changePatch,
    WindingExamples.coalesced_unwrappedTime_changePatch⟩

/-- Under the explicit reversal contract, pseudo entropy is conjugated, its
real part is even, and both its imaginary part and unwrapped time are odd. -/
theorem specification_pseudoEntropy_reversalParity
    {State : Type u} {Patch : Type v}
    {atlas : LocalPhaseAtlas State Patch}
    {R : PseudoEntropyPhaseAtlasRealization atlas}
    (contract : R.ReversalContract) (state : AtlasLiftedState atlas) :
    R.pseudoEntropy (contract.reverse state) = star (R.pseudoEntropy state) ∧
      (R.pseudoEntropy (contract.reverse state)).re =
        (R.pseudoEntropy state).re ∧
      (R.pseudoEntropy (contract.reverse state)).im =
        -(R.pseudoEntropy state).im ∧
      (contract.reverse state).unwrappedTime = -state.unwrappedTime :=
  ⟨contract.pseudoEntropy_reverse state,
    contract.pseudoEntropy_reverse_re state,
    contract.pseudoEntropy_reverse_im state,
    contract.unwrappedTime_reverse state⟩

/-- With an explicit commuting loop assignment, the same reversal also
negates loop winding and its real lifted increment. -/
theorem specification_pseudoEntropy_loopReversalCovariance
    {State : Type u} [TopologicalSpace State] {Patch : Type v}
    {atlas : LocalPhaseAtlas State Patch}
    {R : PseudoEntropyPhaseAtlasRealization atlas}
    {reversal : R.ReversalContract}
    (contract : R.ReversalLoopContract reversal)
    (state : AtlasLiftedState atlas) :
    R.pseudoEntropy (reversal.reverse state) = star (R.pseudoEntropy state) ∧
      (R.pseudoEntropy (reversal.reverse state)).re =
        (R.pseudoEntropy state).re ∧
      (R.pseudoEntropy (reversal.reverse state)).im =
        -(R.pseudoEntropy state).im ∧
      (reversal.reverse state).unwrappedTime = -state.unwrappedTime ∧
      (contract.loop (reversal.reverse state)).winding =
        -(contract.loop state).winding ∧
      (contract.loop (reversal.reverse state)).unwrappedIncrement =
        -(contract.loop state).unwrappedIncrement :=
  contract.covariance_bundle state

#print axioms specification_pseudoEntropy_branchShift
#print axioms specification_atlasPseudoEntropy_unwrappedTime
#print axioms specification_nonzeroPatchTransition_compensated
#print axioms specification_pseudoEntropy_reversalParity
#print axioms specification_pseudoEntropy_loopReversalCovariance

end


end QuantumValidation
end LeanPlayground

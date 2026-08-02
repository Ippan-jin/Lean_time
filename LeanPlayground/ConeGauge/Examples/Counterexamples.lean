/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Dynamics.Model
import LeanPlayground.ConeGauge.Entropy.Constructors
import LeanPlayground.ConeGauge.Entropy.Reality
import LeanPlayground.ConeGauge.Examples.ElectronLike
import Mathlib.Tactic

/-!
# Counterexamples to over-strong readings

These examples make the intended separation explicit: an internal component and
even a non-Hermitian contribution assumption do not by themselves force a
nonzero internal-time reading.
-/

namespace LeanPlayground
namespace ConeGauge
namespace Examples

/-- Speed scales for the counterexample model. -/
def counterexampleSpeeds : Speeds where
  c := 3
  vF := 1
  hc := by norm_num
  hvF := by norm_num
  hvF_lt_c := by norm_num

/-- A velocity in the intermediate region with an internal component. -/
def internalIntermediateVelocity : GaugeVelocity electronLikeInternalSpace :=
  electronLikeGaugeVelocity 2

/-- A non-Hermitian transition whose pseudo entropy is nevertheless real. -/
def nonHermitianRealPseudoEntropyTransition : TransitionState :=
  TransitionState.realPseudoEntropy True 7

/--
A model with internal-component and non-Hermitian transition data whose
internal-time reading remains at the origin.
-/
def internalNonHermitianOriginModel : ConeGaugeModel electronLikeInternalSpace where
  speeds := counterexampleSpeeds
  velocity := internalIntermediateVelocity
  transition := nonHermitianRealPseudoEntropyTransition

@[deprecated internalNonHermitianOriginModel (since := "2026-07-22")]
abbrev internalNonHermitianNoTimeModel := internalNonHermitianOriginModel

example : internalNonHermitianOriginModel.IsIntermediate := by
  unfold ConeGaugeModel.IsIntermediate GaugeIntermediateRegion ConeGauge.IntermediateRegion
  dsimp [internalNonHermitianOriginModel, internalIntermediateVelocity,
    electronLikeGaugeVelocity, counterexampleSpeeds]
  constructor
  · constructor
    · norm_num
    · exact (by norm_num : |(2 : ℝ)| < 3)
  · exact electronLikeGaugeVelocity_has_internal_component 2

example : internalNonHermitianOriginModel.IsTimelike :=
  internalNonHermitianOriginModel.intermediate_inside_timelike (by
    unfold ConeGaugeModel.IsIntermediate GaugeIntermediateRegion ConeGauge.IntermediateRegion
    dsimp [internalNonHermitianOriginModel, internalIntermediateVelocity,
      electronLikeGaugeVelocity, counterexampleSpeeds]
    constructor
    · constructor
      · norm_num
      · exact (by norm_num : |(2 : ℝ)| < 3)
    · exact electronLikeGaugeVelocity_has_internal_component 2)

example : internalNonHermitianOriginModel.HasNonHermitianContribution where
  hasInternal := electronLikeGaugeVelocity_has_internal_component 2
  contributes := by
    intro _h
    trivial

example : internalNonHermitianOriginModel.transition.nonHermitian :=
  internalNonHermitianOriginModel.nonHermitian_of_contribution (by
    exact {
      hasInternal := electronLikeGaugeVelocity_has_internal_component 2
      contributes := by
        intro _h
        trivial
    })

example : IsRealPseudoEntropy internalNonHermitianOriginModel.transition :=
  TransitionState.realPseudoEntropy_isReal True 7

example : AtInternalTimeOrigin internalNonHermitianOriginModel.transition :=
  TransitionState.realPseudoEntropy_atInternalTimeOrigin True 7

example :
    ¬ HasNonzeroInternalTimeReading internalNonHermitianOriginModel.transition :=
  atInternalTimeOrigin_not_hasNonzeroInternalTimeReading
    (TransitionState.realPseudoEntropy_atInternalTimeOrigin True 7)

end Examples
end ConeGauge
end LeanPlayground

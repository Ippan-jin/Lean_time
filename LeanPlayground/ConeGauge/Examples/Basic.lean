/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Dynamics.Contribution
import LeanPlayground.ConeGauge.Dynamics.Model
import LeanPlayground.ConeGauge.Entropy.CentralCharge
import LeanPlayground.ConeGauge.Entropy.Constructors
import LeanPlayground.ConeGauge.Entropy.Reality
import LeanPlayground.ConeGauge.Gauge.InternalGroup
import LeanPlayground.ConeGauge.Gauge.InternalGroupVelocity
import LeanPlayground.ConeGauge.Gauge.NonCommutative
import LeanPlayground.ConeGauge.Gauge.Holonomy
import LeanPlayground.ConeGauge.Gauge.HolonomyVelocity
import LeanPlayground.ConeGauge.Examples.ConeAndKappa
import LeanPlayground.ConeGauge.Examples.ElectronLike
import LeanPlayground.ConeGauge.Examples.ColorChargedFermion
import Mathlib
import Mathlib.Data.ZMod.Basic

/-!
# Basic examples for Level 0 cone-gauge models
-/

namespace LeanPlayground
namespace ConeGauge
namespace Examples

def sampleGaugeVelocity : GaugeVelocity electronLikeInternalSpace :=
  electronLikeGaugeVelocity 1

/-- A transition state with explicitly nonzero pseudo-entropy imaginary part. -/
def sampleNonHermitianTransition : TransitionState :=
  TransitionState.ofParts True 0 1

/--
A transition may be non-Hermitian while its internal-time reading is at the
origin.  This witnesses why the formalization does not derive a nonzero reading
from an internal component or from non-Hermiticity alone.
-/
def sampleInternalTimeOriginTransition : TransitionState :=
  TransitionState.realPseudoEntropy True 1

@[deprecated sampleInternalTimeOriginTransition (since := "2026-07-22")]
abbrev sampleZeroInternalTimeTransition := sampleInternalTimeOriginTransition

example : sampleGaugeVelocity.hasInternalComponent :=
  electronLikeGaugeVelocity_has_internal_component 1

example : sampleNonHermitianTransition.nonHermitian :=
  trivial

example : HasNonzeroInternalTimeReading sampleNonHermitianTransition := by
  norm_num [HasNonzeroInternalTimeReading, InternalTimeReading,
    sampleNonHermitianTransition]

example : AtInternalTimeOrigin sampleInternalTimeOriginTransition :=
  TransitionState.realPseudoEntropy_atInternalTimeOrigin True 1

example : IsRealPseudoEntropy sampleInternalTimeOriginTransition :=
  TransitionState.realPseudoEntropy_isReal True 1

example : ¬ HasNonzeroInternalTimeReading sampleInternalTimeOriginTransition :=
  atInternalTimeOrigin_not_hasNonzeroInternalTimeReading
    (TransitionState.realPseudoEntropy_atInternalTimeOrigin True 1)

def sampleRealScaleTransition : TransitionState :=
  TransitionState.ofParts True 2 0

example : HasRealPseudoEntropyScale sampleRealScaleTransition := by
  norm_num [HasRealPseudoEntropyScale, sampleRealScaleTransition]

example : AtInternalTimeOrigin sampleRealScaleTransition :=
  isRealPseudoEntropy_atInternalTimeOrigin (by rfl)

def sampleCentralCharge : CentralCharge where
  value := ⟨2, 0⟩

def sampleRealCentralChargeRelation :
    RealCentralChargePseudoEntropyRelation sampleCentralCharge
      sampleRealScaleTransition where
  proportionality := 1
  proportionality_nonzero := by norm_num
  pseudoEntropy_re_eq := by
    norm_num [sampleCentralCharge, sampleRealScaleTransition,
      TransitionState.ofParts]

example : HasRealPseudoEntropyScale sampleRealScaleTransition :=
  hasRealPseudoEntropyScale_of_realCentralChargeRelation
    sampleRealCentralChargeRelation
    (by norm_num [HasRealCentralChargeScale, sampleCentralCharge])

def sampleImaginaryCentralCharge : CentralCharge where
  value := ⟨0, 3⟩

def sampleImaginaryCentralChargeTransition : TransitionState :=
  TransitionState.ofParts True 0 3

def sampleImaginaryCentralChargeRelation :
    ImaginaryCentralChargePseudoEntropyRelation sampleImaginaryCentralCharge
      sampleImaginaryCentralChargeTransition where
  proportionality := 1
  proportionality_nonzero := by norm_num
  pseudoEntropy_im_eq := by
    norm_num [sampleImaginaryCentralCharge,
      sampleImaginaryCentralChargeTransition, TransitionState.ofParts]

example : HasNonzeroInternalTimeReading sampleImaginaryCentralChargeTransition :=
  hasNonzeroInternalTimeReading_of_imaginaryCentralChargeRelation
    sampleImaginaryCentralChargeRelation
    (by norm_num [HasImaginaryCentralCharge, sampleImaginaryCentralCharge])

example : ¬ IsRealPseudoEntropy sampleNonHermitianTransition :=
  hasNonzeroInternalTimeReading_not_isRealPseudoEntropy (by
    norm_num [HasNonzeroInternalTimeReading, InternalTimeReading,
      sampleNonHermitianTransition])

example :
    MayContributeToNonHermiticity sampleGaugeVelocity
      sampleInternalTimeOriginTransition := by
  intro _h
  trivial

example :
    NonHermitianContribution sampleGaugeVelocity
      sampleInternalTimeOriginTransition where
  hasInternal := trivial
  contributes := by
    intro _h
    trivial

/--
A small finite-group holonomy example used only to test the Level 1 shape.

`ZMod 2` is naturally additive, so `Multiplicative (ZMod 2)` is used to view
it as a multiplicative group.
-/
def zmodTwoHolonomy : GaugeHolonomy (Multiplicative (ZMod 2)) where
  U := Multiplicative.ofAdd 1
  nontrivial := by
    decide

example : (GaugeHolonomy.toInternalSpace (Multiplicative (ZMod 2))).nontrivial :=
  zmodTwoHolonomy.witness_nontrivial

/-- A small abelian internal group example for the Level 1 interface. -/
def zmodTwoInternalGroup : InternalGroup where
  G := Multiplicative (ZMod 2)
  group := inferInstance
  nonAbelian := False

/-- A small noncommutative internal group example for algebraic witnessing. -/
def permThreeInternalGroup : InternalGroup where
  G := Equiv.Perm (Fin 3)
  group := inferInstance
  nonAbelian := True

def permThreeNonCommutativeWitness :
    permThreeInternalGroup.NonCommutativeWitness where
  a := Equiv.swap (0 : Fin 3) 1
  b := Equiv.swap (1 : Fin 3) 2
  noncommuting := by
    intro h
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ (0 : Fin 3)) h
    norm_num [Equiv.Perm.coe_mul, Function.comp_apply] at h0
    have hneq :
        (Equiv.swap (0 : Fin 3) 1) ((Equiv.swap (1 : Fin 3) 2) 0) ≠
          (2 : Fin 3) := by
      decide
    exact hneq h0

example : permThreeInternalGroup.HasNonCommutativeWitness :=
  InternalGroup.hasNonCommutativeWitness_of_witness permThreeNonCommutativeWitness

example :
    permThreeNonCommutativeWitness.a * permThreeNonCommutativeWitness.b ≠
      permThreeNonCommutativeWitness.b * permThreeNonCommutativeWitness.a :=
  InternalGroup.witness_noncommuting permThreeNonCommutativeWitness

example : zmodTwoInternalGroup.toInternalSpace.nontrivial :=
  zmodTwoInternalGroup.toInternalSpace_nontrivial_of_holonomy zmodTwoHolonomy

example :
    (zmodTwoInternalGroup.holonomy (Multiplicative.ofAdd (1 : ZMod 2))
      zmodTwoHolonomy.nontrivial).U =
      Multiplicative.ofAdd (1 : ZMod 2) :=
  rfl

example :
    (zmodTwoInternalGroup.toGaugeVelocity (Multiplicative.ofAdd (1 : ZMod 2))
      zmodTwoHolonomy.nontrivial 2).hasInternalComponent :=
  zmodTwoInternalGroup.toGaugeVelocity_has_internal_component
    (Multiplicative.ofAdd (1 : ZMod 2)) zmodTwoHolonomy.nontrivial 2

example :
    GaugeIntermediateRegion sampleSpeeds (zmodTwoHolonomy.toGaugeVelocity 2) :=
  zmodTwoHolonomy.toGaugeVelocity_intermediate (by
    norm_num [IntermediateRegion, sampleSpeeds])

example :
    GaugeTimelikeCone sampleSpeeds (zmodTwoHolonomy.toGaugeVelocity 2) := by
  exact gauge_intermediate_inside_timelike
    (zmodTwoHolonomy.toGaugeVelocity_intermediate (by
      norm_num [IntermediateRegion, sampleSpeeds]))

example :
    GaugeIntermediateRegion sampleSpeeds
      (zmodTwoInternalGroup.toGaugeVelocity (Multiplicative.ofAdd (1 : ZMod 2))
        zmodTwoHolonomy.nontrivial 2) :=
  zmodTwoInternalGroup.toGaugeVelocity_intermediate (by
    norm_num [IntermediateRegion, sampleSpeeds])

example :
    NonzeroInternalTimeReadingAssumption sampleGaugeVelocity
      sampleNonHermitianTransition := by
  constructor
  · trivial
  constructor
  · trivial
  · norm_num [HasNonzeroInternalTimeReading, InternalTimeReading,
      sampleNonHermitianTransition]

def sampleConeGaugeModel : ConeGaugeModel electronLikeInternalSpace where
  speeds := sampleSpeeds
  velocity := sampleGaugeVelocity
  transition := sampleNonHermitianTransition

example : sampleConeGaugeModel.HasNonzeroInternalTimeReadingContribution where
  nonHermitianContribution := {
    hasInternal := electronLikeGaugeVelocity_has_internal_component 1
    contributes := by
      intro _h
      trivial
  }
  hasNonzeroInternalTimeReading := by
    norm_num [HasNonzeroInternalTimeReading, InternalTimeReading, sampleConeGaugeModel,
      sampleNonHermitianTransition]

example : HasNonzeroInternalTimeReading sampleConeGaugeModel.transition :=
  sampleConeGaugeModel.hasNonzeroInternalTimeReading_of_contribution (by
    exact {
      nonHermitianContribution := {
        hasInternal := electronLikeGaugeVelocity_has_internal_component 1
        contributes := by
          intro _h
          trivial
      }
      hasNonzeroInternalTimeReading := by
        norm_num [HasNonzeroInternalTimeReading, InternalTimeReading, sampleConeGaugeModel,
          sampleNonHermitianTransition]
    })

end Examples
end ConeGauge
end LeanPlayground

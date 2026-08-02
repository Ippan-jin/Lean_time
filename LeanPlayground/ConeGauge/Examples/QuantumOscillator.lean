/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Quantum.HilbertProxy
import LeanPlayground.ConeGauge.Examples.ConeAndKappa

/-!
# Quantum oscillator examples

Toy examples showing how an electromagnetic mode can be explicitly packaged as
a quantized oscillator with a Heisenberg uncertainty witness.
-/

namespace LeanPlayground
namespace ConeGauge
namespace Examples

inductive SampleQuadratureObservable where
  | q
  | p
  deriving DecidableEq

def sampleEMMode : EMFieldMode :=
  EMFieldMode.physicalLight sampleSpeeds 2 (by norm_num)

def sampleOscillatorConstants : QuantumOscillatorConstants where
  hbar := 1
  hbar_pos := by norm_num
  omega := 2
  omega_pos := by norm_num

def sampleQuadratureUncertainty : QuadratureUncertainty where
  deltaQ := 1
  deltaP := 1
  deltaQ_nonneg := by norm_num
  deltaP_nonneg := by norm_num

def sampleEMModeAsOscillator : EMModeAsOscillator sampleEMMode where
  constants := sampleOscillatorConstants
  omega_eq_frequency := rfl

def sampleCanonicalCommutationWitness :
    CanonicalCommutationWitness sampleOscillatorConstants where
  canonicalCommutation := True
  canonicalCommutation_holds := trivial

def sampleCommutationScaleProxy :
    CanonicalCommutationScaleProxy sampleOscillatorConstants where
  commutatorMagnitude := 1
  commutatorMagnitude_nonneg := by norm_num
  commutatorMagnitude_eq_hbar := rfl

def sampleHeisenbergWitness :
    HeisenbergUncertaintyWitness sampleOscillatorConstants
      sampleQuadratureUncertainty where
  uncertainty_bound := by
    norm_num [sampleOscillatorConstants, sampleQuadratureUncertainty]

def sampleRobertsonAssumption :
    RobertsonUncertaintyAssumption sampleOscillatorConstants
      sampleQuadratureUncertainty where
  canonical := sampleCanonicalCommutationWitness
  commutationScale := sampleCommutationScaleProxy
  robertson_bound := by
    norm_num [sampleCommutationScaleProxy, sampleQuadratureUncertainty]

def sampleHilbertProxy : AbstractHilbertSpaceProxy where
  State := Unit
  Observable := SampleQuadratureObservable
  stateNonempty := ⟨()⟩
  expectation := fun _ _ => 0
  variance := fun _ _ => 1
  variance_nonneg := by
    intro _ _
    norm_num

def sampleQObservable : SelfAdjointObservableProxy sampleHilbertProxy where
  observable := SampleQuadratureObservable.q
  selfAdjoint := True
  selfAdjoint_holds := trivial

def samplePObservable : SelfAdjointObservableProxy sampleHilbertProxy where
  observable := SampleQuadratureObservable.p
  selfAdjoint := True
  selfAdjoint_holds := trivial

def sampleQuadratureRealizationProxy :
    QuadratureRealizationProxy sampleHilbertProxy ()
      sampleQObservable samplePObservable sampleQuadratureUncertainty where
  deltaQ_sq_eq_variance := by
    simp [sampleQuadratureUncertainty, sampleHilbertProxy, sampleQObservable]
  deltaP_sq_eq_variance := by
    simp [sampleQuadratureUncertainty, sampleHilbertProxy, samplePObservable]

def sampleCommutatorExpectationProxy :
    CommutatorExpectationProxy sampleHilbertProxy ()
      sampleQObservable samplePObservable where
  commutatorExpectation := Complex.I
  commutatorMagnitude := 1
  commutatorMagnitude_nonneg := by norm_num
  commutatorExpectationInterpreted := True
  commutatorExpectationInterpreted_holds := trivial

def sampleRobertsonDerivationProxy :
    RobertsonDerivationProxy sampleHilbertProxy sampleOscillatorConstants
      sampleQuadratureUncertainty () sampleQObservable samplePObservable where
  canonical := sampleCanonicalCommutationWitness
  quadratureRealization := sampleQuadratureRealizationProxy
  commutator := sampleCommutatorExpectationProxy
  commutatorMagnitude_eq_hbar := rfl
  robertsonDerivation := True
  robertsonDerivation_holds := trivial
  robertson_bound := by
    norm_num [sampleCommutatorExpectationProxy, sampleQuadratureUncertainty]

def sampleRobertsonAssumptionFromDerivation :
    RobertsonUncertaintyAssumption sampleOscillatorConstants
      sampleQuadratureUncertainty :=
  sampleRobertsonDerivationProxy.toRobertsonUncertaintyAssumption

def sampleQuantizedOscillatorMode :
    QuantizedOscillatorMode sampleEMMode where
  asOscillator := sampleEMModeAsOscillator
  quadrature := sampleQuadratureUncertainty
  canonical := sampleCanonicalCommutationWitness
  uncertainty := sampleHeisenbergWitness

def sampleQuantizedOscillatorModeFromRobertson :
    QuantizedOscillatorMode sampleEMMode :=
  QuantizedOscillatorMode.ofRobertson
    sampleEMModeAsOscillator
    sampleQuadratureUncertainty
    sampleRobertsonAssumption

def sampleQuantizedOscillatorModeFromDerivation :
    QuantizedOscillatorMode sampleEMMode :=
  QuantizedOscillatorMode.ofRobertson
    sampleEMModeAsOscillator
    sampleQuadratureUncertainty
    sampleRobertsonAssumptionFromDerivation

example :
    sampleOscillatorConstants.hbar / 2 ≤
      sampleQuadratureUncertainty.deltaQ *
        sampleQuadratureUncertainty.deltaP :=
  QuantizedOscillatorMode.heisenbergUncertainty
    sampleQuantizedOscillatorMode

example :
    sampleOscillatorConstants.hbar / 2 ≤
      sampleQuadratureUncertainty.deltaQ *
        sampleQuadratureUncertainty.deltaP :=
  QuantizedOscillatorMode.heisenbergUncertainty
    sampleQuantizedOscillatorModeFromRobertson

example :
    sampleOscillatorConstants.hbar / 2 ≤
      sampleQuadratureUncertainty.deltaQ *
        sampleQuadratureUncertainty.deltaP :=
  QuantizedOscillatorMode.heisenbergUncertainty
    sampleQuantizedOscillatorModeFromDerivation

example :
    0 < sampleCommutationScaleProxy.commutatorMagnitude :=
  CanonicalCommutationScaleProxy.commutatorMagnitude_pos
    sampleCommutationScaleProxy

example :
    0 ≤ sampleQuadratureUncertainty.deltaQ *
      sampleQuadratureUncertainty.deltaP :=
  HeisenbergUncertaintyWitness.product_nonneg sampleHeisenbergWitness

end Examples
end ConeGauge
end LeanPlayground

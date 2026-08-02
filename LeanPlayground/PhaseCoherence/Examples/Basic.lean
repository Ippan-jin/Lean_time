/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.PhaseCoherence.ConeGaugeBridge
import LeanPlayground.ConeGauge.Entropy.Constructors

/-!
# Phase coherence examples

Toy examples showing how the PCT schemas are used and how ConeGauge candidate
internal time still requires a nonzero imaginary pseudo-entropy contribution.
-/

namespace LeanPlayground
namespace PhaseCoherence
namespace Examples

open ConeGauge

/-- A trivial token space with an available complex phase slot. -/
def toyPhaseTokenSpace : PhaseTokenSpace where
  Carrier := Unit
  hasComplexPhase := True

def toyGlobalPhaseAction : GlobalPhaseAction toyPhaseTokenSpace where
  actsOnAllTokens := True
  preservesTokenSpace := True

def toyLocalPhasePerturbation :
    LocalPhasePerturbation toyPhaseTokenSpace where
  actsPerToken := True
  zeroMeanModeAvailable := True

def toyGate : ComplexGate where
  realValued := True
  boundedOnOperatingRange := True
  smoothOnOperatingRange := True
  gradientNonzeroOnOperatingRange := True
  elementIndependent := True

def toyPCTLayer : PCTLikeLayer toyPhaseTokenSpace where
  gate := toyGate
  globalPhase := toyGlobalPhaseAction
  usesComplexSubstrate := by trivial
  usesRealValuedElementwiseGate := by trivial
  commutesWithGlobalPhase := True
  commutesWithGlobalPhase_holds := by trivial

def toyStack : PhaseCoherentStack toyPhaseTokenSpace where
  layer := toyPCTLayer
  hasRepeatedComposition := True

def toyCascadeStable : CascadePhaseStable toyStack where
  depthIndependentBound := True
  zeroMeanPhaseContraction := True

def toyL1 : PerLayerPhaseCoherent toyPCTLayer :=
  pct_L1_schema (by trivial) (by trivial)

def toyL2 : AllLayerPhaseCoherent toyStack :=
  pct_L2_schema toyL1 (by trivial) (by constructor <;> trivial)
    toyCascadeStable

example : PerLayerPhaseCoherent toyPCTLayer :=
  toyL1

example : AllLayerPhaseCoherent toyStack :=
  toyL2

/--
Phase coherence alone is usable as phase-coherence data, but this example does
not construct a nonzero internal-time reading.
-/
example : CascadePhaseStable toyStack :=
  allLayerPhaseCoherent_cascadeStable toyL2

def toyImaginaryTransition : TransitionState :=
  TransitionState.ofParts True 0 1

def toyPhaseContribution :
    PhaseToPseudoEntropyContribution toyStack toyImaginaryTransition where
  phaseStable := toyCascadeStable
  pseudoEntropyImaginaryNonzero := by
    norm_num [toyImaginaryTransition, TransitionState.ofParts]

example : HasNonzeroInternalTimeReading toyImaginaryTransition :=
  toyPhaseContribution.hasNonzeroInternalTimeReading

def toyPCTNonzeroReadingContribution :
    PCTPhaseNonzeroInternalTimeReadingContribution toyStack
      toyImaginaryTransition where
  phaseCoherent := toyL2
  contributes := toyPhaseContribution

@[deprecated toyPCTNonzeroReadingContribution (since := "2026-07-22")]
abbrev toyPCTContribution := toyPCTNonzeroReadingContribution

example : HasNonzeroInternalTimeReading toyImaginaryTransition :=
  toyPCTNonzeroReadingContribution.hasNonzeroInternalTimeReading

def toyRealTransition : TransitionState :=
  TransitionState.realPseudoEntropy False 0

example : AtInternalTimeOrigin toyRealTransition :=
  allLayerPhaseCoherent_atInternalTimeOrigin_of_realPseudoEntropy toyL2
    (TransitionState.realPseudoEntropy_isReal False 0)

end Examples
end PhaseCoherence
end LeanPlayground

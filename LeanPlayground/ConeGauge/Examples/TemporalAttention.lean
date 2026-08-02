/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Learning.TemporalAttention
import Mathlib.Tactic

/-!
# Temporal-transition attention examples

Toy witnesses showing how temporal sideband selection, spatial transition, and
same-wave lock can be represented without deriving a nonzero internal-time
reading
unless an explicit pseudo-entropy-imaginary contribution is supplied.
-/

namespace LeanPlayground
namespace ConeGauge
namespace Examples

inductive ToyTemporalToken where
  | source
  | target
deriving DecidableEq

inductive ToyTemporalChannel where
  | sideband
deriving DecidableEq

inductive ToyTemporalState where
  | spinor
deriving DecidableEq

/-- Carrier `10`, transition `14`, so `Δω = 4`. -/
def toyTemporalTransitionChannel : TemporalTransitionChannel where
  carrierAngularFrequency := 10
  transitionAngularFrequency := 14
  sidebandIndex := 1
  hasTemporalTransition := True

example :
    toyTemporalTransitionChannel.deltaOmega = (4 : ℝ) := by
  norm_num [TemporalTransitionChannel.deltaOmega,
    toyTemporalTransitionChannel]

/-- Spatial shift `Δk = 2`. -/
def toySpatialTransitionChannel : SpatialTransitionChannel where
  waveVectorShift := 2
  hasSpatialInterference := True

/-- With `v_g = 2`, the residual is `4 - 2 * 2 = 0`. -/
def toySpatiotemporalLock :
    SpatiotemporalLockWitness toySpatialTransitionChannel
      toyTemporalTransitionChannel where
  groupVelocity := 2
  sameWaveInterference := True
  lockErrorControlled := True

example :
    toySpatiotemporalLock.lockResidual = (0 : ℝ) := by
  norm_num [SpatiotemporalLockWitness.lockResidual,
    TemporalTransitionChannel.deltaOmega, toySpatiotemporalLock,
    toySpatialTransitionChannel, toyTemporalTransitionChannel]

example :
    toySpatiotemporalLock.ExactlyLocked := by
  norm_num [SpatiotemporalLockWitness.ExactlyLocked,
    SpatiotemporalLockWitness.lockResidual,
    TemporalTransitionChannel.deltaOmega, toySpatiotemporalLock,
    toySpatialTransitionChannel, toyTemporalTransitionChannel]

/-- A toy Theta-Mobius temporal attention with a selected sideband channel. -/
def toyThetaMobiusTemporalAttention :
    ThetaMobiusTemporalAttention ToyTemporalToken ToyTemporalChannel
      ToyTemporalState where
  temporalChannel := fun _ => toyTemporalTransitionChannel
  spatialChannel := fun _ _ => toySpatialTransitionChannel
  query := fun _ => ToyTemporalState.spinor
  key := fun _ _ => ToyTemporalState.spinor
  value := fun _ _ => ToyTemporalState.spinor
  attends := fun src dst channel =>
    src = ToyTemporalToken.source ∧
      dst = ToyTemporalToken.target ∧
      channel = ToyTemporalChannel.sideband
  thetaQKRotation := True
  thetaValueTransport := True
  postAttentionThetaTransport := True
  phaseCovariantUnderSeriesTranslation := True
  preservesTransitionOrder := True

example :
    toyThetaMobiusTemporalAttention.AttendsLockedTransition
      ToyTemporalToken.source ToyTemporalToken.target
      ToyTemporalChannel.sideband toySpatiotemporalLock := by
  simp [ThetaMobiusTemporalAttention.AttendsLockedTransition,
    toyThetaMobiusTemporalAttention, toySpatiotemporalLock]

/-- A toy phase-memory proxy whose abstract slots all hold. -/
def toyTemporalPhaseMemoryProxy : PhaseMemoryProxy where
  survivesCoarseGraining := True
  orderedAsTransitionHistory := True
  hasPhaseCorrelation := True

/-- A toy external container that stores fully witnessed phase memory. -/
def toyTemporalExternalPhysicalContainer : ExternalPhysicalContainer where
  hasRealCostScale := True
  preservesTransitionOrder := True
  storesPhaseMemory := fun mu =>
    mu.survivesCoarseGraining ∧
      mu.orderedAsTransitionHistory ∧
      mu.hasPhaseCorrelation

def toyTemporalAttentionPhaseMemoryBridge :
    TemporalAttentionPhaseMemoryBridge toyThetaMobiusTemporalAttention
      toyTemporalPhaseMemoryProxy where
  lockedTransitionSelected := True
  memorySurvives := by simp [toyTemporalPhaseMemoryProxy]
  transitionOrdered := by simp [toyTemporalPhaseMemoryProxy]
  phaseCorrelated := by simp [toyTemporalPhaseMemoryProxy]

/-- Real pseudo entropy places the reading at the internal-time origin. -/
def toyTemporalAttentionRealPseudoEntropyTransition : TransitionState where
  nonHermitian := True
  pseudoEntropy := ⟨2, 0⟩

example :
    AtInternalTimeOrigin toyTemporalAttentionRealPseudoEntropyTransition :=
  thetaMobiusTemporalAttention_atInternalTimeOrigin_of_realPseudoEntropy
    toyThetaMobiusTemporalAttention (by
      norm_num [IsRealPseudoEntropy,
        toyTemporalAttentionRealPseudoEntropyTransition])

example :
    AtInternalTimeOrigin toyTemporalAttentionRealPseudoEntropyTransition :=
  spatiotemporalLock_atInternalTimeOrigin_of_realPseudoEntropy
    toySpatiotemporalLock (by
      norm_num [IsRealPseudoEntropy,
        toyTemporalAttentionRealPseudoEntropyTransition])

/-- A transition with explicitly nonzero imaginary pseudo entropy. -/
def toyTemporalAttentionImaginaryPseudoEntropyTransition : TransitionState where
  nonHermitian := True
  pseudoEntropy := ⟨2, 1⟩

/--
The explicit contribution package is the only bridge from temporal attention
to a nonzero internal-time reading in this example.
-/
def toyTemporalAttentionPseudoEntropyContribution :
    TemporalAttentionPseudoEntropyContribution toyThetaMobiusTemporalAttention
      toyTemporalExternalPhysicalContainer toyTemporalPhaseMemoryProxy
      toyTemporalAttentionImaginaryPseudoEntropyTransition where
  bridge := toyTemporalAttentionPhaseMemoryBridge
  memoryStored := by
    simp [toyTemporalExternalPhysicalContainer, toyTemporalPhaseMemoryProxy]
  pseudoEntropyImaginaryNonzero := by
    norm_num [toyTemporalAttentionImaginaryPseudoEntropyTransition]

example :
    HasNonzeroInternalTimeReading
      toyTemporalAttentionImaginaryPseudoEntropyTransition :=
  hasNonzeroInternalTimeReading_of_temporalAttentionContribution
    toyTemporalAttentionPseudoEntropyContribution

end Examples
end ConeGauge
end LeanPlayground

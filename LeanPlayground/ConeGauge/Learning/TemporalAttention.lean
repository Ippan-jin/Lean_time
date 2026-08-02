/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Hardware.PhaseMemoryContainer
import Mathlib.Data.Int.Basic

/-!
# Theta-Mobius temporal-transition attention

This module records a guarded Lean vocabulary for reading temporal transition
as channel selection inside Theta-Mobius attention.  It keeps Q/K/V, theta
transport, temporal sidebands, and spatiotemporal locking abstract; no theorem
derives a nonzero internal-time reading from these structures alone.
-/

namespace LeanPlayground
namespace ConeGauge

/--
A temporal transition channel, read as a carrier plus a selected sideband-like
transition frequency.
-/
structure TemporalTransitionChannel where
  carrierAngularFrequency : ℝ
  transitionAngularFrequency : ℝ
  sidebandIndex : ℤ
  hasTemporalTransition : Prop

namespace TemporalTransitionChannel

/-- Frequency shift from carrier to transition channel. -/
def deltaOmega (T : TemporalTransitionChannel) : ℝ :=
  T.transitionAngularFrequency - T.carrierAngularFrequency

end TemporalTransitionChannel

/-- A spatial transition channel, represented by a wave-vector shift. -/
structure SpatialTransitionChannel where
  waveVectorShift : ℝ
  hasSpatialInterference : Prop

/--
Witness that a spatial and temporal transition are treated as the same-wave
interference channel for a given effective group velocity.
-/
structure SpatiotemporalLockWitness
    (S : SpatialTransitionChannel) (T : TemporalTransitionChannel) where
  groupVelocity : ℝ
  sameWaveInterference : Prop
  lockErrorControlled : Prop

namespace SpatiotemporalLockWitness

/-- Residual for the idealized lock condition `Δω = v_g Δk`. -/
def lockResidual {S : SpatialTransitionChannel} {T : TemporalTransitionChannel}
    (L : SpatiotemporalLockWitness S T) : ℝ :=
  T.deltaOmega - L.groupVelocity * S.waveVectorShift

/-- Exact-lock special case.  Approximate lock remains the abstract field above. -/
def ExactlyLocked {S : SpatialTransitionChannel} {T : TemporalTransitionChannel}
    (L : SpatiotemporalLockWitness S T) : Prop :=
  L.lockResidual = 0

end SpatiotemporalLockWitness

universe u v w

/--
Abstract Theta-Mobius temporal attention.

The `query`, `key`, and `value` fields mirror the Python architecture at the
interface level, while `attends` records the selected token/channel relation as
a proposition.
-/
structure ThetaMobiusTemporalAttention
    (Token : Type u) (Channel : Type v) (State : Type w) where
  temporalChannel : Channel → TemporalTransitionChannel
  spatialChannel : Token → Token → SpatialTransitionChannel
  query : Token → State
  key : Token → Channel → State
  value : Token → Channel → State
  attends : Token → Token → Channel → Prop
  thetaQKRotation : Prop
  thetaValueTransport : Prop
  postAttentionThetaTransport : Prop
  phaseCovariantUnderSeriesTranslation : Prop
  preservesTransitionOrder : Prop

namespace ThetaMobiusTemporalAttention

/--
The attention selects a token/channel relation whose spatial and temporal
components are supplied with a same-wave lock witness.
-/
def AttendsLockedTransition
    {Token : Type u} {Channel : Type v} {State : Type w}
    (A : ThetaMobiusTemporalAttention Token Channel State)
    (source target : Token) (channel : Channel)
    (L : SpatiotemporalLockWitness
      (A.spatialChannel source target) (A.temporalChannel channel)) : Prop :=
  A.attends source target channel ∧
    L.sameWaveInterference ∧
    L.lockErrorControlled

end ThetaMobiusTemporalAttention

/--
Bridge from temporal-transition attention to a phase-memory proxy.

This stores only abstract witnesses.  It does not assert nonzero imaginary
pseudo entropy.
-/
structure TemporalAttentionPhaseMemoryBridge
    {Token : Type u} {Channel : Type v} {State : Type w}
    (A : ThetaMobiusTemporalAttention Token Channel State)
    (mu : PhaseMemoryProxy) where
  lockedTransitionSelected : Prop
  memorySurvives : mu.survivesCoarseGraining
  transitionOrdered : mu.orderedAsTransitionHistory
  phaseCorrelated : mu.hasPhaseCorrelation

/--
Explicit package connecting temporal attention and stored phase memory to
nonzero imaginary pseudo entropy for one transition state.
-/
structure TemporalAttentionPseudoEntropyContribution
    {Token : Type u} {Channel : Type v} {State : Type w}
    (A : ThetaMobiusTemporalAttention Token Channel State)
    (C : ExternalPhysicalContainer) (mu : PhaseMemoryProxy)
    (tau : TransitionState) where
  bridge : TemporalAttentionPhaseMemoryBridge A mu
  memoryStored : C.storesPhaseMemory mu
  pseudoEntropyImaginaryNonzero : tau.pseudoEntropy.im ≠ 0

/--
Temporal-attention contribution can be read as the existing phase-memory
contribution package.
-/
def phaseMemoryContribution_of_temporalAttentionContribution
    {Token : Type u} {Channel : Type v} {State : Type w}
    {A : ThetaMobiusTemporalAttention Token Channel State}
    {C : ExternalPhysicalContainer} {mu : PhaseMemoryProxy}
    {tau : TransitionState}
    (h : TemporalAttentionPseudoEntropyContribution A C mu tau) :
    PhaseMemoryPseudoEntropyContribution C mu tau where
  memoryStored := h.memoryStored
  memorySurvives := h.bridge.memorySurvives
  transitionOrdered := h.bridge.transitionOrdered
  pseudoEntropyImaginaryNonzero := h.pseudoEntropyImaginaryNonzero

theorem pseudoEntropy_im_ne_zero_of_temporalAttentionContribution
    {Token : Type u} {Channel : Type v} {State : Type w}
    {A : ThetaMobiusTemporalAttention Token Channel State}
    {C : ExternalPhysicalContainer} {mu : PhaseMemoryProxy}
    {tau : TransitionState}
    (h : TemporalAttentionPseudoEntropyContribution A C mu tau) :
    tau.pseudoEntropy.im ≠ 0 :=
  h.pseudoEntropyImaginaryNonzero

theorem hasNonzeroInternalTimeReading_of_temporalAttentionContribution
    {Token : Type u} {Channel : Type v} {State : Type w}
    {A : ThetaMobiusTemporalAttention Token Channel State}
    {C : ExternalPhysicalContainer} {mu : PhaseMemoryProxy}
    {tau : TransitionState}
    (h : TemporalAttentionPseudoEntropyContribution A C mu tau) :
    HasNonzeroInternalTimeReading tau :=
  hasNonzeroInternalTimeReading_of_phaseMemoryContribution
    (phaseMemoryContribution_of_temporalAttentionContribution h)

/-- Guardrail: temporal channels do not override real pseudo entropy. -/
theorem temporalTransitionChannel_atInternalTimeOrigin_of_realPseudoEntropy
    (_T : TemporalTransitionChannel) {tau : TransitionState}
    (hreal : IsRealPseudoEntropy tau) :
    AtInternalTimeOrigin tau :=
  isRealPseudoEntropy_atInternalTimeOrigin hreal

/-- Guardrail: spatiotemporal lock data does not override real pseudo entropy. -/
theorem spatiotemporalLock_atInternalTimeOrigin_of_realPseudoEntropy
    {S : SpatialTransitionChannel} {T : TemporalTransitionChannel}
    (_L : SpatiotemporalLockWitness S T) {tau : TransitionState}
    (hreal : IsRealPseudoEntropy tau) :
    AtInternalTimeOrigin tau :=
  isRealPseudoEntropy_atInternalTimeOrigin hreal

/-- Guardrail: temporal attention does not override real pseudo entropy. -/
theorem thetaMobiusTemporalAttention_atInternalTimeOrigin_of_realPseudoEntropy
    {Token : Type u} {Channel : Type v} {State : Type w}
    (_A : ThetaMobiusTemporalAttention Token Channel State)
    {tau : TransitionState} (hreal : IsRealPseudoEntropy tau) :
    AtInternalTimeOrigin tau :=
  isRealPseudoEntropy_atInternalTimeOrigin hreal

@[deprecated hasNonzeroInternalTimeReading_of_temporalAttentionContribution
    (since := "2026-07-22")]
theorem hasInternalTime_of_temporalAttentionContribution
    {Token : Type u} {Channel : Type v} {State : Type w}
    {A : ThetaMobiusTemporalAttention Token Channel State}
    {C : ExternalPhysicalContainer} {mu : PhaseMemoryProxy}
    {tau : TransitionState}
    (h : TemporalAttentionPseudoEntropyContribution A C mu tau) :
    HasNonzeroInternalTimeReading tau :=
  hasNonzeroInternalTimeReading_of_temporalAttentionContribution h

@[deprecated temporalTransitionChannel_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem temporalTransitionChannel_noInternalTime_of_realPseudoEntropy
    (T : TemporalTransitionChannel) {tau : TransitionState}
    (hreal : IsRealPseudoEntropy tau) :
    AtInternalTimeOrigin tau :=
  temporalTransitionChannel_atInternalTimeOrigin_of_realPseudoEntropy T hreal

@[deprecated spatiotemporalLock_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem spatiotemporalLock_noInternalTime_of_realPseudoEntropy
    {S : SpatialTransitionChannel} {T : TemporalTransitionChannel}
    (L : SpatiotemporalLockWitness S T) {tau : TransitionState}
    (hreal : IsRealPseudoEntropy tau) :
    AtInternalTimeOrigin tau :=
  spatiotemporalLock_atInternalTimeOrigin_of_realPseudoEntropy L hreal

@[deprecated thetaMobiusTemporalAttention_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem thetaMobiusTemporalAttention_noInternalTime_of_realPseudoEntropy
    {Token : Type u} {Channel : Type v} {State : Type w}
    (A : ThetaMobiusTemporalAttention Token Channel State)
    {tau : TransitionState} (hreal : IsRealPseudoEntropy tau) :
    AtInternalTimeOrigin tau :=
  thetaMobiusTemporalAttention_atInternalTimeOrigin_of_realPseudoEntropy A hreal

end ConeGauge
end LeanPlayground

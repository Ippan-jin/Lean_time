/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Hardware.SignalCone
import LeanPlayground.ConeGauge.Entropy.Reality

/-!
# Phase-memory containers for external physical environments

This file records a guarded bridge from an external physical or virtual
hardware environment to pseudo-entropy.  The container stores only abstract
phase-memory evidence.  A nonzero internal-time reading still appears only when
an explicit contribution to nonzero imaginary pseudo entropy is supplied.
-/

namespace LeanPlayground
namespace ConeGauge

/--
An abstract phase-memory witness.

The fields are propositions rather than data.  Python diagnostics can later
instantiate these slots with operational proxies, while Lean keeps the layer
free of numerical pseudo-entropy computation.
-/
structure PhaseMemoryProxy where
  survivesCoarseGraining : Prop
  orderedAsTransitionHistory : Prop
  hasPhaseCorrelation : Prop

/--
An external physical environment read as a container for phase memory.

This is deliberately weak: a real cost scale and transition-order preservation
do not imply nonzero imaginary pseudo entropy.
-/
structure ExternalPhysicalContainer where
  hasRealCostScale : Prop
  preservesTransitionOrder : Prop
  storesPhaseMemory : PhaseMemoryProxy → Prop

/--
A virtual-hardware phase-memory container.

`K` is carried only as the real-valued hardware cost context.  This structure
does not contain a transition state, pseudo entropy, or a nonzero-reading claim.
-/
structure HardwarePhaseMemoryContainer (K : HardwareCostModel) where
  container : ExternalPhysicalContainer
  costScaleAvailable : container.hasRealCostScale

/--
An explicit package saying that stored phase memory contributes to nonzero
imaginary pseudo entropy for a particular transition.

The nonzero imaginary part is still an explicit field.  This prevents a theorem
from deriving a nonzero internal-time reading from phase memory or hardware context
alone.
-/
structure PhaseMemoryPseudoEntropyContribution
    (C : ExternalPhysicalContainer) (mu : PhaseMemoryProxy)
    (tau : TransitionState) where
  memoryStored : C.storesPhaseMemory mu
  memorySurvives : mu.survivesCoarseGraining
  transitionOrdered : mu.orderedAsTransitionHistory
  pseudoEntropyImaginaryNonzero : tau.pseudoEntropy.im ≠ 0

theorem pseudoEntropy_im_ne_zero_of_phaseMemoryContribution
    {C : ExternalPhysicalContainer} {mu : PhaseMemoryProxy}
    {tau : TransitionState}
    (h : PhaseMemoryPseudoEntropyContribution C mu tau) :
    tau.pseudoEntropy.im ≠ 0 :=
  h.pseudoEntropyImaginaryNonzero

theorem hasNonzeroInternalTimeReading_of_phaseMemoryContribution
    {C : ExternalPhysicalContainer} {mu : PhaseMemoryProxy}
    {tau : TransitionState}
    (h : PhaseMemoryPseudoEntropyContribution C mu tau) :
    HasNonzeroInternalTimeReading tau :=
  (hasNonzeroInternalTimeReading_iff_pseudoEntropy_im_ne_zero tau).mpr
    (pseudoEntropy_im_ne_zero_of_phaseMemoryContribution h)

/--
Guardrail: an external container and phase-memory proxy do not override real
pseudo entropy.
-/
theorem externalPhysicalContainer_atInternalTimeOrigin_of_realPseudoEntropy
    (_C : ExternalPhysicalContainer) (_mu : PhaseMemoryProxy)
    {tau : TransitionState} (hreal : IsRealPseudoEntropy tau) :
    AtInternalTimeOrigin tau :=
  isRealPseudoEntropy_atInternalTimeOrigin hreal

/--
Guardrail: a virtual-hardware phase-memory container does not override real
pseudo entropy.
-/
theorem hardwarePhaseMemoryContainer_atInternalTimeOrigin_of_realPseudoEntropy
    {K : HardwareCostModel} (_H : HardwarePhaseMemoryContainer K)
    (_mu : PhaseMemoryProxy) {tau : TransitionState}
    (hreal : IsRealPseudoEntropy tau) :
    AtInternalTimeOrigin tau :=
  isRealPseudoEntropy_atInternalTimeOrigin hreal

/--
Guardrail: a hardware cost model alone does not override real pseudo entropy.
-/
theorem hardwareCostModel_atInternalTimeOrigin_of_realPseudoEntropy
    (_K : HardwareCostModel) {tau : TransitionState}
    (hreal : IsRealPseudoEntropy tau) :
    AtInternalTimeOrigin tau :=
  isRealPseudoEntropy_atInternalTimeOrigin hreal

@[deprecated hasNonzeroInternalTimeReading_of_phaseMemoryContribution
    (since := "2026-07-22")]
theorem hasInternalTime_of_phaseMemoryContribution
    {C : ExternalPhysicalContainer} {mu : PhaseMemoryProxy}
    {tau : TransitionState}
    (h : PhaseMemoryPseudoEntropyContribution C mu tau) :
    HasNonzeroInternalTimeReading tau :=
  hasNonzeroInternalTimeReading_of_phaseMemoryContribution h

@[deprecated externalPhysicalContainer_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem externalPhysicalContainer_noInternalTime_of_realPseudoEntropy
    (C : ExternalPhysicalContainer) (mu : PhaseMemoryProxy)
    {tau : TransitionState} (hreal : IsRealPseudoEntropy tau) :
    AtInternalTimeOrigin tau :=
  externalPhysicalContainer_atInternalTimeOrigin_of_realPseudoEntropy C mu hreal

@[deprecated hardwarePhaseMemoryContainer_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem hardwarePhaseMemoryContainer_noInternalTime_of_realPseudoEntropy
    {K : HardwareCostModel} (H : HardwarePhaseMemoryContainer K)
    (mu : PhaseMemoryProxy) {tau : TransitionState}
    (hreal : IsRealPseudoEntropy tau) :
    AtInternalTimeOrigin tau :=
  hardwarePhaseMemoryContainer_atInternalTimeOrigin_of_realPseudoEntropy H mu hreal

@[deprecated hardwareCostModel_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem hardwareCostModel_noInternalTime_of_realPseudoEntropy
    (K : HardwareCostModel) {tau : TransitionState}
    (hreal : IsRealPseudoEntropy tau) :
    AtInternalTimeOrigin tau :=
  hardwareCostModel_atInternalTimeOrigin_of_realPseudoEntropy K hreal

end ConeGauge
end LeanPlayground

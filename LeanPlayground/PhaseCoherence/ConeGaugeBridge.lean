/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.PhaseCoherence.Basic
import LeanPlayground.ConeGauge.Entropy.Reality

/-!
# Bridge from phase coherence to ConeGauge

Phase coherence alone does not imply a ConeGauge time coordinate.  The only
bridge supplied here is an explicit contribution hypothesis to a nonzero
imaginary pseudo-entropy reading.
-/

namespace LeanPlayground
namespace PhaseCoherence

open ConeGauge

/--
An explicit contribution package saying that phase-stable PCT-like structure
contributes to nonzero imaginary pseudo entropy for a particular transition.
-/
structure PhaseToPseudoEntropyContribution {X : PhaseTokenSpace}
    (stack : PhaseCoherentStack X) (τ : TransitionState) where
  phaseStable : CascadePhaseStable stack
  pseudoEntropyImaginaryNonzero : τ.pseudoEntropy.im ≠ 0

theorem PhaseToPseudoEntropyContribution.hasNonzeroInternalTimeReading
    {X : PhaseTokenSpace} {stack : PhaseCoherentStack X} {τ : TransitionState}
    (h : PhaseToPseudoEntropyContribution stack τ) :
    HasNonzeroInternalTimeReading τ :=
  (hasNonzeroInternalTimeReading_iff_pseudoEntropy_im_ne_zero τ).mpr
    h.pseudoEntropyImaginaryNonzero

/--
A stronger PCT bridge package: all-layer phase coherence plus an explicit
contribution to nonzero imaginary pseudo entropy.
-/
structure PCTPhaseNonzeroInternalTimeReadingContribution {X : PhaseTokenSpace}
    (stack : PhaseCoherentStack X) (τ : TransitionState) where
  phaseCoherent : AllLayerPhaseCoherent stack
  contributes : PhaseToPseudoEntropyContribution stack τ

theorem PCTPhaseNonzeroInternalTimeReadingContribution.hasNonzeroInternalTimeReading
    {X : PhaseTokenSpace} {stack : PhaseCoherentStack X} {τ : TransitionState}
    (h : PCTPhaseNonzeroInternalTimeReadingContribution stack τ) :
    HasNonzeroInternalTimeReading τ :=
  h.contributes.hasNonzeroInternalTimeReading

/--
Guardrail: even with all-layer phase coherence, real pseudo entropy places the
reading at the internal-time origin.
-/
theorem allLayerPhaseCoherent_atInternalTimeOrigin_of_realPseudoEntropy
    {X : PhaseTokenSpace} {stack : PhaseCoherentStack X}
    (_hphase : AllLayerPhaseCoherent stack) {τ : TransitionState}
    (hreal : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  isRealPseudoEntropy_atInternalTimeOrigin hreal

@[deprecated PhaseToPseudoEntropyContribution.hasNonzeroInternalTimeReading
    (since := "2026-07-22")]
theorem PhaseToPseudoEntropyContribution.hasInternalTime
    {X : PhaseTokenSpace} {stack : PhaseCoherentStack X} {τ : TransitionState}
    (h : PhaseToPseudoEntropyContribution stack τ) :
    HasNonzeroInternalTimeReading τ :=
  h.hasNonzeroInternalTimeReading

@[deprecated PCTPhaseNonzeroInternalTimeReadingContribution
    (since := "2026-07-22")]
abbrev PCTPhaseInternalTimeContribution {X : PhaseTokenSpace}
    (stack : PhaseCoherentStack X) (τ : TransitionState) :=
  PCTPhaseNonzeroInternalTimeReadingContribution stack τ

@[deprecated
    PCTPhaseNonzeroInternalTimeReadingContribution.hasNonzeroInternalTimeReading
    (since := "2026-07-22")]
theorem PCTPhaseInternalTimeContribution.hasInternalTime
    {X : PhaseTokenSpace} {stack : PhaseCoherentStack X} {τ : TransitionState}
    (h : PCTPhaseNonzeroInternalTimeReadingContribution stack τ) :
    HasNonzeroInternalTimeReading τ :=
  h.hasNonzeroInternalTimeReading

@[deprecated allLayerPhaseCoherent_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem allLayerPhaseCoherent_noInternalTime_of_realPseudoEntropy
    {X : PhaseTokenSpace} {stack : PhaseCoherentStack X}
    (hphase : AllLayerPhaseCoherent stack) {τ : TransitionState}
    (hreal : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  allLayerPhaseCoherent_atInternalTimeOrigin_of_realPseudoEntropy hphase hreal

end PhaseCoherence
end LeanPlayground

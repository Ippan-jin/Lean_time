/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Cone.ComplexVelocity
import LeanPlayground.ConeGauge.Cone.Boundary
import LeanPlayground.ConeGauge.Cone.ErgoHorizon
import LeanPlayground.ConeGauge.Gauge.HolonomyVelocity
import LeanPlayground.ConeGauge.Gauge.InternalGroupVelocity
import LeanPlayground.ConeGauge.Entropy.Reality
import LeanPlayground.ConeGauge.Dynamics.Model
import LeanPlayground.ConeGauge.Dynamics.DiracDispersion
import LeanPlayground.ConeGauge.Dynamics.MassProfile
import LeanPlayground.ConeGauge.Dynamics.ProperTime
import LeanPlayground.ConeGauge.CK.ComplexKappa
import LeanPlayground.ConeGauge.Hardware.PhaseMemoryContainer
import LeanPlayground.ConeGauge.Learning.TemporalAttention
import LeanPlayground.ConeGauge.Photonic
import LeanPlayground.ConeGauge.Examples.PhotonicImaginaryGauge
import LeanPlayground.ConeGauge.Examples.RelativisticPseudoEntropy

/-!
# ConeGauge specification invariants

This file collects the guardrails that should remain true as the development
grows.  It states only definitional or already-proved consequences; it does not
add new physical assumptions.
-/

namespace LeanPlayground
namespace ConeGauge

/--
The ConeGauge internal-time reading is definitionally the imaginary part of
pseudo entropy.
-/
theorem internalTimeReading_is_pseudoEntropyImaginaryPart
    (τ : TransitionState) :
    InternalTimeReading τ = τ.pseudoEntropy.im :=
  internalTimeReading_eq_pseudoEntropy_im τ

/--
A nonzero internal-time reading in ConeGauge is exactly a nonzero imaginary
pseudo-entropy component.  This is a definitional guardrail, not a theorem
deriving a clock coordinate from geometry, phase coherence, or dynamics.
-/
theorem hasNonzeroInternalTimeReading_iff_nonzeroPseudoEntropyImaginaryPart
    (τ : TransitionState) :
    HasNonzeroInternalTimeReading τ ↔ τ.pseudoEntropy.im ≠ 0 :=
  hasNonzeroInternalTimeReading_iff_pseudoEntropy_im_ne_zero τ

/--
The causal cone splits into strict timelike propagation and the lightlike
boundary.
-/
theorem causalCone_splits_timelike_or_lightlike {s : Speeds} {v : ℝ} :
    CausalCone s v ↔ TimelikeCone s v ∨ Lightlike s v :=
  causal_iff_timelike_or_lightlike

/--
The Dirac-relative ergo region is exactly the existing intermediate region:
outside the effective Dirac cone but still strictly inside the physical light
cone.
-/
theorem diracErgoRegion_is_intermediate {s : Speeds} {v : ℝ} :
    DiracErgoRegion s v ↔ IntermediateRegion s v :=
  diracErgoRegion_iff_intermediate

/--
The local Dirac horizon lies inside the physical timelike cone because
`vF < c`.
-/
theorem diracHorizon_lies_inside_physicalTimelike {s : Speeds} {v : ℝ}
    (h : DiracHorizon s v) : TimelikeCone s v :=
  diracHorizon_inside_timelike h

/--
The physical light horizon is outside the effective Dirac cone.
-/
theorem physicalLightHorizon_lies_outside_diracCone {s : Speeds} {v : ℝ}
    (h : PhysicalLightHorizon s v) : ¬ DiracCone s v :=
  physicalLightHorizon_not_dirac h

/--
The local Dirac horizon and the physical light horizon are distinct boundaries.
-/
theorem diracHorizon_distinct_from_physicalLightHorizon {s : Speeds} {v : ℝ}
    (h : DiracHorizon s v) : ¬ PhysicalLightHorizon s v :=
  diracHorizon_not_physicalLightHorizon h

/--
Ordinary real-mass Dirac dispersion has nonnegative `E²`; imaginary-energy
candidates require a stronger, non-ordinary mass-gap-square slot.
-/
theorem realMassDiracDispersion_hasRealEnergySquare
    (s : Speeds) (mEff momentum : ℝ) :
    (DiracDispersion.ofRealMass s mEff momentum).HasRealEnergySquareCandidate :=
  DiracDispersion.ofRealMass_energySquared_nonneg s mEff momentum

/--
Massless Dirac-cone dispersion also has nonnegative `E²`.
-/
theorem masslessDiracDispersion_hasRealEnergySquare
    (s : Speeds) (momentum : ℝ) :
    (DiracDispersion.massless s momentum).HasRealEnergySquareCandidate :=
  DiracDispersion.massless_energySquared_nonneg s momentum

/--
An imaginary-energy candidate can only occur if the generalized mass-gap-square
slot is tachyonic.
-/
theorem imaginaryEnergyCandidate_requires_tachyonicGap
    {D : DiracDispersion} (h : D.ImaginaryEnergyCandidate) :
    D.TachyonicGapCandidate :=
  DiracDispersion.imaginaryEnergy_implies_tachyonicGap h

/--
Imaginary-energy data implies non-Hermiticity only when an explicit
contribution assumption is supplied.
-/
theorem imaginaryEnergyContribution_nonHermitian
    {D : DiracDispersion} {τ : TransitionState}
    (h : ImaginaryEnergyContribution D τ) : τ.nonHermitian :=
  h.nonHermitian

/--
A spatial mass profile gives an ordinary real-mass local Dirac dispersion at
each point, so its local `E²` is nonnegative.
-/
theorem localMassProfileDispersion_hasRealEnergySquare
    (M : DiracMassProfile) (x momentum : ℝ) :
    (M.localDispersion x momentum).HasRealEnergySquareCandidate :=
  M.localDispersion_energySquared_nonneg x momentum

/--
The squared rest-energy slot forgets the sign of the signed mass.  Jackiw-
Rebbi sign-wall data therefore belongs to `DiracMassProfile.mass`, not merely
to `DiracDispersion.restEnergySq`.
-/
theorem signedMassSign_is_lost_in_restEnergySq (s : Speeds) (m : ℝ) :
    DiracDispersion.realMassRestEnergySq s (-m) =
      DiracDispersion.realMassRestEnergySq s m :=
  DiracMassProfile.realMassRestEnergySq_neg_eq s m

/--
Local ordinary real-mass profile data is separate from imaginary-energy
candidates.
-/
theorem localMassProfileDispersion_not_imaginaryEnergy
    (M : DiracMassProfile) (x momentum : ℝ) :
    ¬ (M.localDispersion x momentum).ImaginaryEnergyCandidate :=
  M.localDispersion_not_imaginaryEnergy x momentum

/--
SODS-like clock frequency shifts are compatible with an averaged proper-time
model; this is weaker than a nonzero internal-time-reading claim.
-/
theorem properTime_frequencyShiftCompatible
    (P : ClockTrapParameters) :
    P.FrequencyShiftCompatibleWithAveragedProperTime :=
  P.frequencyShiftCompatibleWithAveragedProperTime

/--
A squeezed visibility loss is a quantum proper-time witness candidate.
-/
theorem properTime_visibilityLoss_quantumWitness
    {P : ClockTrapParameters} (h : P.VisibilityLossWitness) :
    P.QuantumProperTimeWitness :=
  P.visibilityLoss_quantumProperTimeWitness h

/--
Quantum proper-time data implies a nonzero internal-time reading only when an
explicit contribution assumption is supplied.
-/
theorem properTimeContribution_hasNonzeroInternalTimeReading
    {P : ClockTrapParameters} {τ : TransitionState}
    (h : ProperTimeNonzeroInternalTimeReadingContribution P τ) :
    HasNonzeroInternalTimeReading τ :=
  h.hasNonzeroInternalTimeReading

/--
Frequency-shift compatibility with averaged proper time does not override real
pseudo entropy; real pseudo entropy still places the reading at the origin.
-/
theorem averagedProperTime_atInternalTimeOrigin_of_realPseudoEntropy
    {P : ClockTrapParameters} {τ : TransitionState}
    (hfreq : P.FrequencyShiftCompatibleWithAveragedProperTime)
    (hreal : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  frequencyShiftCompatible_atInternalTimeOrigin_of_realPseudoEntropy hfreq hreal

/--
A visibility witness alone still does not override real pseudo entropy.
-/
theorem visibilityWitness_atInternalTimeOrigin_of_realPseudoEntropy
    {P : ClockTrapParameters} {τ : TransitionState}
    (hvis : P.VisibilityLossWitness)
    (hreal : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  visibilityLoss_atInternalTimeOrigin_of_realPseudoEntropy hvis hreal

/-- The lightlike boundary is not part of the strict timelike cone. -/
theorem lightlike_boundary_not_timelike {s : Speeds} {v : ℝ}
    (h : Lightlike s v) : ¬ TimelikeCone s v :=
  lightlike_not_timelike h

/--
Scalar complex velocities are tested against the relativistic cone using only
their real part.
-/
theorem complexVelocity_timelike_iff_realPart {s : Speeds} {v : ComplexVelocity} :
    v.TimelikeCone s ↔ TimelikeCone s v.re :=
  Iff.rfl

/--
Scalar complex velocities are tested against the intermediate region by real
propagation plus a separate nonzero scalar imaginary component.
-/
theorem complexVelocity_intermediate_iff_realPart_and_imaginary
    {s : Speeds} {v : ComplexVelocity} :
    v.IntermediateRegion s ↔ IntermediateRegion s v.re ∧ v.hasImaginaryComponent :=
  Iff.rfl

/-!
## Photonic nonreciprocity and imaginary-gauge transport

The paper's time-reversal condition is entrywise conjugation.  It is kept
separate from reciprocity, Hermiticity, and pseudo-entropy time readings.
-/

/-- Every real tensor `[[r,a],[b,r]]` obeys entrywise time reversal. -/
theorem photonicRealTensor_isTimeReversalInvariant (r a b : ℝ) :
    Photonic.IsTimeReversalInvariant
      (Photonic.nonreciprocalTensor r a b) :=
  Photonic.nonreciprocalTensor_timeReversalInvariant r a b

/-- Reciprocity of the real optical tensor is exactly equality of couplings. -/
theorem photonicRealTensor_reciprocal_iff (r a b : ℝ) :
    Photonic.IsReciprocal (Photonic.nonreciprocalTensor r a b) ↔ a = b :=
  Photonic.nonreciprocalTensor_reciprocal_iff r a b

/-- Unequal real couplings give a non-Hermitian tensor. -/
theorem photonicRealTensor_nonHermitian_of_couplings_ne
    {r a b : ℝ} (h : a ≠ b) :
    ¬ (Photonic.nonreciprocalTensor r a b).IsHermitian :=
  Photonic.nonreciprocalTensor_not_isHermitian h

/-- The product of imaginary-gauge hoppings is independent of its strength. -/
theorem imaginaryGaugeHopping_productInvariant
    (H : Photonic.ImaginaryGaugeHopping) :
    H.right * H.left = H.base ^ 2 :=
  H.right_mul_left

/--
The four-dimensional Hatano--Nelson real-time evolution is a pure similarity
transform.  This low-level statement alone asserts neither spectral
conjugation after reduction nor a pseudo-entropy response.
-/
theorem hatanoNelson4_timeEvolution_isPureSimilarity (J g s : ℝ) :
    Photonic.HatanoNelson4.timeEvolution J g s =
      Photonic.HatanoNelson4.gaugeMatrix4 g *
        Photonic.HatanoNelson4.timeEvolution J 0 s *
          Photonic.HatanoNelson4.gaugeMatrix4 (-g) :=
  Photonic.HatanoNelson4.timeEvolution_eq_similarity J g s

/--
A nonzero imaginary gauge and asymmetric hopping are compatible with an
internal-time reading at the pseudo-entropy origin.  Thus no bridge between
these two layers is implicit in ConeGauge.
-/
theorem nonzeroImaginaryGauge_compatible_with_internalTimeOrigin :
    ∃ H : Photonic.ImaginaryGaugeHopping, ∃ τ : TransitionState,
      H.base ≠ 0 ∧ H.strength ≠ 0 ∧ H.right ≠ H.left ∧
        AtInternalTimeOrigin τ :=
  Examples.nonzeroImaginaryGauge_compatible_with_internalTimeOrigin

/--
Holonomy-built velocities are tested against the relativistic cone using only
the real speed supplied at construction.
-/
theorem holonomyVelocity_timelike_iff_realPart {G : Type u} [Group G]
    {s : Speeds} (h : GaugeHolonomy G) (re : ℝ) :
    GaugeTimelikeCone s (h.toGaugeVelocity re) ↔ TimelikeCone s re :=
  h.toGaugeVelocity_timelike_iff s re

/--
A nontrivial holonomy supplies the internal-component flag for its associated
effective velocity.
-/
theorem holonomyVelocity_has_internal_component {G : Type u} [Group G]
    (h : GaugeHolonomy G) (re : ℝ) :
    (h.toGaugeVelocity re).hasInternalComponent :=
  h.toGaugeVelocity_has_internal_component re

/--
Internal-group-built velocities are also tested against the relativistic cone
using only the real speed supplied at construction.
-/
theorem internalGroupVelocity_timelike_iff_realPart
    (𝓖 : InternalGroup) (U : 𝓖.G) (hU : U ≠ 1) {s : Speeds} (re : ℝ) :
    GaugeTimelikeCone s (𝓖.toGaugeVelocity U hU re) ↔ TimelikeCone s re :=
  𝓖.toGaugeVelocity_timelike_iff U hU s re

/--
A non-identity internal group element supplies the internal-component flag for
its associated effective velocity.
-/
theorem internalGroupVelocity_has_internal_component
    (𝓖 : InternalGroup) (U : 𝓖.G) (hU : U ≠ 1) (re : ℝ) :
    (𝓖.toGaugeVelocity U hU re).hasInternalComponent :=
  𝓖.toGaugeVelocity_has_internal_component U hU re

/--
Purely real scalar complex velocities reduce the complex kappa candidate to the
real formula embedded in `ℂ`.
-/
theorem complexKappa_pureReal_reduces_to_realFormula (re : ℝ) :
    complexKappaTwoScalar (ComplexVelocity.mkParts re 0) =
      ((-1 / re ^ 2 : ℝ) : ℂ) :=
  complexKappaTwoScalar_mkParts_real re

/--
The effective Dirac-cone real kappa parameter is more negative than the
physical relativistic kappa parameter because `vF < c`.
-/
theorem effectiveDiracKappa_lt_relativisticKappa (s : Speeds) :
    kappaTwoEffectiveDirac s < kappaTwoRelativistic s :=
  kappaTwoEffectiveDirac_lt_relativistic s

/--
A cone-gauge model in the intermediate region is timelike, purely by the real
speed inequality.
-/
theorem model_intermediate_inside_timelike {𝓘 : InternalSpace}
    {M : ConeGaugeModel 𝓘} (h : M.IsIntermediate) : M.IsTimelike :=
  M.intermediate_inside_timelike h

/--
A cone-gauge model has a nonzero internal-time reading only when the stronger
contribution assumption is explicitly supplied.
-/
theorem model_hasNonzeroInternalTimeReading_of_contribution {𝓘 : InternalSpace}
    {M : ConeGaugeModel 𝓘}
    (h : M.HasNonzeroInternalTimeReadingContribution) :
    HasNonzeroInternalTimeReading M.transition :=
  M.hasNonzeroInternalTimeReading_of_contribution h

/--
Lorentzian/relativistic CK placement does not by itself assert a time
coordinate.  A nonzero reading remains equivalent to non-real pseudo entropy.
-/
theorem relativisticModel_hasNonzeroInternalTimeReading_iff_not_realPseudoEntropy
    (M : Examples.RelativisticPseudoEntropyModel) :
    HasNonzeroInternalTimeReading M.transition ↔
      ¬ IsRealPseudoEntropy M.transition :=
  M.hasNonzeroInternalTimeReading_iff_not_realPseudoEntropy

/--
A relativistic model with real pseudo entropy is at the internal-time origin.
-/
theorem relativisticModel_atInternalTimeOrigin_of_realPseudoEntropy
    (M : Examples.RelativisticPseudoEntropyModel)
    (h : IsRealPseudoEntropy M.transition) :
    AtInternalTimeOrigin M.transition :=
  M.atInternalTimeOrigin_of_realPseudoEntropy h

/--
Stored phase memory implies a nonzero internal-time reading only through an
explicit nonzero imaginary pseudo-entropy contribution package.
-/
theorem phaseMemoryContribution_hasNonzeroInternalTimeReading
    {C : ExternalPhysicalContainer} {mu : PhaseMemoryProxy}
    {τ : TransitionState}
    (h : PhaseMemoryPseudoEntropyContribution C mu τ) :
    HasNonzeroInternalTimeReading τ :=
  hasNonzeroInternalTimeReading_of_phaseMemoryContribution h

/--
An external physical container alone does not override real pseudo entropy.
-/
theorem externalContainer_atInternalTimeOrigin_of_realPseudoEntropy
    (C : ExternalPhysicalContainer) (mu : PhaseMemoryProxy)
    {τ : TransitionState} (h : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  externalPhysicalContainer_atInternalTimeOrigin_of_realPseudoEntropy C mu h

/--
A virtual-hardware phase-memory container alone does not override real pseudo
entropy.
-/
theorem hardwareContainer_atInternalTimeOrigin_of_realPseudoEntropy
    {K : HardwareCostModel} (H : HardwarePhaseMemoryContainer K)
    (mu : PhaseMemoryProxy) {τ : TransitionState}
    (h : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  hardwarePhaseMemoryContainer_atInternalTimeOrigin_of_realPseudoEntropy H mu h

/--
Theta-Mobius temporal attention implies a nonzero internal-time reading only
through an explicit nonzero imaginary pseudo-entropy contribution package.
-/
theorem temporalAttentionContribution_hasNonzeroInternalTimeReading
    {Token : Type u} {Channel : Type v} {State : Type w}
    {A : ThetaMobiusTemporalAttention Token Channel State}
    {C : ExternalPhysicalContainer} {mu : PhaseMemoryProxy}
    {τ : TransitionState}
    (h : TemporalAttentionPseudoEntropyContribution A C mu τ) :
    HasNonzeroInternalTimeReading τ :=
  hasNonzeroInternalTimeReading_of_temporalAttentionContribution h

/--
Theta-Mobius temporal attention alone does not override real pseudo entropy.
-/
theorem temporalAttention_atInternalTimeOrigin_of_realPseudoEntropy
    {Token : Type u} {Channel : Type v} {State : Type w}
    (A : ThetaMobiusTemporalAttention Token Channel State)
    {τ : TransitionState} (h : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  thetaMobiusTemporalAttention_atInternalTimeOrigin_of_realPseudoEntropy A h

/-! ## Deprecated terminology compatibility -/

@[deprecated internalTimeReading_is_pseudoEntropyImaginaryPart
    (since := "2026-07-22")]
theorem candidateInternalTime_is_pseudoEntropyImaginaryPart
    (τ : TransitionState) :
    InternalTimeReading τ = τ.pseudoEntropy.im :=
  internalTimeReading_is_pseudoEntropyImaginaryPart τ

@[deprecated hasNonzeroInternalTimeReading_iff_nonzeroPseudoEntropyImaginaryPart
    (since := "2026-07-22")]
theorem hasCandidateInternalTime_iff_nonzeroPseudoEntropyImaginaryPart
    (τ : TransitionState) :
    HasNonzeroInternalTimeReading τ ↔ τ.pseudoEntropy.im ≠ 0 :=
  hasNonzeroInternalTimeReading_iff_nonzeroPseudoEntropyImaginaryPart τ

@[deprecated properTimeContribution_hasNonzeroInternalTimeReading
    (since := "2026-07-22")]
theorem properTimeContribution_hasInternalTime
    {P : ClockTrapParameters} {τ : TransitionState}
    (h : ProperTimeNonzeroInternalTimeReadingContribution P τ) :
    HasNonzeroInternalTimeReading τ :=
  properTimeContribution_hasNonzeroInternalTimeReading h

@[deprecated averagedProperTime_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem averagedProperTime_noInternalTime_of_realPseudoEntropy
    {P : ClockTrapParameters} {τ : TransitionState}
    (hfreq : P.FrequencyShiftCompatibleWithAveragedProperTime)
    (hreal : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  averagedProperTime_atInternalTimeOrigin_of_realPseudoEntropy hfreq hreal

@[deprecated visibilityWitness_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem visibilityWitness_noInternalTime_of_realPseudoEntropy
    {P : ClockTrapParameters} {τ : TransitionState}
    (hvis : P.VisibilityLossWitness)
    (hreal : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  visibilityWitness_atInternalTimeOrigin_of_realPseudoEntropy hvis hreal

@[deprecated model_hasNonzeroInternalTimeReading_of_contribution
    (since := "2026-07-22")]
theorem model_hasInternalTime_of_internalTimeContribution {𝓘 : InternalSpace}
    {M : ConeGaugeModel 𝓘} (h : M.HasNonzeroInternalTimeReadingContribution) :
    HasNonzeroInternalTimeReading M.transition :=
  model_hasNonzeroInternalTimeReading_of_contribution h

@[deprecated
    relativisticModel_hasNonzeroInternalTimeReading_iff_not_realPseudoEntropy
    (since := "2026-07-22")]
theorem relativisticModel_hasInternalTime_iff_not_realPseudoEntropy
    (M : Examples.RelativisticPseudoEntropyModel) :
    HasNonzeroInternalTimeReading M.transition ↔
      ¬ IsRealPseudoEntropy M.transition :=
  relativisticModel_hasNonzeroInternalTimeReading_iff_not_realPseudoEntropy M

@[deprecated relativisticModel_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem relativisticModel_noInternalTime_of_realPseudoEntropy
    (M : Examples.RelativisticPseudoEntropyModel)
    (h : IsRealPseudoEntropy M.transition) :
    AtInternalTimeOrigin M.transition :=
  relativisticModel_atInternalTimeOrigin_of_realPseudoEntropy M h

@[deprecated phaseMemoryContribution_hasNonzeroInternalTimeReading
    (since := "2026-07-22")]
theorem phaseMemoryContribution_hasInternalTime
    {C : ExternalPhysicalContainer} {mu : PhaseMemoryProxy}
    {τ : TransitionState}
    (h : PhaseMemoryPseudoEntropyContribution C mu τ) :
    HasNonzeroInternalTimeReading τ :=
  phaseMemoryContribution_hasNonzeroInternalTimeReading h

@[deprecated externalContainer_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem externalContainer_noInternalTime_of_realPseudoEntropy
    (C : ExternalPhysicalContainer) (mu : PhaseMemoryProxy)
    {τ : TransitionState} (h : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  externalContainer_atInternalTimeOrigin_of_realPseudoEntropy C mu h

@[deprecated hardwareContainer_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem hardwareContainer_noInternalTime_of_realPseudoEntropy
    {K : HardwareCostModel} (H : HardwarePhaseMemoryContainer K)
    (mu : PhaseMemoryProxy) {τ : TransitionState}
    (h : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  hardwareContainer_atInternalTimeOrigin_of_realPseudoEntropy H mu h

@[deprecated temporalAttentionContribution_hasNonzeroInternalTimeReading
    (since := "2026-07-22")]
theorem temporalAttentionContribution_hasInternalTime
    {Token : Type u} {Channel : Type v} {State : Type w}
    {A : ThetaMobiusTemporalAttention Token Channel State}
    {C : ExternalPhysicalContainer} {mu : PhaseMemoryProxy}
    {τ : TransitionState}
    (h : TemporalAttentionPseudoEntropyContribution A C mu τ) :
    HasNonzeroInternalTimeReading τ :=
  temporalAttentionContribution_hasNonzeroInternalTimeReading h

@[deprecated temporalAttention_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem temporalAttention_noInternalTime_of_realPseudoEntropy
    {Token : Type u} {Channel : Type v} {State : Type w}
    (A : ThetaMobiusTemporalAttention Token Channel State)
    {τ : TransitionState} (h : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  temporalAttention_atInternalTimeOrigin_of_realPseudoEntropy A h

end ConeGauge
end LeanPlayground

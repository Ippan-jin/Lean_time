import LeanPlayground.QuantumValidation
import LeanPlayground.ClosedString.Specification
import LeanPlayground.ConeGauge.Photonic
import LeanPlayground.ConeGauge.Examples.PhotonicImaginaryGauge
import LeanPlayground.ConformalSigma
import LeanPlayground.TwoTime

set_option autoImplicit false

namespace QuantumValidation.LocalContractAdapter

open LeanPlayground ConeGauge
open LeanPlayground.QuantumValidation
open LeanPlayground.QuantumValidation.PhotonicImaginaryGaugeBridge
open LeanPlayground.QuantumValidation.HatanoNelsonTransition
open LeanPlayground.QuantumValidation.HatanoNelsonPseudoEntropy
open scoped Topology

theorem real_entropy_stays_at_origin (entropy : ℝ) :
    AtInternalTimeOrigin (realEntropyTransition True entropy) :=
  realEntropyTransition_atInternalTimeOrigin True entropy

theorem backend_scalar_reading_is_imaginary_part
    {BoundaryState Operator : Type*}
    (B : PseudoEntropyBackend BoundaryState Operator)
    (initial final : BoundaryState)
    (hOverlap : B.overlap initial final ≠ 0) :
    InternalTimeReading (B.transitionState initial final hOverlap) =
      (B.pseudoEntropy initial final hOverlap).im :=
  B.internalTimeReading_eq_pseudoEntropy_im initial final hOverlap

theorem real_optical_tensor_reciprocal_iff (r a b : ℝ) :
    Photonic.IsReciprocal (Photonic.nonreciprocalTensor r a b) ↔ a = b :=
  Photonic.nonreciprocalTensor_reciprocal_iff r a b

theorem imaginary_gauge_product_is_base_square
    (H : Photonic.ImaginaryGaugeHopping) :
    H.right * H.left = H.base ^ 2 :=
  H.right_mul_left

theorem nonreciprocal_similarity_control_stays_at_origin :
    ¬ Photonic.IsReciprocal (Photonic.gaugeTransition (1 / 2) (1 / 4) 1) ∧
      AtInternalTimeOrigin
        (spectralTransitionState rightHalfPlaneLogBranch
          (pureGaugeSpectrum (1 / 4)) True) := by
  apply nonreciprocalPureGauge_atInternalTimeOrigin
  all_goals norm_num

theorem exceptional_point_control_is_defective :
    IsExceptionalPoint 1 1 ∧
      ¬ ∃ v w : Fin 2 → ℂ,
        Photonic.tensorEnd (exceptionalPointMatrix 1 1 1) v =
            (1 / 2 : ℂ) • v ∧
          Photonic.tensorEnd (exceptionalPointMatrix 1 1 1) w =
            (1 / 2 : ℂ) • w ∧
          LinearIndependent ℂ ![v, w] := by
  have hEP : IsExceptionalPoint 1 1 := by
    constructor <;> norm_num
  exact ⟨hEP, isExceptionalPoint_defective hEP 1⟩

theorem smooth_control_has_nonzero_local_response :
    ∀ᶠ g in 𝓝[≠] (0 : ℝ),
      (exponentialSmoothPseudoEntropy (1 / 3) g).im ≠ 0 := by
  apply exponentialSmoothPseudoEntropy_eventually_im_ne_zero
  all_goals norm_num

theorem exceptional_point_real_region_complete (μ : ℂ) :
    (Photonic.tensorEnd (exceptionalPointMatrix 2 1 1)).HasEigenvalue μ ↔
      μ = exceptionalRealEigenvaluePlus 2 1 ∨
        μ = exceptionalRealEigenvalueMinus 2 1 := by
  simpa using
    (exceptionalPoint_real_hasEigenvalue_iff
      (t := 2) (γ := 1) (by norm_num) 1 μ)

theorem exceptional_point_complex_region_complete (μ : ℂ) :
    (Photonic.tensorEnd (exceptionalPointMatrix 1 2 1)).HasEigenvalue μ ↔
      μ = exceptionalComplexEigenvaluePlus 1 2 ∨
        μ = exceptionalComplexEigenvalueMinus 1 2 := by
  simpa using
    (exceptionalPoint_complex_hasEigenvalue_iff
      (t := 1) (γ := 2) (by norm_num) 1 μ)

theorem hatano_nelson_evolution_is_similarity (J g s : ℝ) :
    Photonic.HatanoNelson4.timeEvolution J g s =
      Photonic.HatanoNelson4.gaugeMatrix4 g *
        Photonic.HatanoNelson4.timeEvolution J 0 s *
          Photonic.HatanoNelson4.gaugeMatrix4 (-g) :=
  Photonic.HatanoNelson4.timeEvolution_eq_similarity J g s

theorem hatano_nelson_transition_trace_contract
    (d : RawTransitionData) (hχ : d.χ ≠ 0) :
    d.full.trace = d.χ ∧
      (partialTraceB d.full).trace = d.full.trace ∧
      (d.normalizedReduced hχ).trace = 1 := by
  exact ⟨d.trace_full_eq_overlap, trace_partialTraceB d.full,
    d.normalizedReduced_trace_one hχ⟩

theorem hatano_nelson_single_excitation_spectrum_is_complete
    (u v p q : ℂ)
    (hχ : (singleExcitationRaw u v p q).χ ≠ 0)
    (z : ℂ) :
    (SpectrumWitness2.matrixEnd
      ((singleExcitationRaw u v p q).normalizedReduced hχ)).HasEigenvalue z ↔
      z =
        singleExcitationX u p / (singleExcitationRaw u v p q).χ ∨
      z =
        singleExcitationY v q / (singleExcitationRaw u v p q).χ :=
  singleExcitation_hasEigenvalue_iff u v p q hχ z

theorem hatano_nelson_full_reversal_contract
    (family : SpectralReducedFamily)
    (branch : LogBranch)
    (hraw :
      family.toAdmissibleReducedFamily.RawReversalConjugate)
    (hspectrum : family.SpectrumReversalConjugateUpToSwap)
    (hbranch : family.BranchCompatible branch)
    (g : ℝ) :
    family.toAdmissibleReducedFamily.normalized (-g) =
        (family.toAdmissibleReducedFamily.normalized g).map star ∧
      family.pseudoEntropy branch (-g) =
        star (family.pseudoEntropy branch g) ∧
      (family.pseudoEntropy branch (-g)).im =
        -(family.pseudoEntropy branch g).im :=
  family.fullReversalChain branch hraw hspectrum hbranch g

example :
    spectralPseudoEntropyShifted rightHalfPlaneLogBranch 0 0
        coalescedSpectrum -
      spectralPseudoEntropy rightHalfPlaneLogBranch coalescedSpectrum = 0 := by
  simpa using coalescedSpectrum_commonBranchShift 0

example :
    spectralPseudoEntropyShifted rightHalfPlaneLogBranch 1 1
        coalescedSpectrum -
      spectralPseudoEntropy rightHalfPlaneLogBranch coalescedSpectrum =
        -LogBranch.twoPiI := by
  simpa using coalescedSpectrum_commonBranchShift 1

example :
    spectralPseudoEntropyShifted rightHalfPlaneLogBranch (-1) (-1)
        coalescedSpectrum -
      spectralPseudoEntropy rightHalfPlaneLogBranch coalescedSpectrum =
        LogBranch.twoPiI := by
  simpa using coalescedSpectrum_commonBranchShift (-1)

#print axioms LeanPlayground.QuantumValidation.realEntropyTransition_atInternalTimeOrigin
#print axioms LeanPlayground.QuantumValidation.PseudoEntropyBackend.internalTimeReading_eq_pseudoEntropy_im
#print axioms LeanPlayground.QuantumValidation.BackendClockRealization.reading_strictMono
#print axioms LeanPlayground.ConeGauge.Photonic.nonreciprocalTensor_hasEigenvalue_iff
#print axioms LeanPlayground.ConeGauge.Photonic.circularBasis_mem_unitary
#print axioms LeanPlayground.ConeGauge.Photonic.circularBasis_diagonalizes
#print axioms LeanPlayground.ConeGauge.Photonic.ImaginaryGaugeHopping.reciprocal_iff_strength_zero
#print axioms LeanPlayground.ConeGauge.Examples.nonzeroImaginaryGauge_compatible_with_internalTimeOrigin
#print axioms LeanPlayground.ConeGauge.Photonic.matrixPseudoEntropy_similarity_invariant
#print axioms LeanPlayground.ConeGauge.Photonic.gaugeTransition_hasEigenvalue_iff
#print axioms LeanPlayground.ConeGauge.Photonic.gaugeTransition_noGo_imaginary_part
#print axioms LeanPlayground.ConeGauge.Photonic.reduced_matrixPseudoEntropy_similarity_invariant
#print axioms LeanPlayground.QuantumValidation.spectralPseudoEntropy_commonShift_sub
#print axioms LeanPlayground.QuantumValidation.spectralPseudoEntropy_shift
#print axioms LeanPlayground.ConeGauge.PhaseCoverState.existsUnique_deckShift_of_sameBase
#print axioms LeanPlayground.ConeGauge.PhaseCoverState.sheetNumber_normalizedLift
#print axioms LeanPlayground.ConeGauge.ContinuousWrappedPhase.loopWinding_trans_sameStart
#print axioms LeanPlayground.ConeGauge.ContinuousWrappedPhase.nonempty_basedGlobalLift_iff_zeroWinding
#print axioms LeanPlayground.ConeGauge.unwrappedTime_not_factorsThroughBase
#print axioms LeanPlayground.ConeGauge.phaseCircleGeneratorLoop_winding
#print axioms LeanPlayground.ConeGauge.identityWrappedPhase_no_globalLift
#print axioms LeanPlayground.ConeGauge.OddWrappedPhaseInvolution.liftTransform_deckShift
#print axioms LeanPlayground.ConeGauge.OrientedLiftedLoop.reverse_unwrappedIncrement
#print axioms LeanPlayground.ConeGauge.loopWinding_reverse
#print axioms LeanPlayground.ConeGauge.LocalPhaseAtlas.transition_cocycle
#print axioms LeanPlayground.ConeGauge.AtlasLiftedState.toPhaseCover_changePatch
#print axioms LeanPlayground.QuantumValidation.PseudoEntropyPhaseAtlasRealization.pseudoEntropy_im_eq_unwrappedTime
#print axioms LeanPlayground.QuantumValidation.PseudoEntropyPhaseAtlasRealization.pseudoEntropy_changePatch
#print axioms LeanPlayground.QuantumValidation.WindingExamples.transitionState_windingOne_reading
#print axioms LeanPlayground.QuantumValidation.specification_nonzeroPatchTransition_compensated
#print axioms LeanPlayground.QuantumValidation.specification_pseudoEntropy_reversalParity
#print axioms LeanPlayground.QuantumValidation.specification_pseudoEntropy_loopReversalCovariance
#print axioms LeanPlayground.QuantumValidation.ToyWindingSpecification.specification_matrixSpectrum
#print axioms LeanPlayground.QuantumValidation.ToyWindingSpecification.specification_complexClosedForm
#print axioms LeanPlayground.QuantumValidation.ToyWindingSpecification.specification_realClosedForm
#print axioms LeanPlayground.QuantumValidation.ToyWindingSpecification.specification_reversalParity
#print axioms LeanPlayground.QuantumValidation.ToyWindingSpecification.specification_patchCompensation
#print axioms LeanPlayground.QuantumValidation.ToyWindingSpecification.specification_unitStepDynamics
#print axioms LeanPlayground.QuantumValidation.ToyWindingSpecification.specification_radiusOneMonodromy
#print axioms LeanPlayground.QuantumValidation.ToyWindingSpecification.specification_radiusOneEigenvalueLogShifts
#print axioms LeanPlayground.ClosedString.specification_orientedPhaseCover_tDual
#print axioms LeanPlayground.QuantumValidation.reducedSpectrumBackend_pseudoEntropy
#print axioms LeanPlayground.QuantumValidation.ReversalConjugateSpectrumFamily.pseudoEntropy_im_odd
#print axioms LeanPlayground.QuantumValidation.PhotonicImaginaryGaugeBridge.smoothPseudoEntropy_eventually_im_ne_zero
#print axioms LeanPlayground.QuantumValidation.PhotonicImaginaryGaugeBridge.exponentialSmoothPseudoEntropy_eventually_im_ne_zero
#print axioms LeanPlayground.QuantumValidation.PhotonicImaginaryGaugeBridge.nonreciprocalPureGauge_atInternalTimeOrigin
#print axioms LeanPlayground.QuantumValidation.PhotonicImaginaryGaugeBridge.exceptionalPoint_real_hasEigenvalue_iff
#print axioms LeanPlayground.QuantumValidation.PhotonicImaginaryGaugeBridge.exceptionalPoint_complex_hasEigenvalue_iff
#print axioms LeanPlayground.QuantumValidation.PhotonicImaginaryGaugeBridge.exceptionalComplexSpectrum_pseudoEntropy_im_eq_zero
#print axioms LeanPlayground.QuantumValidation.PhotonicImaginaryGaugeBridge.isExceptionalPoint_defective
#print axioms LeanPlayground.QuantumValidation.PhotonicImaginaryGaugeBridge.coalescedSpectrum_atInternalTimeOrigin
#print axioms LeanPlayground.QuantumValidation.PhotonicImaginaryGaugeBridge.coalescedSpectrum_commonBranchShift
#print axioms QuantumValidation.LocalContractAdapter.hatano_nelson_evolution_is_similarity
#print axioms QuantumValidation.LocalContractAdapter.hatano_nelson_transition_trace_contract
#print axioms QuantumValidation.LocalContractAdapter.hatano_nelson_single_excitation_spectrum_is_complete
#print axioms QuantumValidation.LocalContractAdapter.hatano_nelson_full_reversal_contract
#print axioms LeanPlayground.QuantumValidation.HatanoNelsonPseudoEntropy.SpectralReducedFamily.completeValidationChain
#print axioms LeanPlayground.QuantumValidation.GaugeTemporalOrbit.stateAt_add_period
#print axioms LeanPlayground.QuantumValidation.TemporalSpectralFamily.pseudoEntropyAt_gauge_reversal
#print axioms LeanPlayground.QuantumValidation.TemporalGaugeBridge.temporal_period_and_gauge_odd
#print axioms LeanPlayground.TwoTime.edgeAction_sp2_smul
#print axioms LeanPlayground.TwoTime.discreteAction_sp2
#print axioms LeanPlayground.TwoTime.relativePhase_eq_zero_of_pureGauge
#print axioms LeanPlayground.TwoTime.DiscreteInterference.quantumHolonomy_reverse
#print axioms LeanPlayground.TwoTime.TransitionSpectrumBridge.pseudoEntropy_im_reverse
#print axioms LeanPlayground.TwoTime.constraints_imply_slash_relations
#print axioms LeanPlayground.TwoTime.cliffordBivector_commutator_slash
#print axioms LeanPlayground.TwoTime.orbitalCliffordGenerator_sp2_smul
#print axioms LeanPlayground.TwoTime.orbitalCliffordGenerator_sq_eq_zero_of_constraints
#print axioms LeanPlayground.TwoTime.orbitalBivector_sp2_smul
#print axioms LeanPlayground.TwoTime.orbitalBivector_wedge_self_eq_zero
#print axioms LeanPlayground.TwoTime.single_decomposable_pseudoscalar_eq_zero
#print axioms LeanPlayground.TwoTime.orbitalLeviCivitaContraction_sp2_smul_first
#print axioms LeanPlayground.TwoTime.orbitalLeviCivitaContraction_eq_zero_of_gaugeEquivalent_first_second
#print axioms LeanPlayground.TwoTime.Signature24.three_bivector_example_contraction
#print axioms LeanPlayground.TwoTime.Signature24.constrained_three_bivector_contraction
#print axioms LeanPlayground.TwoTime.TransitionSpectrumBridge.pseudoEntropy_re_reverse
#print axioms LeanPlayground.TwoTime.holonomyPseudoEntropy_re_reverse
#print axioms LeanPlayground.TwoTime.phaseResolvedPseudoEntropy_im_zero
#print axioms LeanPlayground.TwoTime.phaseResolvedPseudoEntropy_re_at_zero
#print axioms LeanPlayground.TwoTime.Signature24.chirality_sq
#print axioms LeanPlayground.TwoTime.Signature24.chirality_anticommutes_slash
#print axioms LeanPlayground.TwoTime.Signature24.chirality_commutes_bivector
#print axioms LeanPlayground.TwoTime.Signature24.chirality_commutes_complexify_even
#print axioms LeanPlayground.TwoTime.ConcreteGamma.Signature24.gamma_anticommutator
#print axioms LeanPlayground.TwoTime.ConcreteGamma.Signature24.concrete_chirality_sq
#print axioms LeanPlayground.TwoTime.ConcreteGamma.Signature24.concrete_realizes_abstract_clifford
#print axioms LeanPlayground.TwoTime.ConcreteGamma.Signature24.complexCliffordRepresentation_chirality
#print axioms LeanPlayground.TwoTime.PinOrientationReversal.not_mem_spin
#print axioms LeanPlayground.TwoTime.SpinorCPStructure.cp_spectrum_conjugateUpToSwap
#print axioms LeanPlayground.TwoTime.SpinHolonomyModel.totalTransition_cp
#print axioms LeanPlayground.TwoTime.SpinTransitionReduction.pathSpectrum_reverse
#print axioms LeanPlayground.TwoTime.SpinTransitionSpectrumRealization.toTransitionSpectrumBridge_eq
#print axioms LeanPlayground.TwoTime.SpinTransitionSpectrumRealization.cpPseudoEntropy_reverse
#print axioms LeanPlayground.TwoTime.SpinTransitionSpectrumRealization.cpPseudoEntropy_re_reverse
#print axioms LeanPlayground.TwoTime.SpinTransitionSpectrumRealization.cpPseudoEntropy_im_reverse
#print axioms LeanPlayground.ConformalSigma.WeightedClosedHomothety.norm_sq_eq_weight_potential
#print axioms LeanPlayground.ConformalSigma.WeightedClosedHomothety.inverseLieDerivative_eq
#print axioms LeanPlayground.ConformalSigma.WeightedClosedHomothety.lowerOneForm_isClosed
#print axioms LeanPlayground.ConformalSigma.Flat.closedHomothety_lowerOneForm_isClosed
#print axioms LeanPlayground.ConformalSigma.ExpLine.closedHomothety_lowerOneForm_isClosed
#print axioms LeanPlayground.ConformalSigma.ConformalKillingData.curvature_identity
#print axioms LeanPlayground.ConformalSigma.BosonicConformalVariationContract.action_hasDerivAt_zero_of_closed
#print axioms LeanPlayground.ConformalSigma.FormalDimensionalContinuation.atZero_bracket_q11_q22
#print axioms LeanPlayground.ConformalSigma.FormalDimensionalContinuation.atZero_bars_bracket_q22_q12
#print axioms LeanPlayground.ConformalSigma.FlatContinuation.background_isFlatSpecialization
#print axioms LeanPlayground.ConformalSigma.FlatContinuation.constraints_iff_flat
#print axioms LeanPlayground.TwoTime.CurvedSp2Background.bracket_q11_q22
#print axioms LeanPlayground.TwoTime.CurvedSp2Background.bracket_q22_q12
#print axioms LeanPlayground.TwoTime.CurvedSp2Background.bars_bracket_q11_q22
#print axioms LeanPlayground.ConformalSigma.ConformalKillingSpinor3D.integrability
#print axioms LeanPlayground.ConformalSigma.ConformalKillingSpinor3D.toConformalKillingData
#print axioms LeanPlayground.ConformalSigma.SuperconformalVariationContract.action_hasDerivAt_zero_of_closed
#print axioms LeanPlayground.ConformalSigma.OnShellField.supersymmetry_commutator_scalar
#print axioms LeanPlayground.ConformalSigma.OnShellField.supersymmetry_commutator_fermion
#print axioms LeanPlayground.ConformalSigma.generatedCK_bosonic_action_hasDerivAt_zero_of_closed

end QuantumValidation.LocalContractAdapter

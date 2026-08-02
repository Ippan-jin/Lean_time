/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.Examples.Basic
import LeanPlayground.TwoTime.Examples.Clifford
import LeanPlayground.TwoTime.LeviCivitaInvariant
import LeanPlayground.TwoTime.Clifford.Volume
import LeanPlayground.TwoTime.ConcreteGamma.Signature24
import LeanPlayground.TwoTime.CPPseudoEntropy

/-!
# Two-time specification guardrails

This file collects the intended interpretation boundaries of the initial
formalization.  In particular, the pseudo-entropy clock connection is available
only through explicit `PseudoEntropyClockBridge` compatibility data.
-/

namespace LeanPlayground
namespace TwoTime

open ConeGauge
open QuantumValidation
open scoped ComplexConjugate TensorProduct

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- The three constraints are exactly the vanishing of the doublet Gram matrix. -/
theorem specification_constraints_are_gram_zero
    (η : TwoTimeMetric V) (z : PhasePoint V) :
    SatisfiesSp2Constraints η z ↔ gram η z = 0 :=
  satisfiesSp2Constraints_iff_gram_eq_zero η z

/-- Every constrained point lies on the quartic zero locus. -/
theorem specification_constraints_lie_on_quartic_zero
    {η : TwoTimeMetric V} {z : PhasePoint V}
    (h : SatisfiesSp2Constraints η z) :
    quarticInvariant η z = 0 :=
  constraints_imply_quartic_eq_zero h

/-- Both the constraint locus and quartic polynomial are preserved by `Sp2R`. -/
theorem specification_sp2_preserves_constraints_and_quartic
    (η : TwoTimeMetric V) (g : Sp2R) (z : PhasePoint V) :
    (SatisfiesSp2Constraints η (g • z) ↔ SatisfiesSp2Constraints η z) ∧
      quarticInvariant η (g • z) = quarticInvariant η z :=
  ⟨satisfiesSp2Constraints_sp2_smul η g z, quarticInvariant_sp2_smul η g z⟩

/-- The three classical constraints imply the universal slash relations. -/
theorem specification_constraints_give_clifford_relations
    (η : TwoTimeMetric V) (z : PhasePoint V)
    (h : SatisfiesSp2Constraints η z) :
    SatisfiesCliffordConstraints η z :=
  constraints_imply_slash_relations η z h

/--
The half Clifford commutator realizes the infinitesimal orthogonal action on
slash vectors, with the factor `2` fixed by this normalization.  This is an
`so(η)`-generator statement, not a claim that the bivector itself is an
element of the Spin group.
-/
theorem specification_cliffordBivector_acts_on_slash
    (η : TwoTimeMetric V) (x y v : V) :
    cliffordBivector η x y * slash η v -
        slash η v * cliffordBivector η x y =
      2 • (η.form y v • slash η x - η.form x v • slash η y) :=
  cliffordBivector_commutator_slash η x y v

/--
The orbital Clifford generator is both `Sp2R` invariant and nilpotent on the
constraint surface.
-/
theorem specification_orbitalCliffordGenerator
    (η : TwoTimeMetric V) (g : Sp2R) (z : PhasePoint V)
    (h : SatisfiesSp2Constraints η z) :
    orbitalCliffordGenerator η (g • z) =
        orbitalCliffordGenerator η z ∧
      orbitalCliffordGenerator η z * orbitalCliffordGenerator η z = 0 :=
  ⟨orbitalCliffordGenerator_sp2_smul η g z,
    orbitalCliffordGenerator_sq_eq_zero_of_constraints η z h⟩

/--
The abstract exterior orbital bivector is gauge invariant and decomposable.
-/
theorem specification_orbitalBivector
    (g : Sp2R) (z : PhasePoint V) :
    orbitalBivector (g • z) = orbitalBivector z ∧
      orbitalBivector z * orbitalBivector z = 0 :=
  ⟨orbitalBivector_sp2_smul g z,
    orbitalBivector_wedge_self_eq_zero z⟩

/--
A single decomposable orbital bivector cannot produce a nonzero cubic
six-dimensional Levi-Civita pseudoscalar.
-/
theorem specification_single_decomposable_pseudoscalar_zero
    (o : TwoTimeOrientation V 6) (z : PhasePoint V) :
    orbitalLeviCivitaContraction o z z z = 0 :=
  single_decomposable_pseudoscalar_eq_zero o z

/--
The same no-go applies as soon as two bivector representatives lie in one
`Sp2R` gauge orbit, even if the third representative is arbitrary.
-/
theorem specification_sameGaugeOrbit_pseudoscalar_zero
    (o : TwoTimeOrientation V 6) {z w : PhasePoint V} (u : PhasePoint V)
    (hzw : GaugeEquivalent z w) :
    orbitalLeviCivitaContraction o z w u = 0 :=
  orbitalLeviCivitaContraction_eq_zero_of_gaugeEquivalent_first_second
    o u hzw

/--
Each of the three decomposable pairs can be transformed by an independent
local `Sp2R` element without changing the Levi-Civita contraction.
-/
theorem specification_leviCivita_independent_sp2_invariance
    (o : TwoTimeOrientation V 6) (g₀ g₁ g₂ : Sp2R)
    (z₀ z₁ z₂ : PhasePoint V) :
    orbitalLeviCivitaContraction o (g₀ • z₀) (g₁ • z₁) (g₂ • z₂) =
      orbitalLeviCivitaContraction o z₀ z₁ z₂ := by
  rw [orbitalLeviCivitaContraction_sp2_smul_first,
    orbitalLeviCivitaContraction_sp2_smul_second,
    orbitalLeviCivitaContraction_sp2_smul_third]

/--
The ordered coordinate frame provides a normalization check: three distinct
coordinate bivectors in signature `(2,4)` have contraction `+1`.  The
constraint-compatible algebraic example is recorded separately below.
-/
theorem specification_three_bivectors_can_have_nonzero_pseudoscalar :
    Signature24.leviCivitaContraction
      Signature24.exampleBivector₀
      Signature24.exampleBivector₁
      Signature24.exampleBivector₂ = 1 :=
  Signature24.three_bivector_example_contraction

/--
The constraint-compatible algebraic example is stronger than the coordinate
normalization check: all three pairs obey the `(2,4)` constraints, their
contraction is `+4`, and they lie in three pairwise distinct `Sp2R` gauge
orbits.
-/
theorem specification_constrained_three_bivectors_nonzero :
    (SatisfiesSp2Constraints (Concrete.metric 4)
        Signature24.constrainedBivector₀ ∧
      SatisfiesSp2Constraints (Concrete.metric 4)
        Signature24.constrainedBivector₁ ∧
      SatisfiesSp2Constraints (Concrete.metric 4)
        Signature24.constrainedBivector₂) ∧
    Signature24.leviCivitaContraction
        Signature24.constrainedBivector₀
        Signature24.constrainedBivector₁
        Signature24.constrainedBivector₂ = 4 ∧
    (¬ GaugeEquivalent Signature24.constrainedBivector₀
        Signature24.constrainedBivector₁ ∧
      ¬ GaugeEquivalent Signature24.constrainedBivector₀
        Signature24.constrainedBivector₂ ∧
      ¬ GaugeEquivalent Signature24.constrainedBivector₁
        Signature24.constrainedBivector₂) :=
  ⟨⟨Signature24.constrainedBivector₀_constraints,
      Signature24.constrainedBivector₁_constraints,
      Signature24.constrainedBivector₂_constraints⟩,
    Signature24.constrained_three_bivector_contraction,
    Signature24.constrained_bivectors_pairwise_gaugeInequivalent⟩

/--
The oriented Clifford volume in signature `(2,4)` defines an involutive
chirality element after complexification.
-/
theorem specification_abstract_chirality_sq :
    Signature24.chirality * Signature24.chirality = 1 :=
  Signature24.chirality_sq

/--
Abstract chirality distinguishes the odd vector representation from the even
orthogonal generators: it anticommutes with slashes and commutes with
bivectors.
-/
theorem specification_abstract_chirality_grading
    (x y v : Signature24.Vector) :
    Signature24.chirality *
          complexSlash (Concrete.metric 4) v =
        -(complexSlash (Concrete.metric 4) v *
          Signature24.chirality) ∧
      Signature24.chirality *
          complexCliffordBivector (Concrete.metric 4) x y =
        complexCliffordBivector (Concrete.metric 4) x y *
          Signature24.chirality :=
  ⟨Signature24.chirality_anticommutes_slash v,
    Signature24.chirality_commutes_bivector x y⟩

/-- Abstract chirality commutes with every represented real even Clifford element. -/
theorem specification_abstract_chirality_commutes_even
    (a : TwoTimeClifford (Concrete.metric 4))
    (ha : a ∈ CliffordAlgebra.even (Concrete.metric 4).quadraticForm) :
    Signature24.chirality *
          complexifyClifford (Concrete.metric 4) a =
      complexifyClifford (Concrete.metric 4) a *
        Signature24.chirality :=
  Signature24.chirality_commutes_complexify_even a ha

/-- The explicit eight-dimensional gamma matrices realize `Cl(2,4)`. -/
theorem specification_concrete_gamma_anticommutator
    (i j : Fin 6) :
    ConcreteGamma.Signature24.gamma i *
          ConcreteGamma.Signature24.gamma j +
        ConcreteGamma.Signature24.gamma j *
          ConcreteGamma.Signature24.gamma i =
      if i = j then
        (2 * ConcreteGamma.Signature24.coordinateSign i) •
          (1 : ConcreteGamma.Signature24.SpinMatrix)
      else 0 :=
  ConcreteGamma.Signature24.gamma_anticommutator i j

/-- The concrete gamma representation sends every abstract slash to its matrix slash. -/
theorem specification_concrete_realizes_abstract_clifford
    (v : Signature24.Vector) :
    ConcreteGamma.Signature24.cliffordRepresentation
        (slash (Concrete.metric 4) v) =
      ConcreteGamma.Signature24.gammaSlash v :=
  ConcreteGamma.Signature24.concrete_realizes_abstract_clifford v

/-- Concrete chirality is the image of the representation-independent volume element. -/
theorem specification_concrete_chirality_is_abstract_image :
    ConcreteGamma.Signature24.complexCliffordRepresentation
        Signature24.chirality =
      ConcreteGamma.Signature24.chirality :=
  ConcreteGamma.Signature24.complexCliffordRepresentation_chirality

/-- An odd parity lift belongs to Pin but cannot belong to the even Spin subgroup. -/
theorem specification_orientation_reversal_is_pin_not_spin
    {η : TwoTimeMetric V}
    (parity : PinOrientationReversal η) :
    (parity.element : TwoTimeClifford η) ∉ TwoTimeSpin η :=
  parity.not_mem_spin

/--
The full transition is literally the tensor product of the symplectic phase
transport and the Spin-group representation.
-/
theorem specification_total_transition_is_tensor_product
    {η : TwoTimeMetric V}
    {Spinor : Type v} [AddCommGroup Spinor] [Module ℂ Spinor]
    {n₀ n₁ : ℕ}
    (cpStructure : SpinorCPStructure η Spinor)
    (model : SpinHolonomyModel cpStructure n₀ n₁)
    (interference : OrientedGaugeInterference η n₀ n₁)
    (z : ℂ) (ψ : Spinor) :
    SpinHolonomyModel.totalTransition cpStructure model interference
        (z ⊗ₜ[ℂ] ψ) =
      (orientedSymplecticHolonomy η model.hbar interference * z) ⊗ₜ[ℂ]
        model.spinTransport cpStructure interference ψ :=
  SpinHolonomyModel.totalTransition_tmul cpStructure model interference z ψ

/-- Pin-plus-charge CP intertwines total transport with path reversal. -/
theorem specification_total_transition_cp
    {η : TwoTimeMetric V}
    {Spinor : Type v} [AddCommGroup Spinor] [Module ℂ Spinor]
    {n₀ n₁ : ℕ}
    (cpStructure : SpinorCPStructure η Spinor)
    (model : SpinHolonomyModel cpStructure n₀ n₁)
    (interference : OrientedGaugeInterference η n₀ n₁)
    (Ψ : TotalSpinor Spinor) :
    SpinHolonomyModel.totalCP cpStructure
        (SpinHolonomyModel.totalTransition cpStructure model interference Ψ) =
      SpinHolonomyModel.totalTransition cpStructure model
        interference.reverse
        (SpinHolonomyModel.totalCP cpStructure Ψ) :=
  SpinHolonomyModel.totalTransition_cp cpStructure model interference Ψ

/--
The path construction and the transition already carried by the abstract CP
structure define the same reduced spectral bridge.
-/
theorem specification_spin_transition_spectrum_is_coherent
    {η : TwoTimeMetric V}
    {Spinor : Type v} [AddCommGroup Spinor] [Module ℂ Spinor]
    {n₀ n₁ : ℕ}
    (cpStructure : SpinorCPStructure η Spinor)
    (model : SpinHolonomyModel cpStructure n₀ n₁)
    (realization : SpinTransitionSpectrumRealization cpStructure model) :
    realization.toTransitionSpectrumBridge cpStructure model =
      cpStructure.toTransitionSpectrumBridge :=
  realization.toTransitionSpectrumBridge_eq cpStructure model

/--
Under an explicit conjugation-compatible logarithm branch, the final CP
pseudo entropy is conjugated; its real part is even and imaginary part odd.
-/
theorem specification_cp_pseudoEntropy_symmetry
    {η : TwoTimeMetric V}
    {Spinor : Type v} [AddCommGroup Spinor] [Module ℂ Spinor]
    {n₀ n₁ : ℕ}
    (cpStructure : SpinorCPStructure η Spinor)
    (model : SpinHolonomyModel cpStructure n₀ n₁)
    (realization : SpinTransitionSpectrumRealization cpStructure model)
    (branch : LogBranch)
    (hbranch :
      (realization.toTransitionSpectrumBridge cpStructure model).BranchCompatible
        branch)
    (pair : OrientedGaugePair η) :
    realization.cpPseudoEntropy cpStructure model branch pair.reverse =
        star (realization.cpPseudoEntropy cpStructure model branch pair) ∧
      (realization.cpPseudoEntropy cpStructure model branch pair.reverse).re =
        (realization.cpPseudoEntropy cpStructure model branch pair).re ∧
      (realization.cpPseudoEntropy cpStructure model branch pair.reverse).im =
        -(realization.cpPseudoEntropy cpStructure model branch pair).im :=
  ⟨realization.cpPseudoEntropy_reverse cpStructure model branch hbranch pair,
    realization.cpPseudoEntropy_re_reverse cpStructure model branch hbranch pair,
    realization.cpPseudoEntropy_im_reverse cpStructure model branch hbranch pair⟩

/--
A zero relational-clock reading implies the ConeGauge origin only through
explicit bridge compatibility data.
-/
theorem specification_bridge_zero_reading
    {η : TwoTimeMetric V} {State : Type v}
    (B : PseudoEntropyClockBridge η State) (state : State)
    (h : B.clock (B.slice.representative state) = 0) :
    AtInternalTimeOrigin (B.transition state) :=
  (B.clock_eq_zero_iff_atInternalTimeOrigin state).mp h

/--
A nonzero relational-clock reading implies a nonzero ConeGauge reading only
through explicit bridge compatibility data.
-/
theorem specification_bridge_nonzero_reading
    {η : TwoTimeMetric V} {State : Type v}
    (B : PseudoEntropyClockBridge η State) (state : State)
    (h : B.clock (B.slice.representative state) ≠ 0) :
    HasNonzeroInternalTimeReading (B.transition state) :=
  (B.clock_ne_zero_iff_hasNonzeroInternalTimeReading state).mp h

/--
A classical two-path interference contained entirely in one constrained
`Sp2R` orbit has zero relative symplectic phase.
-/
theorem specification_pureGauge_interference_has_zero_phase
    {n₀ n₁ : ℕ} {η : TwoTimeMetric V}
    {interference : DiscreteInterference V n₀ n₁}
    (hpure : interference.IsPureGauge η) :
    interference.relativePhase η = 0 :=
  relativePhase_eq_zero_of_pureGauge hpure

/--
Reversal oddness of the pseudo-entropy reading follows only from a supplied
spectrum-reversal bridge and a conjugation-compatible logarithm branch.
-/
theorem specification_spectral_reading_is_reversal_odd
    {η : TwoTimeMetric V}
    (bridge : TransitionSpectrumBridge η)
    (branch : LogBranch)
    (hbranch : bridge.BranchCompatible branch)
    (pair : OrientedGaugePair η) :
    (bridge.pseudoEntropy branch pair.reverse).im =
      -(bridge.pseudoEntropy branch pair).im :=
  bridge.pseudoEntropy_im_reverse branch hbranch pair

/--
The real part is reversal even under the same explicit spectral and branch
compatibility hypotheses.
-/
theorem specification_spectral_realPart_is_reversal_even
    {η : TwoTimeMetric V}
    (bridge : TransitionSpectrumBridge η)
    (branch : LogBranch)
    (hbranch : bridge.BranchCompatible branch)
    (pair : OrientedGaugePair η) :
    (bridge.pseudoEntropy branch pair.reverse).re =
      (bridge.pseudoEntropy branch pair).re :=
  bridge.pseudoEntropy_re_reverse branch hbranch pair

/--
A pure-gauge two-path interference has zero imaginary pseudo entropy in the
phase-resolved toy model.
-/
theorem specification_pureGauge_toyPseudoEntropy_im_zero
    {n₀ n₁ : ℕ} {η : TwoTimeMetric V}
    {interference : OrientedGaugeInterference η n₀ n₁}
    (hpure : interference.toDiscreteInterference.IsPureGauge η)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (κ hbar : ℝ) :
    (holonomyPseudoEntropy p κ hbar interference).im = 0 := by
  have hphase : interference.relativePhase = 0 :=
    relativePhase_eq_zero_of_pureGauge hpure
  change
    (phaseResolvedPseudoEntropy p κ
      (interference.relativePhase / hbar)).im = 0
  rw [hphase, zero_div]
  exact phaseResolvedPseudoEntropy_im_zero hp hp1 κ

/--
At the same pure-gauge phase origin the real part remains the binary Shannon
entropy; phase zero therefore does not mean pseudo entropy zero.
-/
theorem specification_pureGauge_toyPseudoEntropy_re
    {n₀ n₁ : ℕ} {η : TwoTimeMetric V}
    {interference : OrientedGaugeInterference η n₀ n₁}
    (hpure : interference.toDiscreteInterference.IsPureGauge η)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (κ hbar : ℝ) :
    (holonomyPseudoEntropy p κ hbar interference).re =
      -p * Real.log p - (1 - p) * Real.log (1 - p) := by
  have hphase : interference.relativePhase = 0 :=
    relativePhase_eq_zero_of_pureGauge hpure
  change
    (phaseResolvedPseudoEntropy p κ
      (interference.relativePhase / hbar)).re =
        -p * Real.log p - (1 - p) * Real.log (1 - p)
  rw [hphase, zero_div]
  exact phaseResolvedPseudoEntropy_re_at_zero hp hp1 κ

end TwoTime
end LeanPlayground

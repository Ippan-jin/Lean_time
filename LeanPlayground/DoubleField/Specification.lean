/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DoubleField.GaugeOrbit
import LeanPlayground.DoubleField.ODD
import LeanPlayground.DoubleField.GeneralizedMetric
import LeanPlayground.DoubleField.Examples.Translation
import LeanPlayground.DoubleField.Examples.SplitSection
import LeanPlayground.DoubleField.Examples.CircleGeneralizedMetric
import LeanPlayground.DoubleField.Examples.BarsFlow

/-!
# Double-field-theory specification guardrails

This file collects the central claims of the formalization in compact public
theorems.  In particular, the finite result is obtained from a supplied global
flow and ordinary Fréchet differentiation; it does not assume a Taylor series.
-/

namespace LeanPlayground
namespace DoubleField

open ConformalSigma

universe u

noncomputable section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/--
For the unit coordinate-gauge coefficient, the section constraint,
infinitesimal invariance, and finite-flow invariance form an equivalence chain.
-/
theorem specification_section_infinitesimal_finite
    (η : DoubledMetric E) (ψ f : ScalarField E)
    (hψ : HasSymmetricHessian E ψ)
    (Φ : GeneratedGaugeFlow
      (coordinateGaugeVector η (ScalarField.const 1) ψ hψ)) :
    (StrongSectionPair η ψ f ↔
        LieInvariant
          (coordinateGaugeVector η (ScalarField.const 1) ψ hψ) f) ∧
      (LieInvariant
          (coordinateGaugeVector η (ScalarField.const 1) ψ hψ) f ↔
        FlowInvariant Φ f) := by
  constructor
  · change StrongSectionPair η ψ f ↔
      ∀ x, f.derivative x
        (coordinateGaugeDirection η (ScalarField.const 1) ψ x) = 0
    exact strongSectionPair_iff_unit_coordinateGauge η ψ f
  · exact (flowInvariant_iff_lieInvariant Φ f).symm

/-- Self-parallelness identifies a certified flow with the paper's affine shift. -/
theorem specification_selfParallel_flow_is_affine
    {X : VectorField E} (Φ : GeneratedGaugeFlow X)
    (hX : IsSelfParallel X) (s : ℝ) (x : E) :
    Φ s x = x + s • X x :=
  flow_eq_affine_of_isSelfParallel Φ hX s x

/-- Every admissible scalar field has a representative-independent quotient function. -/
theorem specification_admissible_field_descends
    {η : DoubledMetric E} {𝓕 : StrongSectionFamily (E := E) η}
    (f : Field 𝓕) :
    ∃ F : GaugeOrbit 𝓕 → ℝ,
      ∀ x, F (gaugeProjection 𝓕 x) = f.1 x :=
  ⟨f.descend, f.descend_gaugeProjection⟩

/-- The standard polarization makes all physical-coordinate fields compatible. -/
theorem specification_standard_split_section
    (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] (f g : ScalarField W) :
    StrongSectionPair (SplitSection.metric W)
      (SplitSection.physicalLift W f) (SplitSection.physicalLift W g) :=
  SplitSection.strongSectionPair_physicalLift W f g

/-- The dual polarization is equally admissible, and is exchanged with the
physical polarization by the split `O(D,D)` isometry. -/
theorem specification_standard_dual_section
    (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] (f g : ScalarField W) :
    StrongSectionPair (SplitSection.metric W)
      (SplitSection.dualLift W f) (SplitSection.dualLift W g) ∧
      SplitSection.swapIsometry W • SplitSection.physicalLift W f =
        SplitSection.dualLift W f :=
  ⟨SplitSection.strongSectionPair_dualLift W f g,
    SplitSection.swapIsometry_smul_physicalLift W f⟩

/-- In one doubled dimension the integral full T-duality is an involution. -/
theorem specification_odd_one_fullSwap
    (x : SplitSpace ℤ (Fin 1)) :
    SplitOrthogonalGroup.fullSwap
        (SplitOrthogonalGroup.fullSwap x) = x :=
  SplitOrthogonalGroup.fullSwap_involutive x

/-- A factorized duality gives a certified involution in two dimensions. -/
theorem specification_odd_two_factorized
    (x : SplitSpace ℤ (Fin 2)) :
    let T := SplitOrthogonalGroup.factorizedDuality
      (R := ℤ) ({0} : Finset (Fin 2))
    T (T x) = x := by
  dsimp only
  exact SplitOrthogonalGroup.factorizedDuality_involutive {0} x

/-- The same partial `D = 2` T-duality preserves the split pairing. -/
theorem specification_odd_two_factorized_pairing
    (x y : SplitSpace ℤ (Fin 2)) :
    let T := SplitOrthogonalGroup.factorizedDuality
      (R := ℤ) ({0} : Finset (Fin 2))
    SplitSpace.pairing ℤ (Fin 2) (T x) (T y) =
      SplitSpace.pairing ℤ (Fin 2) x y := by
  dsimp only
  exact SplitOrthogonalGroup.pairing_map _ x y

/-- Simultaneous coordinate permutations preserve the split pairing. -/
theorem specification_odd_two_permutation
    (x y : SplitSpace ℤ (Fin 2)) :
    let P := SplitOrthogonalGroup.coordinatePermutation
      (R := ℤ) (Equiv.swap (0 : Fin 2) 1)
    SplitSpace.pairing ℤ (Fin 2) (P x) (P y) =
      SplitSpace.pairing ℤ (Fin 2) x y := by
  dsimp only
  exact SplitOrthogonalGroup.pairing_map _ x y

/-- Coordinate permutation composition agrees with the `O(2,2)` group law. -/
theorem specification_odd_two_permutation_groupLaw
    (e f : Fin 2 ≃ Fin 2) :
    SplitOrthogonalGroup.coordinatePermutation (R := ℤ) (e.trans f) =
      SplitOrthogonalGroup.coordinatePermutation e *
        SplitOrthogonalGroup.coordinatePermutation f :=
  SplitOrthogonalGroup.coordinatePermutation_trans e f

/-- Public covariance statement for an arbitrary generalized metric. -/
theorem specification_generalizedMetric_odd_covariance
    {η : DoubledMetric E} (H : DoubledGeneralizedMetric η)
    (g : DoubledIsometry η) (u v : E) :
    (g • H).form (g u) (g v) = H.form u v :=
  H.transport_form_map g u v

/-- The `D = 1`, `B = 0` abstract generalized metric is exactly the standard
circle momentum--winding quadratic form. -/
theorem specification_circleGeneralizedMetric_realization
    (alphaPrime radius : ℝ) (hAlpha : 0 < alphaPrime) (hRadius : 0 < radius)
    (u v : SplitSection.Space ℝ) :
    (SplitSection.CircleGeneralizedMetric.circle
      alphaPrime radius hAlpha hRadius).form u v =
      alphaPrime / radius ^ 2 * u.fst * v.fst +
        radius ^ 2 / alphaPrime * u.snd * v.snd :=
  SplitSection.CircleGeneralizedMetric.circle_form_apply
    alphaPrime radius hAlpha hRadius u v

/-- The concrete circle background transforms by the split-coordinate swap. -/
theorem specification_circleGeneralizedMetric_tDual
    (alphaPrime radius : ℝ) (hAlpha : 0 < alphaPrime) (hRadius : 0 < radius)
    (u v : SplitSection.Space ℝ) :
    (SplitSection.CircleGeneralizedMetric.circle
      alphaPrime (alphaPrime / radius) hAlpha
      (div_pos hAlpha hRadius)).form
        (SplitSection.swap ℝ u) (SplitSection.swap ℝ v) =
      (SplitSection.CircleGeneralizedMetric.circle
        alphaPrime radius hAlpha hRadius).form u v :=
  SplitSection.CircleGeneralizedMetric.circle_dual_swap_form
    alphaPrime radius hAlpha hRadius u v

/-- Both Bars shear generators are represented by their affine global flows. -/
theorem specification_bars_shear_flows
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (s : ℝ) (z : TwoTime.PhasePoint V) :
    BarsFlow.q11Flow (V := V) s z =
        z + s • BarsFlow.q11VectorField (V := V) z ∧
      BarsFlow.q22Flow (V := V) s z =
        z + s • BarsFlow.q22VectorField (V := V) z :=
  ⟨BarsFlow.q11Flow_affine (V := V) s z,
    BarsFlow.q22Flow_affine (V := V) s z⟩

/-- The mixed Bars scaling generator is a regression witness for the hypothesis. -/
theorem specification_bars_mixed_generator_not_selfParallel :
    ¬ IsSelfParallel (BarsFlow.q12VectorField (V := ℝ)) :=
  BarsFlow.q12_not_isSelfParallel_real

end


end DoubleField
end LeanPlayground

/-! Executable dependency audit for the new `O(D,D)` layer. -/

#print axioms LeanPlayground.DoubleField.specification_odd_one_fullSwap
#print axioms LeanPlayground.DoubleField.specification_odd_two_factorized
#print axioms LeanPlayground.DoubleField.specification_odd_two_factorized_pairing
#print axioms LeanPlayground.DoubleField.specification_odd_two_permutation
#print axioms LeanPlayground.DoubleField.specification_odd_two_permutation_groupLaw
#print axioms LeanPlayground.DoubleField.specification_standard_dual_section
#print axioms LeanPlayground.DoubleField.specification_generalizedMetric_odd_covariance
#print axioms LeanPlayground.DoubleField.specification_circleGeneralizedMetric_realization
#print axioms LeanPlayground.DoubleField.specification_circleGeneralizedMetric_tDual

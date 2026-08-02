/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ClosedString.Circle
import LeanPlayground.ClosedString.StatisticalDuality
import LeanPlayground.ClosedString.CountableDuality
import LeanPlayground.ClosedString.BarsBridge
import LeanPlayground.ClosedString.PhaseRealization
import LeanPlayground.DoubleField.Examples.CircleGeneralizedMetric

/-!
# Closed-string information-geometry specification

This file presents the main circle T-duality and statistical-duality claims as
compact public theorems.  The physical statements compare a circle background
only with its T-dual background.  The statistical `pi` bound is universal and
does not assert that observations at arbitrary unrelated radii have equal
Fisher distance.
-/

namespace LeanPlayground
namespace ClosedString

open InformationGeometry

noncomputable section

universe u v w x

/-- Dualizing a circle background twice recovers the original background. -/
theorem specification_circleDual_involutive (C : CircleBackground) :
    C.dual.dual = C :=
  CircleBackground.dual_dual C

/-- Exchanging momentum and winding twice recovers the original mode. -/
theorem specification_modeTDual_involutive (m : ClosedStringMode) :
    m.tDual.tDual = m :=
  ClosedStringMode.tDual_tDual m

/-- Circle T-duality fixes `pL` and reverses the sign of `pR`. -/
theorem specification_leftRightMomentum_covariant
    (C : CircleBackground) (m : ClosedStringMode) :
    leftMomentum C.dual m.tDual = leftMomentum C m ∧
      rightMomentum C.dual m.tDual = -rightMomentum C m :=
  ⟨leftMomentum_dual_tDual C m, rightMomentum_dual_tDual C m⟩

/-- The compact zero-mode mass contribution is invariant under T-duality. -/
theorem specification_compactMass_invariant
    (C : CircleBackground) (m : ClosedStringMode) :
    compactMass C.dual m.tDual = compactMass C m :=
  compactMass_dual_tDual C m

/-- The level-matching condition is invariant under momentum--winding exchange. -/
theorem specification_levelMatching_invariant
    (m : ClosedStringMode) (N : OscillatorLevels) :
    LevelMatched m.tDual N ↔ LevelMatched m N :=
  levelMatched_tDual_iff m N

/-- The circle generalized metric transforms covariantly under T-duality. -/
theorem specification_circleGeneralizedMetric_covariant
    (C : CircleBackground) (z z' : CircleCharge) :
    circleGeneralizedMetric C.dual
        (CircleCharge.tDual z) (CircleCharge.tDual z') =
      circleGeneralizedMetric C z z' :=
  circleGeneralizedMetric_dual_tDual C z z'

/-- The circle bilinear form is the coordinate expression of the abstract
`D = 1`, `B = 0` doubled generalized metric. -/
theorem specification_circleGeneralizedMetric_abstract_realization
    (C : CircleBackground) (z z' : CircleCharge) :
    (DoubleField.SplitSection.CircleGeneralizedMetric.circle
      C.alphaPrime C.radius C.alphaPrime_pos C.radius_pos).form
        (WithLp.toLp 2 z) (WithLp.toLp 2 z') =
      circleGeneralizedMetric C z z' := by
  simpa only [WithLp.toLp_fst, WithLp.toLp_snd,
    circleGeneralizedMetric_apply] using
    (DoubleField.SplitSection.CircleGeneralizedMetric.circle_form_apply
      C.alphaPrime C.radius C.alphaPrime_pos C.radius_pos
      (WithLp.toLp 2 z) (WithLp.toLp 2 z'))

/-- On integral charges, the generalized-metric norm has the fixed mass normalization. -/
theorem specification_circleModeMetric_mass
    (C : CircleBackground) (m : ClosedStringMode) :
    circleModeMetric C m m = C.alphaPrime / 2 * compactMass C m :=
  circleModeMetric_self_eq_compactMass C m

/-- The unwrapped right-moving phase is T-odd and its wrapped holonomy is
complex-conjugated. -/
theorem specification_orientedPhase_tDual
    (scale : RightMovingPhaseScale) (state : CircleModeState) :
    rightMovingTheta scale state.tDual = -rightMovingTheta scale state ∧
      rightMovingHolonomy scale state.tDual =
        star (rightMovingHolonomy scale state) :=
  ⟨rightMovingTheta_tDual scale state,
    rightMovingHolonomy_tDual scale state⟩

/-- On the pullback phase cover, T-duality negates both unwrapped time and the
integer deck displacement recording history. -/
theorem specification_orientedPhaseCover_tDual
    (scale : RightMovingPhaseScale) (state : CircleModeState) (k : ℤ) :
    (rightMovingWrappedPhaseInvolution scale).liftTransform
        (ConeGauge.PhaseCoverState.deckShift k
          (rightMovingPhaseCoverState scale state)) =
      ConeGauge.PhaseCoverState.deckShift (-k)
        (rightMovingPhaseCoverState scale state.tDual) :=
  rightMovingPhaseCover_tDual_deckShift scale state k

/-- The real representatives `pi` and `-pi` are distinct orientations but
wrap to the same unit-complex point. -/
theorem specification_orientedPi_wraps_to_neg_one :
    Real.pi ≠ -Real.pi ∧
      phaseHolonomy Real.pi = -1 ∧
      phaseHolonomy (-Real.pi) = -1 :=
  ⟨pi_ne_neg_pi, phaseHolonomy_pi, phaseHolonomy_neg_pi⟩

/-- Unlike the oriented phase coordinate, a Fisher distance can never be the
negative endpoint `-pi`. -/
theorem specification_closedFisherDistance_ne_neg_pi
    {ι : Type u} [Fintype ι]
    (p q : ClosedProbabilitySimplex ι) :
    p.fisherDistance q ≠ -Real.pi := by
  intro hneg
  have hnonneg := ClosedProbabilitySimplex.fisherDistance_nonneg p q
  have hpi := Real.pi_pos
  rw [hneg] at hnonneg
  linarith

/-- The finite momentum--winding cutoff exchange is an involution. -/
theorem specification_cutoffTDuality_involutive
    (D : Type u) (N : ℕ) (z : ModeCutoff D N) :
    cutoffTDuality D N (cutoffTDuality D N z) = z :=
  cutoffTDuality_involutive D N z

/-- The symmetric finite cutoff has a concrete point-observation statistical
duality witness; both its observation square and Fisher isometry type-check. -/
theorem specification_cutoffStatisticalDuality
    (D : Type u) [Fintype D] [DecidableEq D] (N : ℕ)
    (z z' : ModeCutoff D N) :
    let W := cutoffStatisticalDualityWitness D N
    W.observeRight (W.stateEquiv z) =
        (W.observeLeft z).relabel W.outcomeEquiv ∧
      (W.observeRight (W.stateEquiv z)).fisherDistance
          (W.observeRight (W.stateEquiv z')) =
        (W.observeLeft z).fisherDistance (W.observeLeft z') := by
  let W := cutoffStatisticalDualityWitness D N
  exact ⟨W.naturality z, W.fisherDistance_eq z z'⟩

/-- Every integral `O(D,D)` element is a Fisher isometry on the full countable
momentum--winding lattice.  No finite coordinate box is asserted invariant. -/
theorem specification_narain_odd_fisher_isometry
    {D : Type u} [Fintype D] (g : DoubleField.ODDIntegral D)
    (p q : CountableProbability (NarainMode D)) :
    (p.relabel (narainOutcomeDuality g)).fisherDistance
        (q.relabel (narainOutcomeDuality g)) = p.fisherDistance q :=
  narain_fisherDistance_invariant g p q

/--
A strict statistical duality is simultaneously a Fisher isometry and obeys
the unattained universal `pi` bound on both sides of the duality square.
-/
theorem specification_strictStatisticalDuality
    {StateLeft : Type u} {StateRight : Type v}
    {OutcomeLeft : Type w} {OutcomeRight : Type x}
    [Fintype OutcomeLeft] [Fintype OutcomeRight] [Nonempty OutcomeLeft]
    (W : StrictStatisticalDualityWitness
      StateLeft StateRight OutcomeLeft OutcomeRight)
    (s t : StateLeft) :
    fisherDistance
        (W.observeRight (W.stateEquiv s))
        (W.observeRight (W.stateEquiv t)) =
        fisherDistance (W.observeLeft s) (W.observeLeft t) ∧
      fisherDistance (W.observeLeft s) (W.observeLeft t) < Real.pi ∧
      fisherDistance
        (W.observeRight (W.stateEquiv s))
        (W.observeRight (W.stateEquiv t)) < Real.pi :=
  ⟨W.fisherDistance_eq s t, W.fisherDistance_lt_pi s t,
    W.dual_fisherDistance_lt_pi s t⟩

/--
A closed-simplex statistical duality is a Fisher isometry and obeys the
attained universal `pi` bound on both sides of the duality square.
-/
theorem specification_closedStatisticalDuality
    {StateLeft : Type u} {StateRight : Type v}
    {OutcomeLeft : Type w} {OutcomeRight : Type x}
    [Fintype OutcomeLeft] [Fintype OutcomeRight]
    (W : StatisticalDualityWitness
      StateLeft StateRight OutcomeLeft OutcomeRight)
    (s t : StateLeft) :
    (W.observeRight (W.stateEquiv s)).fisherDistance
        (W.observeRight (W.stateEquiv t)) =
        (W.observeLeft s).fisherDistance (W.observeLeft t) ∧
      (W.observeLeft s).fisherDistance (W.observeLeft t) ≤ Real.pi ∧
      (W.observeRight (W.stateEquiv s)).fisherDistance
        (W.observeRight (W.stateEquiv t)) ≤ Real.pi :=
  ⟨W.fisherDistance_eq s t, W.fisherDistance_le_pi s t,
    W.dual_fisherDistance_le_pi s t⟩

/-- Positive overlap upgrades the closed universal bound to a strict bound. -/
theorem specification_closedStatisticalDuality_lt_pi_of_positiveOverlap
    {StateLeft : Type u} {StateRight : Type v}
    {OutcomeLeft : Type w} {OutcomeRight : Type x}
    [Fintype OutcomeLeft] [Fintype OutcomeRight]
    (W : StatisticalDualityWitness
      StateLeft StateRight OutcomeLeft OutcomeRight)
    (s t : StateLeft)
    (h : StatisticalDualityWitness.PositiveOverlap
      (W.observeLeft s) (W.observeLeft t)) :
    (W.observeLeft s).fisherDistance (W.observeLeft t) < Real.pi :=
  W.fisherDistance_lt_pi_of_positiveOverlap s t h

/-- An abstract Bars--DFT intertwiner simultaneously supplies transformed
constraint preservation, cross-description Fisher isometry, and the universal
closed-simplex bound.  This statement does not equate the two constraint
notions. -/
theorem specification_barsDFT_intertwiner
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type v} [AddCommGroup V] [Module ℝ V]
    {etaDFT : DoubleField.DoubledMetric E}
    {etaBars : TwoTime.TwoTimeMetric V}
    {OutcomeDFT : Type w} {OutcomeBars : Type x}
    [Fintype OutcomeDFT] [Fintype OutcomeBars]
    (W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars)
    {z z' : E} (hz : z ∈ W.admissible) (hz' : z' ∈ W.admissible) :
    TwoTime.SatisfiesSp2Constraints etaBars (W.embedding (W.odd • z)) ∧
      (W.observeBars (W.sp2 • W.embedding z)).fisherDistance
          (W.observeBars (W.sp2 • W.embedding z')) =
        (W.observeDFT (W.odd • z)).fisherDistance
          (W.observeDFT (W.odd • z')) ∧
      (W.observeDFT z).fisherDistance (W.observeDFT z') ≤ Real.pi :=
  ⟨W.odd_smul_mapsToBarsConstraint hz,
    W.transformed_fisherDistance_eq hz hz', W.fisherDistance_le_pi z z'⟩

/-- The selected doubled isometry is even on the embedded Bars phase, while
path reversal and its composition with that isometry are odd. -/
theorem specification_barsPhase_action_split
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type v} [AddCommGroup V] [Module ℝ V]
    {etaDFT : DoubleField.DoubledMetric E}
    {etaBars : TwoTime.TwoTimeMetric V}
    {OutcomeDFT : Type w} {OutcomeBars : Type x}
    [Fintype OutcomeDFT] [Fintype OutcomeBars]
    (W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars)
    (hbar : PositiveHbar) {n₀ n₁ : ℕ}
    (interference : DoubledInterference E n₀ n₁) :
    W.barsTheta hbar (interference.mapOdd W.odd) =
        W.barsTheta hbar interference ∧
      W.barsTheta hbar interference.reverse =
        -W.barsTheta hbar interference ∧
      W.barsTheta hbar (interference.mapOdd W.odd).reverse =
        -W.barsTheta hbar interference ∧
      W.barsHolonomy hbar (interference.mapOdd W.odd).reverse =
        star (W.barsHolonomy hbar interference) :=
  ⟨W.barsTheta_mapOdd hbar interference,
    W.barsTheta_reverse hbar interference,
    W.barsTheta_mapOdd_reverse hbar interference,
    W.barsHolonomy_mapOdd_reverse hbar interference⟩

/-- Conditional no-go for a purely symplectic realization of the T-odd
right-moving phase. -/
theorem specification_symplecticOnlyPhase_noGo
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type v} [AddCommGroup V] [Module ℝ V]
    {etaDFT : DoubleField.DoubledMetric E}
    {etaBars : TwoTime.TwoTimeMetric V}
    {OutcomeDFT : Type w} {OutcomeBars : Type x}
    [Fintype OutcomeDFT] [Fintype OutcomeBars]
    {scale : RightMovingPhaseScale}
    {W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars}
    {hbar : PositiveHbar} {n₀ n₁ : ℕ}
    (R : SymplecticOnlyPhaseRealization scale W hbar n₀ n₁)
    (state : CircleModeState) :
    rightMovingTheta scale state = 0 ∧
      W.barsTheta hbar (R.interference state) = 0 :=
  ⟨R.rightMovingTheta_eq_zero state, R.barsTheta_eq_zero state⟩

/-- Adding Bars path reversal supplies the same oddness and holonomy
conjugation as the circle T-duality law. -/
theorem specification_reversingPhase_covariant
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type v} [AddCommGroup V] [Module ℝ V]
    {etaDFT : DoubleField.DoubledMetric E}
    {etaBars : TwoTime.TwoTimeMetric V}
    {OutcomeDFT : Type w} {OutcomeBars : Type x}
    [Fintype OutcomeDFT] [Fintype OutcomeBars]
    {scale : RightMovingPhaseScale}
    {W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars}
    {hbar : PositiveHbar} {n₀ n₁ : ℕ}
    (R : ReversingPhaseRealization scale W hbar n₀ n₁)
    (state : CircleModeState) :
    W.barsTheta hbar (R.interference state.tDual) =
        -W.barsTheta hbar (R.interference state) ∧
      W.barsHolonomy hbar (R.interference state.tDual) =
        star (W.barsHolonomy hbar (R.interference state)) :=
  ⟨R.barsTheta_tDual state, R.barsHolonomy_tDual state⟩

/-- Exchanging equal-length interference arms is an alternative realization
of the same odd phase and conjugated holonomy. -/
theorem specification_swappingPhase_covariant
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type v} [AddCommGroup V] [Module ℝ V]
    {etaDFT : DoubleField.DoubledMetric E}
    {etaBars : TwoTime.TwoTimeMetric V}
    {OutcomeDFT : Type w} {OutcomeBars : Type x}
    [Fintype OutcomeDFT] [Fintype OutcomeBars]
    {scale : RightMovingPhaseScale}
    {W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars}
    {hbar : PositiveHbar} {n : ℕ}
    (R : SwappingPhaseRealization scale W hbar n)
    (state : CircleModeState) :
    W.barsTheta hbar (R.interference state.tDual) =
        -W.barsTheta hbar (R.interference state) ∧
      W.barsHolonomy hbar (R.interference state.tDual) =
        star (W.barsHolonomy hbar (R.interference state)) :=
  ⟨R.barsTheta_tDual state, R.barsHolonomy_tDual state⟩

/-- Under the explicit spectral, branch, and phase-identification contract,
T-duality conjugates pseudo entropy, preserves its real part, and negates its
imaginary part. -/
theorem specification_tDualPseudoEntropy_covariant
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type v} [AddCommGroup V] [Module ℝ V]
    {etaDFT : DoubleField.DoubledMetric E}
    {etaBars : TwoTime.TwoTimeMetric V}
    {OutcomeDFT : Type w} {OutcomeBars : Type x}
    [Fintype OutcomeDFT] [Fintype OutcomeBars]
    {scale : RightMovingPhaseScale}
    {W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars}
    {bridge : TwoTime.TransitionSpectrumBridge etaBars}
    (R : TDualPseudoEntropyPhaseRealization scale W bridge)
    (state : CircleModeState) :
    bridge.pseudoEntropy R.branch (R.pair state.tDual) =
        star (bridge.pseudoEntropy R.branch (R.pair state)) ∧
      (bridge.pseudoEntropy R.branch (R.pair state.tDual)).re =
        (bridge.pseudoEntropy R.branch (R.pair state)).re ∧
      (bridge.pseudoEntropy R.branch (R.pair state.tDual)).im =
        -(bridge.pseudoEntropy R.branch (R.pair state)).im :=
  ⟨R.pseudoEntropy_tDual state, R.pseudoEntropy_re_tDual state,
    R.pseudoEntropy_im_tDual state⟩

/-- A T-duality-fixed state is at the origin of both the unwrapped circle
phase and the identified pseudo-entropy imaginary coordinate. -/
theorem specification_tDualFixed_phase_im_zero
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type v} [AddCommGroup V] [Module ℝ V]
    {etaDFT : DoubleField.DoubledMetric E}
    {etaBars : TwoTime.TwoTimeMetric V}
    {OutcomeDFT : Type w} {OutcomeBars : Type x}
    [Fintype OutcomeDFT] [Fintype OutcomeBars]
    {scale : RightMovingPhaseScale}
    {W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars}
    {bridge : TwoTime.TransitionSpectrumBridge etaBars}
    (R : TDualPseudoEntropyPhaseRealization scale W bridge)
    {state : CircleModeState} (hfixed : state.tDual = state) :
    rightMovingTheta scale state = 0 ∧
      (bridge.pseudoEntropy R.branch (R.pair state)).im = 0 :=
  ⟨rightMovingTheta_eq_zero_of_tDual_fixed scale hfixed,
    R.pseudoEntropy_im_eq_zero_of_tDual_fixed hfixed⟩

/-- A point mass on the closed two-outcome simplex. -/
def finTwoPointMass (i : Fin 2) : ClosedProbabilitySimplex (Fin 2) where
  toFun j := if j = i then 1 else 0
  nonnegative j := by split <;> norm_num
  mass_eq_one := by simp [InformationGeometry.mass]

@[simp]
theorem finTwoPointMass_apply (i j : Fin 2) :
    finTwoPointMass i j = if j = i then 1 else 0 :=
  rfl

/-- Exchange the two outcomes of `Fin 2`. -/
def finTwoSwap : Fin 2 ≃ Fin 2 :=
  Equiv.swap 0 1

/-- Relabelling the zero point mass by the swap gives the one point mass. -/
theorem finTwoPointMass_zero_relabel_swap :
    (finTwoPointMass 0).relabel finTwoSwap = finTwoPointMass 1 := by
  ext j
  fin_cases j <;> simp [finTwoSwap]

/-- Relabelling the one point mass by the swap gives the zero point mass. -/
theorem finTwoPointMass_one_relabel_swap :
    (finTwoPointMass 1).relabel finTwoSwap = finTwoPointMass 0 := by
  ext j
  fin_cases j <;> simp [finTwoSwap]

/-- The two point masses have disjoint support. -/
theorem finTwoPointMass_zero_one_disjoint :
    ClosedProbabilitySimplex.DisjointSupport
      (finTwoPointMass 0) (finTwoPointMass 1) := by
  intro i
  fin_cases i <;> norm_num

/-- The closed Fisher distance attains `pi` on the two disjoint point masses. -/
theorem specification_finTwoPointMass_distance_eq_pi :
    (finTwoPointMass 0).fisherDistance (finTwoPointMass 1) = Real.pi :=
  (ClosedProbabilitySimplex.fisherDistance_eq_pi_iff _ _).2
    finTwoPointMass_zero_one_disjoint

end

end ClosedString
end LeanPlayground

/-!
The commands below audit the dependency footprint of the main specification
theorems.  Mathlib's standard logical axioms may appear; this file introduces
no custom axiom.
-/

#print axioms LeanPlayground.ClosedString.specification_circleDual_involutive
#print axioms LeanPlayground.ClosedString.specification_leftRightMomentum_covariant
#print axioms LeanPlayground.ClosedString.specification_circleGeneralizedMetric_covariant
#print axioms LeanPlayground.ClosedString.specification_circleGeneralizedMetric_abstract_realization
#print axioms LeanPlayground.ClosedString.specification_orientedPhase_tDual
#print axioms LeanPlayground.ClosedString.specification_orientedPhaseCover_tDual
#print axioms LeanPlayground.ClosedString.specification_orientedPi_wraps_to_neg_one
#print axioms LeanPlayground.ClosedString.specification_closedFisherDistance_ne_neg_pi
#print axioms LeanPlayground.ClosedString.specification_cutoffStatisticalDuality
#print axioms LeanPlayground.ClosedString.specification_narain_odd_fisher_isometry
#print axioms LeanPlayground.ClosedString.specification_strictStatisticalDuality
#print axioms LeanPlayground.ClosedString.specification_closedStatisticalDuality
#print axioms LeanPlayground.ClosedString.specification_barsDFT_intertwiner
#print axioms LeanPlayground.ClosedString.specification_barsPhase_action_split
#print axioms LeanPlayground.ClosedString.specification_symplecticOnlyPhase_noGo
#print axioms LeanPlayground.ClosedString.specification_reversingPhase_covariant
#print axioms LeanPlayground.ClosedString.specification_swappingPhase_covariant
#print axioms LeanPlayground.ClosedString.specification_tDualPseudoEntropy_covariant
#print axioms LeanPlayground.ClosedString.specification_tDualFixed_phase_im_zero
#print axioms LeanPlayground.ClosedString.specification_finTwoPointMass_distance_eq_pi

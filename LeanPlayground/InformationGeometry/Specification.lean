/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.InformationGeometry.AffineHessian
import LeanPlayground.InformationGeometry.ClassicalDomain
import LeanPlayground.InformationGeometry.ClosedSimplex
import LeanPlayground.InformationGeometry.Countable
import LeanPlayground.InformationGeometry.ClassicalQuantumBridge
import LeanPlayground.InformationGeometry.Purification
import LeanPlayground.InformationGeometry.QuantumDomain
import LeanPlayground.InformationGeometry.QuantumMetrics
import LeanPlayground.InformationGeometry.ClosedHomothetyBridge

/-!
# Information-geometry specification guardrails

These theorems pin down the conventions which are easiest to conflate:
standard versus quarter Fisher normalization, angle versus chord distance,
distance versus oriented phase, and a positive information cone versus an
indefinite two-time null surface.
-/

namespace LeanPlayground
namespace InformationGeometry

universe u

noncomputable section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A Fisher distance is never the negatively oriented value `-pi`. -/
theorem specification_fisherDistance_ne_neg_pi
    (p q : ProbabilitySimplex ι) :
    fisherDistance p q ≠ -Real.pi := by
  have hnonnegative := fisherDistance_nonneg p q
  linarith [Real.pi_pos]

omit [DecidableEq ι] in
/-- Strict positivity makes the finite Fisher diameter bound unattained. -/
theorem specification_strictSimplex_distance_lt_pi
    [Nonempty ι] (p q : ProbabilitySimplex ι) :
    fisherDistance p q < Real.pi :=
  fisherDistance_lt_pi p q

omit [DecidableEq ι] in
/-- Finite outcome relabelling is an exact Fisher isometry on the open simplex. -/
theorem specification_strict_relabel_isometry
    {κ : Type*} [Fintype κ] (e : ι ≃ κ) (p q : ProbabilitySimplex ι) :
    fisherDistance (p.relabel e) (q.relabel e) = fisherDistance p q :=
  ProbabilitySimplex.fisherDistance_relabel e p q

/-- The `Fin 2` label swap is an explicit open-simplex Fisher isometry. -/
theorem specification_finTwo_strict_swap_isometry
    (p q : ProbabilitySimplex (Fin 2)) :
    fisherDistance (p.relabel (Equiv.swap 0 1))
        (q.relabel (Equiv.swap 0 1)) = fisherDistance p q :=
  ProbabilitySimplex.fisherDistance_relabel (Equiv.swap 0 1) p q

/-- The two boundary point masses of `Fin 2` attain the closed-simplex diameter. -/
theorem specification_finTwo_closed_distance_eq_pi :
    closedFisherDistance
        (ClosedProbabilitySimplex.dirac (0 : Fin 2))
        (ClosedProbabilitySimplex.dirac (1 : Fin 2)) = Real.pi := by
  exact ClosedProbabilitySimplex.fisherDistance_dirac_eq_pi (by decide)

/-- Swapping the two labels of `Fin 2` is a closed-simplex Fisher isometry. -/
theorem specification_finTwo_swap_isometry
    (p q : ClosedProbabilitySimplex (Fin 2)) :
    closedFisherDistance (p.relabel (Equiv.swap 0 1))
        (q.relabel (Equiv.swap 0 1)) = closedFisherDistance p q :=
  ClosedProbabilitySimplex.fisherDistance_relabel (Equiv.swap 0 1) p q

omit [DecidableEq ι] in
/-- A permutation kernel upgrades both data-processing inequalities to equalities. -/
theorem specification_permutationKernel_isometry
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (p q : ClosedProbabilitySimplex ι) :
    ((FiniteStochasticMap.ofEquiv e).mapProbability p).hellingerCoefficient
        ((FiniteStochasticMap.ofEquiv e).mapProbability q) =
        p.hellingerCoefficient q ∧
      ((FiniteStochasticMap.ofEquiv e).mapProbability p).fisherDistance
          ((FiniteStochasticMap.ofEquiv e).mapProbability q) =
        p.fisherDistance q :=
  ⟨FiniteStochasticMap.hellingerCoefficient_ofEquiv e p q,
    FiniteStochasticMap.fisherDistance_ofEquiv e p q⟩

omit [DecidableEq ι] in
/-- A finite stochastic coarse graining cannot increase closed Fisher distance. -/
theorem specification_closed_dataProcessing
    {κ : Type*} [Fintype κ] (M : FiniteStochasticMap ι κ)
    (p q : ClosedProbabilitySimplex ι) :
    closedFisherDistance (M.mapProbability p) (M.mapProbability q) ≤
      closedFisherDistance p q :=
  M.fisherDistance_mapProbability_le p q

/-- The identity strict Markov kernel preserves distance exactly. -/
theorem specification_markovIdentity_isometry
    (p q : ProbabilitySimplex ι) :
    fisherDistance ((FiniteMarkovMap.id ι).mapProbability p)
        ((FiniteMarkovMap.id ι).mapProbability q) = fisherDistance p q := by
  simp

omit [DecidableEq ι] in
/-- Complete irreversible coarse graining collapses every closed Fisher distance to zero. -/
theorem specification_discard_distance_eq_zero
    (p q : ClosedProbabilitySimplex ι) :
    closedFisherDistance
        ((FiniteStochasticMap.discard ι).mapProbability p)
        ((FiniteStochasticMap.discard ι).mapProbability q) = 0 := by
  simp

/-- Countable outcome relabelling is likewise an exact Fisher isometry. -/
theorem specification_countable_relabel_isometry
    {α β : Type*} [Countable α] [Countable β]
    (e : α ≃ β) (p q : CountableProbability α) :
    (p.relabel e).fisherDistance (q.relabel e) = p.fisherDistance q :=
  CountableProbability.fisherDistance_relabel e p q

/-- The concrete diagonal Lyapunov solver fixes the BW/Fisher factor to `1/4`. -/
theorem specification_diagonal_metric_is_quarterFisher
    (p : PositiveMeasure ι) (H K : ι → ℝ) :
    buresWassersteinMetric ι
        (diagonalLyapunovSolver ι p p.positive)
        (realDiagonalHermitian ι H) (realDiagonalHermitian ι K) =
      quarterFisherMetric p H K :=
  diagonal_buresWasserstein_eq_quarterFisherMetric p H K

/-- The two diagonal distance normalizations are recorded simultaneously. -/
theorem specification_diagonal_angle_and_chord
    [Nonempty ι] {p q : ProbabilitySimplex ι}
    (F : DiagonalFidelityCompatibility ι p q) :
    F.witness.buresAngle = fisherDistance p q / 2 ∧
      F.witness.buresChordDistance =
        2 * Real.sin (fisherDistance p q / 4) :=
  ⟨F.buresAngle_eq_fisherDistance_div_two,
    F.buresChordDistance_eq_two_sin_fisherDistance_div_four⟩

omit [DecidableEq ι] in
/-- Root and squared fidelity remain distinct conventions. -/
theorem specification_squaredFidelity_is_square
    {rho sigma : PositiveDefiniteMatrix ι}
    (F : FidelityWitness ι rho sigma) :
    squaredFidelity ι F = (rootFidelity ι F) ^ 2 :=
  squaredFidelity_eq_sq ι F

omit [DecidableEq ι] in
/-- The classical mass potential is also nonzero throughout its positive cone. -/
theorem specification_classicalCone_potential_ne_zero
    [Nonempty ι] (C : ClassicalDomainHomothetyContract ι)
    (p : ι → ℝ) (hp : p ∈ classicalPositiveCone ι) :
    C.homothety.potential p ≠ 0 :=
  C.potential_ne_zero p hp

omit [DecidableEq ι] in
/-- The BW cone's mass potential is positive, hence it has no `W = 0` point. -/
theorem specification_bwCone_potential_ne_zero
    [Nonempty ι] (R : BuresWassersteinDomainRealization ι)
    (p : HermitianMatrix ι) (hp : p ∈ R.domain) :
    R.homothety.potential p ≠ 0 :=
  R.potential_ne_zero p hp

/-- A noncommuting certified witness prevents unconditional quantum-metric uniqueness. -/
theorem specification_quantumFisher_not_unconditionally_unique
    {G₁ G₂ : QuantumMetricFamily (Fin 2)}
    (W : NoncommutativeMetricSeparationWitness G₁ G₂) :
    G₁ ≠ G₂ :=
  metric_ne_of_separationWitness W

end

end InformationGeometry
end LeanPlayground

/-!
The commands below are an executable dependency audit.  Standard logical
axioms used by Mathlib may appear; no declaration in this namespace introduces
a custom axiom.
-/

open LeanPlayground.InformationGeometry

#print axioms LeanPlayground.InformationGeometry.BregmanConstruction.recovers_hessian
#print axioms LeanPlayground.InformationGeometry.DomainWeightedClosedHomothety.metric_vector_self
#print axioms LeanPlayground.InformationGeometry.GeneralizedKLEguchiRecoveryContract.recovers_fisher
#print axioms LeanPlayground.InformationGeometry.generalizedKLDivergence_probability_eq
#print axioms LeanPlayground.InformationGeometry.fisherDistance_lt_pi
#print axioms LeanPlayground.InformationGeometry.specification_strict_relabel_isometry
#print axioms LeanPlayground.InformationGeometry.specification_finTwo_strict_swap_isometry
#print axioms LeanPlayground.InformationGeometry.specification_finTwo_closed_distance_eq_pi
#print axioms LeanPlayground.InformationGeometry.specification_finTwo_swap_isometry
#print axioms LeanPlayground.InformationGeometry.specification_permutationKernel_isometry
#print axioms LeanPlayground.InformationGeometry.specification_closed_dataProcessing
#print axioms LeanPlayground.InformationGeometry.specification_markovIdentity_isometry
#print axioms LeanPlayground.InformationGeometry.specification_discard_distance_eq_zero
#print axioms LeanPlayground.InformationGeometry.specification_countable_relabel_isometry
#print axioms LeanPlayground.InformationGeometry.binaryBoundaryDistance_tendsto_pi
#print axioms LeanPlayground.InformationGeometry.quarterFisher_lieDerivative_eq_two
#print axioms LeanPlayground.InformationGeometry.diagonal_buresWasserstein_eq_quarterFisherMetric
#print axioms DiagonalFidelityCompatibility.buresChordDistance_eq_two_sin_fisherDistance_div_four
#print axioms LeanPlayground.InformationGeometry.PurificationAmplitude.projection_rightUnitaryAction
#print axioms LeanPlayground.InformationGeometry.diagonal_sld_eq_fisher
#print axioms LeanPlayground.InformationGeometry.diagonal_bkm_eq_fisher
#print axioms
  LeanPlayground.InformationGeometry.BuresWassersteinDomainRealization.lieDerivative_eq_two
#print axioms LeanPlayground.InformationGeometry.sld_ne_bkm_of_noncommutativeWitness
#print axioms LeanPlayground.InformationGeometry.no_curved_constraints_of_potential_pos
#print axioms LeanPlayground.InformationGeometry.InformationCurvedSp2Bridge.noConstrainedPoint
#print axioms LeanPlayground.InformationGeometry.InformationCurvedSp2Bridge.normalizedBrackets
#print axioms LeanPlayground.InformationGeometry.ClassicalDomainHomothetyContract.noConstrainedPoint
#print axioms BuresWassersteinDomainRealization.noConstrainedPoint

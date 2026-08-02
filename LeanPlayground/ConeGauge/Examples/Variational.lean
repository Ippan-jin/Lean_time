/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Variational
import Mathlib.Tactic

/-!
# Toy variational examples

These examples exercise the boundary-cost, generalized-entropy, fixed-point,
relative-DEQ, and local IFT interfaces without asserting analytic physics.
-/

namespace LeanPlayground
namespace ConeGauge
namespace Examples

open Filter
open scoped Topology

/-- A zero boundary-cost model over one region and one boundary. -/
def zeroBoundaryCostModel : BoundaryCostModel Unit Unit where
  boundaryOf := id
  geometricCutCost := fun _ => 0
  phaseJumpCost := fun _ => 0
  holonomyMismatchCost := fun _ => 0
  parityLabelMismatchCost := fun _ => 0
  informationReadoutCost := fun _ => 0

theorem zeroBoundaryCostModel_total :
    totalBoundaryCost zeroBoundaryCostModel () = 0 := by
  norm_num [totalBoundaryCost, zeroBoundaryCostModel]

/-- A toy model whose geometric and parity/readout costs each contribute `1`. -/
def toyBoundaryCostModel : BoundaryCostModel Unit Unit where
  boundaryOf := id
  geometricCutCost := fun _ => 1
  phaseJumpCost := fun _ => 0
  holonomyMismatchCost := fun _ => 0
  parityLabelMismatchCost := fun _ => 1
  informationReadoutCost := fun _ => 0

theorem toyBoundaryCostModel_total :
    totalBoundaryCost toyBoundaryCostModel () = 2 := by
  norm_num [totalBoundaryCost, toyBoundaryCostModel]

/-- Two toy saddle candidates used to demonstrate a dominance switch. -/
inductive ToySaddleCandidate where
  | pathA
  | pathB
  deriving DecidableEq

/--
A two-saddle effective functional.  At parameter `false`, `pathA` dominates;
at parameter `true`, `pathB` dominates.
-/
def toyThetaGeneralizedEntropy :
    ThetaGeneralizedEntropy Bool ToySaddleCandidate where
  boundaryCost := fun select γ =>
    match select, γ with
    | false, ToySaddleCandidate.pathA => 0
    | false, ToySaddleCandidate.pathB => 1
    | true, ToySaddleCandidate.pathA => 1
    | true, ToySaddleCandidate.pathB => 0
  pseudoEntropyCost := fun _ _ => 0
  phaseHolonomyCost := fun _ _ => 0
  parityInfoAsymmetryCost := fun _ _ => 0

theorem toy_pathA_dominant_before :
    DominantSaddle toyThetaGeneralizedEntropy false
      ToySaddleCandidate.pathA := by
  intro δ
  cases δ <;>
    norm_num [DominantSaddle, MinimizesAt, Minimizes,
      ThetaGeneralizedEntropy.total, toyThetaGeneralizedEntropy]

theorem toy_pathB_dominant_after :
    DominantSaddle toyThetaGeneralizedEntropy true
      ToySaddleCandidate.pathB := by
  intro δ
  cases δ <;>
    norm_num [DominantSaddle, MinimizesAt, Minimizes,
      ThetaGeneralizedEntropy.total, toyThetaGeneralizedEntropy]

/-- The toy functional packages a saddle switch from `pathA` to `pathB`. -/
def toySaddleSwitch :
    SaddleSwitch toyThetaGeneralizedEntropy false true where
  oldCandidate := ToySaddleCandidate.pathA
  newCandidate := ToySaddleCandidate.pathB
  oldDominant := toy_pathA_dominant_before
  newDominant := toy_pathB_dominant_after
  switched := by decide

/-- The identity DEQ problem: every state is a fixed point. -/
def identityFixedPointProblem :
    FixedPointProblem ToySaddleCandidate Bool where
  step := fun z _ => z

/-- A toy regularity predicate which is always true. -/
def allRegularity :
    IFTRegularity ToySaddleCandidate Bool where
  regularAt := fun _ _ => True

def pathAFixedBefore :
    FixedPointWitness identityFixedPointProblem false where
  state := ToySaddleCandidate.pathA
  fixed := rfl

def pathAFixedAfter :
    FixedPointWitness identityFixedPointProblem true where
  state := ToySaddleCandidate.pathA
  fixed := rfl

def pathBFixedAfter :
    FixedPointWitness identityFixedPointProblem true where
  state := ToySaddleCandidate.pathB
  fixed := rfl

def pathARegularBefore :
    IFTRegularWitness identityFixedPointProblem allRegularity false where
  fixedPoint := pathAFixedBefore
  regular := trivial

def pathARegularAfter :
    IFTRegularWitness identityFixedPointProblem allRegularity true where
  fixedPoint := pathAFixedAfter
  regular := trivial

/-- Same-branch tracking is explicit, not derived from the fixed-point equation. -/
def pathASameSaddleBranch :
    SameSaddleBranch identityFixedPointProblem allRegularity false true where
  source := pathARegularBefore
  target := pathARegularAfter
  trackedWithinRegularRegion := True
  trackedWithinRegularRegion_holds := trivial

/--
The same toy DEQ fixed-point problem can also package an equilibrium saddle
switch when the dominant functional state changes.
-/
def toyEquilibriumSaddleSwitch :
    EquilibriumSaddleSwitch identityFixedPointProblem allRegularity
      toyThetaGeneralizedEntropy false true where
  oldFixed := pathAFixedBefore
  newFixed := pathBFixedAfter
  oldDominant := toy_pathA_dominant_before
  newDominant := toy_pathB_dominant_after
  switchReason := Or.inl (by decide)

section RelativeDEQExamples

/--
At a fixed base point with zero coupling, the `U = -I` auxiliary dynamics has
a genuine period-two orbit through `(0, 1)`.
-/
theorem negSkewStep_period_two :
    (skewStep (fun _ : ℝ ↦ (0 : ℝ))
      (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ)
      (fun _ : ℝ ↦ (0 : ℝ)))^[2] ((0 : ℝ), (1 : ℝ)) = (0, 1) := by
  exact skewStep_neg_iterate_two
    (𝕜 := ℝ) (Q := ℝ) (B := ℝ)
    (f := fun _ : ℝ ↦ 0) (c := fun _ : ℝ ↦ 0) (qStar := 0)
    rfl rfl 1

theorem negSkewStep_not_fixed :
    skewStep (fun _ : ℝ ↦ (0 : ℝ))
      (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ)
      (fun _ : ℝ ↦ (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) ≠ (0, 1) := by
  exact skewStep_neg_not_fixed
    (𝕜 := ℝ) (Q := ℝ) (B := ℝ)
    (f := fun _ : ℝ ↦ 0) (c := fun _ : ℝ ↦ 0) (qStar := 0)
    rfl rfl one_ne_zero

/-- A parameter-only quotient update, used as a transparent IFT regression example. -/
def parameterOnlyStep (θ _q : ℝ) : ℝ :=
  θ

/--
For `step θ q = θ`, the base equilibrium is `(θ,q) = (0,0)`, the parameter
derivative is the identity, and the state derivative is zero.
-/
def parameterOnlyIFTData : QuotientDEQIFTData ℝ ℝ ℝ where
  step := parameterOnlyStep
  baseParameter := 0
  baseState := 0
  fixed_base := rfl
  parameterDerivative := fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ
  stateDerivative := fun _ _ ↦ 0
  hasFDerivAt_parameter := by
    filter_upwards [] with p
    simpa [parameterOnlyStep] using hasFDerivAt_id p.1
  hasFDerivAt_state := by
    filter_upwards [] with p
    simpa [parameterOnlyStep] using hasFDerivAt_const p.1 p.2
  continuousAt_parameterDerivative := continuousAt_const
  continuousAt_stateDerivative := continuousAt_const
  stateDerivative_norm_lt_one := by simp

/-- The constructed local branch satisfies `step θ q(θ) = q(θ)` near zero. -/
theorem eventually_parameterOnly_localEquilibrium_isFixedPoint :
    ∀ᶠ θ in 𝓝 (0 : ℝ),
      IsFixedPoint parameterOnlyIFTData.fixedPointProblem
        (parameterOnlyIFTData.localEquilibrium θ) θ := by
  exact parameterOnlyIFTData.eventually_localEquilibrium_isFixedPoint

/-- In this model the local equilibrium is concretely `q(θ) = θ`. -/
theorem eventually_parameterOnly_localEquilibrium_eq :
    ∀ᶠ θ in 𝓝 (0 : ℝ),
      parameterOnlyIFTData.localEquilibrium θ = θ := by
  filter_upwards [eventually_parameterOnly_localEquilibrium_isFixedPoint] with θ hθ
  change θ = parameterOnlyIFTData.localEquilibrium θ at hθ
  exact hθ.symm

/-- The sensitivity formula reduces to the identity operator in the toy model. -/
theorem parameterOnly_equilibriumDerivative :
    parameterOnlyIFTData.equilibriumDerivative =
      ContinuousLinearMap.id ℝ ℝ := by
  simp [QuotientDEQIFTData.equilibriumDerivative,
    QuotientDEQIFTData.stateResidualDerivative, parameterOnlyIFTData]

/-- The generic IFT sensitivity theorem specializes to the toy local branch. -/
theorem parameterOnly_localEquilibrium_hasDerivative :
    HasStrictFDerivAt parameterOnlyIFTData.localEquilibrium
      (ContinuousLinearMap.id ℝ ℝ) 0 := by
  rw [← parameterOnly_equilibriumDerivative]
  exact parameterOnlyIFTData.hasStrictFDerivAt_localEquilibrium

end RelativeDEQExamples

end Examples
end ConeGauge
end LeanPlayground

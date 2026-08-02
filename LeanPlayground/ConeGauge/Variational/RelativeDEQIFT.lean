/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
import Mathlib.Analysis.SpecificLimits.Normed
import LeanPlayground.ConeGauge.Variational.RelativeDEQ

/-!
# Local implicit-function branches for quotient DEQs

For a parameterized quotient update `step θ q`, an equilibrium is a zero of
`q - step θ q`.  If the state derivative has norm less than one, the Neumann
series makes `I - Dq(step)` invertible.  The bivariate implicit function theorem
then gives a local equilibrium branch and its sensitivity formula.
-/

namespace LeanPlayground
namespace ConeGauge

noncomputable section

open Filter Function NNReal
open scoped Topology

set_option linter.unusedSectionVars false

universe uK uΘ uQ

variable
    {𝕜 : Type uK} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    {Θ : Type uΘ} [NormedAddCommGroup Θ] [NormedSpace 𝕜 Θ] [CompleteSpace Θ]
    {Q : Type uQ} [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] [CompleteSpace Q]

/--
Analytic data for a parameterized quotient DEQ near one base equilibrium.

The derivative hypotheses are required on a neighbourhood because mathlib's
bivariate implicit-function theorem upgrades them to strict differentiability
at the base point.
-/
structure QuotientDEQIFTData
    (𝕜 : Type uK) (Θ : Type uΘ) (Q : Type uQ)
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [NormedAddCommGroup Θ] [NormedSpace 𝕜 Θ] [CompleteSpace Θ]
    [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] [CompleteSpace Q] where
  step : Θ → Q → Q
  baseParameter : Θ
  baseState : Q
  fixed_base : step baseParameter baseState = baseState
  parameterDerivative : Θ → Q → Θ →L[𝕜] Q
  stateDerivative : Θ → Q → Q →L[𝕜] Q
  hasFDerivAt_parameter :
    ∀ᶠ p in 𝓝 (baseParameter, baseState),
      HasFDerivAt (step · p.2) (parameterDerivative p.1 p.2) p.1
  hasFDerivAt_state :
    ∀ᶠ p in 𝓝 (baseParameter, baseState),
      HasFDerivAt (step p.1) (stateDerivative p.1 p.2) p.2
  continuousAt_parameterDerivative :
    ContinuousAt (fun p : Θ × Q ↦ parameterDerivative p.1 p.2)
      (baseParameter, baseState)
  continuousAt_stateDerivative :
    ContinuousAt (fun p : Θ × Q ↦ stateDerivative p.1 p.2)
      (baseParameter, baseState)
  stateDerivative_norm_lt_one :
    ‖stateDerivative baseParameter baseState‖ < 1

namespace QuotientDEQIFTData

variable (data : QuotientDEQIFTData 𝕜 Θ Q)

/-- The parameterized quotient update as a `FixedPointProblem`. -/
def fixedPointProblem : FixedPointProblem Q Θ where
  step q θ := data.step θ q

/-- The equilibrium residual `q - step θ q`. -/
def residual (θ : Θ) (q : Q) : Q :=
  q - data.step θ q

/-- Partial derivative of the residual with respect to the parameter. -/
def parameterResidualDerivative (θ : Θ) (q : Q) : Θ →L[𝕜] Q :=
  -data.parameterDerivative θ q

/-- Partial derivative of the residual with respect to the quotient state. -/
def stateResidualDerivative (θ : Θ) (q : Q) : Q →L[𝕜] Q :=
  ContinuousLinearMap.id 𝕜 Q - data.stateDerivative θ q

@[simp]
theorem residual_base :
    data.residual data.baseParameter data.baseState = 0 := by
  simp [residual, data.fixed_base]

theorem eventually_hasFDerivAt_residual_parameter :
    ∀ᶠ p in 𝓝 (data.baseParameter, data.baseState),
      HasFDerivAt (data.residual · p.2)
        (data.parameterResidualDerivative p.1 p.2) p.1 := by
  filter_upwards [data.hasFDerivAt_parameter] with p hp
  simpa [residual, parameterResidualDerivative] using
    (hasFDerivAt_const p.2 p.1).sub hp

theorem eventually_hasFDerivAt_residual_state :
    ∀ᶠ p in 𝓝 (data.baseParameter, data.baseState),
      HasFDerivAt (data.residual p.1)
        (data.stateResidualDerivative p.1 p.2) p.2 := by
  filter_upwards [data.hasFDerivAt_state] with p hp
  simpa [residual, stateResidualDerivative] using
    (hasFDerivAt_id p.2).sub hp

theorem continuousAt_parameterResidualDerivative :
    ContinuousAt
      (fun p : Θ × Q ↦ data.parameterResidualDerivative p.1 p.2)
      (data.baseParameter, data.baseState) := by
  simpa [parameterResidualDerivative] using
    data.continuousAt_parameterDerivative.neg

theorem continuousAt_stateResidualDerivative :
    ContinuousAt
      (fun p : Θ × Q ↦ data.stateResidualDerivative p.1 p.2)
      (data.baseParameter, data.baseState) := by
  simpa [stateResidualDerivative] using
    continuousAt_const.sub data.continuousAt_stateDerivative

/--
`I - A` is invertible when `‖A‖ < 1`.  The inverse supplied here is the
geometric (Neumann) series encoded by `Units.oneSub`.
-/
theorem isInvertible_one_sub_of_norm_lt_one
    (A : Q →L[𝕜] Q) (hA : ‖A‖ < 1) :
    (ContinuousLinearMap.id 𝕜 Q - A).IsInvertible := by
  let unit : (Q →L[𝕜] Q)ˣ := Units.oneSub A hA
  apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := (↑(unit⁻¹) : Q →L[𝕜] Q))
  · change (↑unit : Q →L[𝕜] Q) * (↑(unit⁻¹) : Q →L[𝕜] Q) = 1
    exact unit.val_inv
  · change (↑(unit⁻¹) : Q →L[𝕜] Q) * (↑unit : Q →L[𝕜] Q) = 1
    exact unit.inv_val

theorem stateResidualDerivative_isInvertible :
    (data.stateResidualDerivative data.baseParameter data.baseState).IsInvertible := by
  exact isInvertible_one_sub_of_norm_lt_one
    (data.stateDerivative data.baseParameter data.baseState)
    data.stateDerivative_norm_lt_one

/--
The local quotient equilibrium branch supplied by the implicit function
theorem.
-/
def localEquilibrium : Θ → Q :=
  implicitFunctionOfBivariate
    data.eventually_hasFDerivAt_residual_parameter
    data.eventually_hasFDerivAt_residual_state
    data.continuousAt_parameterResidualDerivative
    data.continuousAt_stateResidualDerivative
    data.stateResidualDerivative_isInvertible

theorem tendsto_localEquilibrium :
    Tendsto data.localEquilibrium (𝓝 data.baseParameter) (𝓝 data.baseState) := by
  exact tendsto_implicitFunctionOfBivariate
    data.eventually_hasFDerivAt_residual_parameter
    data.eventually_hasFDerivAt_residual_state
    data.continuousAt_parameterResidualDerivative
    data.continuousAt_stateResidualDerivative
    data.stateResidualDerivative_isInvertible

theorem eventually_residual_localEquilibrium_eq_zero :
    ∀ᶠ θ in 𝓝 data.baseParameter,
      data.residual θ (data.localEquilibrium θ) = 0 := by
  simpa only [data.residual_base] using
    eventually_apply_implicitFunctionOfBivariate
      data.eventually_hasFDerivAt_residual_parameter
      data.eventually_hasFDerivAt_residual_state
      data.continuousAt_parameterResidualDerivative
      data.continuousAt_stateResidualDerivative
      data.stateResidualDerivative_isInvertible

theorem eventually_localEquilibrium_isFixedPoint :
    ∀ᶠ θ in 𝓝 data.baseParameter,
      IsFixedPoint data.fixedPointProblem (data.localEquilibrium θ) θ := by
  filter_upwards [data.eventually_residual_localEquilibrium_eq_zero] with θ hθ
  exact (sub_eq_zero.mp hθ).symm

theorem eventually_fixedPoint_iff_eq_localEquilibrium :
    ∀ᶠ p in 𝓝 (data.baseParameter, data.baseState),
      IsFixedPoint data.fixedPointProblem p.2 p.1 ↔
        data.localEquilibrium p.1 = p.2 := by
  filter_upwards [
    eventually_apply_eq_iff_implicitFunctionOfBivariate
      data.eventually_hasFDerivAt_residual_parameter
      data.eventually_hasFDerivAt_residual_state
      data.continuousAt_parameterResidualDerivative
      data.continuousAt_stateResidualDerivative
      data.stateResidualDerivative_isInvertible] with p hp
  constructor
  · intro hfixed
    apply hp.mp
    rw [data.residual_base]
    change data.step p.1 p.2 = p.2 at hfixed
    exact sub_eq_zero.mpr hfixed.symm
  · intro heq
    have hresidual := hp.mpr heq
    rw [data.residual_base] at hresidual
    exact (sub_eq_zero.mp hresidual).symm

/--
Whenever the update at a nearby parameter is globally contracting, the IFT
branch is exactly its Banach fixed point.
-/
theorem eventually_localEquilibrium_eq_contractingFixedPoint
    {K : ℝ≥0} :
    ∀ᶠ θ in 𝓝 data.baseParameter,
      ∀ hcontract : ContractingWith K (data.step θ),
        data.localEquilibrium θ = hcontract.fixedPoint (data.step θ) := by
  filter_upwards [data.eventually_localEquilibrium_isFixedPoint] with θ hθ
  intro hcontract
  exact hcontract.fixedPoint_unique hθ

/-- Sensitivity operator for the local quotient equilibrium branch. -/
def equilibriumDerivative : Θ →L[𝕜] Q :=
  (data.stateResidualDerivative data.baseParameter data.baseState).inverse ∘L
    data.parameterDerivative data.baseParameter data.baseState

theorem hasStrictFDerivAt_localEquilibrium :
    HasStrictFDerivAt data.localEquilibrium data.equilibriumDerivative
      data.baseParameter := by
  simpa [localEquilibrium, equilibriumDerivative, parameterResidualDerivative] using
    hasStrictFDerivAt_implicitFunctionOfBivariate
      data.eventually_hasFDerivAt_residual_parameter
      data.eventually_hasFDerivAt_residual_state
      data.continuousAt_parameterResidualDerivative
      data.continuousAt_stateResidualDerivative
      data.stateResidualDerivative_isInvertible

end QuotientDEQIFTData

end

end ConeGauge
end LeanPlayground

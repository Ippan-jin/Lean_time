/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Variational.EffectiveAction

/-!
# DEQ and implicit-function-theorem proxies

This module gives the minimal fixed-point language needed to talk about
DEQ-style equilibria and IFT-regular saddle branches.  Analytic hypotheses such
as Jacobian invertibility are not derived; they are explicit witnesses.
-/

namespace LeanPlayground
namespace ConeGauge

universe u v

/-- A DEQ-like fixed-point problem `step z x = z`. -/
structure FixedPointProblem (State : Type u) (Input : Type v) where
  step : State → Input → State

/-- Predicate that a state is a fixed point for an input. -/
def IsFixedPoint {State : Type u} {Input : Type v}
    (P : FixedPointProblem State Input) (z : State) (x : Input) : Prop :=
  P.step z x = z

/-- A fixed-point witness for a particular input. -/
structure FixedPointWitness {State : Type u} {Input : Type v}
    (P : FixedPointProblem State Input) (x : Input) where
  state : State
  fixed : IsFixedPoint P state x

/--
An explicit IFT-regularity predicate.

For concrete analytic models this can later stand for invertibility of
`I - ∂f/∂z`, but this layer only records the proposition.
-/
structure IFTRegularity (State : Type u) (Input : Type v) where
  regularAt : State → Input → Prop

/-- A fixed point together with a regularity witness at the same input. -/
structure IFTRegularWitness {State : Type u} {Input : Type v}
    (P : FixedPointProblem State Input)
    (R : IFTRegularity State Input) (x : Input) where
  fixedPoint : FixedPointWitness P x
  regular : R.regularAt fixedPoint.state x

/--
Two fixed points lie on the same saddle branch when both endpoints are
IFT-regular and an explicit tracking relation is supplied.
-/
structure SameSaddleBranch {State : Type u} {Input : Type v}
    (P : FixedPointProblem State Input)
    (R : IFTRegularity State Input) (x₀ x₁ : Input) where
  source : IFTRegularWitness P R x₀
  target : IFTRegularWitness P R x₁
  trackedWithinRegularRegion : Prop
  trackedWithinRegularRegion_holds : trackedWithinRegularRegion

/--
An equilibrium saddle switch: fixed-point candidates are dominant before and
after a parameter change, and either the dominant state changes or old-branch
regularity fails at the new input.
-/
structure EquilibriumSaddleSwitch {State : Type u} {Input : Type v}
    (P : FixedPointProblem State Input)
    (R : IFTRegularity State Input)
    (F : ThetaGeneralizedEntropy Input State)
    (oldInput newInput : Input) where
  oldFixed : FixedPointWitness P oldInput
  newFixed : FixedPointWitness P newInput
  oldDominant : DominantSaddle F oldInput oldFixed.state
  newDominant : DominantSaddle F newInput newFixed.state
  switchReason : oldFixed.state ≠ newFixed.state ∨
    ¬ R.regularAt oldFixed.state newInput

end ConeGauge
end LeanPlayground

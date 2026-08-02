/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Learning.Hebbian
import LeanPlayground.ConeGauge.Learning.Observable
import LeanPlayground.ConeGauge.Variational

/-!
# Bridge from learning witnesses to variational saddle stability

This module records how an objective-improving update can be connected to
dominant-saddle stability or saddle switching.  The connection is explicit; a
Hebbian update alone does not imply a physical saddle transition.
-/

namespace LeanPlayground
namespace ConeGauge

universe u v w x y

/--
A dominant saddle together with a positive margin witness.

`marginPositive` is a proposition slot so concrete models can choose their own
margin definition.
-/
structure SaddleStabilityWitness
    {Parameter : Type u} {Candidate : Type v}
    (F : ThetaGeneralizedEntropy Parameter Candidate)
    (ω : Parameter) (γ : Candidate) where
  dominant : DominantSaddle F ω γ
  marginPositive : Prop
  marginPositive_holds : marginPositive

/--
An explicit package saying that an objective-improving update stabilizes the
same variational saddle.
-/
structure HebbianSaddleStabilization
    {Model : Type u} {State : Type v} {Context : Type w}
    {Parameter : Type x} {Candidate : Type y}
    (U : HebbianUpdateRule Model State)
    (J : LearningObjective Model Context)
    (ctx : Context)
    (F : ThetaGeneralizedEntropy Parameter Candidate)
    (ω : Parameter) (γ : Candidate) where
  hebbianImprovement : HebbianImprovementWitness U J ctx
  saddleStability : SaddleStabilityWitness F ω γ
  updateSupportsStability : Prop
  updateSupportsStability_holds : updateSupportsStability

/--
An explicit package for the other outcome: the update is associated with a
saddle switch rather than stabilization of the old saddle.
-/
structure HebbianSaddleSwitchWitness
    {Model : Type u} {State : Type v} {Context : Type w}
    {Parameter : Type x} {Candidate : Type y}
    (U : HebbianUpdateRule Model State)
    (J : LearningObjective Model Context)
    (ctx : Context)
    (F : ThetaGeneralizedEntropy Parameter Candidate)
    (oldParameter newParameter : Parameter) where
  hebbianImprovement : HebbianImprovementWitness U J ctx
  saddleSwitch : SaddleSwitch F oldParameter newParameter
  updateSupportsSwitch : Prop
  updateSupportsSwitch_holds : updateSupportsSwitch

end ConeGauge
end LeanPlayground

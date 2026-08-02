/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Learning.Evaluation
import LeanPlayground.ConeGauge.Learning.Objective

/-!
# Effective observables and stability witnesses

This module formalizes the conservative step from an internal readout to an
effective observable candidate.  A candidate becomes meaningful only through
explicit stability and readout-bridge witnesses.
-/

namespace LeanPlayground
namespace ConeGauge

universe u v w

/-- An effective observable read from a model. -/
structure EffectiveObservable (Model : Type u) (Observable : Type v) where
  read : Model → Observable

/--
An observable is stable across an update when an explicit stability relation
holds between its before/after readings.
-/
structure ObservableStabilityWitness
    {Model : Type u} {Observable : Type v}
    (O : EffectiveObservable Model Observable) where
  before : Model
  after : Model
  stable : Observable → Observable → Prop
  stable_holds : stable (O.read before) (O.read after)

/--
An explicit bridge from an internal observable to an external diagnostic
readout or pseudo-entropy response.

The bridge relation is supplied as a proposition; no theorem derives physical
meaning from the observable alone.
-/
structure ObservableReadoutBridge
    {Model : Type u} {Observable : Type v} {Context : Type w}
    (O : EffectiveObservable Model Observable)
    (D : DiagnosticReadout Model Context) (ctx : Context) where
  model : Model
  bridgeRelation : Observable → DiagnosticReadout Model Context → Model → Context → Prop
  bridge_holds : bridgeRelation (O.read model) D model ctx

/--
An observable whose stability is explicitly connected to an objective
improvement.
-/
structure StabilizedObservableImprovement
    {Model : Type u} {Observable : Type v} {Context : Type w}
    (O : EffectiveObservable Model Observable)
    (J : LearningObjective Model Context) (ctx : Context) where
  stability : ObservableStabilityWitness O
  improvement : ObjectiveImprovementWitness J ctx
  same_before : improvement.before = stability.before
  same_after : improvement.after = stability.after

end ConeGauge
end LeanPlayground

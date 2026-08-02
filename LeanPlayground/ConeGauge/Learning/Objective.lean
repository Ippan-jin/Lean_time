/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Data.Real.Basic

/-!
# Learning objectives and improvement witnesses

This module separates an external task objective from an internal
self-organization objective.  It does not formalize autograd, SGD, Adam, or
convergence; it only records which objective an update improves.
-/

namespace LeanPlayground
namespace ConeGauge

universe u v

/--
A learning objective with both externally evaluated and internally generated
terms.

`Context` can carry a dataset, task condition, readout condition, or local
training environment.
-/
structure LearningObjective (Model : Type u) (Context : Type v) where
  taskLoss : Model → Context → ℝ
  internalCost : Model → Context → ℝ
  variationalCost : Model → Context → ℝ
  hebbianRegularizer : Model → Context → ℝ

namespace LearningObjective

/-- The total value of a learning objective. -/
def total {Model : Type u} {Context : Type v}
    (J : LearningObjective Model Context)
    (M : Model) (ctx : Context) : ℝ :=
  J.taskLoss M ctx +
    J.internalCost M ctx +
    J.variationalCost M ctx +
    J.hebbianRegularizer M ctx

end LearningObjective

/--
An objective made only from internal self-organization terms.

This is the formal slot for unsupervised or internally driven Hebbian-style
updates: no external task loss is required to state improvement.
-/
structure InternalLearningObjective (Model : Type u) (Context : Type v) where
  phaseMismatchCost : Model → Context → ℝ
  coherenceCost : Model → Context → ℝ
  currentInstabilityCost : Model → Context → ℝ
  boundaryHolonomyCost : Model → Context → ℝ
  collapsePenalty : Model → Context → ℝ

namespace InternalLearningObjective

/-- The total internal self-organization objective. -/
def total {Model : Type u} {Context : Type v}
    (J : InternalLearningObjective Model Context)
    (M : Model) (ctx : Context) : ℝ :=
  J.phaseMismatchCost M ctx +
    J.coherenceCost M ctx +
    J.currentInstabilityCost M ctx +
    J.boundaryHolonomyCost M ctx +
    J.collapsePenalty M ctx

/-- View an internal objective as a full learning objective with zero task loss. -/
def toLearningObjective {Model : Type u} {Context : Type v}
    (J : InternalLearningObjective Model Context) :
    LearningObjective Model Context where
  taskLoss := fun _ _ => 0
  internalCost := fun M ctx => J.total M ctx
  variationalCost := fun _ _ => 0
  hebbianRegularizer := fun _ _ => 0

end InternalLearningObjective

/--
An explicit witness that an update improves a specified learning objective.

This says nothing about all possible objectives, only the one supplied here.
-/
structure ObjectiveImprovementWitness {Model : Type u} {Context : Type v}
    (J : LearningObjective Model Context) (ctx : Context) where
  before : Model
  after : Model
  improves : J.total after ctx ≤ J.total before ctx

/-- Improvement for an internal objective, without an external task loss. -/
structure InternalObjectiveImprovementWitness
    {Model : Type u} {Context : Type v}
    (J : InternalLearningObjective Model Context) (ctx : Context) where
  before : Model
  after : Model
  improves : J.total after ctx ≤ J.total before ctx

namespace InternalObjectiveImprovementWitness

def toObjectiveImprovementWitness
    {Model : Type u} {Context : Type v}
    {J : InternalLearningObjective Model Context} {ctx : Context}
    (h : InternalObjectiveImprovementWitness J ctx) :
    ObjectiveImprovementWitness J.toLearningObjective ctx where
  before := h.before
  after := h.after
  improves := by
    simpa [InternalLearningObjective.toLearningObjective,
      InternalLearningObjective.total, LearningObjective.total]
      using h.improves

end InternalObjectiveImprovementWitness

end ConeGauge
end LeanPlayground

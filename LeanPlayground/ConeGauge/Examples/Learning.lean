/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Learning
import LeanPlayground.ConeGauge.Examples.Variational
import Mathlib.Tactic

/-!
# Toy learning examples

These examples exercise the learning-objective, Hebbian-update,
effective-observable, and saddle-stability witness interfaces.
-/

namespace LeanPlayground
namespace ConeGauge
namespace Examples

/-- A two-state toy model representing a before/after update. -/
inductive ToyLearningModel where
  | before
  | after
  deriving DecidableEq

/-- A one-point local state used for the toy Hebbian update. -/
inductive ToyLocalState where
  | active
  deriving DecidableEq

/-- A toy objective whose total is `2` before the update and `1` after. -/
def toyLearningObjective :
    LearningObjective ToyLearningModel Unit where
  taskLoss := fun M _ =>
    match M with
    | ToyLearningModel.before => 1
    | ToyLearningModel.after => 0
  internalCost := fun _ _ => 1
  variationalCost := fun _ _ => 0
  hebbianRegularizer := fun _ _ => 0

theorem toyLearningObjective_before_total :
    toyLearningObjective.total ToyLearningModel.before () = 2 := by
  norm_num [LearningObjective.total, toyLearningObjective]

theorem toyLearningObjective_after_total :
    toyLearningObjective.total ToyLearningModel.after () = 1 := by
  norm_num [LearningObjective.total, toyLearningObjective]

/-- A toy full-objective improvement witness. -/
def toyObjectiveImprovement :
    ObjectiveImprovementWitness toyLearningObjective () where
  before := ToyLearningModel.before
  after := ToyLearningModel.after
  improves := by
    norm_num [LearningObjective.total, toyLearningObjective]

/--
An internal-only objective.  It can improve without any external task-loss
term.
-/
def toyInternalLearningObjective :
    InternalLearningObjective ToyLearningModel Unit where
  phaseMismatchCost := fun M _ =>
    match M with
    | ToyLearningModel.before => 1
    | ToyLearningModel.after => 0
  coherenceCost := fun _ _ => 0
  currentInstabilityCost := fun _ _ => 0
  boundaryHolonomyCost := fun _ _ => 0
  collapsePenalty := fun _ _ => 0

theorem toyInternalLearningObjective_before_total :
    toyInternalLearningObjective.total ToyLearningModel.before () = 1 := by
  norm_num [InternalLearningObjective.total, toyInternalLearningObjective]

theorem toyInternalLearningObjective_after_total :
    toyInternalLearningObjective.total ToyLearningModel.after () = 0 := by
  norm_num [InternalLearningObjective.total, toyInternalLearningObjective]

/-- Improvement of an internal objective without an external task loss. -/
def toyInternalObjectiveImprovement :
    InternalObjectiveImprovementWitness toyInternalLearningObjective () where
  before := ToyLearningModel.before
  after := ToyLearningModel.after
  improves := by
    norm_num [InternalLearningObjective.total, toyInternalLearningObjective]

/-- The same internal improvement viewed as a full objective improvement. -/
def toyInternalAsObjectiveImprovement :
    ObjectiveImprovementWitness
      toyInternalLearningObjective.toLearningObjective () :=
  toyInternalObjectiveImprovement.toObjectiveImprovementWitness

/-- Toy compatibility: the active state is fully coactive and phase-aligned. -/
def toyHebbianCompatibility :
    HebbianCompatibility ToyLocalState where
  coactivation := fun _ _ => 1
  phaseAlignment := fun _ _ => 1
  saddleCompatibility := fun _ _ => 1

/-- A toy phase-aligned Hebbian compatibility witness. -/
def toyPhaseAlignedHebbianWitness :
    PhaseAlignedHebbianWitness toyHebbianCompatibility
      ToyLocalState.active ToyLocalState.active where
  coactivationThreshold := 1
  phaseAlignmentThreshold := 1
  saddleCompatibilityThreshold := 1
  coactivation_ok := by norm_num [toyHebbianCompatibility]
  phaseAlignment_ok := by norm_num [toyHebbianCompatibility]
  saddleCompatibility_ok := by norm_num [toyHebbianCompatibility]

/-- Toy update: the active-active Hebbian pair maps the model to `after`. -/
def toyHebbianUpdate :
    HebbianUpdateRule ToyLearningModel ToyLocalState where
  update := fun _ _ _ => ToyLearningModel.after

/-- The toy Hebbian update improves the supplied full objective. -/
def toyHebbianImprovement :
    HebbianImprovementWitness toyHebbianUpdate toyLearningObjective () where
  before := ToyLearningModel.before
  source := ToyLocalState.active
  target := ToyLocalState.active
  after := ToyLearningModel.after
  after_eq_update := rfl
  compatibility := toyHebbianCompatibility
  phaseAligned := toyPhaseAlignedHebbianWitness
  improvement := toyObjectiveImprovement
  improvement_before := rfl
  improvement_after := rfl

theorem toyHebbianImprovesObjective :
    toyLearningObjective.total toyHebbianImprovement.after () ≤
      toyLearningObjective.total toyHebbianImprovement.before () :=
  toyHebbianImprovement.improves_objective

/-- A toy effective observable that reads a stable scalar. -/
def toyEffectiveObservable :
    EffectiveObservable ToyLearningModel ℕ where
  read := fun _ => 1

/-- The toy observable is stable across the update by equality. -/
def toyObservableStability :
    ObservableStabilityWitness toyEffectiveObservable where
  before := ToyLearningModel.before
  after := ToyLearningModel.after
  stable := Eq
  stable_holds := rfl

/-- Toy diagnostic slots mirroring numerical metrics abstractly. -/
def toyDiagnosticReadout :
    DiagnosticReadout ToyLearningModel Unit where
  accuracy := fun _ _ => 1
  attentionEntropy := fun _ _ => 0
  currentScore := fun _ _ => 1
  coherenceScore := fun _ _ => 1
  saddleBalanceScore := fun _ _ => 1
  holonomyScore := fun _ _ => 1
  coneAlignmentScore := fun _ _ => 1

/-- The stable observable is explicitly bridged to the toy diagnostic readout. -/
def toyObservableReadoutBridge :
    ObservableReadoutBridge toyEffectiveObservable toyDiagnosticReadout () where
  model := ToyLearningModel.after
  bridgeRelation := fun _ _ _ _ => True
  bridge_holds := trivial

/-- The observable stability is connected to the objective improvement. -/
def toyStabilizedObservableImprovement :
    StabilizedObservableImprovement toyEffectiveObservable
      toyLearningObjective () where
  stability := toyObservableStability
  improvement := toyObjectiveImprovement
  same_before := rfl
  same_after := rfl

/-- The existing toy variational saddle is stable with an explicit margin slot. -/
def toySaddleStability :
    SaddleStabilityWitness toyThetaGeneralizedEntropy false
      ToySaddleCandidate.pathA where
  dominant := toy_pathA_dominant_before
  marginPositive := True
  marginPositive_holds := trivial

/-- The Hebbian improvement is explicitly linked to saddle stabilization. -/
def toyHebbianSaddleStabilization :
    HebbianSaddleStabilization toyHebbianUpdate toyLearningObjective ()
      toyThetaGeneralizedEntropy false ToySaddleCandidate.pathA where
  hebbianImprovement := toyHebbianImprovement
  saddleStability := toySaddleStability
  updateSupportsStability := True
  updateSupportsStability_holds := trivial

/-- The update can also be packaged with the existing toy saddle switch. -/
def toyHebbianSaddleSwitchWitness :
    HebbianSaddleSwitchWitness toyHebbianUpdate toyLearningObjective ()
      toyThetaGeneralizedEntropy false true where
  hebbianImprovement := toyHebbianImprovement
  saddleSwitch := toySaddleSwitch
  updateSupportsSwitch := True
  updateSupportsSwitch_holds := trivial

end Examples
end ConeGauge
end LeanPlayground

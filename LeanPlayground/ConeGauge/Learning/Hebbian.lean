/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Learning.Objective

/-!
# Hebbian-style update witnesses

This module records a phase-aligned Hebbian update as an abstract rule and
explicit compatibility witness.  No numerical optimizer or convergence theorem
is asserted here.
-/

namespace LeanPlayground
namespace ConeGauge

universe u v w

/--
Compatibility data for a Hebbian-style update.

The three real slots represent co-activation, phase alignment, and
saddle-compatibility scores for a pair of local states.
-/
structure HebbianCompatibility (State : Type u) where
  coactivation : State → State → ℝ
  phaseAlignment : State → State → ℝ
  saddleCompatibility : State → State → ℝ

/-- A model update driven by a pair of local states. -/
structure HebbianUpdateRule (Model : Type u) (State : Type v) where
  update : Model → State → State → Model

/--
The local data used to justify a phase-aligned Hebbian update.

The thresholds are explicit so that later examples can choose conservative or
aggressive notions of compatibility.
-/
structure PhaseAlignedHebbianWitness {State : Type u}
    (H : HebbianCompatibility State)
    (source target : State) where
  coactivationThreshold : ℝ
  phaseAlignmentThreshold : ℝ
  saddleCompatibilityThreshold : ℝ
  coactivation_ok :
    coactivationThreshold ≤ H.coactivation source target
  phaseAlignment_ok :
    phaseAlignmentThreshold ≤ H.phaseAlignment source target
  saddleCompatibility_ok :
    saddleCompatibilityThreshold ≤ H.saddleCompatibility source target

/--
A Hebbian update together with an explicit improvement of a specified learning
objective.
-/
structure HebbianImprovementWitness
    {Model : Type u} {State : Type v} {Context : Type w}
    (U : HebbianUpdateRule Model State)
    (J : LearningObjective Model Context)
    (ctx : Context) where
  before : Model
  source : State
  target : State
  after : Model
  after_eq_update : after = U.update before source target
  compatibility : HebbianCompatibility State
  phaseAligned :
    PhaseAlignedHebbianWitness compatibility source target
  improvement :
    ObjectiveImprovementWitness J ctx
  improvement_before : improvement.before = before
  improvement_after : improvement.after = after

namespace HebbianImprovementWitness

/--
The post-update model recorded by the improvement witness.

This theorem is intentionally weak: it only exposes the supplied witness,
because the update rule itself does not prove improvement.
-/
theorem improves_objective
    {Model : Type u} {State : Type v} {Context : Type w}
    {U : HebbianUpdateRule Model State}
    {J : LearningObjective Model Context} {ctx : Context}
    (h : HebbianImprovementWitness U J ctx) :
    J.total h.after ctx ≤ J.total h.before ctx := by
  rw [← h.improvement_after, ← h.improvement_before]
  exact h.improvement.improves

end HebbianImprovementWitness

end ConeGauge
end LeanPlayground

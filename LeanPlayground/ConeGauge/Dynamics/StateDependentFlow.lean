/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Dynamics.Flow
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# State-dependent continuous flows

A `StateDependentFlow Q B` assigns a reversible real-time continuous flow on
`B` to every selector state `q : Q`.  The flow laws hold while `q` is frozen.
If `q` changes along a discrete trajectory, the resulting evolution is a
cocycle assembled from different flows, rather than one autonomous flow.

This file does not interpret the parameter as emergent or physical time.  It
only records the precise logical statement that the selected dynamics may
depend on the state.
-/

namespace LeanPlayground
namespace ConeGauge

open Function Set

universe uQ uB

/-- A selector state chooses a reversible continuous real-time flow on `B`. -/
structure StateDependentFlow
    (Q : Type uQ) (B : Type uB) [TopologicalSpace B] where
  flow : Q → Flow ℝ B

namespace StateDependentFlow

variable {Q : Type uQ} {B : Type uB} [TopologicalSpace B]
variable (Φ : StateDependentFlow Q B)

/-- Apply the flow selected by `q` for duration `t` to `b`. -/
def act (q : Q) (t : ℝ) (b : B) : B :=
  Φ.flow q t b

/-- At every fixed selector and time, the action is a homeomorphism. -/
def timeHomeomorph (q : Q) (t : ℝ) : B ≃ₜ B :=
  (Φ.flow q).toHomeomorph t

@[simp]
theorem act_zero (q : Q) (b : B) :
    Φ.act q 0 b = b :=
  (Φ.flow q).map_zero_apply b

theorem act_add (q : Q) (t s : ℝ) (b : B) :
    Φ.act q (t + s) b = Φ.act q t (Φ.act q s b) :=
  (Φ.flow q).map_add t s b

@[simp]
theorem act_neg_act (q : Q) (t : ℝ) (b : B) :
    Φ.act q (-t) (Φ.act q t b) = b := by
  rw [← Φ.act_add, neg_add_cancel, Φ.act_zero]

@[simp]
theorem act_act_neg (q : Q) (t : ℝ) (b : B) :
    Φ.act q t (Φ.act q (-t) b) = b := by
  rw [← Φ.act_add, add_neg_cancel, Φ.act_zero]

/-- Joint continuity in time and branch state for a fixed selector. -/
theorem continuous_uncurry_act (q : Q) :
    Continuous (Function.uncurry fun t b => Φ.act q t b) :=
  (Φ.flow q).cont'

/-- Continuity in time for a fixed selector and branch state. -/
theorem continuous_act_time (q : Q) (b : B) :
    Continuous fun t : ℝ => Φ.act q t b :=
  (Φ.flow q).continuous continuous_id continuous_const

/-- Continuity in the branch state for a fixed selector and time. -/
theorem continuous_act_state (q : Q) (t : ℝ) :
    Continuous fun b : B => Φ.act q t b :=
  (Φ.flow q).continuous continuous_const continuous_id

/-- Repeating one frozen-state time step accumulates its duration. -/
theorem iterate_act (q : Q) (Δ : ℝ) (n : ℕ) (b : B) :
    (Φ.act q Δ)^[n] b = Φ.act q (n • Δ) b := by
  induction n generalizing b with
  | zero =>
      simp
  | succ n ih =>
      rw [Function.iterate_succ_apply, ih]
      simpa only [succ_nsmul] using
        (Φ.act_add q (n • Δ) Δ b).symm

/-- All selector states choose one and the same flow. -/
def IsStateIndependent : Prop :=
  ∃ φ : Flow ℝ B, ∀ q, Φ.flow q = φ

/-- The selected family of flows does not collapse to one constant flow. -/
def IsStateDependent : Prop :=
  ¬ Φ.IsStateIndependent

/--
A single unequal action value witnesses state dependence.  This is a logical
non-constancy statement, not by itself a claim that internal time has emerged.
-/
theorem isStateDependent_of_act_ne
    {q₁ q₂ : Q} {t : ℝ} {b : B}
    (h : Φ.act q₁ t b ≠ Φ.act q₂ t b) :
    Φ.IsStateDependent := by
  intro hIndependent
  rcases hIndependent with ⟨φ, hφ⟩
  apply h
  simp only [act, hφ]

/--
Optional continuity across selector states.  Pointwise `Flow` continuity does
not imply this property, so it is deliberately not a structure field.
-/
def IsJointlyContinuous [TopologicalSpace Q] : Prop :=
  Continuous fun x : Q × (ℝ × B) =>
    Φ.act x.1 x.2.1 x.2.2

/-- A set preserved by every selected flow at every real time. -/
def IsCommonInvariantSet (C : Set B) : Prop :=
  ∀ q t, MapsTo (Φ.act q t) C C

section Examples

/-- The state-independent identity family. -/
private def identityStateFlow
    (Q : Type uQ) (B : Type uB) [TopologicalSpace B] :
    StateDependentFlow Q B where
  flow := fun _ => Flow.id ℝ B

example :
    (identityStateFlow Q B).IsStateIndependent := by
  exact ⟨Flow.id ℝ B, fun _ => rfl⟩

/-- Translation with state-selected velocity. -/
private def realTranslationFlow (velocity : ℝ) : Flow ℝ ℝ where
  toFun := fun t b => b + t * velocity
  cont' := by fun_prop
  map_add' := by
    intro t s b
    ring
  map_zero' := by
    intro b
    ring

/-- The selector itself is the translation velocity. -/
private def realVelocityFlow : StateDependentFlow ℝ ℝ where
  flow := realTranslationFlow

example :
    realVelocityFlow.IsStateDependent := by
  apply realVelocityFlow.isStateDependent_of_act_ne
    (q₁ := 0) (q₂ := 1) (t := 1) (b := 0)
  norm_num [act, realVelocityFlow, realTranslationFlow]

example (q t b : ℝ) :
    realVelocityFlow.act q (-t) (realVelocityFlow.act q t b) = b :=
  realVelocityFlow.act_neg_act q t b

example (q Δ b : ℝ) (n : ℕ) :
    (realVelocityFlow.act q Δ)^[n] b =
      realVelocityFlow.act q (n • Δ) b :=
  realVelocityFlow.iterate_act q Δ n b

example :
    realVelocityFlow.IsCommonInvariantSet Set.univ := by
  intro _ _ _ _
  trivial

end Examples

#print axioms StateDependentFlow.act_add
#print axioms StateDependentFlow.iterate_act
#print axioms StateDependentFlow.isStateDependent_of_act_ne

end StateDependentFlow
end ConeGauge
end LeanPlayground

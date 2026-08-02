/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Dynamics.StateDependentFlow
import LeanPlayground.ConeGauge.Variational.RelativeDEQCocycle

/-!
# State-dependent flows in triangular relative DEQs

This file uses a `StateDependentFlow Q B` as the branch update of a driven
relative DEQ.  One discrete update uses the old selector `q` synchronously:

`b' = Φ_q (duration p q) b`.

When `q` varies, the branch trajectory is a cocycle assembled from different
flows.  Only when the selector is fixed can repeated updates be collapsed to
one flow evaluated at the accumulated duration.
-/

namespace LeanPlayground
namespace ConeGauge

open Function Set

universe uP uQ uB uM

namespace DrivenRelativeDEQ

variable
    {P : Type uP} {Q : Type uQ} {B : Type uB} {M : Type uM}
    [TopologicalSpace B]

/--
Build a triangular relative DEQ whose branch update is selected by the old
quotient state and run for the specified duration.
-/
def ofStateDependentFlow
    (baseStep : P → P)
    (quotientStep : P → Q → Q)
    (stateFlow : StateDependentFlow Q B)
    (duration : P → Q → ℝ)
    (historyStep : P → Q → B → M → M) :
    DrivenRelativeDEQ P Q B M where
  baseStep := baseStep
  quotientStep := quotientStep
  branchStep := fun p q b => stateFlow.act q (duration p q) b
  historyStep := historyStep

@[simp]
theorem ofStateDependentFlow_baseStep
    (baseStep : P → P)
    (quotientStep : P → Q → Q)
    (stateFlow : StateDependentFlow Q B)
    (duration : P → Q → ℝ)
    (historyStep : P → Q → B → M → M) :
    (ofStateDependentFlow baseStep quotientStep stateFlow duration historyStep).baseStep =
      baseStep :=
  rfl

@[simp]
theorem ofStateDependentFlow_quotientStep
    (baseStep : P → P)
    (quotientStep : P → Q → Q)
    (stateFlow : StateDependentFlow Q B)
    (duration : P → Q → ℝ)
    (historyStep : P → Q → B → M → M)
    (p : P) (q : Q) :
    (ofStateDependentFlow baseStep quotientStep stateFlow duration historyStep).quotientStep
        p q =
      quotientStep p q :=
  rfl

@[simp]
theorem ofStateDependentFlow_branchStep
    (baseStep : P → P)
    (quotientStep : P → Q → Q)
    (stateFlow : StateDependentFlow Q B)
    (duration : P → Q → ℝ)
    (historyStep : P → Q → B → M → M)
    (p : P) (q : Q) (b : B) :
    (ofStateDependentFlow baseStep quotientStep stateFlow duration historyStep).branchStep
        p q b =
      stateFlow.act q (duration p q) b :=
  rfl

@[simp]
theorem ofStateDependentFlow_historyStep
    (baseStep : P → P)
    (quotientStep : P → Q → Q)
    (stateFlow : StateDependentFlow Q B)
    (duration : P → Q → ℝ)
    (historyStep : P → Q → B → M → M)
    (p : P) (q : Q) (b : B) (m : M) :
    (ofStateDependentFlow baseStep quotientStep stateFlow duration historyStep).historyStep
        p q b m =
      historyStep p q b m :=
  rfl

/-- The complete one-step update uses the pre-update selector and branch. -/
@[simp]
theorem ofStateDependentFlow_stateStep
    (baseStep : P → P)
    (quotientStep : P → Q → Q)
    (stateFlow : StateDependentFlow Q B)
    (duration : P → Q → ℝ)
    (historyStep : P → Q → B → M → M)
    (p : P) (q : Q) (b : B) (m : M) :
    ((ofStateDependentFlow
        baseStep quotientStep stateFlow duration historyStep).toDrivenSystem).stateStep
      p (q, b, m) =
      (quotientStep p q,
        stateFlow.act q (duration p q) b,
        historyStep p q b m) :=
  rfl

/-- The existing quotient projection theorem specializes without new axioms. -/
theorem ofStateDependentFlow_quotientProjection_semiconj
    (baseStep : P → P)
    (quotientStep : P → Q → Q)
    (stateFlow : StateDependentFlow Q B)
    (duration : P → Q → ℝ)
    (historyStep : P → Q → B → M → M) :
    let system :=
      ofStateDependentFlow baseStep quotientStep stateFlow duration historyStep
    Function.Semiconj system.quotientProjection
      system.toDrivenSystem.totalStep
      system.quotientSystem.totalStep := by
  dsimp only
  exact
    (ofStateDependentFlow
      baseStep quotientStep stateFlow duration historyStep).quotientProjection_semiconj

/-- The existing quotient/branch projection theorem also specializes. -/
theorem ofStateDependentFlow_coreProjection_semiconj
    (baseStep : P → P)
    (quotientStep : P → Q → Q)
    (stateFlow : StateDependentFlow Q B)
    (duration : P → Q → ℝ)
    (historyStep : P → Q → B → M → M) :
    let system :=
      ofStateDependentFlow baseStep quotientStep stateFlow duration historyStep
    Function.Semiconj system.coreProjection
      system.toDrivenSystem.totalStep
      system.coreSystem.totalStep := by
  dsimp only
  exact
    (ofStateDependentFlow
      baseStep quotientStep stateFlow duration historyStep).coreProjection_semiconj

/--
At step `n`, the old core state chooses the flow used to produce the branch
state at step `n + 1`.
-/
theorem ofStateDependentFlow_branch_evolve_succ_last
    (baseStep : P → P)
    (quotientStep : P → Q → Q)
    (stateFlow : StateDependentFlow Q B)
    (duration : P → Q → ℝ)
    (historyStep : P → Q → B → M → M)
    (n : ℕ) (p : P) (q : Q) (b : B) :
    let system :=
      ofStateDependentFlow baseStep quotientStep stateFlow duration historyStep
    let current := system.coreSystem.evolve n p (q, b)
    (system.coreSystem.evolve (n + 1) p (q, b)).2 =
      stateFlow.act current.1
        (duration (system.coreSystem.baseAt n p) current.1)
        current.2 := by
  dsimp only
  rw [DrivenSystem.evolve_succ_last]
  rfl

/-- The varying-selector core trajectory obeys the driven cocycle law. -/
theorem ofStateDependentFlow_core_evolve_add
    (baseStep : P → P)
    (quotientStep : P → Q → Q)
    (stateFlow : StateDependentFlow Q B)
    (duration : P → Q → ℝ)
    (historyStep : P → Q → B → M → M)
    (m n : ℕ) (p : P) (state : Q × B) :
    let system :=
      ofStateDependentFlow baseStep quotientStep stateFlow duration historyStep
    system.coreSystem.evolve (m + n) p state =
      system.coreSystem.evolve n
        (system.coreSystem.baseAt m p)
        (system.coreSystem.evolve m p state) := by
  dsimp only
  exact
    ((ofStateDependentFlow
      baseStep quotientStep stateFlow duration historyStep).coreSystem).evolve_add m n p state

/--
If the selector is fixed and every step has duration `Δ`, the branch cocycle
collapses to the frozen flow at accumulated time `n • Δ`.
-/
theorem ofStateDependentFlow_branch_evolve_of_fixed
    (baseStep : P → P)
    (quotientStep : P → Q → Q)
    (stateFlow : StateDependentFlow Q B)
    (duration : P → Q → ℝ)
    (historyStep : P → Q → B → M → M)
    (Δ : ℝ)
    (hquotient : ∀ p q, quotientStep p q = q)
    (hduration : ∀ p q, duration p q = Δ)
    (n : ℕ) (p : P) (q : Q) (b : B) :
    ((ofStateDependentFlow
      baseStep quotientStep stateFlow duration historyStep).coreSystem.evolve n p (q, b)).2 =
      stateFlow.act q (n • Δ) b := by
  induction n generalizing p q b with
  | zero =>
      simp
  | succ n ih =>
      rw [DrivenSystem.evolve_succ]
      change
        ((ofStateDependentFlow
          baseStep quotientStep stateFlow duration historyStep).coreSystem.evolve
            n (baseStep p) (quotientStep p q,
              stateFlow.act q (duration p q) b)).2 =
          stateFlow.act q (Nat.succ n • Δ) b
      rw [hquotient p q, hduration p q]
      calc
        ((ofStateDependentFlow
          baseStep quotientStep stateFlow duration historyStep).coreSystem.evolve
            n (baseStep p) (q, stateFlow.act q Δ b)).2 =
            stateFlow.act q (n • Δ) (stateFlow.act q Δ b) :=
          ih (p := baseStep p) (q := q) (b := stateFlow.act q Δ b)
        _ = stateFlow.act q (Nat.succ n • Δ) b := by
          simpa only [succ_nsmul] using
            (stateFlow.act_add q (n • Δ) Δ b).symm

/--
A common invariant branch set is preserved by every branch step generated by
the state-dependent flow.
-/
theorem ofStateDependentFlow_branch_mapsTo
    (baseStep : P → P)
    (quotientStep : P → Q → Q)
    (stateFlow : StateDependentFlow Q B)
    (duration : P → Q → ℝ)
    (historyStep : P → Q → B → M → M)
    (Bsafe : Set B)
    (hBsafe : stateFlow.IsCommonInvariantSet Bsafe)
    (p : P) (q : Q) :
    MapsTo
      ((ofStateDependentFlow baseStep quotientStep stateFlow duration historyStep).branchStep
        p q)
      Bsafe Bsafe :=
  hBsafe q (duration p q)

section Examples

/-- Translation by a state-selected real velocity. -/
private def realTranslationFlow (velocity : ℝ) : Flow ℝ ℝ where
  toFun := fun t b => b + t * velocity
  cont' := by fun_prop
  map_add' := by
    intro t s b
    ring
  map_zero' := by
    intro b
    ring

private def realVelocityFlow : StateDependentFlow ℝ ℝ where
  flow := realTranslationFlow

/-- A fixed selector gives repeated applications of one flow. -/
private def fixedVelocityRelative :
    DrivenRelativeDEQ Unit ℝ ℝ Unit :=
  ofStateDependentFlow
    id
    (fun _ q => q)
    realVelocityFlow
    (fun _ _ => 1)
    (fun _ _ _ m => m)

example (n : ℕ) (q b : ℝ) :
    (fixedVelocityRelative.coreSystem.evolve n () (q, b)).2 =
      realVelocityFlow.act q (n • (1 : ℝ)) b := by
  exact
    ofStateDependentFlow_branch_evolve_of_fixed
      id (fun _ q' => q') realVelocityFlow (fun _ _ => 1)
      (fun _ _ _ m => m) 1
      (fun _ _ => rfl) (fun _ _ => rfl) n () q b

/-- The selector changes at every step, so successive flows have new speeds. -/
private def varyingVelocityRelative :
    DrivenRelativeDEQ Unit ℝ ℝ Unit :=
  ofStateDependentFlow
    id
    (fun _ q => q + 1)
    realVelocityFlow
    (fun _ _ => 1)
    (fun _ _ _ m => m)

example :
    varyingVelocityRelative.coreSystem.evolve 3 () (0, 0) = (3, 3) := by
  norm_num [varyingVelocityRelative, ofStateDependentFlow,
    coreSystem, DrivenSystem.evolve, StateDependentFlow.act,
    realVelocityFlow, realTranslationFlow]

example (m n : ℕ) (state : ℝ × ℝ) :
    varyingVelocityRelative.coreSystem.evolve (m + n) () state =
      varyingVelocityRelative.coreSystem.evolve n
        (varyingVelocityRelative.coreSystem.baseAt m ())
        (varyingVelocityRelative.coreSystem.evolve m () state) :=
  varyingVelocityRelative.coreSystem.evolve_add m n () state

example :
    MapsTo varyingVelocityRelative.branchStep Set.univ Set.univ := by
  intro _ _
  trivial

end Examples

#print axioms
  DrivenRelativeDEQ.ofStateDependentFlow_branch_evolve_succ_last
#print axioms
  DrivenRelativeDEQ.ofStateDependentFlow_branch_evolve_of_fixed
#print axioms
  DrivenRelativeDEQ.ofStateDependentFlow_core_evolve_add

end DrivenRelativeDEQ
end ConeGauge
end LeanPlayground

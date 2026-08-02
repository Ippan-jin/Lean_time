/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Topology.MetricSpace.Contracting
import LeanPlayground.ConeGauge.Variational.Equilibrium

/-!
# Relative deep-equilibrium problems

This file separates an ordinary fixed point on a complete metric quotient from
a relative fixed point upstairs.  The quotient is abstract: constructing a
metric on a concrete orbit quotient is deliberately a separate problem.
-/

namespace LeanPlayground
namespace ConeGauge

open Function Filter NNReal
open scoped Topology

universe uG uS uQ uI

/-- A point is fixed relative to a specified symmetry map. -/
def IsRelativeFixedPoint {State : Type uS}
    (step symmetry : State → State) (state : State) : Prop :=
  step state = symmetry state

/-- A point is fixed relative to some element of a group action. -/
def IsOrbitRelativeFixedPoint
    {G : Type uG} {State : Type uS} {Input : Type uI}
    [Group G] [MulAction G State]
    (problem : FixedPointProblem State Input) (state : State) (input : Input) : Prop :=
  ∃ g : G, problem.step state input = g • state

/--
A DEQ problem that descends exactly to an orbit quotient.

`sameFiber_iff_orbit` says that the fibers of `project` are precisely the
`G`-orbits.  This is stronger than merely forgetting an auxiliary Banach
factor; the latter is treated separately by the skew-product development.
-/
structure OrbitQuotientDEQ
    (G : Type uG) (State : Type uS) (QuotientState : Type uQ) (Input : Type uI)
    [Group G] [MulAction G State] extends FixedPointProblem State Input where
  quotientProblem : FixedPointProblem QuotientState Input
  project : State → QuotientState
  project_surjective : Function.Surjective project
  step_descends : ∀ state input,
    project (step state input) = quotientProblem.step (project state) input
  sameFiber_iff_orbit : ∀ source target,
    project source = project target ↔ ∃ g : G, source = g • target
  step_equivariant : ∀ (g : G) (state : State) (input : Input),
    step (g • state) input = g • step state input

namespace OrbitQuotientDEQ

variable
    {G : Type uG} {State : Type uS} {QuotientState : Type uQ} {Input : Type uI}
    [Group G] [MulAction G State]
    (problem : OrbitQuotientDEQ G State QuotientState Input)

/-- The upstairs self-map for a fixed input. -/
def stateStep (input : Input) : State → State :=
  fun state ↦ problem.step state input

/-- The quotient self-map for a fixed input. -/
def quotientStep (input : Input) : QuotientState → QuotientState :=
  fun state ↦ problem.quotientProblem.step state input

theorem project_smul (g : G) (state : State) :
    problem.project (g • state) = problem.project state := by
  exact (problem.sameFiber_iff_orbit (g • state) state).2 ⟨g, rfl⟩

theorem project_semiconj (input : Input) :
    Function.Semiconj problem.project (problem.stateStep input)
      (problem.quotientStep input) :=
  fun state ↦ problem.step_descends state input

theorem project_iterate (input : Input) (state : State) (n : ℕ) :
    problem.project ((problem.stateStep input)^[n] state) =
      (problem.quotientStep input)^[n] (problem.project state) :=
  (problem.project_semiconj input).iterate_right n state

theorem stateStep_commutes_smul (input : Input) (g : G) :
    Function.Commute (problem.stateStep input) (g • ·) :=
  fun state ↦ problem.step_equivariant g state input

theorem iterate_eq_group_power
    {input : Input} {state : State} {g : G}
    (hrelative : problem.step state input = g • state) (n : ℕ) :
    (problem.stateStep input)^[n] state = g ^ n • state := by
  calc
    (problem.stateStep input)^[n] state = (g • ·)^[n] state :=
      (problem.stateStep_commutes_smul input g).iterate_eq_of_map_eq n hrelative
    _ = g ^ n • state := smul_iterate_apply g n state

theorem iterate_eq_self_of_pow_eq_one
    {input : Input} {state : State} {g : G}
    (hrelative : problem.step state input = g • state)
    {period : ℕ} (hperiod : g ^ period = 1) :
    (problem.stateStep input)^[period] state = state := by
  rw [problem.iterate_eq_group_power hrelative period, hperiod, one_smul]

theorem iterate_two_eq_self
    {input : Input} {state : State} {g : G}
    (hrelative : problem.step state input = g • state)
    (hinvolution : g ^ 2 = 1) :
    (problem.stateStep input)^[2] state = state :=
  problem.iterate_eq_self_of_pow_eq_one hrelative hinvolution

section Contracting

variable [MetricSpace QuotientState] [CompleteSpace QuotientState] [Nonempty QuotientState]
variable {K : ℝ≥0} {input : Input}

/-- The Banach fixed point of the quotient dynamics. -/
noncomputable def quotientFixedPoint
    (hcontract : ContractingWith K (problem.quotientStep input)) : QuotientState :=
  hcontract.fixedPoint (problem.quotientStep input)

theorem quotientFixedPoint_isFixedPt
    (hcontract : ContractingWith K (problem.quotientStep input)) :
    IsFixedPt (problem.quotientStep input)
      (problem.quotientFixedPoint hcontract) :=
  hcontract.fixedPoint_isFixedPt

/-- Choose one representative of the quotient fixed point. -/
noncomputable def relativeFixedPointLift
    (hcontract : ContractingWith K (problem.quotientStep input)) : State :=
  Classical.choose
    (problem.project_surjective (problem.quotientFixedPoint hcontract))

@[simp]
theorem project_relativeFixedPointLift
    (hcontract : ContractingWith K (problem.quotientStep input)) :
    problem.project (problem.relativeFixedPointLift hcontract) =
      problem.quotientFixedPoint hcontract :=
  Classical.choose_spec
    (problem.project_surjective (problem.quotientFixedPoint hcontract))

theorem relativeFixedPointLift_isOrbitRelative
    (hcontract : ContractingWith K (problem.quotientStep input)) :
    IsOrbitRelativeFixedPoint (G := G) problem.toFixedPointProblem
      (problem.relativeFixedPointLift hcontract) input := by
  have hsame :
      problem.project
          (problem.step (problem.relativeFixedPointLift hcontract) input) =
        problem.project (problem.relativeFixedPointLift hcontract) := by
    rw [problem.step_descends, problem.project_relativeFixedPointLift hcontract]
    exact hcontract.fixedPoint_isFixedPt
  exact (problem.sameFiber_iff_orbit _ _).1 hsame

theorem project_eq_quotientFixedPoint_of_isOrbitRelative
    (hcontract : ContractingWith K (problem.quotientStep input))
    {state : State}
    (hrelative :
      IsOrbitRelativeFixedPoint (G := G) problem.toFixedPointProblem state input) :
    problem.project state = problem.quotientFixedPoint hcontract := by
  rcases hrelative with ⟨g, hg⟩
  apply hcontract.fixedPoint_unique
  change problem.quotientProblem.step (problem.project state) input =
    problem.project state
  rw [← problem.step_descends state input, hg, problem.project_smul]

theorem orbit_unique_of_isOrbitRelative
    (hcontract : ContractingWith K (problem.quotientStep input))
    {source target : State}
    (hsource :
      IsOrbitRelativeFixedPoint (G := G) problem.toFixedPointProblem source input)
    (htarget :
      IsOrbitRelativeFixedPoint (G := G) problem.toFixedPointProblem target input) :
    ∃ g : G, source = g • target := by
  apply (problem.sameFiber_iff_orbit source target).1
  rw [problem.project_eq_quotientFixedPoint_of_isOrbitRelative hcontract hsource,
    problem.project_eq_quotientFixedPoint_of_isOrbitRelative hcontract htarget]

theorem tendsto_project_iterate
    (hcontract : ContractingWith K (problem.quotientStep input))
    (state : State) :
    Tendsto
      (fun n ↦ problem.project ((problem.stateStep input)^[n] state))
      atTop (𝓝 (problem.quotientFixedPoint hcontract)) := by
  simpa only [problem.project_iterate] using
    hcontract.tendsto_iterate_fixedPoint (problem.project state)

/-- Residual visible on the quotient. -/
def relativeResidual (state : State) (input : Input) : ℝ :=
  dist (problem.project state)
    (problem.project (problem.step state input))

theorem dist_project_quotientFixedPoint_le
    (hcontract : ContractingWith K (problem.quotientStep input))
    (state : State) :
    dist (problem.project state) (problem.quotientFixedPoint hcontract) ≤
      problem.relativeResidual state input / (1 - K) := by
  simpa only [relativeResidual, problem.step_descends] using
    hcontract.dist_fixedPoint_le (problem.project state)

end Contracting

end OrbitQuotientDEQ

section QuotientTower

universe uQ₁ uQ₂

variable
    {Q₁ : Type uQ₁} {Q₂ : Type uQ₂}
    [MetricSpace Q₁] [CompleteSpace Q₁] [Nonempty Q₁]
    [MetricSpace Q₂] [CompleteSpace Q₂] [Nonempty Q₂]
    {K₁ K₂ : ℝ≥0} {f₁ : Q₁ → Q₁} {f₂ : Q₂ → Q₂}

/--
Fixed points commute with a map that semiconjugates two contracting quotient
dynamics.  This is the compatibility statement needed at each stage of a
quotient tower.
-/
theorem contractingFixedPoint_map
    (project : Q₁ → Q₂)
    (hsemiconj : Function.Semiconj project f₁ f₂)
    (hcontract₁ : ContractingWith K₁ f₁)
    (hcontract₂ : ContractingWith K₂ f₂) :
    project (hcontract₁.fixedPoint f₁) = hcontract₂.fixedPoint f₂ := by
  apply hcontract₂.fixedPoint_unique
  change f₂ (project (hcontract₁.fixedPoint f₁)) =
    project (hcontract₁.fixedPoint f₁)
  rw [← hsemiconj]
  exact congrArg project hcontract₁.fixedPoint_isFixedPt

end QuotientTower

end ConeGauge
end LeanPlayground

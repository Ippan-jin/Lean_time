/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Topology.Bornology.Constructions
import LeanPlayground.ConeGauge.Variational.BoundedHistory
import LeanPlayground.ConeGauge.Variational.RelativeDEQBanach

/-!
# Externally driven relative-DEQ cocycles

This file adds an external base and bounded history to the quotient/branch
architecture.  The update is triangular:

* the quotient update sees only the external and quotient states;
* the branch update may also see the quotient state;
* the history update may see all preceding components.

The resulting projection identities are the nonlinear, non-differential
counterpart of a block-triangular derivative with zero upper-right blocks.
They do not require differentiability.

The external state is autonomous.  Any parameter adapted using the internal
state must therefore be included in `RelativeState` (possibly by enlarging one
of its factors), rather than being treated as an independent external state.
-/

namespace LeanPlayground
namespace ConeGauge

open Function Set
open Bornology

universe uP uQ uB uM uK

/-- Quotient, branch/phase, and bounded-history components. -/
abbrev RelativeState
    (Q : Type uQ) (B : Type uB) (M : Type uM) :=
  Q × (B × M)

/-- A triangular relative DEQ driven by an autonomous external state. -/
structure DrivenRelativeDEQ
    (P : Type uP) (Q : Type uQ) (B : Type uB) (M : Type uM) where
  baseStep : P → P
  quotientStep : P → Q → Q
  branchStep : P → Q → B → B
  historyStep : P → Q → B → M → M

namespace DrivenRelativeDEQ

variable
    {P : Type uP} {Q : Type uQ} {B : Type uB} {M : Type uM}
    (system : DrivenRelativeDEQ P Q B M)

/-- The complete triangular update as a generic driven system. -/
def toDrivenSystem : DrivenSystem P (RelativeState Q B M) where
  baseStep := system.baseStep
  stateStep := fun p state =>
    (system.quotientStep p state.1,
      system.branchStep p state.1 state.2.1,
      system.historyStep p state.1 state.2.1 state.2.2)

/-- The quotient subsystem, which is independent of branch and history. -/
def quotientSystem : DrivenSystem P Q where
  baseStep := system.baseStep
  stateStep := system.quotientStep

/-- The quotient/branch core, which is independent of history. -/
def coreSystem : DrivenSystem P (Q × B) where
  baseStep := system.baseStep
  stateStep := fun p state =>
    (system.quotientStep p state.1,
      system.branchStep p state.1 state.2)

@[simp]
theorem toDrivenSystem_baseStep :
    system.toDrivenSystem.baseStep = system.baseStep :=
  rfl

@[simp]
theorem toDrivenSystem_stateStep
    (p : P) (q : Q) (b : B) (m : M) :
    system.toDrivenSystem.stateStep p (q, b, m) =
      (system.quotientStep p q,
        system.branchStep p q b,
        system.historyStep p q b m) :=
  rfl

@[simp]
theorem quotientSystem_stateStep (p : P) (q : Q) :
    system.quotientSystem.stateStep p q = system.quotientStep p q :=
  rfl

@[simp]
theorem coreSystem_stateStep (p : P) (q : Q) (b : B) :
    system.coreSystem.stateStep p (q, b) =
      (system.quotientStep p q, system.branchStep p q b) :=
  rfl

/-- Projection of total states to the external/quotient subsystem. -/
def quotientProjection
    (_system : DrivenRelativeDEQ P Q B M) :
    P × RelativeState Q B M → P × Q :=
  fun state => (state.1, state.2.1)

/-- Projection of total states to the external quotient/branch core. -/
def coreProjection
    (_system : DrivenRelativeDEQ P Q B M) :
    P × RelativeState Q B M → P × (Q × B) :=
  fun state => (state.1, state.2.1, state.2.2.1)

/--
The quotient projection commutes with one update.  In particular, neither
branch nor history can feed back into the quotient coordinate.
-/
theorem quotientProjection_semiconj :
    Function.Semiconj system.quotientProjection
      system.toDrivenSystem.totalStep
      system.quotientSystem.totalStep := by
  rintro ⟨p, q, b, m⟩
  rfl

/--
The core projection commutes with one update.  Thus history cannot feed back
into either quotient or branch.
-/
theorem coreProjection_semiconj :
    Function.Semiconj system.coreProjection
      system.toDrivenSystem.totalStep
      system.coreSystem.totalStep := by
  rintro ⟨p, q, b, m⟩
  rfl

theorem quotientProjection_iterate
    (n : ℕ) (state : P × RelativeState Q B M) :
    system.quotientProjection (system.toDrivenSystem.totalStep^[n] state) =
      system.quotientSystem.totalStep^[n]
        (system.quotientProjection state) :=
  system.quotientProjection_semiconj.iterate_right n state

theorem coreProjection_iterate
    (n : ℕ) (state : P × RelativeState Q B M) :
    system.coreProjection (system.toDrivenSystem.totalStep^[n] state) =
      system.coreSystem.totalStep^[n] (system.coreProjection state) :=
  system.coreProjection_semiconj.iterate_right n state

/-- Projection of an internal trajectory to the quotient trajectory. -/
theorem evolve_fst
    (n : ℕ) (p : P) (state : RelativeState Q B M) :
    (system.toDrivenSystem.evolve n p state).1 =
      system.quotientSystem.evolve n p state.1 := by
  have h := system.quotientProjection_iterate n (p, state)
  rw [system.toDrivenSystem.totalStep_iterate,
    system.quotientSystem.totalStep_iterate] at h
  exact congrArg Prod.snd h

/-- Projection of an internal trajectory to the quotient/branch trajectory. -/
theorem evolve_core
    (n : ℕ) (p : P) (state : RelativeState Q B M) :
    ((system.toDrivenSystem.evolve n p state).1,
        (system.toDrivenSystem.evolve n p state).2.1) =
      system.coreSystem.evolve n p (state.1, state.2.1) := by
  have h := system.coreProjection_iterate n (p, state)
  rw [system.toDrivenSystem.totalStep_iterate,
    system.coreSystem.totalStep_iterate] at h
  exact congrArg Prod.snd h

/-- The componentwise product of quotient, branch, and history safe sets. -/
def safeFamily
    (Qsafe : P → Set Q) (Bsafe : P → Set B) (Msafe : P → Set M) :
    P → Set (RelativeState Q B M) :=
  fun p => Qsafe p ×ˢ (Bsafe p ×ˢ Msafe p)

@[simp]
theorem mem_safeFamily
    (Qsafe : P → Set Q) (Bsafe : P → Set B) (Msafe : P → Set M)
    (p : P) (q : Q) (b : B) (m : M) :
    (q, b, m) ∈ safeFamily Qsafe Bsafe Msafe p ↔
      q ∈ Qsafe p ∧ b ∈ Bsafe p ∧ m ∈ Msafe p :=
  Iff.rfl

/-- Componentwise safety implies invariance of the full product family. -/
theorem safeFamily_isInvariant
    (Qsafe : P → Set Q) (Bsafe : P → Set B) (Msafe : P → Set M)
    (hquotient :
      ∀ p, MapsTo (system.quotientStep p)
        (Qsafe p) (Qsafe (system.baseStep p)))
    (hbranch :
      ∀ p q, q ∈ Qsafe p →
        MapsTo (system.branchStep p q)
          (Bsafe p) (Bsafe (system.baseStep p)))
    (hhistory :
      ∀ p q b, q ∈ Qsafe p → b ∈ Bsafe p →
        MapsTo (system.historyStep p q b)
          (Msafe p) (Msafe (system.baseStep p))) :
    system.toDrivenSystem.IsInvariantFamily
      (safeFamily Qsafe Bsafe Msafe) := by
  intro p state hstate
  rcases state with ⟨q, b, m⟩
  exact
    ⟨hquotient p hstate.1,
      hbranch p q hstate.1 hstate.2.1,
      hhistory p q b hstate.1 hstate.2.1 hstate.2.2⟩

/-- Fixed component sets give a fixed invariant product set. -/
theorem safeSet_isInvariant
    (Qsafe : Set Q) (Bsafe : Set B) (Msafe : Set M)
    (hquotient :
      ∀ p, MapsTo (system.quotientStep p) Qsafe Qsafe)
    (hbranch :
      ∀ p q, q ∈ Qsafe →
        MapsTo (system.branchStep p q) Bsafe Bsafe)
    (hhistory :
      ∀ p q b, q ∈ Qsafe → b ∈ Bsafe →
        MapsTo (system.historyStep p q b) Msafe Msafe) :
    system.toDrivenSystem.IsInvariantSet
      (Qsafe ×ˢ (Bsafe ×ˢ Msafe)) := by
  rw [← system.toDrivenSystem.isInvariantFamily_const_iff]
  exact
    system.safeFamily_isInvariant
      (fun _ => Qsafe) (fun _ => Bsafe) (fun _ => Msafe)
      hquotient hbranch hhistory

/-- Uniform boundedness of all three components bounds the product family. -/
theorem safeFamily_isUniformlyBounded
    [PseudoMetricSpace Q] [PseudoMetricSpace B] [PseudoMetricSpace M]
    (Qsafe : P → Set Q) (Bsafe : P → Set B) (Msafe : P → Set M)
    (hQ : DrivenSystem.IsUniformlyBounded Qsafe)
    (hB : DrivenSystem.IsUniformlyBounded Bsafe)
    (hM : DrivenSystem.IsUniformlyBounded Msafe) :
    DrivenSystem.IsUniformlyBounded
      (safeFamily Qsafe Bsafe Msafe) := by
  unfold DrivenSystem.IsUniformlyBounded at hQ hB hM ⊢
  apply (hQ.prod (hB.prod hM)).subset
  intro state hstate
  rcases Set.mem_iUnion.1 hstate with ⟨p, hp⟩
  exact
    ⟨Set.mem_iUnion.2 ⟨p, hp.1⟩,
      Set.mem_iUnion.2 ⟨p, hp.2.1⟩,
      Set.mem_iUnion.2 ⟨p, hp.2.2⟩⟩

/--
An initial state in a uniformly bounded invariant product family has a
bounded full trajectory.
-/
theorem isBounded_range_evolve
    [PseudoMetricSpace Q] [PseudoMetricSpace B] [PseudoMetricSpace M]
    (Qsafe : P → Set Q) (Bsafe : P → Set B) (Msafe : P → Set M)
    (hquotient :
      ∀ p, MapsTo (system.quotientStep p)
        (Qsafe p) (Qsafe (system.baseStep p)))
    (hbranch :
      ∀ p q, q ∈ Qsafe p →
        MapsTo (system.branchStep p q)
          (Bsafe p) (Bsafe (system.baseStep p)))
    (hhistory :
      ∀ p q b, q ∈ Qsafe p → b ∈ Bsafe p →
        MapsTo (system.historyStep p q b)
          (Msafe p) (Msafe (system.baseStep p)))
    (hQ : DrivenSystem.IsUniformlyBounded Qsafe)
    (hB : DrivenSystem.IsUniformlyBounded Bsafe)
    (hM : DrivenSystem.IsUniformlyBounded Msafe)
    {p : P} {state : RelativeState Q B M}
    (hstate : state ∈ safeFamily Qsafe Bsafe Msafe p) :
    IsBounded
      (Set.range fun n => system.toDrivenSystem.evolve n p state) := by
  exact
    (system.safeFamily_isInvariant Qsafe Bsafe Msafe
      hquotient hbranch hhistory).isBounded_range_evolve
      (safeFamily_isUniformlyBounded Qsafe Bsafe Msafe hQ hB hM)
      hstate

section BoundedHistory

variable [AddCommGroup M] [Module ℝ M]

/-- A relative DEQ whose last component uses a bounded convex update. -/
def withBoundedHistory
    (baseStep : P → P)
    (quotientStep : P → Q → Q)
    (branchStep : P → Q → B → B)
    (gate : P → Q → B → ℝ)
    (event : P → Q → B → M) :
    DrivenRelativeDEQ P Q B M where
  baseStep := baseStep
  quotientStep := quotientStep
  branchStep := branchStep
  historyStep := fun p q b memory =>
    historyUpdate (gate p q b) memory (event p q b)

@[simp]
theorem withBoundedHistory_historyStep
    (baseStep : P → P)
    (quotientStep : P → Q → Q)
    (branchStep : P → Q → B → B)
    (gate : P → Q → B → ℝ)
    (event : P → Q → B → M)
    (p : P) (q : Q) (b : B) (m : M) :
    (withBoundedHistory baseStep quotientStep branchStep gate event).historyStep
        p q b m =
      historyUpdate (gate p q b) m (event p q b) :=
  rfl

/--
Direct safety theorem for convex history updates.  The old history and the
new event are both placed in the next safe fiber before convexity is applied.
-/
theorem withBoundedHistory_safeFamily_isInvariant
    (baseStep : P → P)
    (quotientStep : P → Q → Q)
    (branchStep : P → Q → B → B)
    (gate : P → Q → B → ℝ)
    (event : P → Q → B → M)
    (Qsafe : P → Set Q) (Bsafe : P → Set B) (Msafe : P → Set M)
    (hquotient :
      ∀ p, MapsTo (quotientStep p) (Qsafe p) (Qsafe (baseStep p)))
    (hbranch :
      ∀ p q, q ∈ Qsafe p →
        MapsTo (branchStep p q) (Bsafe p) (Bsafe (baseStep p)))
    (hconvex : ∀ p, Convex ℝ (Msafe (baseStep p)))
    (hcarry : ∀ p, Msafe p ⊆ Msafe (baseStep p))
    (hgate :
      ∀ p q b, q ∈ Qsafe p → b ∈ Bsafe p →
        gate p q b ∈ Icc (0 : ℝ) 1)
    (hevent :
      ∀ p q b, q ∈ Qsafe p → b ∈ Bsafe p →
        event p q b ∈ Msafe (baseStep p)) :
    (withBoundedHistory baseStep quotientStep branchStep gate event).toDrivenSystem
      |>.IsInvariantFamily (safeFamily Qsafe Bsafe Msafe) := by
  apply
    (withBoundedHistory baseStep quotientStep branchStep gate event)
      |>.safeFamily_isInvariant Qsafe Bsafe Msafe hquotient hbranch
  intro p q b hq hb memory hm
  exact BoundedHistory.historyUpdate_mem
    (hconvex p) (hgate p q b hq hb) (hcarry p hm) (hevent p q b hq hb)

end BoundedHistory

section SkewBranch

variable
    {𝕜 : Type uK} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B]

/-- Parameter-dependent realization of the existing Banach skew branch. -/
def ofSkew
    (baseStep : P → P)
    (quotientStep : P → Q → Q)
    (transport : P → B ≃ₗᵢ[𝕜] B)
    (coupling : P → Q → B)
    (historyStep : P → Q → B → M → M) :
    DrivenRelativeDEQ P Q B M where
  baseStep := baseStep
  quotientStep := quotientStep
  branchStep := fun p q b => transport p b + coupling p q
  historyStep := historyStep

/-- At each parameter, the new core step is exactly the old `skewStep`. -/
theorem ofSkew_coreSystem_stateStep
    (baseStep : P → P)
    (quotientStep : P → Q → Q)
    (transport : P → B ≃ₗᵢ[𝕜] B)
    (coupling : P → Q → B)
    (historyStep : P → Q → B → M → M)
    (p : P) (state : Q × B) :
    (ofSkew baseStep quotientStep transport coupling historyStep).coreSystem.stateStep
        p state =
      skewStep (quotientStep p) (transport p) (coupling p) state :=
  rfl

end SkewBranch

section Examples

/-- Identity dynamics used to compile-check the product-safety interface. -/
private def identityRelative :
    DrivenRelativeDEQ Unit ℝ ℝ ℝ where
  baseStep := id
  quotientStep := fun _ q => q
  branchStep := fun _ _ b => b
  historyStep := fun _ _ _ m => m

example (Qsafe Bsafe Msafe : Set ℝ) :
    identityRelative.toDrivenSystem.IsInvariantSet
      (Qsafe ×ˢ (Bsafe ×ˢ Msafe)) := by
  apply identityRelative.safeSet_isInvariant Qsafe Bsafe Msafe
  · intro _ q hq
    exact hq
  · intro _ _ _ b hb
    exact hb
  · intro _ _ _ _ _ m hm
    exact hm

end Examples

end DrivenRelativeDEQ
end ConeGauge
end LeanPlayground

/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Externally driven discrete cocycles

This file formalizes a discrete system with an autonomous external state
`pₙ₊₁ = σ(pₙ)` and an internally driven state `zₙ₊₁ = F(pₙ, zₙ)`.

The invariant-set API is stated first for parameter-dependent families
`C : P → Set Z`.  A family is called uniformly bounded only when the union
over all external parameters is bounded; boundedness of every individual
fiber is intentionally not enough.
-/

namespace LeanPlayground
namespace ConeGauge

open Function Set
open Bornology

universe uP uZ

/-- A discrete system driven by an autonomously evolving external state. -/
structure DrivenSystem (P : Type uP) (Z : Type uZ) where
  baseStep : P → P
  stateStep : P → Z → Z

namespace DrivenSystem

variable {P : Type uP} {Z : Type uZ}

/-- The external state after `n` updates. -/
def baseAt (system : DrivenSystem P Z) (n : ℕ) (p : P) : P :=
  system.baseStep^[n] p

/--
The internal state after `n` updates, following the external orbit starting
at `p`.
-/
def evolve (system : DrivenSystem P Z) : ℕ → P → Z → Z
  | 0, _, z => z
  | n + 1, p, z =>
      system.evolve n (system.baseStep p) (system.stateStep p z)

@[simp]
theorem evolve_zero (system : DrivenSystem P Z) (p : P) (z : Z) :
    system.evolve 0 p z = z :=
  rfl

@[simp]
theorem evolve_succ (system : DrivenSystem P Z) (n : ℕ) (p : P) (z : Z) :
    system.evolve (n + 1) p z =
      system.evolve n (system.baseStep p) (system.stateStep p z) :=
  rfl

@[simp]
theorem baseAt_zero (system : DrivenSystem P Z) (p : P) :
    system.baseAt 0 p = p :=
  rfl

@[simp]
theorem baseAt_succ (system : DrivenSystem P Z) (n : ℕ) (p : P) :
    system.baseAt (n + 1) p =
      system.baseAt n (system.baseStep p) :=
  rfl

theorem baseAt_add (system : DrivenSystem P Z) (m n : ℕ) (p : P) :
    system.baseAt (m + n) p =
      system.baseAt n (system.baseAt m p) := by
  simp only [baseAt]
  rw [Nat.add_comm, Function.iterate_add_apply]

/--
The cocycle law.  The second segment starts at the external and internal
states reached after the first `m` steps.
-/
theorem evolve_add (system : DrivenSystem P Z) (m n : ℕ) (p : P) (z : Z) :
    system.evolve (m + n) p z =
      system.evolve n (system.baseAt m p) (system.evolve m p z) := by
  induction m generalizing p z with
  | zero => simp
  | succ m ih =>
      rw [Nat.succ_add, Nat.succ_eq_add_one, evolve_succ]
      change
        system.evolve (m + n) (system.baseStep p) (system.stateStep p z) =
          system.evolve n
            (system.baseAt m (system.baseStep p))
            (system.evolve m (system.baseStep p) (system.stateStep p z))
      exact ih (p := system.baseStep p) (z := system.stateStep p z)

/-- The equivalent recursion that performs the update at the end of the orbit. -/
theorem evolve_succ_last
    (system : DrivenSystem P Z) (n : ℕ) (p : P) (z : Z) :
    system.evolve (n + 1) p z =
      system.stateStep (system.baseAt n p) (system.evolve n p z) := by
  simpa using system.evolve_add n 1 p z

/-- The autonomous update on the combined external/internal state. -/
def totalStep (system : DrivenSystem P Z) : P × Z → P × Z :=
  fun state => (system.baseStep state.1, system.stateStep state.1 state.2)

@[simp]
theorem totalStep_apply (system : DrivenSystem P Z) (p : P) (z : Z) :
    system.totalStep (p, z) = (system.baseStep p, system.stateStep p z) :=
  rfl

/-- Iterating the total update simultaneously produces `baseAt` and `evolve`. -/
theorem totalStep_iterate (system : DrivenSystem P Z) (n : ℕ) (p : P) (z : Z) :
    system.totalStep^[n] (p, z) =
      (system.baseAt n p, system.evolve n p z) := by
  induction n generalizing p z with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact ih (p := system.baseStep p) (z := system.stateStep p z)

/--
A family of safe sets transported along the external dynamics.

This is more general than a single set invariant under every parameter value.
-/
def IsInvariantFamily (system : DrivenSystem P Z) (C : P → Set Z) : Prop :=
  ∀ p, MapsTo (system.stateStep p) (C p) (C (system.baseStep p))

/-- A fixed set invariant under every external parameter value. -/
def IsInvariantSet (system : DrivenSystem P Z) (C : Set Z) : Prop :=
  ∀ p, MapsTo (system.stateStep p) C C

theorem isInvariantFamily_const_iff
    (system : DrivenSystem P Z) (C : Set Z) :
    system.IsInvariantFamily (fun _ => C) ↔ system.IsInvariantSet C :=
  Iff.rfl

/-- Membership in an invariant family is preserved for every finite time. -/
theorem IsInvariantFamily.evolve_mem
    {system : DrivenSystem P Z} {C : P → Set Z}
    (hC : system.IsInvariantFamily C)
    {p : P} {z : Z} (hz : z ∈ C p) (n : ℕ) :
    system.evolve n p z ∈ C (system.baseAt n p) := by
  induction n generalizing p z with
  | zero => exact hz
  | succ n ih =>
      exact ih (p := system.baseStep p) (z := system.stateStep p z) (hC p hz)

/-- The constant-family specialization of `IsInvariantFamily.evolve_mem`. -/
theorem IsInvariantSet.evolve_mem
    {system : DrivenSystem P Z} {C : Set Z}
    (hC : system.IsInvariantSet C)
    {p : P} {z : Z} (hz : z ∈ C) (n : ℕ) :
    system.evolve n p z ∈ C :=
  (system.isInvariantFamily_const_iff C).2 hC |>.evolve_mem hz n

/--
Uniform boundedness means boundedness after taking the union over all
external parameters.
-/
def IsUniformlyBounded [Bornology Z] (C : P → Set Z) : Prop :=
  IsBounded (⋃ p, C p)

/-- An orbit contained in a uniformly bounded invariant family is bounded. -/
theorem IsInvariantFamily.isBounded_range_evolve
    [PseudoMetricSpace Z]
    {system : DrivenSystem P Z} {C : P → Set Z}
    (hC : system.IsInvariantFamily C)
    (hbounded : IsUniformlyBounded C)
    {p : P} {z : Z} (hz : z ∈ C p) :
    IsBounded (Set.range fun n => system.evolve n p z) := by
  apply hbounded.subset
  rintro _ ⟨n, rfl⟩
  exact Set.mem_iUnion.2 ⟨system.baseAt n p, hC.evolve_mem hz n⟩

section Examples

/-- A concrete externally driven system used to exercise the cocycle API. -/
private def natDriven : DrivenSystem ℕ ℕ where
  baseStep := Nat.succ
  stateStep := fun _ z => z

example (m n p z : ℕ) :
    natDriven.evolve (m + n) p z =
      natDriven.evolve n (natDriven.baseAt m p) (natDriven.evolve m p z) :=
  natDriven.evolve_add m n p z

example :
    natDriven.IsInvariantFamily (fun p => {z | z ≤ p}) := by
  intro p z hz
  exact Nat.le.step hz

example {p z : ℕ} (hz : z ≤ p) (n : ℕ) :
    natDriven.evolve n p z ≤ natDriven.baseAt n p :=
  (show natDriven.IsInvariantFamily (fun p => {z | z ≤ p}) by
      intro p' z' hz'
      exact Nat.le.step hz').evolve_mem hz n

end Examples

end DrivenSystem
end ConeGauge
end LeanPlayground

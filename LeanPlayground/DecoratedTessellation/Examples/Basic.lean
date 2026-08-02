/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DecoratedTessellation.Basic

/-!
# Basic SU(2)/SU(3)-style decorated tessellation examples

This file gives a toy two-label model.  The SU(2)-like observation collapses a
label and its dual, while the SU(3)-like observation keeps the distinction.
-/

namespace LeanPlayground
namespace DecoratedTessellation
namespace Examples

/-- A minimal pair of fundamental/anti-fundamental-style labels. -/
inductive RepLabel where
  | fundamental
  | antiFundamental
  deriving DecidableEq, Repr

namespace RepLabel

/-- Dual/conjugate label operation for the toy model. -/
def dual : RepLabel → RepLabel
  | fundamental => antiFundamental
  | antiFundamental => fundamental

theorem dual_involutive : Function.Involutive dual := by
  intro l
  cases l <;> rfl

end RepLabel

/--
A toy decorated tessellation.  The base is only a one-dimensional sampling
carrier; the geometry itself is intentionally not used to prove aperiodicity.
-/
def repDecoratedTessellation : LeanPlayground.DecoratedTessellation where
  Base := ℕ
  Label := RepLabel
  labelAt := fun n =>
    if n % 2 = 0 then RepLabel.fundamental else RepLabel.antiFundamental
  sigmaAt := fun n => decide (n % 2 = 1)
  dual := RepLabel.dual
  dual_involutive := RepLabel.dual_involutive
  locallyAdmissible := True

/-- SU(2)-like observation: dual labels are identified. -/
def su2Observation : Observation repDecoratedTessellation where
  Seen := Unit
  observeLabel := fun _ => ()

/-- SU(3)-like observation: dual labels remain visible. -/
def su3Observation : Observation repDecoratedTessellation where
  Seen := RepLabel
  observeLabel := id

theorem su2Observation_dualCollapsed : DualCollapsed su2Observation := by
  intro l
  rfl

theorem su3Observation_dualDistinguished :
    DualDistinguished su3Observation := by
  refine ⟨RepLabel.fundamental, ?_⟩
  simp [su3Observation, repDecoratedTessellation, RepLabel.dual]

/-- Any label sequence becomes periodic after the SU(2)-like collapse. -/
theorem su2_observedSequence_periodic
    (s : LabelSequence repDecoratedTessellation) :
    PeriodicSequence (ObservedSequence su2Observation s) := by
  refine ⟨1, Nat.succ_ne_zero 0, ?_⟩
  intro n
  rfl

/--
Finite Fibonacci-word approximants over the two representation labels.

This is a generator for experiments and documentation.  No theorem here claims
that its infinite limit is aperiodic.
-/
def fibonacciWordApprox : ℕ → List RepLabel
  | 0 => [RepLabel.fundamental]
  | 1 => [RepLabel.fundamental, RepLabel.antiFundamental]
  | n + 2 => fibonacciWordApprox (n + 1) ++ fibonacciWordApprox n

example :
    fibonacciWordApprox 2 =
      [RepLabel.fundamental, RepLabel.antiFundamental, RepLabel.fundamental] :=
  rfl

/--
Build the split SU(2)/SU(3) witness once the SU(3)-visible sequence is assumed
aperiodic.
-/
def splitWitnessOfSu3Aperiodic
    (s : LabelSequence repDecoratedTessellation)
    (h : AperiodicSequence (ObservedSequence su3Observation s)) :
    SplitSequenceWitness su2Observation su3Observation s where
  su2DualCollapsed := su2Observation_dualCollapsed
  su3DualDistinguished := su3Observation_dualDistinguished
  su2Periodic := su2_observedSequence_periodic s
  su3Aperiodic := h

end Examples
end DecoratedTessellation
end LeanPlayground

/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Algebra.Ring.Periodic

/-!
# Decorated tessellations

This module records the first abstraction layer for SU(2)/SU(3)-decorated
tessellation notes.  The intended distinction is observational: one observation
may collapse dual labels, while another may retain the dual distinction.

No Lie group, representation category, or aperiodicity theorem is asserted at
this layer.
-/

namespace LeanPlayground

universe u v w x

/--
A tessellation-like base with an internal label decoration.

`Base` is the underlying geometric carrier.  `Label` is the internal decoration
attached through `labelAt`; `sigmaAt` records a lightweight orientation,
mirror, or chirality bit.  The map `dual` abstracts dual/conjugate labels.
-/
structure DecoratedTessellation where
  Base : Type u
  Label : Type v
  labelAt : Base → Label
  sigmaAt : Base → Bool
  dual : Label → Label
  dual_involutive : Function.Involutive dual
  locallyAdmissible : Prop

namespace DecoratedTessellation

variable {T : DecoratedTessellation.{u, v}}

/-- An observation of labels in a decorated tessellation. -/
structure Observation (T : DecoratedTessellation.{u, v}) where
  Seen : Type w
  observeLabel : T.Label → Seen

/-- The observation identifies every label with its dual. -/
def DualCollapsed (obs : Observation.{u, v, w} T) : Prop :=
  ∀ l : T.Label, obs.observeLabel (T.dual l) = obs.observeLabel l

/-- The observation can distinguish some label from its dual. -/
def DualDistinguished (obs : Observation.{u, v, w} T) : Prop :=
  ∃ l : T.Label, obs.observeLabel (T.dual l) ≠ obs.observeLabel l

/-- A one-dimensional label sequence sampled from a decorated tessellation. -/
abbrev LabelSequence (T : DecoratedTessellation.{u, v}) :=
  ℕ → T.Label

/-- A sequence has a nonzero period. -/
def PeriodicSequence {α : Type u} (s : ℕ → α) : Prop :=
  ∃ p : ℕ, p ≠ 0 ∧ Function.Periodic s p

/-- A sequence is aperiodic when it has no nonzero period. -/
def AperiodicSequence {α : Type u} (s : ℕ → α) : Prop :=
  ¬ PeriodicSequence s

/-- The sequence seen through an observation. -/
def ObservedSequence (obs : Observation.{u, v, w} T) (s : LabelSequence T) :
    ℕ → obs.Seen :=
  fun n => obs.observeLabel (s n)

theorem DualCollapsed.observed_dual_eq {obs : Observation.{u, v, w} T}
    (h : DualCollapsed obs) (s : LabelSequence T) (n : ℕ) :
    obs.observeLabel (T.dual (s n)) = ObservedSequence obs s n :=
  h (s n)

/--
Witness that the same label sequence is periodic after an SU(2)-like collapse
but aperiodic after an SU(3)-like observation retaining a dual distinction.
-/
structure SplitSequenceWitness
    {T : DecoratedTessellation.{u, v}}
    (pi2 : Observation.{u, v, w} T)
    (pi3 : Observation.{u, v, x} T)
    (s : LabelSequence T) where
  su2DualCollapsed : DualCollapsed pi2
  su3DualDistinguished : DualDistinguished pi3
  su2Periodic : PeriodicSequence (ObservedSequence pi2 s)
  su3Aperiodic : AperiodicSequence (ObservedSequence pi3 s)

end DecoratedTessellation
end LeanPlayground

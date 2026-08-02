/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DecoratedTessellation.Regular2D

/-!
# SU(2)-like and SU(3)-like observations

This module only packages the observational distinction used in the decorated
tessellation notes.  It does not formalize Lie groups or representation
categories.
-/

namespace LeanPlayground
namespace DecoratedTessellation

universe u v w x

variable {T : DecoratedTessellation.{u, v}}

/-- An SU(2)-like observation collapses each label with its dual. -/
structure SU2LikeObservation (T : DecoratedTessellation.{u, v}) where
  obs : Observation.{u, v, w} T
  dualCollapsed : DualCollapsed obs

/-- An SU(3)-like observation can distinguish at least one label from its dual. -/
structure SU3LikeObservation (T : DecoratedTessellation.{u, v}) where
  obs : Observation.{u, v, w} T
  dualDistinguished : DualDistinguished obs

theorem SU2LikeObservation.observed_dual_eq
    (su2 : SU2LikeObservation.{u, v, w} T)
    (s : LabelSequence T) (n : ℕ) :
    su2.obs.observeLabel (T.dual (s n)) = ObservedSequence su2.obs s n :=
  su2.dualCollapsed.observed_dual_eq s n

theorem SU3LikeObservation.distinguishes_dual
    (su3 : SU3LikeObservation.{u, v, w} T) :
    ∃ l : T.Label, su3.obs.observeLabel (T.dual l) ≠ su3.obs.observeLabel l :=
  su3.dualDistinguished

/--
A regular two-dimensional SU-like split witness on `SquarePoint`-based
decorations.  Regularity is the constant finite-neighbor degree.
-/
structure RegularSULikeSplitWitness2D {Label Seen2 Seen3 : Type u}
    (neighbors : SquarePoint → Finset SquarePoint) (degree : ℕ)
    (label : SquarePoint → Label) (dual : Label → Label)
    (pi2 : Label → Seen2) (pi3 : Label → Seen3) : Prop where
  regular : ∀ p, (neighbors p).card = degree
  split : SplitDecorationWitness2D label dual pi2 pi3

/--
A regular hexagonal SU-like split witness, using color-preserving translations
for the periodicity side.
-/
structure RegularSULikeHexSplitWitness2D {Label Seen2 Seen3 : Type u}
    (neighbors : HexPoint → Finset HexPoint) (degree : ℕ)
    (label : HexPoint → Label) (dual : Label → Label)
    (pi2 : Label → Seen2) (pi3 : Label → Seen3) : Prop where
  regular : ∀ p, (neighbors p).card = degree
  split : SplitHexDecorationWitness2D label dual pi2 pi3

end DecoratedTessellation
end LeanPlayground

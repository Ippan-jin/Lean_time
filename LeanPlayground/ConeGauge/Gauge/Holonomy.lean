/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Gauge.InternalSpace
import Mathlib.Algebra.Group.Basic

/-!
# Group-level internal holonomy

This is the first step beyond the purely propositional `InternalSpace` layer.
It records a group-valued internal transport/holonomy `U` and a proposition
saying that this transport is nontrivial.

No Lie algebra, connection, Wilson line, trace, or matrix representation is
introduced here.
-/

namespace LeanPlayground
namespace ConeGauge

universe u

/--
A group-valued internal holonomy.

`nontrivial` is stored as data because many later toy models only need the
distinction between identity and non-identity transport.
-/
structure GaugeHolonomy (G : Type u) [Group G] where
  U : G
  nontrivial : U ≠ 1

namespace GaugeHolonomy

/-- A holonomy gives a nontrivial internal-space descriptor at Level 0. -/
def toInternalSpace (G : Type u) [Group G] : InternalSpace where
  Carrier := Unit
  Descriptor := G
  nontrivial := ∃ U : G, U ≠ 1

theorem witness_nontrivial {G : Type u} [Group G]
    (h : GaugeHolonomy G) : (toInternalSpace G).nontrivial :=
  ⟨h.U, h.nontrivial⟩

theorem U_ne_one {G : Type u} [Group G]
    (h : GaugeHolonomy G) : h.U ≠ 1 :=
  h.nontrivial

end GaugeHolonomy

end ConeGauge
end LeanPlayground

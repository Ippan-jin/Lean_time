/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Gauge.Holonomy

/-!
# Internal groups

This file marks the first group-structured internal layer.  It is still far
below a Lie group or representation-theoretic formalization: the only algebraic
structure required is `Group`.
-/

namespace LeanPlayground
namespace ConeGauge

universe u

/--
An internal degree of freedom promoted to an actual group.

`nonAbelian` is recorded as metadata for later branching.  It is not used to
derive commutator identities in this Level 1 layer.
-/
structure InternalGroup where
  G : Type u
  group : Group G
  nonAbelian : Prop

namespace InternalGroup

instance (𝓖 : InternalGroup) : Group 𝓖.G :=
  𝓖.group

/-- Forget the group structure down to the Level 0 internal-space abstraction. -/
def toInternalSpace (𝓖 : InternalGroup) : InternalSpace where
  Carrier := Unit
  Descriptor := 𝓖.G
  nontrivial := ∃ U : 𝓖.G, U ≠ 1

/-- Build a holonomy from a non-identity group element. -/
def holonomy (𝓖 : InternalGroup) (U : 𝓖.G) (hU : U ≠ 1) :
    GaugeHolonomy 𝓖.G where
  U := U
  nontrivial := hU

theorem holonomy_witness_nontrivial (𝓖 : InternalGroup)
    (U : 𝓖.G) (hU : U ≠ 1) :
    (𝓖.holonomy U hU).U ≠ 1 :=
  hU

theorem toInternalSpace_nontrivial_of_holonomy (𝓖 : InternalGroup)
    (h : GaugeHolonomy 𝓖.G) : 𝓖.toInternalSpace.nontrivial :=
  ⟨h.U, h.nontrivial⟩

end InternalGroup

end ConeGauge
end LeanPlayground

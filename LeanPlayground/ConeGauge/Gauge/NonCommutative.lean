/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Gauge.InternalGroup

/-!
# Explicit noncommutativity witnesses

`InternalGroup.nonAbelian` is metadata in the current Level 1 layer.  This file
adds a separate witness structure for the stronger algebraic fact that two
group elements fail to commute.
-/

namespace LeanPlayground
namespace ConeGauge

namespace InternalGroup

/-- Two internal group elements witnessing noncommutativity. -/
structure NonCommutativeWitness (𝓖 : InternalGroup) where
  a : 𝓖.G
  b : 𝓖.G
  noncommuting : a * b ≠ b * a

/-- The proposition that an internal group has an explicit noncommuting pair. -/
def HasNonCommutativeWitness (𝓖 : InternalGroup) : Prop :=
  Nonempty (NonCommutativeWitness 𝓖)

theorem hasNonCommutativeWitness_of_witness
    {𝓖 : InternalGroup} (w : NonCommutativeWitness 𝓖) :
    𝓖.HasNonCommutativeWitness :=
  ⟨w⟩

theorem witness_noncommuting {𝓖 : InternalGroup}
    (w : NonCommutativeWitness 𝓖) : w.a * w.b ≠ w.b * w.a :=
  w.noncommuting

end InternalGroup

end ConeGauge
end LeanPlayground

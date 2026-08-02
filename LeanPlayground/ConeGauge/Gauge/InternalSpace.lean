/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Data.Real.Basic

/-!
# Abstract internal spaces

At Level 0 we deliberately avoid asserting that every internal degree of
freedom is a gauge group.  The same abstraction can cover spin, valley,
sublattice pseudospin, electromagnetic charge, or a later color representation.
-/

namespace LeanPlayground
namespace ConeGauge

universe u v

/--
An abstract internal degree of freedom.

`Carrier` is the state-like space being discussed, while `Descriptor` is a
lightweight slot for labels, directions, charges, or later algebraic data.
-/
structure InternalSpace where
  Carrier : Type u
  Descriptor : Type v
  nontrivial : Prop

end ConeGauge
end LeanPlayground

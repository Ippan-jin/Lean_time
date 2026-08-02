/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib

/-!
# Finite, T-symmetric closed-string mode cutoffs

The full momentum--winding lattice is infinite.  This file provides only a
finite observation alphabet whose two factors have the same cutoff, so the
factorized T-duality exchanging momentum and winding is an honest
equivalence.  No claim is made that an arbitrary integral `O(D,D)` element
preserves this coordinate box.
-/

namespace LeanPlayground
namespace ClosedString

universe u

/-- A finite coordinate alphabet representing the integers from `-N` to `N`. -/
abbrev BoundedInt (N : ℕ) := Fin (2 * N + 1)

namespace BoundedInt

/-- Interpret a cutoff coordinate as an integer in the interval `[-N, N]`. -/
def value {N : ℕ} (i : BoundedInt N) : ℤ :=
  (i : ℤ) - N

theorem value_lower_bound {N : ℕ} (i : BoundedInt N) :
    -(N : ℤ) ≤ i.value := by
  simp [value]

theorem value_upper_bound {N : ℕ} (i : BoundedInt N) :
    i.value ≤ N := by
  have hi : (i : ℤ) < 2 * (N : ℤ) + 1 := by
    exact_mod_cast i.isLt
  unfold value
  omega

end BoundedInt

/-- A finite momentum--winding observation alphabet in `D` compact directions. -/
abbrev ModeCutoff (D : Type u) (N : ℕ) :=
  (D → BoundedInt N) × (D → BoundedInt N)

/-- Factorized T-duality on the cutoff alphabet exchanges the two factors. -/
def cutoffTDuality (D : Type u) (N : ℕ) :
    ModeCutoff D N ≃ ModeCutoff D N :=
  Equiv.prodComm _ _

@[simp]
theorem cutoffTDuality_apply (D : Type u) (N : ℕ)
    (z : ModeCutoff D N) :
    cutoffTDuality D N z = (z.2, z.1) :=
  rfl

@[simp]
theorem cutoffTDuality_involutive (D : Type u) (N : ℕ)
    (z : ModeCutoff D N) :
    cutoffTDuality D N (cutoffTDuality D N z) = z :=
  rfl

end ClosedString
end LeanPlayground

/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DoubleField.ODD
import LeanPlayground.InformationGeometry.Countable

/-!
# Countable Narain-lattice observations

An arbitrary integral `O(D,D)` transformation need not preserve a finite
coordinate box.  On the full momentum--winding lattice it is, however, an
honest equivalence of the countable outcome type.  Consequently its action on
probability distributions is a relabelling and preserves root fidelity and
Fisher--Rao distance without invoking a countable data-processing axiom.

Genuinely non-bijective infinite kernels remain behind
`CountableDataProcessingContract`.
-/

namespace LeanPlayground
namespace ClosedString

open InformationGeometry

noncomputable section

universe u

/-- The full integral momentum--winding lattice in finitely many directions. -/
abbrev NarainMode (D : Type u) := DoubleField.SplitSpace ℤ D

/-- An integral `O(D,D)` element as a relabelling of the full Narain lattice. -/
def narainOutcomeDuality {D : Type u} [Fintype D]
    (g : DoubleField.ODDIntegral D) : NarainMode D ≃ NarainMode D :=
  g.toLinearEquiv.toEquiv

@[simp]
theorem narainOutcomeDuality_apply {D : Type u} [Fintype D]
    (g : DoubleField.ODDIntegral D) (z : NarainMode D) :
    narainOutcomeDuality g z = g z :=
  rfl

/-- Integral `O(D,D)` relabelling preserves countable root fidelity. -/
theorem narain_hellingerCoefficient_invariant {D : Type u} [Fintype D]
    (g : DoubleField.ODDIntegral D)
    (p q : CountableProbability (NarainMode D)) :
    (p.relabel (narainOutcomeDuality g)).hellingerCoefficient
        (q.relabel (narainOutcomeDuality g)) =
      p.hellingerCoefficient q :=
  CountableProbability.hellingerCoefficient_relabel
    (narainOutcomeDuality g) p q

/-- Integral `O(D,D)` relabelling is a countable Fisher--Rao isometry. -/
theorem narain_fisherDistance_invariant {D : Type u} [Fintype D]
    (g : DoubleField.ODDIntegral D)
    (p q : CountableProbability (NarainMode D)) :
    (p.relabel (narainOutcomeDuality g)).fisherDistance
        (q.relabel (narainOutcomeDuality g)) =
      p.fisherDistance q :=
  CountableProbability.fisherDistance_relabel
    (narainOutcomeDuality g) p q

/-- The universal countable Fisher bound also applies after any integral duality. -/
theorem narain_fisherDistance_le_pi {D : Type u} [Fintype D]
    (g : DoubleField.ODDIntegral D)
    (p q : CountableProbability (NarainMode D)) :
    (p.relabel (narainOutcomeDuality g)).fisherDistance
        (q.relabel (narainOutcomeDuality g)) ≤ Real.pi :=
  CountableProbability.fisherDistance_le_pi _ _

end

end ClosedString
end LeanPlayground

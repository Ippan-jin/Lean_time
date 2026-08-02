/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DecoratedTessellation.Examples.SquareAperiodic

/-!
# Aperiodic triangular-lattice examples

The triangular lattice uses the same axial `ℤ × ℤ` coordinate base as the
square-lattice example, but with six nearest-neighbor directions.
-/

namespace LeanPlayground
namespace DecoratedTessellation

/-- The triangular-lattice mechanical decoration at the golden slope. -/
noncomputable def triangularMechanicalDecoratedTessellation : DecoratedTessellation where
  Base := TriangularPoint
  Label := ℤ × ℤ
  labelAt := productMechanicalLabel goldenSlope
  sigmaAt := fun _ => true
  dual := Neg.neg
  dual_involutive := by
    intro l
    ext <;> simp
  locallyAdmissible := True

/-- SU(2)-like observation: all triangular labels are collapsed. -/
noncomputable def triangularMechanicalSu2Observation :
    triangularMechanicalDecoratedTessellation.Observation where
  Seen := Unit
  observeLabel := fun _ => ()

/-- SU(3)-like observation: the triangular integer-pair label is retained. -/
noncomputable def triangularMechanicalSu3Observation :
    triangularMechanicalDecoratedTessellation.Observation where
  Seen := ℤ × ℤ
  observeLabel := id

theorem triangularMechanicalSu2Observation_dualCollapsed :
    DualCollapsed triangularMechanicalSu2Observation := by
  intro l
  rfl

theorem triangularMechanicalSu3Observation_dualDistinguished :
    DualDistinguished triangularMechanicalSu3Observation := by
  refine ⟨((1, 0) : ℤ × ℤ), ?_⟩
  change ¬ -((1, 0) : ℤ × ℤ) = ((1, 0) : ℤ × ℤ)
  norm_num

theorem triangularMechanicalSu2_periodic :
    ∃ v : SquarePoint,
      TranslationPeriod2D
        (fun p => triangularMechanicalSu2Observation.observeLabel
          (triangularMechanicalDecoratedTessellation.labelAt p)) v := by
  refine ⟨((1, 0) : SquarePoint), ?_, ?_⟩
  · norm_num
  · intro p
    rfl

/--
Concrete triangular-lattice split witness: the collapsed observation is
periodic, while the identity observation sees the golden-slope product
decoration as aperiodic.
-/
theorem goldenTriangularMechanicalSplitWitness2D :
    SplitDecorationWitness2D (productMechanicalLabel goldenSlope) Neg.neg
      (fun _ : ℤ × ℤ => ()) (id : ℤ × ℤ → ℤ × ℤ) where
  su2DualCollapsed := by
    intro l
    rfl
  su3DualDistinguished := by
    refine ⟨((1, 0) : ℤ × ℤ), ?_⟩
    norm_num
  su2Periodic := by
    refine ⟨((1, 0) : SquarePoint), ?_, ?_⟩
    · norm_num
    · intro p
      rfl
  su3Aperiodic := by
    simpa using goldenProductMechanicalLabel_aperiodic

end DecoratedTessellation
end LeanPlayground

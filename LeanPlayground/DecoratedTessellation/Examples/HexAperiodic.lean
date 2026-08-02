/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DecoratedTessellation.Examples.SquareAperiodic

/-!
# Aperiodic hexagonal-lattice examples

The hexagonal lattice is modeled as a two-color axial graph
`SquarePoint × Bool`.  Periods are color-preserving translations by
`SquarePoint`.
-/

namespace LeanPlayground
namespace DecoratedTessellation

/-- Hexagonal mechanical decoration, constant across the color coordinate. -/
noncomputable def hexMechanicalLabel (α : ℝ) (p : HexPoint) : ℤ × ℤ :=
  productMechanicalLabel α p.1

theorem hexMechanicalLabel_aperiodic_of_irrational {α : ℝ}
    (hα : Irrational α) :
    AperiodicHexDecoration (hexMechanicalLabel α) := by
  rintro ⟨v, hvne, hper⟩
  have hper_product : Function.Periodic (productMechanicalLabel α) v := by
    intro p
    have h := hper (p, false)
    simpa [hexMechanicalLabel, hexTranslate] using h
  exact productMechanicalLabel_aperiodic_of_irrational hα ⟨v, hvne, hper_product⟩

/-- The hexagonal-lattice mechanical decoration at the golden slope. -/
noncomputable def hexMechanicalDecoratedTessellation : DecoratedTessellation where
  Base := HexPoint
  Label := ℤ × ℤ
  labelAt := hexMechanicalLabel goldenSlope
  sigmaAt := fun _ => true
  dual := Neg.neg
  dual_involutive := by
    intro l
    ext <;> simp
  locallyAdmissible := True

/-- SU(2)-like observation: all hexagonal labels are collapsed. -/
noncomputable def hexMechanicalSu2Observation :
    hexMechanicalDecoratedTessellation.Observation where
  Seen := Unit
  observeLabel := fun _ => ()

/-- SU(3)-like observation: the hexagonal integer-pair label is retained. -/
noncomputable def hexMechanicalSu3Observation :
    hexMechanicalDecoratedTessellation.Observation where
  Seen := ℤ × ℤ
  observeLabel := id

theorem hexMechanicalSu2Observation_dualCollapsed :
    DualCollapsed hexMechanicalSu2Observation := by
  intro l
  rfl

theorem hexMechanicalSu3Observation_dualDistinguished :
    DualDistinguished hexMechanicalSu3Observation := by
  refine ⟨((1, 0) : ℤ × ℤ), ?_⟩
  change ¬ -((1, 0) : ℤ × ℤ) = ((1, 0) : ℤ × ℤ)
  norm_num

theorem hexMechanicalSu2_periodic :
    ∃ v : SquarePoint,
      HexTranslationPeriod
        (fun p => hexMechanicalSu2Observation.observeLabel
          (hexMechanicalDecoratedTessellation.labelAt p)) v := by
  refine ⟨((1, 0) : SquarePoint), ?_, ?_⟩
  · norm_num
  · intro p
    rfl

theorem goldenHexMechanicalLabel_aperiodic :
    AperiodicHexDecoration (hexMechanicalLabel goldenSlope) :=
  hexMechanicalLabel_aperiodic_of_irrational goldenSlope_irrational

/--
Concrete hexagonal-lattice split witness: the collapsed observation is
periodic under a color-preserving translation, while the identity observation
sees the golden-slope decoration as aperiodic.
-/
theorem goldenHexMechanicalSplitWitness2D :
    SplitHexDecorationWitness2D (hexMechanicalLabel goldenSlope) Neg.neg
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
    simpa using goldenHexMechanicalLabel_aperiodic

end DecoratedTessellation
end LeanPlayground

/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DecoratedTessellation.Aperiodic
import LeanPlayground.DecoratedTessellation.Regular2D
import Mathlib.Tactic

/-!
# Aperiodic square-lattice examples

The example decorates each coordinate axis by the same irrational mechanical
floor-step sequence.  The underlying square lattice is still the regular
`ℤ × ℤ` lattice, but the identity observation has no nonzero translation
period.
-/

namespace LeanPlayground
namespace DecoratedTessellation

/-- Product decoration obtained by applying the integer mechanical step on each coordinate. -/
noncomputable def productMechanicalLabel (α : ℝ) (p : SquarePoint) : ℤ × ℤ :=
  (floorStepInt α p.1, floorStepInt α p.2)

theorem productMechanicalLabel_aperiodic_of_irrational {α : ℝ}
    (hα : Irrational α) :
    AperiodicDecoration2D (productMechanicalLabel α) := by
  rintro ⟨⟨a, b⟩, hvne, hper⟩
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      apply hvne
      ext <;> simp [ha, hb]
    have hper_y : Function.Periodic (floorStepInt α) b := by
      intro z
      have h := hper (0, z)
      exact congrArg Prod.snd h
    exact floorStepInt_aperiodic_of_irrational hα ⟨b, hb, hper_y⟩
  · have hper_x : Function.Periodic (floorStepInt α) a := by
      intro z
      have h := hper (z, 0)
      exact congrArg Prod.fst h
    exact floorStepInt_aperiodic_of_irrational hα ⟨a, ha, hper_x⟩

/-- The square-lattice mechanical decoration at the golden slope. -/
noncomputable def squareMechanicalDecoratedTessellation : DecoratedTessellation where
  Base := SquarePoint
  Label := ℤ × ℤ
  labelAt := productMechanicalLabel goldenSlope
  sigmaAt := fun _ => true
  dual := Neg.neg
  dual_involutive := by
    intro l
    ext <;> simp
  locallyAdmissible := True

/-- SU(2)-like observation: all labels are collapsed. -/
noncomputable def squareMechanicalSu2Observation :
    squareMechanicalDecoratedTessellation.Observation where
  Seen := Unit
  observeLabel := fun _ => ()

/-- SU(3)-like observation: the integer-pair label is retained. -/
noncomputable def squareMechanicalSu3Observation :
    squareMechanicalDecoratedTessellation.Observation where
  Seen := ℤ × ℤ
  observeLabel := id

theorem squareMechanicalSu2Observation_dualCollapsed :
    DualCollapsed squareMechanicalSu2Observation := by
  intro l
  rfl

theorem squareMechanicalSu3Observation_dualDistinguished :
    DualDistinguished squareMechanicalSu3Observation := by
  refine ⟨((1, 0) : ℤ × ℤ), ?_⟩
  change ¬ -((1, 0) : ℤ × ℤ) = ((1, 0) : ℤ × ℤ)
  norm_num

theorem squareMechanicalSu2_periodic :
    ∃ v : SquarePoint,
      TranslationPeriod2D
        (fun p => squareMechanicalSu2Observation.observeLabel
          (squareMechanicalDecoratedTessellation.labelAt p)) v := by
  refine ⟨((1, 0) : SquarePoint), ?_, ?_⟩
  · norm_num
  · intro p
    rfl

theorem goldenProductMechanicalLabel_aperiodic :
    AperiodicDecoration2D (productMechanicalLabel goldenSlope) :=
  productMechanicalLabel_aperiodic_of_irrational goldenSlope_irrational

/--
Concrete two-dimensional split witness: the collapsed observation is periodic,
while the identity observation sees the golden-slope product decoration as
aperiodic.
-/
theorem goldenSquareMechanicalSplitWitness2D :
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

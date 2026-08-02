/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DecoratedTessellation.Aperiodic

/-!
# A concrete aperiodic mechanical-step example

This example uses the `ℤ`-valued golden mechanical-step sequence directly.  It
does not map the sequence into the two `RepLabel` labels from `Examples.Basic`.
-/

namespace LeanPlayground
namespace DecoratedTessellation
namespace Examples

/-- Golden mechanical-step labels on a one-dimensional sampling carrier. -/
noncomputable def mechanicalStepDecoratedTessellation :
    LeanPlayground.DecoratedTessellation where
  Base := ℕ
  Label := ℤ
  labelAt := floorStep goldenSlope
  sigmaAt := fun n => decide (n % 2 = 1)
  dual := Neg.neg
  dual_involutive := by
    intro z
    exact neg_neg z
  locallyAdmissible := True

/-- SU(2)-like observation: all integer step labels are collapsed. -/
def mechanicalSu2Observation :
    Observation mechanicalStepDecoratedTessellation where
  Seen := Unit
  observeLabel := fun _ => ()

/-- SU(3)-like observation: integer step labels remain visible. -/
def mechanicalSu3Observation :
    Observation mechanicalStepDecoratedTessellation where
  Seen := ℤ
  observeLabel := id

theorem mechanicalSu2Observation_dualCollapsed :
    DualCollapsed mechanicalSu2Observation := by
  intro z
  rfl

theorem mechanicalSu3Observation_dualDistinguished :
    DualDistinguished mechanicalSu3Observation := by
  refine ⟨(1 : ℤ), ?_⟩
  simp [mechanicalSu3Observation, mechanicalStepDecoratedTessellation]

/-- Any label sequence is periodic after collapse to the unit observation. -/
theorem mechanicalSu2_observedSequence_periodic
    (s : LabelSequence mechanicalStepDecoratedTessellation) :
    PeriodicSequence (ObservedSequence mechanicalSu2Observation s) := by
  refine ⟨1, Nat.succ_ne_zero 0, ?_⟩
  intro n
  rfl

/-- The golden mechanical-step sequence as a label sequence. -/
noncomputable def goldenMechanicalSequence :
    LabelSequence mechanicalStepDecoratedTessellation :=
  floorStep goldenSlope

/--
The concrete split witness: the collapsed observation is periodic, while the
integer-valued golden mechanical-step observation is aperiodic.
-/
noncomputable def goldenMechanicalSplitWitness :
    SplitSequenceWitness mechanicalSu2Observation mechanicalSu3Observation
      goldenMechanicalSequence where
  su2DualCollapsed := mechanicalSu2Observation_dualCollapsed
  su3DualDistinguished := mechanicalSu3Observation_dualDistinguished
  su2Periodic := mechanicalSu2_observedSequence_periodic goldenMechanicalSequence
  su3Aperiodic := by
    simpa [goldenMechanicalSequence, ObservedSequence, mechanicalSu3Observation]
      using goldenFloorStep_aperiodic

end Examples
end DecoratedTessellation
end LeanPlayground

/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.Orientation
import LeanPlayground.TwoTime.GaugeOrbit
import Mathlib.LinearAlgebra.Alternating.Curry

/-!
# Six-dimensional Levi-Civita contraction of orbital bivectors

For three decomposable orbital bivectors

`Lᵣ = Xᵣ ∧ Pᵣ`,

their top-degree contraction is the ambient volume form evaluated on

`(X₀, P₀, X₁, P₁, X₂, P₂)`.

With the full-index component convention
`Lᵣᴹᴺ = Xᵣᴹ Pᵣᴺ - Xᵣᴺ Pᵣᴹ`, this representative formula is

`volume(X₀,P₀,X₁,P₁,X₂,P₂) = (1 / 8) ε L₀ L₁ L₂`.

The factor `1 / 8` comes from the two antisymmetric terms in each of the three
bivectors.  This component expansion documents the normalization; the present
API formalizes the representative side and its invariances directly, without
yet defining the full indexed tensor contraction.
-/

namespace LeanPlayground
namespace TwoTime

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

private def alternatingPair {n : ℕ}
    (f : V [⋀^Fin (n + 2)]→ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] V [⋀^Fin n]→ₗ[ℝ] ℝ :=
  AlternatingMap.curryLeftLinearMap.comp f.curryLeft

@[simp]
private theorem alternatingPair_apply {n : ℕ}
    (f : V [⋀^Fin (n + 2)]→ₗ[ℝ] ℝ) (x y : V) :
    alternatingPair f x y = (f.curryLeft x).curryLeft y :=
  rfl

@[simp]
private theorem alternatingPair_self {n : ℕ}
    (f : V [⋀^Fin (n + 2)]→ₗ[ℝ] ℝ) (x : V) :
    alternatingPair f x x = 0 :=
  AlternatingMap.curryLeft_same f x

private theorem alternatingPair_swap {n : ℕ}
    (f : V [⋀^Fin (n + 2)]→ₗ[ℝ] ℝ) (x y : V) :
    alternatingPair f y x = -alternatingPair f x y := by
  have h := AlternatingMap.curryLeft_same f (x + y)
  change alternatingPair f (x + y) (x + y) = 0 at h
  simp only [map_add, LinearMap.add_apply, alternatingPair_self,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left (by
    simpa [add_comm] using h)

private theorem curryLeft_pair_linearCombination
    {n : ℕ} (f : V [⋀^Fin (n + 2)]→ₗ[ℝ] ℝ)
    (a b c d : ℝ) (x y : V) :
    (f.curryLeft (a • x + b • y)).curryLeft (c • x + d • y) =
      (a * d - b * c) • (f.curryLeft x).curryLeft y := by
  change
    alternatingPair f (a • x + b • y) (c • x + d • y) =
      (a * d - b * c) • alternatingPair f x y
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    alternatingPair_self, smul_zero, add_zero, zero_add]
  rw [alternatingPair_swap]
  module

/-- The ordered six-frame underlying three decomposable orbital bivectors. -/
def orbitalSixFrame (z₀ z₁ z₂ : PhasePoint V) : Fin 6 → V :=
  ![z₀.position, z₀.momentum, z₁.position, z₁.momentum,
    z₂.position, z₂.momentum]

/-- The six-linear representative formula for the top-degree Levi-Civita
contraction of three decomposable orbital bivectors.

Each bivector argument is represented by its ordered pair `(X, P)`.  The
following theorems prove that an independent determinant-one change of either
vector pair leaves the result unchanged.  A general factorization through
three arbitrary elements of `Λ² V` is intentionally left to a later API.
-/
def orbitalLeviCivitaContraction
    (o : TwoTimeOrientation V 6) (z₀ z₁ z₂ : PhasePoint V) : ℝ :=
  o.volumeForm (orbitalSixFrame z₀ z₁ z₂)

/-- Acting on the first decomposable pair by `Sp2R` leaves the contraction fixed. -/
@[simp]
theorem orbitalLeviCivitaContraction_sp2_smul_first
    (o : TwoTimeOrientation V 6) (g : Sp2R)
    (z₀ z₁ z₂ : PhasePoint V) :
    orbitalLeviCivitaContraction o (g • z₀) z₁ z₂ =
      orbitalLeviCivitaContraction o z₀ z₁ z₂ := by
  rw [orbitalLeviCivitaContraction, orbitalLeviCivitaContraction,
    orbitalSixFrame, orbitalSixFrame, sp2_smul_position, sp2_smul_momentum]
  change
    ((o.volumeForm.curryLeft
      (g 0 0 • z₀.position + g 0 1 • z₀.momentum)).curryLeft
        (g 1 0 • z₀.position + g 1 1 • z₀.momentum))
          ![z₁.position, z₁.momentum, z₂.position, z₂.momentum] =
      ((o.volumeForm.curryLeft z₀.position).curryLeft z₀.momentum)
        ![z₁.position, z₁.momentum, z₂.position, z₂.momentum]
  rw [curryLeft_pair_linearCombination]
  have hdet := Matrix.SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two] at hdet
  rw [hdet, one_smul]

/-- Acting on the second decomposable pair by `Sp2R` leaves the contraction fixed. -/
@[simp]
theorem orbitalLeviCivitaContraction_sp2_smul_second
    (o : TwoTimeOrientation V 6) (g : Sp2R)
    (z₀ z₁ z₂ : PhasePoint V) :
    orbitalLeviCivitaContraction o z₀ (g • z₁) z₂ =
      orbitalLeviCivitaContraction o z₀ z₁ z₂ := by
  rw [orbitalLeviCivitaContraction, orbitalLeviCivitaContraction,
    orbitalSixFrame, orbitalSixFrame, sp2_smul_position, sp2_smul_momentum]
  change
    (((o.volumeForm.curryLeft z₀.position).curryLeft z₀.momentum).curryLeft
      (g 0 0 • z₁.position + g 0 1 • z₁.momentum)).curryLeft
        (g 1 0 • z₁.position + g 1 1 • z₁.momentum)
          ![z₂.position, z₂.momentum] =
      (((o.volumeForm.curryLeft z₀.position).curryLeft z₀.momentum).curryLeft
        z₁.position).curryLeft z₁.momentum ![z₂.position, z₂.momentum]
  rw [curryLeft_pair_linearCombination]
  have hdet := Matrix.SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two] at hdet
  rw [hdet, one_smul]

/-- Acting on the third decomposable pair by `Sp2R` leaves the contraction fixed. -/
@[simp]
theorem orbitalLeviCivitaContraction_sp2_smul_third
    (o : TwoTimeOrientation V 6) (g : Sp2R)
    (z₀ z₁ z₂ : PhasePoint V) :
    orbitalLeviCivitaContraction o z₀ z₁ (g • z₂) =
      orbitalLeviCivitaContraction o z₀ z₁ z₂ := by
  rw [orbitalLeviCivitaContraction, orbitalLeviCivitaContraction,
    orbitalSixFrame, orbitalSixFrame, sp2_smul_position, sp2_smul_momentum]
  change
    (((((o.volumeForm.curryLeft z₀.position).curryLeft z₀.momentum).curryLeft
      z₁.position).curryLeft z₁.momentum).curryLeft
        (g 0 0 • z₂.position + g 0 1 • z₂.momentum)).curryLeft
          (g 1 0 • z₂.position + g 1 1 • z₂.momentum) ![] =
      (((((o.volumeForm.curryLeft z₀.position).curryLeft z₀.momentum).curryLeft
        z₁.position).curryLeft z₁.momentum).curryLeft z₂.position).curryLeft
          z₂.momentum ![]
  rw [curryLeft_pair_linearCombination]
  have hdet := Matrix.SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two] at hdet
  rw [hdet, one_smul]

@[simp]
theorem orbitalLeviCivitaContraction_reverse_orientation
    (o : TwoTimeOrientation V 6) (z₀ z₁ z₂ : PhasePoint V) :
    orbitalLeviCivitaContraction o.reverse z₀ z₁ z₂ =
      -orbitalLeviCivitaContraction o z₀ z₁ z₂ :=
  rfl

/-- Repeating the first decomposable bivector forces the top contraction to
vanish. -/
theorem orbitalLeviCivitaContraction_self_first
    (o : TwoTimeOrientation V 6) (z w : PhasePoint V) :
    orbitalLeviCivitaContraction o z z w = 0 := by
  apply o.volumeForm.map_eq_zero_of_eq
      (orbitalSixFrame z z w) (i := (0 : Fin 6)) (j := (2 : Fin 6))
  · rfl
  · decide

/-- Repeating the second decomposable bivector forces the top contraction to
vanish. -/
theorem orbitalLeviCivitaContraction_self_second
    (o : TwoTimeOrientation V 6) (z w : PhasePoint V) :
    orbitalLeviCivitaContraction o w z z = 0 := by
  apply o.volumeForm.map_eq_zero_of_eq
      (orbitalSixFrame w z z) (i := (2 : Fin 6)) (j := (4 : Fin 6))
  · rfl
  · decide

/-- Two equal outer decomposable bivectors also force the contraction to
vanish. -/
theorem orbitalLeviCivitaContraction_self_outer
    (o : TwoTimeOrientation V 6) (z w : PhasePoint V) :
    orbitalLeviCivitaContraction o z w z = 0 := by
  apply o.volumeForm.map_eq_zero_of_eq
      (orbitalSixFrame z w z) (i := (0 : Fin 6)) (j := (4 : Fin 6))
  · rfl
  · decide

/-- A single decomposable classical orbital bivector has zero cubic
Levi-Civita pseudoscalar: `(X ∧ P)³ = 0`. -/
theorem single_decomposable_pseudoscalar_eq_zero
    (o : TwoTimeOrientation V 6) (z : PhasePoint V) :
    orbitalLeviCivitaContraction o z z z = 0 :=
  orbitalLeviCivitaContraction_self_first o z z

/-- Two representatives from the same `Sp2R` orbit give zero in the first
and second bivector slots. -/
theorem orbitalLeviCivitaContraction_eq_zero_of_gaugeEquivalent_first_second
    (o : TwoTimeOrientation V 6) {z w : PhasePoint V} (u : PhasePoint V)
    (hzw : GaugeEquivalent z w) :
    orbitalLeviCivitaContraction o z w u = 0 := by
  rcases hzw with ⟨g, rfl⟩
  rw [orbitalLeviCivitaContraction_sp2_smul_second]
  exact orbitalLeviCivitaContraction_self_first o z u

/-- Two representatives from the same `Sp2R` orbit give zero in the two
outer bivector slots. -/
theorem orbitalLeviCivitaContraction_eq_zero_of_gaugeEquivalent_first_third
    (o : TwoTimeOrientation V 6) {z w : PhasePoint V} (u : PhasePoint V)
    (hzw : GaugeEquivalent z w) :
    orbitalLeviCivitaContraction o z u w = 0 := by
  rcases hzw with ⟨g, rfl⟩
  rw [orbitalLeviCivitaContraction_sp2_smul_third]
  exact orbitalLeviCivitaContraction_self_outer o z u

/-- Two representatives from the same `Sp2R` orbit give zero in the second
and third bivector slots. -/
theorem orbitalLeviCivitaContraction_eq_zero_of_gaugeEquivalent_second_third
    (o : TwoTimeOrientation V 6) (u : PhasePoint V) {z w : PhasePoint V}
    (hzw : GaugeEquivalent z w) :
    orbitalLeviCivitaContraction o u z w = 0 := by
  rcases hzw with ⟨g, rfl⟩
  rw [orbitalLeviCivitaContraction_sp2_smul_third]
  exact orbitalLeviCivitaContraction_self_second o z u

namespace Signature24

/-- The canonical signature `(2, 4)` epsilon contraction. -/
noncomputable def leviCivitaContraction
    (z₀ z₁ z₂ : PhasePoint Vector) : ℝ :=
  orbitalLeviCivitaContraction orientation z₀ z₁ z₂

/-- First standard decomposable bivector, spanning coordinate directions
`0 ∧ 1`. -/
noncomputable def exampleBivector₀ : PhasePoint Vector :=
  ![standardFrame 0, standardFrame 1]

/-- Second standard decomposable bivector, spanning coordinate directions
`2 ∧ 3`. -/
noncomputable def exampleBivector₁ : PhasePoint Vector :=
  ![standardFrame 2, standardFrame 3]

/-- Third standard decomposable bivector, spanning coordinate directions
`4 ∧ 5`. -/
noncomputable def exampleBivector₂ : PhasePoint Vector :=
  ![standardFrame 4, standardFrame 5]

/-- First constrained null pair used by the algebraic nonzero example. -/
noncomputable def constrainedBivector₀ : PhasePoint Vector :=
  ![standardFrame 0 + standardFrame 2,
    standardFrame 1 + standardFrame 3]

/-- Second constrained null pair used by the algebraic nonzero example. -/
noncomputable def constrainedBivector₁ : PhasePoint Vector :=
  ![standardFrame 0 - standardFrame 2,
    standardFrame 1 + standardFrame 4]

/-- Third constrained null pair used by the algebraic nonzero example. -/
noncomputable def constrainedBivector₂ : PhasePoint Vector :=
  ![standardFrame 0 + standardFrame 5,
    standardFrame 1 - standardFrame 3]

@[simp]
theorem constrainedBivector₀_constraints :
    SatisfiesSp2Constraints (Concrete.metric 4) constrainedBivector₀ := by
  norm_num [SatisfiesSp2Constraints, constrainedBivector₀,
    PhasePoint.position, PhasePoint.momentum,
    LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right]
  all_goals simp [Fin.ext_iff]

@[simp]
theorem constrainedBivector₁_constraints :
    SatisfiesSp2Constraints (Concrete.metric 4) constrainedBivector₁ := by
  norm_num [SatisfiesSp2Constraints, constrainedBivector₁,
    PhasePoint.position, PhasePoint.momentum, sub_eq_add_neg,
    LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right]
  all_goals simp [Fin.ext_iff]

@[simp]
theorem constrainedBivector₂_constraints :
    SatisfiesSp2Constraints (Concrete.metric 4) constrainedBivector₂ := by
  norm_num [SatisfiesSp2Constraints, constrainedBivector₂,
    PhasePoint.position, PhasePoint.momentum, sub_eq_add_neg,
    LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right]
  all_goals simp [Fin.ext_iff]

private def constrainedFrameMatrix : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, 0, 1, 0, 1, 0;
     0, 1, 0, 1, 0, 1;
     1, 0, -1, 0, 0, 0;
     0, 1, 0, 0, 0, -1;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 0]

private theorem constrainedFrameMatrix_det :
    constrainedFrameMatrix.det = 4 := by
  set_option maxRecDepth 10000 in
    decide

private theorem constrained_orbitalSixFrame_toMatrix :
    coordinateBasis.toMatrix
      (orbitalSixFrame constrainedBivector₀ constrainedBivector₁
        constrainedBivector₂) =
      constrainedFrameMatrix.map (fun x : ℤ ↦ (x : ℝ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Module.Basis.toMatrix_apply, orbitalSixFrame,
      constrainedBivector₀, constrainedBivector₁, constrainedBivector₂,
      PhasePoint.position, PhasePoint.momentum, standardFrame,
      constrainedFrameMatrix]

/-- Three constrained null orbital bivectors can have a nonzero six-dimensional
Levi-Civita contraction. -/
theorem constrained_three_bivector_contraction :
    leviCivitaContraction constrainedBivector₀ constrainedBivector₁
      constrainedBivector₂ = 4 := by
  rw [leviCivitaContraction, orbitalLeviCivitaContraction,
    orientation_volumeForm, volumeForm, Module.Basis.det_apply,
    constrained_orbitalSixFrame_toMatrix]
  rw [← Int.cast_det, constrainedFrameMatrix_det]
  norm_num

theorem constrained_three_bivector_contraction_ne_zero :
    leviCivitaContraction constrainedBivector₀ constrainedBivector₁
      constrainedBivector₂ ≠ 0 := by
  rw [constrained_three_bivector_contraction]
  norm_num

/-- The constrained nonzero example belongs to three distinct gauge orbits. -/
theorem constrained_bivectors_pairwise_gaugeInequivalent :
    ¬ GaugeEquivalent constrainedBivector₀ constrainedBivector₁ ∧
      ¬ GaugeEquivalent constrainedBivector₀ constrainedBivector₂ ∧
      ¬ GaugeEquivalent constrainedBivector₁ constrainedBivector₂ := by
  have hnonzero := constrained_three_bivector_contraction_ne_zero
  constructor
  · intro h
    exact hnonzero
      (orbitalLeviCivitaContraction_eq_zero_of_gaugeEquivalent_first_second
        orientation constrainedBivector₂ h)
  constructor
  · intro h
    exact hnonzero
      (orbitalLeviCivitaContraction_eq_zero_of_gaugeEquivalent_first_third
        orientation constrainedBivector₁ h)
  · intro h
    exact hnonzero
      (orbitalLeviCivitaContraction_eq_zero_of_gaugeEquivalent_second_third
        orientation constrainedBivector₀ h)

theorem example_orbitalSixFrame :
    orbitalSixFrame exampleBivector₀ exampleBivector₁ exampleBivector₂ =
      standardFrame := by
  funext i
  fin_cases i <;>
    rfl

/-- Three different coordinate orbital bivectors have nonzero epsilon
contraction.  The chosen normalization gives exactly `+1`. -/
theorem three_bivector_example_contraction :
    leviCivitaContraction exampleBivector₀ exampleBivector₁ exampleBivector₂ = 1 := by
  rw [leviCivitaContraction, orbitalLeviCivitaContraction,
    example_orbitalSixFrame]
  exact volumeForm_standardFrame

theorem three_bivector_example_contraction_ne_zero :
    leviCivitaContraction exampleBivector₀ exampleBivector₁ exampleBivector₂ ≠ 0 := by
  rw [three_bivector_example_contraction]
  exact one_ne_zero

/-- The nonzero example necessarily uses three distinct `Sp2R` gauge orbits. -/
theorem example_bivectors_pairwise_gaugeInequivalent :
    ¬ GaugeEquivalent exampleBivector₀ exampleBivector₁ ∧
      ¬ GaugeEquivalent exampleBivector₀ exampleBivector₂ ∧
      ¬ GaugeEquivalent exampleBivector₁ exampleBivector₂ := by
  have hnonzero := three_bivector_example_contraction_ne_zero
  constructor
  · intro h
    exact hnonzero
      (orbitalLeviCivitaContraction_eq_zero_of_gaugeEquivalent_first_second
        orientation exampleBivector₂ h)
  constructor
  · intro h
    exact hnonzero
      (orbitalLeviCivitaContraction_eq_zero_of_gaugeEquivalent_first_third
        orientation exampleBivector₁ h)
  · intro h
    exact hnonzero
      (orbitalLeviCivitaContraction_eq_zero_of_gaugeEquivalent_second_third
        orientation exampleBivector₀ h)

end Signature24

end TwoTime
end LeanPlayground

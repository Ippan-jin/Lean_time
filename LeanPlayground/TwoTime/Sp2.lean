/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The `Sp(2, ℝ)` action

In the two-dimensional convention used in two-time physics,
`Sp(2, ℝ) ≃ SL(2, ℝ)`.  We use Mathlib's special linear group as the public
implementation and prove directly that it preserves the standard alternating
form.
-/

namespace LeanPlayground
namespace TwoTime

open Matrix MatrixGroups

universe u

/-- Bars' `Sp(2, ℝ)`, implemented through its two-dimensional realization `SL(2, ℝ)`. -/
abbrev Sp2R :=
  Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Standard alternating matrix on the position-momentum doublet. -/
def epsilon : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

theorem sp2_preserves_epsilon_left (g : Sp2R) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) * epsilon * (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      epsilon := by
  induction g using Matrix.SpecialLinearGroup.fin_two_induction with
  | h a b c d hdet =>
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [epsilon, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf at hdet ⊢ <;>
        linarith

theorem sp2_preserves_epsilon_right (g : Sp2R) :
    (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * epsilon * (g : Matrix (Fin 2) (Fin 2) ℝ) =
      epsilon := by
  induction g using Matrix.SpecialLinearGroup.fin_two_induction with
  | h a b c d hdet =>
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [epsilon, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf at hdet ⊢ <;>
        linarith

section Action

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- Matrix action of `Sp2R` on the position-momentum doublet. -/
def sp2Act (g : Sp2R) (z : PhasePoint V) : PhasePoint V :=
  fun i ↦ ∑ j : Fin 2, g i j • z j

instance : SMul Sp2R (PhasePoint V) :=
  ⟨sp2Act⟩

theorem sp2_smul_apply (g : Sp2R) (z : PhasePoint V) (i : Fin 2) :
    (g • z) i = ∑ j : Fin 2, g i j • z j :=
  rfl

instance : MulAction Sp2R (PhasePoint V) where
  one_smul z := by
    funext i
    fin_cases i <;> simp [sp2_smul_apply, Fin.sum_univ_two]
  mul_smul g h z := by
    funext i
    simp only [sp2_smul_apply, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Finset.sum_smul, Finset.smul_sum, mul_smul]
    rw [Finset.sum_comm]

@[simp]
theorem sp2_smul_position (g : Sp2R) (z : PhasePoint V) :
    (g • z).position = g 0 0 • z.position + g 0 1 • z.momentum := by
  simp [PhasePoint.position, PhasePoint.momentum, sp2_smul_apply, Fin.sum_univ_two]

@[simp]
theorem sp2_smul_momentum (g : Sp2R) (z : PhasePoint V) :
    (g • z).momentum = g 1 0 • z.position + g 1 1 • z.momentum := by
  simp [PhasePoint.position, PhasePoint.momentum, sp2_smul_apply, Fin.sum_univ_two]

theorem gram_sp2_smul (η : TwoTimeMetric V) (g : Sp2R) (z : PhasePoint V) :
    gram η (g • z) =
      (g : Matrix (Fin 2) (Fin 2) ℝ) * gram η z *
        (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
  induction g using Matrix.SpecialLinearGroup.fin_two_induction with
  | h a b c d hdet =>
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gram, sp2_smul_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, LinearMap.BilinForm.add_right] <;> ring

theorem quarticInvariant_sp2_smul
    (η : TwoTimeMetric V) (g : Sp2R) (z : PhasePoint V) :
    quarticInvariant η (g • z) = quarticInvariant η z := by
  rw [quarticInvariant_eq_det_gram, gram_sp2_smul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one,
    ← quarticInvariant_eq_det_gram]

theorem satisfiesSp2Constraints_sp2_smul
    (η : TwoTimeMetric V) (g : Sp2R) (z : PhasePoint V) :
    SatisfiesSp2Constraints η (g • z) ↔ SatisfiesSp2Constraints η z := by
  constructor
  · intro h
    have h' : SatisfiesSp2Constraints η (g⁻¹ • (g • z)) :=
      (satisfiesSp2Constraints_iff_gram_eq_zero η _).2 <| by
        rw [gram_sp2_smul, (satisfiesSp2Constraints_iff_gram_eq_zero η _).1 h]
        simp
    simpa using h'
  · intro h
    apply (satisfiesSp2Constraints_iff_gram_eq_zero η _).2
    rw [gram_sp2_smul, (satisfiesSp2Constraints_iff_gram_eq_zero η _).1 h]
    simp

theorem symplecticForm_sp2_smul
    (η : TwoTimeMetric V) (g : Sp2R) (z w : PhasePoint V) :
    symplecticForm η (g • z) (g • w) = symplecticForm η z w := by
  induction g using Matrix.SpecialLinearGroup.fin_two_induction with
  | h a b c d hdet =>
      simp only [symplecticForm, sp2_smul_position, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
        Matrix.cons_val_one, map_add, map_smul, sp2_smul_momentum,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [η.symmetric.eq z.momentum w.position, η.symmetric.eq z.position w.momentum]
      linear_combination
        ((η.form w.momentum z.position) - (η.form w.position z.momentum)) * hdet

end Action

end TwoTime
end LeanPlayground

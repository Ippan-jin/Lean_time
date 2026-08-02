/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Data.Matrix.Reflection
import Mathlib.Algebra.Star.Unitary
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic

/-!
# Time-reversal-invariant nonreciprocal optical tensors

This file formalizes the real nonsymmetric two-by-two tensor used in
time-reversal-invariant nonreciprocal photonics.  The paper's `M* = M`
condition is represented by entrywise complex conjugation, not by the matrix
star operation (which is conjugate transpose in Mathlib).
-/

namespace LeanPlayground
namespace ConeGauge
namespace Photonic

noncomputable section

open scoped ComplexConjugate Matrix
open Matrix Module.End Polynomial

/-- Complex two-by-two optical tensors. -/
abbrev OpticalTensor2 := Matrix (Fin 2) (Fin 2) ℂ

/-- The real tensor `[[r, a], [b, r]]`, embedded in complex matrices. -/
def nonreciprocalTensor (r a b : ℝ) : OpticalTensor2 :=
  !![(r : ℂ), (a : ℂ); (b : ℂ), (r : ℂ)]

/--
Time reversal for the photonic tensor: entrywise complex conjugation.

This is deliberately not `star M = M`, because Mathlib's star on square
matrices is conjugate transpose.
-/
def IsTimeReversalInvariant (M : OpticalTensor2) : Prop :=
  M.map star = M

/-- Reciprocity of the optical tensor is ordinary matrix symmetry. -/
def IsReciprocal (M : OpticalTensor2) : Prop :=
  M.transpose = M

theorem nonreciprocalTensor_timeReversalInvariant (r a b : ℝ) :
    IsTimeReversalInvariant (nonreciprocalTensor r a b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nonreciprocalTensor]

theorem nonreciprocalTensor_reciprocal_iff (r a b : ℝ) :
    IsReciprocal (nonreciprocalTensor r a b) ↔ a = b := by
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simpa [IsReciprocal, nonreciprocalTensor] using h01.symm
  · intro h
    subst b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [nonreciprocalTensor]

theorem nonreciprocalTensor_isHermitian_iff (r a b : ℝ) :
    (nonreciprocalTensor r a b).IsHermitian ↔ a = b := by
  constructor
  · intro h
    have h01 := h.apply 0 1
    simpa [nonreciprocalTensor] using h01.symm
  · intro h
    subst b
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [nonreciprocalTensor]

theorem nonreciprocalTensor_not_isHermitian {r a b : ℝ} (h : a ≠ b) :
    ¬ (nonreciprocalTensor r a b).IsHermitian :=
  fun hHermitian ↦ h ((nonreciprocalTensor_isHermitian_iff r a b).mp hHermitian)

/-- The complex-linear endomorphism represented by an optical tensor. -/
def tensorEnd (M : OpticalTensor2) : Module.End ℂ (Fin 2 → ℂ) :=
  Matrix.toLin' M

/-- Positive square-root scale appearing when `a*b < 0`. -/
def conjugatePairScale (a b : ℝ) : ℝ :=
  Real.sqrt (-(a * b))

/-- The upper-half-plane spectral value. -/
def eigenvaluePlus (r a b : ℝ) : ℂ :=
  (r : ℂ) + Complex.I * (conjugatePairScale a b : ℂ)

/-- The lower-half-plane spectral value. -/
def eigenvalueMinus (r a b : ℝ) : ℂ :=
  (r : ℂ) - Complex.I * (conjugatePairScale a b : ℂ)

/-- An explicit eigenvector for `eigenvaluePlus`. -/
def eigenvectorPlus (a b : ℝ) : Fin 2 → ℂ :=
  ![(a : ℂ), Complex.I * (conjugatePairScale a b : ℂ)]

/-- An explicit eigenvector for `eigenvalueMinus`. -/
def eigenvectorMinus (a b : ℝ) : Fin 2 → ℂ :=
  ![(a : ℂ), -Complex.I * (conjugatePairScale a b : ℂ)]

theorem conjugatePairScale_pos {a b : ℝ} (h : a * b < 0) :
    0 < conjugatePairScale a b :=
  Real.sqrt_pos.2 (neg_pos.2 h)

theorem conjugatePairScale_sq {a b : ℝ} (h : a * b < 0) :
    conjugatePairScale a b ^ 2 = -(a * b) :=
  Real.sq_sqrt (le_of_lt (neg_pos.2 h))

@[simp]
theorem eigenvaluePlus_im (r a b : ℝ) :
    (eigenvaluePlus r a b).im = conjugatePairScale a b := by
  simp [eigenvaluePlus]

@[simp]
theorem eigenvalueMinus_im (r a b : ℝ) :
    (eigenvalueMinus r a b).im = -conjugatePairScale a b := by
  simp [eigenvalueMinus]

theorem eigenvaluePlus_im_pos {r a b : ℝ} (h : a * b < 0) :
    0 < (eigenvaluePlus r a b).im := by
  simpa using conjugatePairScale_pos h

theorem eigenvalueMinus_im_neg {r a b : ℝ} (h : a * b < 0) :
    (eigenvalueMinus r a b).im < 0 := by
  simpa using neg_neg_of_pos (conjugatePairScale_pos h)

theorem eigenvaluePlus_ne_eigenvalueMinus {r a b : ℝ} (h : a * b < 0) :
    eigenvaluePlus r a b ≠ eigenvalueMinus r a b := by
  intro heq
  have him := congrArg Complex.im heq
  simp only [eigenvaluePlus_im, eigenvalueMinus_im] at him
  linarith [conjugatePairScale_pos h]

theorem eigenvalueMinus_eq_conj_eigenvaluePlus (r a b : ℝ) :
    eigenvalueMinus r a b = star (eigenvaluePlus r a b) := by
  simp [eigenvaluePlus, eigenvalueMinus, sub_eq_add_neg]

private theorem leftCoupling_ne_zero {a b : ℝ} (h : a * b < 0) : a ≠ 0 := by
  intro ha
  simp [ha] at h

private theorem eigenvectorPlus_ne_zero {a b : ℝ} (h : a * b < 0) :
    eigenvectorPlus a b ≠ 0 := by
  intro hv
  have h0 := congrFun hv 0
  exact leftCoupling_ne_zero h (Complex.ofReal_injective (by simpa [eigenvectorPlus] using h0))

private theorem eigenvectorMinus_ne_zero {a b : ℝ} (h : a * b < 0) :
    eigenvectorMinus a b ≠ 0 := by
  intro hv
  have h0 := congrFun hv 0
  exact leftCoupling_ne_zero h (Complex.ofReal_injective (by simpa [eigenvectorMinus] using h0))

set_option linter.flexible false in
theorem nonreciprocalTensor_hasEigenvalue_plus {r a b : ℝ} (h : a * b < 0) :
    (tensorEnd (nonreciprocalTensor r a b)).HasEigenvalue
      (eigenvaluePlus r a b) := by
  apply Module.End.hasEigenvalue_of_hasEigenvector
  rw [Module.End.hasEigenvector_iff]
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, eigenvectorPlus_ne_zero h⟩
  rw [tensorEnd, Matrix.toLin'_apply]
  funext i
  fin_cases i <;>
    simp [nonreciprocalTensor, eigenvectorPlus, eigenvaluePlus]
  · ring
  · have hs : (conjugatePairScale a b : ℂ) ^ 2 = (-(a * b) : ℝ) := by
      exact_mod_cast conjugatePairScale_sq h
    have hab :
        (a : ℂ) * (b : ℂ) = -(conjugatePairScale a b : ℂ) ^ 2 := by
      rw [hs]
      push_cast
      ring
    rw [hab]
    ring_nf
    simp [Complex.I_sq]
    ring

set_option linter.flexible false in
theorem nonreciprocalTensor_hasEigenvalue_minus {r a b : ℝ} (h : a * b < 0) :
    (tensorEnd (nonreciprocalTensor r a b)).HasEigenvalue
      (eigenvalueMinus r a b) := by
  apply Module.End.hasEigenvalue_of_hasEigenvector
  rw [Module.End.hasEigenvector_iff]
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, eigenvectorMinus_ne_zero h⟩
  rw [tensorEnd, Matrix.toLin'_apply]
  funext i
  fin_cases i <;>
    simp [nonreciprocalTensor, eigenvectorMinus, eigenvalueMinus]
  · ring
  · have hs : (conjugatePairScale a b : ℂ) ^ 2 = (-(a * b) : ℝ) := by
      exact_mod_cast conjugatePairScale_sq h
    have hab :
        (a : ℂ) * (b : ℂ) = -(conjugatePairScale a b : ℂ) ^ 2 := by
      rw [hs]
      push_cast
      ring
    rw [hab]
    ring_nf
    simp [Complex.I_sq]
    ring

/--
Under `a*b < 0`, the two displayed conjugate values are exactly all
eigenvalues of the tensor.
-/
theorem nonreciprocalTensor_hasEigenvalue_iff {r a b : ℝ} (h : a * b < 0)
    (μ : ℂ) :
    (tensorEnd (nonreciprocalTensor r a b)).HasEigenvalue μ ↔
      μ = eigenvaluePlus r a b ∨ μ = eigenvalueMinus r a b := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, tensorEnd, Matrix.charpoly_toLin',
    Matrix.charpoly_fin_two]
  change Polynomial.eval μ
      (X ^ 2 - C (nonreciprocalTensor r a b).trace * X +
        C (nonreciprocalTensor r a b).det) = 0 ↔ _
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  simp only [nonreciprocalTensor, Matrix.trace_fin_two, Matrix.det_fin_two]
  change
    μ ^ 2 - ((r : ℂ) + (r : ℂ)) * μ +
        ((r : ℂ) * (r : ℂ) - (a : ℂ) * (b : ℂ)) = 0 ↔
      μ = eigenvaluePlus r a b ∨ μ = eigenvalueMinus r a b
  have hs : (conjugatePairScale a b : ℂ) ^ 2 = (-(a * b) : ℝ) := by
    exact_mod_cast conjugatePairScale_sq h
  have hab :
      (a : ℂ) * (b : ℂ) = -(conjugatePairScale a b : ℂ) ^ 2 := by
    rw [hs]
    push_cast
    ring
  have hfactor :
      (μ - eigenvaluePlus r a b) * (μ - eigenvalueMinus r a b) =
        μ ^ 2 - ((r : ℂ) + (r : ℂ)) * μ +
          ((r : ℂ) * (r : ℂ) - (a : ℂ) * (b : ℂ)) := by
    rw [hab]
    simp only [eigenvaluePlus, eigenvalueMinus]
    ring_nf
    simp [Complex.I_sq]
  rw [← hfactor]
  constructor
  · intro hμ
    rcases mul_eq_zero.mp hμ with hp | hm
    · exact Or.inl (sub_eq_zero.mp hp)
    · exact Or.inr (sub_eq_zero.mp hm)
  · rintro (rfl | rfl) <;> simp

/-- Circular-polarization change-of-basis matrix. -/
def circularBasis : OpticalTensor2 :=
  (1 / (Real.sqrt 2 : ℂ)) •
    !![(1 : ℂ), (1 : ℂ); Complex.I, -Complex.I]

theorem circularBasis_unitary :
    circularBasisᴴ * circularBasis = (1 : OpticalTensor2) := by
  have hsqrt : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrtC : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast hsqrt
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circularBasis, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals
    field_simp
    rw [hsqrtC]
    norm_num [Complex.I_sq]

theorem circularBasis_mul_conjTranspose :
    circularBasis * circularBasisᴴ = (1 : OpticalTensor2) := by
  have hsqrt : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrtC : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast hsqrt
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circularBasis, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals
    field_simp
    rw [hsqrtC]
    norm_num [Complex.I_sq]

/-- The circular change-of-basis matrix is unitary in the algebraic sense. -/
theorem circularBasis_mem_unitary :
    circularBasis ∈ unitary OpticalTensor2 := by
  rw [Unitary.mem_iff]
  constructor
  · simpa [Matrix.star_eq_conjTranspose] using circularBasis_unitary
  · simpa [Matrix.star_eq_conjTranspose] using circularBasis_mul_conjTranspose

/--
For the antisymmetric case `b = -a`, the circular basis diagonalizes the
tensor with diagonal entries `r + i*a` and `r - i*a`.
-/
theorem circularBasis_diagonalizes (r a : ℝ) :
    circularBasisᴴ * nonreciprocalTensor r a (-a) * circularBasis =
      !![(r : ℂ) + Complex.I * (a : ℂ), 0;
         0, (r : ℂ) - Complex.I * (a : ℂ)] := by
  have hsqrt : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrtC : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast hsqrt
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circularBasis, nonreciprocalTensor, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals
    field_simp
    rw [hsqrtC]
    ring_nf
    simp [Complex.I_sq] <;> ring

theorem nonreciprocalTensor_isotropic (r : ℝ) :
    nonreciprocalTensor r 0 0 = (r : ℂ) • (1 : OpticalTensor2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nonreciprocalTensor]

theorem reciprocalControl_reciprocal (r a : ℝ) :
    IsReciprocal (nonreciprocalTensor r a a) :=
  (nonreciprocalTensor_reciprocal_iff r a a).2 rfl

theorem reciprocalControl_isHermitian (r a : ℝ) :
    (nonreciprocalTensor r a a).IsHermitian :=
  (nonreciprocalTensor_isHermitian_iff r a a).2 rfl

def reciprocalEigenvaluePlus (r a : ℝ) : ℂ :=
  (r + a : ℝ)

def reciprocalEigenvalueMinus (r a : ℝ) : ℂ :=
  (r - a : ℝ)

theorem reciprocalControl_hasEigenvalue_plus (r a : ℝ) :
    (tensorEnd (nonreciprocalTensor r a a)).HasEigenvalue
      (reciprocalEigenvaluePlus r a) := by
  apply Module.End.hasEigenvalue_of_hasEigenvector
    (x := ![(1 : ℂ), (1 : ℂ)])
  rw [Module.End.hasEigenvector_iff]
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · rw [tensorEnd, Matrix.toLin'_apply]
    funext i
    fin_cases i
    · simp [nonreciprocalTensor, reciprocalEigenvaluePlus]
    · simp [nonreciprocalTensor, reciprocalEigenvaluePlus]
      ring
  · intro h
    have h0 := congrFun h 0
    norm_num at h0

theorem reciprocalControl_hasEigenvalue_minus (r a : ℝ) :
    (tensorEnd (nonreciprocalTensor r a a)).HasEigenvalue
      (reciprocalEigenvalueMinus r a) := by
  apply Module.End.hasEigenvalue_of_hasEigenvector
    (x := ![(1 : ℂ), (-1 : ℂ)])
  rw [Module.End.hasEigenvector_iff]
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · rw [tensorEnd, Matrix.toLin'_apply]
    funext i
    fin_cases i <;>
      simp [nonreciprocalTensor, reciprocalEigenvalueMinus] <;> try ring
  · intro h
    have h0 := congrFun h 0
    norm_num at h0

end

end Photonic
end ConeGauge
end LeanPlayground

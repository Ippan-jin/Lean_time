/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.Hamiltonian
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The concrete `(2, d)` extended metric

The two `Fin 2` coordinates have negative sign and the `Fin d` coordinates
have positive sign.
-/

namespace LeanPlayground
namespace TwoTime
namespace Concrete

open Matrix
open LinearMap (BilinForm)

/-- Coordinate indices for two time directions and `d` positive directions. -/
abbrev ExtendedIndex (d : ℕ) :=
  Fin 2 ⊕ Fin d

/-- Coordinate vectors of the extended spacetime. -/
abbrev ExtendedVector (d : ℕ) :=
  ExtendedIndex d → ℝ

/-- Diagonal sign of the `(2, d)` metric. -/
def signatureWeight {d : ℕ} : ExtendedIndex d → ℝ
  | .inl _ => -1
  | .inr _ => 1

/-- Diagonal matrix of the `(2, d)` metric. -/
def metricMatrix (d : ℕ) : Matrix (ExtendedIndex d) (ExtendedIndex d) ℝ :=
  Matrix.diagonal signatureWeight

/-- Bilinear form with two negative and `d` positive coordinate directions. -/
noncomputable def extendedForm (d : ℕ) : BilinForm ℝ (ExtendedVector d) :=
  Matrix.toBilin' (metricMatrix d)

theorem extendedForm_apply {d : ℕ} (x y : ExtendedVector d) :
    extendedForm d x y = ∑ i, signatureWeight i * x i * y i := by
  simp [extendedForm, metricMatrix, Matrix.toBilin'_apply, Matrix.diagonal]
  ring_nf
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem extendedForm_self {d : ℕ} (x : ExtendedVector d) :
    extendedForm d x x =
      -(∑ a : Fin 2, x (.inl a) ^ 2) +
        ∑ μ : Fin d, x (.inr μ) ^ 2 := by
  rw [extendedForm_apply, Fintype.sum_sum_type]
  simp only [signatureWeight]
  simp_rw [neg_one_mul, one_mul, neg_mul, pow_two]
  rw [Finset.sum_neg_distrib]

theorem extendedForm_symmetric (d : ℕ) :
    (extendedForm d).IsSymm := by
  refine ⟨?_⟩
  intro x y
  rw [extendedForm_apply, extendedForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem signatureWeight_ne_zero {d : ℕ} (i : ExtendedIndex d) :
    signatureWeight i ≠ 0 := by
  cases i <;> norm_num [signatureWeight]

theorem extendedForm_nondegenerate (d : ℕ) :
    (extendedForm d).Nondegenerate := by
  constructor
  · intro x hx
    funext i
    have hi := hx (Pi.single i 1)
    rw [extendedForm_apply] at hi
    have hi' : signatureWeight i * x i = 0 := by
      simpa [Pi.single_apply] using hi
    exact (mul_eq_zero.mp hi').resolve_left (signatureWeight_ne_zero i)
  · intro y hy
    funext i
    have hi := hy (Pi.single i 1)
    rw [extendedForm_apply] at hi
    have hi' : signatureWeight i * y i = 0 := by
      simpa [Pi.single_apply] using hi
    exact (mul_eq_zero.mp hi').resolve_left (signatureWeight_ne_zero i)

/-- Bundled concrete metric of signature `(2, d)`. -/
noncomputable def metric (d : ℕ) : TwoTimeMetric (ExtendedVector d) where
  form := extendedForm d
  symmetric := extendedForm_symmetric d
  nondegenerate := extendedForm_nondegenerate d

/-- Coordinate angular momentum, the decomposable bivector `X ∧ P`. -/
def angularMomentum {d : ℕ} (z : PhasePoint (ExtendedVector d))
    (i j : ExtendedIndex d) : ℝ :=
  z.position i * z.momentum j - z.position j * z.momentum i

theorem angularMomentum_sp2_smul {d : ℕ}
    (g : Sp2R) (z : PhasePoint (ExtendedVector d)) (i j : ExtendedIndex d) :
    angularMomentum (g • z) i j = angularMomentum z i j := by
  induction g using Matrix.SpecialLinearGroup.fin_two_induction with
  | h a b c e hdet =>
      simp [angularMomentum, sp2_smul_position, sp2_smul_momentum]
      linear_combination
        (z.position i * z.momentum j - z.position j * z.momentum i) * hdet

namespace Example22

/-- A null vector supported on the first time-space pair. -/
def exampleX : ExtendedVector 2 :=
  fun
    | .inl i => if i = 0 then 1 else 0
    | .inr i => if i = 0 then 1 else 0

/-- An independent null vector supported on the second time-space pair. -/
def exampleP : ExtendedVector 2 :=
  fun
    | .inl i => if i = 1 then 1 else 0
    | .inr i => if i = 1 then 1 else 0

/-- A nontrivial constrained phase point in signature `(2, 2)`. -/
def examplePhase : PhasePoint (ExtendedVector 2) :=
  ![exampleX, exampleP]

theorem examplePhase_constraints :
    SatisfiesSp2Constraints (metric 2) examplePhase := by
  norm_num [SatisfiesSp2Constraints, metric, extendedForm_apply,
    PhasePoint.position, PhasePoint.momentum, examplePhase, exampleX, exampleP,
    signatureWeight, Fin.sum_univ_two, Fintype.sum_sum_type]

theorem examplePhase_nonzero_angularMomentum :
    angularMomentum examplePhase (.inl 0) (.inl 1) = 1 := by
  norm_num [angularMomentum, PhasePoint.position, PhasePoint.momentum,
    examplePhase, exampleX, exampleP]

theorem examplePhase_quartic_eq_zero :
    quarticInvariant (metric 2) examplePhase = 0 :=
  constraints_imply_quartic_eq_zero examplePhase_constraints

end Example22

end Concrete
end TwoTime
end LeanPlayground

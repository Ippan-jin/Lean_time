/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Photonic.GaugeSimilarity
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Tactic

/-!
# Four-dimensional Hatano--Nelson model

This module realizes the two-site Hatano--Nelson hopping operator on the
bipartite basis `Fin 2 × Fin 2`.  The product index is kept visible so that
later modules can define a genuine partial trace instead of treating a
four-dimensional matrix as an unstructured `Fin 4` matrix.

Only the single-excitation states `|01⟩` and `|10⟩` are coupled:

`H(g) = J (exp(g) |01⟩⟨10| + exp(-g) |10⟩⟨01|)`.

For every finite real `g`, the diagonal matrix `gaugeMatrix4 g` is invertible
with inverse `gaugeMatrix4 (-g)`, and `H(g)` is similar to `H(0)`.
-/

namespace LeanPlayground
namespace ConeGauge
namespace Photonic
namespace HatanoNelson4

noncomputable section

open Matrix
open NormedSpace

/-- One qubit/site index. -/
abbrev Qubit := Fin 2

/-- Product basis for the two-site Hilbert space. -/
abbrev BasisAB := Qubit × Qubit

/-- A two-site state vector. -/
abbrev KetAB := BasisAB → ℂ

/-- A two-site linear functional, stored independently of a ket. -/
abbrev BraAB := BasisAB → ℂ

/-- A four-dimensional operator with the tensor-product index exposed. -/
abbrev OperatorAB := Matrix BasisAB BasisAB ℂ

/-- A reduced two-dimensional operator on subsystem `A`. -/
abbrev OperatorA := Matrix Qubit Qubit ℂ

/-- Basis label `|00⟩`. -/
def basis00 : BasisAB := (0, 0)

/-- Basis label `|01⟩`. -/
def basis01 : BasisAB := (0, 1)

/-- Basis label `|10⟩`. -/
def basis10 : BasisAB := (1, 0)

/-- Basis label `|11⟩`. -/
def basis11 : BasisAB := (1, 1)

/--
Multiplying a matrix unit on the left and right by diagonal matrices only
rescales its nonzero entry.
-/
theorem diagonal_mul_single_mul_diagonal
    {n : Type*} [Fintype n] [DecidableEq n]
    (d e : n → ℂ) (i j : n) (z : ℂ) :
    Matrix.diagonal d * Matrix.single i j z * Matrix.diagonal e =
      Matrix.single i j (d i * z * e j) := by
  ext a b
  by_cases h : i = a ∧ j = b
  · rcases h with ⟨rfl, rfl⟩
    simp [Matrix.mul_diagonal]
  · simp [Matrix.diagonal_mul, Matrix.mul_diagonal, h]

/-- Diagonal imaginary-gauge weight on the product basis. -/
def gaugeWeight (g : ℝ) (i : BasisAB) : ℂ :=
  if i = basis01 then Complex.exp ((g : ℂ) / 2)
  else if i = basis10 then Complex.exp (-(g : ℂ) / 2)
  else 1

/-- Four-dimensional diagonal imaginary-gauge matrix. -/
def gaugeMatrix4 (g : ℝ) : OperatorAB :=
  Matrix.diagonal (gaugeWeight g)

/-- Two-site Hatano--Nelson hopping operator. -/
def hamiltonian (J g : ℝ) : OperatorAB :=
  Matrix.single basis01 basis10 ((J : ℂ) * Complex.exp (g : ℂ)) +
  Matrix.single basis10 basis01 ((J : ℂ) * Complex.exp (-(g : ℂ)))

@[simp]
theorem gaugeWeight_mul_neg (g : ℝ) (i : BasisAB) :
    gaugeWeight g i * gaugeWeight (-g) i = 1 := by
  rcases i with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [gaugeWeight, basis01, basis10, ← Complex.exp_add] <;>
    ring_nf <;> simp

@[simp]
theorem gaugeMatrix4_mul_neg (g : ℝ) :
    gaugeMatrix4 g * gaugeMatrix4 (-g) = (1 : OperatorAB) := by
  rw [gaugeMatrix4, gaugeMatrix4, Matrix.diagonal_mul_diagonal]
  ext i j
  simp

@[simp]
theorem gaugeMatrix4_neg_mul (g : ℝ) :
    gaugeMatrix4 (-g) * gaugeMatrix4 g = (1 : OperatorAB) := by
  simpa using gaugeMatrix4_mul_neg (-g)

/-- The four-dimensional Hatano--Nelson operator is a pure similarity. -/
theorem hamiltonian_eq_similarity (J g : ℝ) :
    hamiltonian J g =
      gaugeMatrix4 g * hamiltonian J 0 * gaugeMatrix4 (-g) := by
  have hpositive :
      Complex.exp ((g : ℂ) / 2) * Complex.exp ((g : ℂ) / 2) =
        Complex.exp (g : ℂ) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hnegative :
      Complex.exp (-(g : ℂ) / 2) * Complex.exp (-(g : ℂ) / 2) =
        Complex.exp (-(g : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hamiltonian, hamiltonian, gaugeMatrix4, gaugeMatrix4]
  simp only [Complex.ofReal_zero, Complex.exp_zero, mul_one, mul_add, add_mul]
  rw [diagonal_mul_single_mul_diagonal,
    diagonal_mul_single_mul_diagonal]
  apply congrArg₂ (· + ·)
  · apply congrArg (Matrix.single basis01 basis10)
    simp only [gaugeWeight, basis01, Fin.isValue, ↓reduceIte, basis10,
      Prod.mk.injEq, one_ne_zero, zero_ne_one, and_self,
      Complex.ofReal_neg, neg_neg]
    rw [← hpositive]
    ring
  · apply congrArg (Matrix.single basis10 basis01)
    simp only [gaugeWeight, basis10, Fin.isValue, basis01, Prod.mk.injEq,
      one_ne_zero, zero_ne_one, and_self, ↓reduceIte, neg_zero,
      Complex.exp_zero, mul_one, Complex.ofReal_neg]
    rw [← hnegative]
    ring

/-- Reusable similarity witness for the four-dimensional hopping operator. -/
def hamiltonianSimilarity (J g : ℝ) :
    SimilarityWitness (hamiltonian J 0) (hamiltonian J g) where
  change := gaugeMatrix4 g
  inverse := gaugeMatrix4 (-g)
  change_mul_inverse := gaugeMatrix4_mul_neg g
  inverse_mul_change := gaugeMatrix4_neg_mul g
  target_eq := hamiltonian_eq_similarity J g

/-- The diagonal gauge matrix packaged as an invertible matrix. -/
def gaugeMatrix4Unit (g : ℝ) : OperatorABˣ where
  val := gaugeMatrix4 g
  inv := gaugeMatrix4 (-g)
  val_inv := gaugeMatrix4_mul_neg g
  inv_val := gaugeMatrix4_neg_mul g

/-- Nonunitary real-time evolution generated by the Hatano--Nelson operator. -/
def timeEvolution (J g s : ℝ) : OperatorAB :=
  exp ((-(s : ℂ) * Complex.I) • hamiltonian J g)

/-- The matrix exponential is transported by the same imaginary-gauge similarity. -/
theorem timeEvolution_eq_similarity (J g s : ℝ) :
    timeEvolution J g s =
      gaugeMatrix4 g * timeEvolution J 0 s * gaugeMatrix4 (-g) := by
  rw [timeEvolution, timeEvolution, hamiltonian_eq_similarity]
  have hsmul :
      ((-(s : ℂ) * Complex.I) •
          (gaugeMatrix4 g * hamiltonian J 0 * gaugeMatrix4 (-g))) =
        gaugeMatrix4 g *
          ((-(s : ℂ) * Complex.I) • hamiltonian J 0) *
          gaugeMatrix4 (-g) := by
    simp
  rw [hsmul]
  simpa [gaugeMatrix4Unit] using
    Matrix.exp_units_conj (gaugeMatrix4Unit g)
      ((-(s : ℂ) * Complex.I) • hamiltonian J 0)

@[simp]
theorem hamiltonian_trace (J g : ℝ) :
    (hamiltonian J g).trace = (hamiltonian J 0).trace :=
  (hamiltonianSimilarity J g).trace_eq

@[simp]
theorem hamiltonian_det (J g : ℝ) :
    (hamiltonian J g).det = (hamiltonian J 0).det :=
  (hamiltonianSimilarity J g).det_eq

end

end HatanoNelson4
end Photonic
end ConeGauge
end LeanPlayground

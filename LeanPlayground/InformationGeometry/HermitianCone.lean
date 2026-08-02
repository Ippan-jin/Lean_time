/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The finite-dimensional Hermitian information cone

This file fixes the matrix conventions used by the quantum information
geometry modules.  States are positive-definite complex matrices, while
tangent vectors are self-adjoint matrices over the real scalars.

The inverse of the Lyapunov operator is deliberately packaged as a certified
contract.  This exposes exactly the finite-dimensional spectral theorem
obligation without pretending that an arbitrary, unverified inverse has been
constructed.
-/

namespace LeanPlayground
namespace InformationGeometry

open scoped ComplexConjugate
open scoped ComplexOrder

universe u

noncomputable section

variable (ι : Type u) [Fintype ι] [DecidableEq ι]

/-- Complex square matrices with a finite index type. -/
abbrev ComplexMatrix := Matrix ι ι ℂ

/-- Hermitian matrices, regarded as a real vector space. -/
abbrev HermitianMatrix := selfAdjoint (ComplexMatrix ι)

/-- The entrywise sup norm restricted to Hermitian matrices. -/
noncomputable instance hermitianMatrixNormedAddCommGroup :
    NormedAddCommGroup (HermitianMatrix ι) := by
  letI : NormedAddCommGroup (ComplexMatrix ι) := Matrix.normedAddCommGroup
  infer_instance

/-- The compatible real normed-space structure on Hermitian matrices. -/
noncomputable instance hermitianMatrixNormedSpace :
    NormedSpace ℝ (HermitianMatrix ι) := by
  letI : NormedAddCommGroup (ComplexMatrix ι) := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ (ComplexMatrix ι) := Matrix.normedSpace
  infer_instance

/-- The real part of the ordinary matrix trace. -/
def realTrace (A : ComplexMatrix ι) : ℝ :=
  (Matrix.trace A).re

omit [DecidableEq ι] in
@[simp]
theorem realTrace_zero : realTrace ι 0 = 0 := by
  simp [realTrace]

omit [DecidableEq ι] in
theorem realTrace_add (A B : ComplexMatrix ι) :
    realTrace ι (A + B) = realTrace ι A + realTrace ι B := by
  simp [realTrace]

omit [DecidableEq ι] in
theorem realTrace_real_smul (r : ℝ) (A : ComplexMatrix ι) :
    realTrace ι (r • A) = r * realTrace ι A := by
  simp [realTrace, Matrix.trace, Finset.mul_sum]

/-- A point of the open positive-definite Hermitian cone. -/
structure PositiveDefiniteMatrix where
  matrix : ComplexMatrix ι
  posDef : matrix.PosDef

namespace PositiveDefiniteMatrix

instance : Coe (PositiveDefiniteMatrix ι) (ComplexMatrix ι) :=
  ⟨PositiveDefiniteMatrix.matrix⟩

omit [Fintype ι] [DecidableEq ι] in
@[ext]
theorem ext {rho sigma : PositiveDefiniteMatrix ι}
    (h : rho.matrix = sigma.matrix) : rho = sigma := by
  cases rho
  cases sigma
  cases h
  rfl

/-- The underlying matrix, bundled as a Hermitian tangent vector. -/
def toHermitian (rho : PositiveDefiniteMatrix ι) : HermitianMatrix ι :=
  ⟨rho.matrix, rho.posDef.isHermitian⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem coe_toHermitian (rho : PositiveDefiniteMatrix ι) :
    (rho.toHermitian : ComplexMatrix ι) = rho.matrix :=
  rfl

/-- The positive mass coordinate of the cone. -/
def mass (rho : PositiveDefiniteMatrix ι) : ℝ :=
  realTrace ι rho.matrix

omit [DecidableEq ι] in
theorem mass_pos [Nonempty ι] (rho : PositiveDefiniteMatrix ι) :
    0 < rho.mass := by
  exact (RCLike.pos_iff.mp rho.posDef.trace_pos).1

/-- Positive rescaling stays in the positive-definite cone. -/
def scale (rho : PositiveDefiniteMatrix ι) (r : ℝ) (hr : 0 < r) :
    PositiveDefiniteMatrix ι where
  matrix := r • rho.matrix
  posDef := rho.posDef.smul hr

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem scale_matrix (rho : PositiveDefiniteMatrix ι) (r : ℝ) (hr : 0 < r) :
    (scale ι rho r hr).matrix = r • rho.matrix :=
  rfl

omit [DecidableEq ι] in
theorem mass_scale (rho : PositiveDefiniteMatrix ι) (r : ℝ) (hr : 0 < r) :
    (scale ι rho r hr).mass = r * rho.mass := by
  exact realTrace_real_smul ι r rho.matrix

end PositiveDefiniteMatrix

/-- A faithful density matrix is positive definite and has trace one. -/
structure FaithfulDensityMatrix extends PositiveDefiniteMatrix ι where
  trace_eq_one : Matrix.trace matrix = 1

namespace FaithfulDensityMatrix

instance : Coe (FaithfulDensityMatrix ι) (ComplexMatrix ι) :=
  ⟨fun rho ↦ rho.matrix⟩

/-- Forget normalization and retain the positive-definite cone point. -/
def toPositiveDefinite (rho : FaithfulDensityMatrix ι) :
    PositiveDefiniteMatrix ι :=
  rho.toPositiveDefiniteMatrix

omit [DecidableEq ι] in
@[simp]
theorem mass_eq_one (rho : FaithfulDensityMatrix ι) :
    rho.toPositiveDefinite.mass = 1 := by
  change (Matrix.trace rho.matrix).re = 1
  rw [rho.trace_eq_one]
  norm_num

end FaithfulDensityMatrix

/-- The real trace as a real-linear functional on Hermitian matrices. -/
def hermitianRealTraceLinearMap : HermitianMatrix ι →ₗ[ℝ] ℝ where
  toFun H := realTrace ι (H : ComplexMatrix ι)
  map_add' H K := realTrace_add ι (H : ComplexMatrix ι) (K : ComplexMatrix ι)
  map_smul' r H := realTrace_real_smul ι r (H : ComplexMatrix ι)

/-- The trace-zero subspace of Hermitian tangent vectors. -/
def traceZeroHermitianSubmodule : Submodule ℝ (HermitianMatrix ι) where
  carrier := { H | Matrix.trace (H : ComplexMatrix ι) = 0 }
  zero_mem' := by simp
  add_mem' := by
    intro H K hH hK
    change Matrix.trace (H : ComplexMatrix ι) = 0 at hH
    change Matrix.trace (K : ComplexMatrix ι) = 0 at hK
    simp [hH, hK]
  smul_mem' := by
    intro r H hH
    change Matrix.trace (H : ComplexMatrix ι) = 0 at hH
    simp [hH]

/-- Trace-zero Hermitian tangent vectors to the faithful-state slice. -/
abbrev TraceZeroHermitian := ↥(traceZeroHermitianSubmodule ι)

omit [DecidableEq ι] in
@[simp]
theorem traceZeroHermitian_trace (H : TraceZeroHermitian ι) :
    Matrix.trace (H.1 : ComplexMatrix ι) = 0 :=
  H.2

omit [DecidableEq ι] in
@[simp]
theorem traceZeroHermitian_realTrace (H : TraceZeroHermitian ι) :
    realTrace ι (H.1 : ComplexMatrix ι) = 0 := by
  change (Matrix.trace (H.1 : ComplexMatrix ι)).re = 0
  rw [traceZeroHermitian_trace]
  rfl

/-- The radial cone vector `D_rho = 2 rho`. -/
def radialVector (rho : PositiveDefiniteMatrix ι) : HermitianMatrix ι :=
  (2 : ℝ) • rho.toHermitian

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem radialVector_coe (rho : PositiveDefiniteMatrix ι) :
    (radialVector ι rho : ComplexMatrix ι) = (2 : ℝ) • rho.matrix :=
  rfl

/--
A certified inverse of `A ↦ rho A + A rho` on Hermitian matrices.

Existence is a finite-dimensional spectral fact.  Keeping it as proof-carrying
data lets downstream geometry distinguish an actual solver from a merely
postulated formula.
-/
structure LyapunovSolver (rho : PositiveDefiniteMatrix ι) where
  solve : HermitianMatrix ι →ₗ[ℝ] HermitianMatrix ι
  equation : ∀ H : HermitianMatrix ι,
    rho.matrix * (solve H : ComplexMatrix ι) +
        (solve H : ComplexMatrix ι) * rho.matrix =
      (H : ComplexMatrix ι)
  unique : ∀ (H A : HermitianMatrix ι),
    rho.matrix * (A : ComplexMatrix ι) +
        (A : ComplexMatrix ι) * rho.matrix =
      (H : ComplexMatrix ι) →
    A = solve H

namespace LyapunovSolver

variable {ι}
variable {rho : PositiveDefiniteMatrix ι}

omit [DecidableEq ι] in
@[simp]
theorem solve_zero (L : LyapunovSolver ι rho) : L.solve 0 = 0 :=
  L.solve.map_zero

omit [DecidableEq ι] in
@[simp]
theorem solve_add (L : LyapunovSolver ι rho) (H K : HermitianMatrix ι) :
    L.solve (H + K) = L.solve H + L.solve K :=
  L.solve.map_add H K

omit [DecidableEq ι] in
@[simp]
theorem solve_smul (L : LyapunovSolver ι rho) (r : ℝ)
    (H : HermitianMatrix ι) :
    L.solve (r • H) = r • L.solve H :=
  L.solve.map_smul r H

/-- The radial vector is sent to the identity matrix. -/
theorem solve_radial (L : LyapunovSolver ι rho) :
    L.solve (radialVector ι rho) = 1 := by
  symm
  apply L.unique
  simp only [selfAdjoint.val_one, mul_one, one_mul, radialVector_coe]
  exact (two_smul ℝ rho.matrix).symm

end LyapunovSolver

/-! ## An inhabited diagonal model -/

/-- A positive diagonal point of the Hermitian cone. -/
def positiveDiagonal (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    PositiveDefiniteMatrix ι where
  matrix := Matrix.diagonal fun i ↦ (d i : ℂ)
  posDef := Matrix.PosDef.diagonal fun i ↦ by
    rw [RCLike.pos_iff]
    exact ⟨by simpa using hd i, by simp⟩

omit [Fintype ι] in
@[simp]
theorem positiveDiagonal_apply (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (i j : ι) :
    (positiveDiagonal ι d hd).matrix i j =
      if i = j then (d i : ℂ) else 0 := by
  simp [positiveDiagonal, Matrix.diagonal_apply]

/-- A positive diagonal matrix normalized to trace one. -/
def faithfulDiagonal (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hmass : ∑ i, d i = 1) : FaithfulDensityMatrix ι where
  toPositiveDefiniteMatrix := positiveDiagonal ι d hd
  trace_eq_one := by
    change Matrix.trace (Matrix.diagonal fun i ↦ (d i : ℂ)) = 1
    rw [Matrix.trace_diagonal]
    exact_mod_cast hmass

@[simp]
theorem faithfulDiagonal_matrix (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hmass : ∑ i, d i = 1) :
    (faithfulDiagonal ι d hd hmass).matrix =
      (positiveDiagonal ι d hd).matrix :=
  rfl

/-- A real diagonal Hermitian tangent vector. -/
def realDiagonalHermitian (h : ι → ℝ) : HermitianMatrix ι :=
  ⟨Matrix.diagonal fun i ↦ (h i : ℂ),
    Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ by
      simp [isSelfAdjoint_iff]⟩

omit [Fintype ι] in
@[simp]
theorem realDiagonalHermitian_apply (h : ι → ℝ) (i j : ι) :
    (realDiagonalHermitian ι h : ComplexMatrix ι) i j =
      if i = j then (h i : ℂ) else 0 := by
  simp [realDiagonalHermitian, Matrix.diagonal_apply]

/-- Entrywise solution of the Lyapunov equation at a diagonal point. -/
def diagonalLyapunovSolution (d : ι → ℝ) (H : HermitianMatrix ι) :
    HermitianMatrix ι where
  val i j := (((d i : ℂ) + d j) : ℂ)⁻¹ * (H : ComplexMatrix ι) i j
  property := by
    change Matrix.IsHermitian _
    rw [Matrix.IsHermitian.ext_iff]
    intro i j
    have hH := Matrix.IsHermitian.ext_iff.mp H.prop i j
    simp [hH, add_comm]

/-- The diagonal solution is real-linear in the Hermitian tangent. -/
def diagonalLyapunovLinearMap (d : ι → ℝ) :
    HermitianMatrix ι →ₗ[ℝ] HermitianMatrix ι where
  toFun := diagonalLyapunovSolution ι d
  map_add' H K := by
    ext i j
    simp [diagonalLyapunovSolution, mul_add]
  map_smul' r H := by
    ext i j
    simp [diagonalLyapunovSolution]
    ring

/--
The Lyapunov solver at an arbitrary positive diagonal matrix.  This is the
concrete inhabited model behind diagonal Bures--Wasserstein/Fisher reduction.
-/
def diagonalLyapunovSolver (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    LyapunovSolver ι (positiveDiagonal ι d hd) where
  solve := diagonalLyapunovLinearMap ι d
  equation H := by
    ext i j
    have hs : ((d i : ℂ) + d j) ≠ 0 := by
      exact_mod_cast ne_of_gt (add_pos (hd i) (hd j))
    simp only [positiveDiagonal, Matrix.add_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    change (d i : ℂ) * (((d i : ℂ) + d j)⁻¹ * (H : ComplexMatrix ι) i j) +
      (((d i : ℂ) + d j)⁻¹ * (H : ComplexMatrix ι) i j) * d j =
        (H : ComplexMatrix ι) i j
    field_simp [hs]
  unique H A hA := by
    ext i j
    have hs : ((d i : ℂ) + d j) ≠ 0 := by
      exact_mod_cast ne_of_gt (add_pos (hd i) (hd j))
    have hij := congrFun (congrFun hA i) j
    simp only [positiveDiagonal, Matrix.add_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal] at hij
    have hsumA : ((d i : ℂ) + d j) * (A : ComplexMatrix ι) i j =
        (H : ComplexMatrix ι) i j := by
      calc
        ((d i : ℂ) + d j) * (A : ComplexMatrix ι) i j =
            (d i : ℂ) * (A : ComplexMatrix ι) i j +
              (A : ComplexMatrix ι) i j * d j := by ring
        _ = (H : ComplexMatrix ι) i j := hij
    change (A : ComplexMatrix ι) i j =
      ((d i : ℂ) + d j)⁻¹ * (H : ComplexMatrix ι) i j
    rw [← hsumA]
    field_simp [hs]

/-- The concrete diagonal solver preserves diagonal tangent vectors. -/
theorem diagonalLyapunovSolver_realDiagonal
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) (h : ι → ℝ) :
    (diagonalLyapunovSolver ι d hd).solve (realDiagonalHermitian ι h) =
      realDiagonalHermitian ι (fun i ↦ h i / (2 * d i)) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [diagonalLyapunovSolver, diagonalLyapunovLinearMap,
      diagonalLyapunovSolution, realDiagonalHermitian]
    field_simp [ne_of_gt (hd i)]
    ring
  · simp [diagonalLyapunovSolver, diagonalLyapunovLinearMap,
      diagonalLyapunovSolution, realDiagonalHermitian, hij]

/-- Frobenius trace pairing of two real diagonal Hermitian matrices. -/
theorem realTrace_realDiagonal_mul (h k : ι → ℝ) :
    realTrace ι
        ((realDiagonalHermitian ι h : ComplexMatrix ι) *
          (realDiagonalHermitian ι k : ComplexMatrix ι)) =
      ∑ i, h i * k i := by
  simp [realTrace, Matrix.trace, realDiagonalHermitian]

end
end InformationGeometry
end LeanPlayground

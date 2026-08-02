/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.InformationGeometry.BuresWasserstein
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Finite purification geometry

Invertible amplitudes project to the positive-definite cone by `M ↦ M Mᴴ`.
The right unitary action and its projection invariance are proved directly.
Global fiber, horizontal-lift, and polar-optimality statements are represented
by proof-carrying contracts because they require substantial quotient and
spectral geometry not provided by the ambient matrix API.
-/

namespace LeanPlayground
namespace InformationGeometry

open scoped ComplexConjugate ComplexOrder

universe u

noncomputable section

variable (ι : Type u) [Fintype ι] [DecidableEq ι]

/-- An invertible complex amplitude, the finite-dimensional purification space. -/
structure PurificationAmplitude where
  matrix : ComplexMatrix ι
  isUnit : IsUnit matrix

namespace PurificationAmplitude

instance : Coe (PurificationAmplitude ι) (ComplexMatrix ι) :=
  ⟨PurificationAmplitude.matrix⟩

/-- The positive-definite matrix represented by an invertible amplitude. -/
def projection (M : PurificationAmplitude ι) : PositiveDefiniteMatrix ι where
  matrix := M.matrix * Matrix.conjTranspose M.matrix
  posDef := Matrix.PosDef.mul_conjTranspose_self M.matrix
    (Matrix.vecMul_injective_iff_isUnit.mpr M.isUnit)

@[simp]
theorem projection_matrix (M : PurificationAmplitude ι) :
    (projection ι M).matrix = M.matrix * Matrix.conjTranspose M.matrix :=
  rfl

/-- Right multiplication by a unitary matrix preserves invertibility. -/
def rightUnitaryAction (M : PurificationAmplitude ι)
    (U : Matrix.unitaryGroup ι ℂ) : PurificationAmplitude ι where
  matrix := M.matrix * (U : ComplexMatrix ι)
  isUnit := M.isUnit.mul Unitary.isUnit_coe

@[simp]
theorem rightUnitaryAction_matrix (M : PurificationAmplitude ι)
    (U : Matrix.unitaryGroup ι ℂ) :
    (rightUnitaryAction ι M U).matrix = M.matrix * (U : ComplexMatrix ι) :=
  rfl

@[simp]
theorem rightUnitaryAction_one (M : PurificationAmplitude ι) :
    rightUnitaryAction ι M 1 = M := by
  cases M
  simp [rightUnitaryAction]

theorem rightUnitaryAction_mul (M : PurificationAmplitude ι)
    (U V : Matrix.unitaryGroup ι ℂ) :
    rightUnitaryAction ι (rightUnitaryAction ι M U) V =
      rightUnitaryAction ι M (U * V) := by
  cases M
  simp [rightUnitaryAction, Matrix.mul_assoc]

/-- The purification projection is invariant under the right unitary gauge action. -/
theorem projection_rightUnitaryAction (M : PurificationAmplitude ι)
    (U : Matrix.unitaryGroup ι ℂ) :
    projection ι (rightUnitaryAction ι M U) = projection ι M := by
  apply PositiveDefiniteMatrix.ext
  simp only [projection_matrix, rightUnitaryAction_matrix,
    Matrix.conjTranspose_mul]
  have hU : (U : ComplexMatrix ι) *
      Matrix.conjTranspose (U : ComplexMatrix ι) = 1 := by
    exact U.property.2
  calc
    M.matrix * (U : ComplexMatrix ι) *
        (Matrix.conjTranspose (U : ComplexMatrix ι) *
          Matrix.conjTranspose M.matrix) =
      M.matrix * (((U : ComplexMatrix ι) *
        Matrix.conjTranspose (U : ComplexMatrix ι)) *
          Matrix.conjTranspose M.matrix) := by noncomm_ring
    _ = M.matrix * Matrix.conjTranspose M.matrix := by rw [hU, one_mul]

end PurificationAmplitude

/-- Squared Frobenius length, written using the real trace convention. -/
def frobeniusNormSquared (A : ComplexMatrix ι) : ℝ :=
  realTrace ι (Matrix.conjTranspose A * A)

omit [DecidableEq ι] in
theorem frobeniusNormSquared_nonneg (A : ComplexMatrix ι) :
    0 ≤ frobeniusNormSquared ι A := by
  unfold frobeniusNormSquared realTrace
  exact (RCLike.nonneg_iff.mp
    (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).1

/--
The fiber theorem for two chosen amplitudes.  The equivalence is kept as data;
its forward direction is precisely the nontrivial polar-decomposition result.
-/
structure PurificationFiberContract
    (M N : PurificationAmplitude ι) : Prop where
  equivalent : PurificationAmplitude.projection ι M =
      PurificationAmplitude.projection ι N ↔
    ∃ U : Matrix.unitaryGroup ι ℂ,
      N = PurificationAmplitude.rightUnitaryAction ι M U

/-- A certified horizontal/vertical decomposition at an amplitude. -/
structure PurificationTangentDecomposition (M : PurificationAmplitude ι) where
  horizontal : Submodule ℝ (ComplexMatrix ι)
  vertical : Submodule ℝ (ComplexMatrix ι)
  orthogonal : ∀ H ∈ horizontal, ∀ V ∈ vertical,
    realTrace ι (Matrix.conjTranspose H * V) = 0
  decompose : ∀ Z : ComplexMatrix ι,
    ∃ H ∈ horizontal, ∃ V ∈ vertical, Z = H + V

/-- A certified horizontal lift of a Hermitian cone tangent. -/
structure HorizontalLiftContract
    (M : PurificationAmplitude ι)
    (D : PurificationTangentDecomposition ι M) where
  lift : HermitianMatrix ι →ₗ[ℝ] ComplexMatrix ι
  isHorizontal : ∀ H, lift H ∈ D.horizontal
  projectionDifferential : ∀ H,
    lift H * Matrix.conjTranspose M.matrix +
        M.matrix * Matrix.conjTranspose (lift H) =
      (H : ComplexMatrix ι)

/--
A unitary polar alignment together with the Procrustes optimality statement.
No optimizer is selected without this certificate.
-/
structure PolarAlignmentContract
    (M N : PurificationAmplitude ι) where
  unitary : Matrix.unitaryGroup ι ℂ
  alignedCrossTermIsHermitian :
    (Matrix.conjTranspose M.matrix * N.matrix *
      (unitary : ComplexMatrix ι)).IsHermitian
  minimizes : ∀ U : Matrix.unitaryGroup ι ℂ,
    frobeniusNormSquared ι
        (M.matrix - N.matrix * (unitary : ComplexMatrix ι)) ≤
      frobeniusNormSquared ι
        (M.matrix - N.matrix * (U : ComplexMatrix ι))

/-- A quotient-distance formula certified by a chosen polar alignment. -/
def purificationQuotientDistanceSquared
    {M N : PurificationAmplitude ι}
    (P : PolarAlignmentContract ι M N) : ℝ :=
  frobeniusNormSquared ι
    (M.matrix - N.matrix * (P.unitary : ComplexMatrix ι))

end
end InformationGeometry
end LeanPlayground

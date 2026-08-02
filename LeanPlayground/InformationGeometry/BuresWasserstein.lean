/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.InformationGeometry.HermitianCone
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Bures--Wasserstein metric data

The differential metric is defined from a certified Lyapunov solver.  The
finite spectral work needed for global square roots and polar factors is kept
in explicit witness structures, so no existence or uniqueness theorem is
silently assumed.
-/

namespace LeanPlayground
namespace InformationGeometry

open scoped ComplexOrder MatrixOrder

universe u

noncomputable section

variable (ι : Type u) [Fintype ι] [DecidableEq ι]

/-- The raw Bures--Wasserstein form determined by a Lyapunov solver. -/
def buresWassersteinMetric {rho : PositiveDefiniteMatrix ι}
    (L : LyapunovSolver ι rho) (H K : HermitianMatrix ι) : ℝ :=
  (1 / 2 : ℝ) *
    realTrace ι ((L.solve H : ComplexMatrix ι) * (K : ComplexMatrix ι))

omit [DecidableEq ι] in
@[simp]
theorem buresWassersteinMetric_zero_left {rho : PositiveDefiniteMatrix ι}
    (L : LyapunovSolver ι rho) (K : HermitianMatrix ι) :
    buresWassersteinMetric ι L 0 K = 0 := by
  simp [buresWassersteinMetric, realTrace]

omit [DecidableEq ι] in
theorem buresWassersteinMetric_add_left {rho : PositiveDefiniteMatrix ι}
    (L : LyapunovSolver ι rho) (H₁ H₂ K : HermitianMatrix ι) :
    buresWassersteinMetric ι L (H₁ + H₂) K =
      buresWassersteinMetric ι L H₁ K +
        buresWassersteinMetric ι L H₂ K := by
  simp [buresWassersteinMetric, Matrix.add_mul, realTrace_add]
  ring

omit [DecidableEq ι] in
theorem buresWassersteinMetric_smul_left {rho : PositiveDefiniteMatrix ι}
    (L : LyapunovSolver ι rho) (r : ℝ) (H K : HermitianMatrix ι) :
    buresWassersteinMetric ι L (r • H) K =
      r * buresWassersteinMetric ι L H K := by
  simp [buresWassersteinMetric, realTrace_real_smul]
  ring

/--
On positive diagonal matrices, the Bures--Wasserstein metric is one quarter
of the standard finite Fisher form.
-/
theorem diagonal_buresWasserstein_eq_quarter_fisher
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) (h k : ι → ℝ) :
    buresWassersteinMetric ι (diagonalLyapunovSolver ι d hd)
        (realDiagonalHermitian ι h) (realDiagonalHermitian ι k) =
      (1 / 4 : ℝ) * ∑ i, h i * k i / d i := by
  rw [buresWassersteinMetric, diagonalLyapunovSolver_realDiagonal,
    realTrace_realDiagonal_mul]
  have hsum :
      (∑ i, (h i / (2 * d i)) * k i) =
        (1 / 2 : ℝ) * ∑ i, h i * k i / d i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [ne_of_gt (hd i)]
  rw [hsum]
  ring

/--
A proof-carrying Bures--Wasserstein geometry on the positive-definite cone.

`symmetric` and `positive` are the analytic spectral obligations.  Once they
are supplied, all metric and homothety identities below are unconditional.
-/
structure BuresWassersteinConeGeometry where
  solver : ∀ rho : PositiveDefiniteMatrix ι, LyapunovSolver ι rho
  symmetric : ∀ (rho : PositiveDefiniteMatrix ι) (H K : HermitianMatrix ι),
    buresWassersteinMetric ι (solver rho) H K =
      buresWassersteinMetric ι (solver rho) K H
  positive : ∀ (rho : PositiveDefiniteMatrix ι) (H : HermitianMatrix ι),
    H ≠ 0 → 0 < buresWassersteinMetric ι (solver rho) H H

namespace BuresWassersteinConeGeometry

variable {ι}

/-- The radial vector has Lyapunov representative equal to the identity. -/
theorem solver_radial (G : BuresWassersteinConeGeometry ι)
    (rho : PositiveDefiniteMatrix ι) :
    (G.solver rho).solve (radialVector ι rho) = 1 :=
  (G.solver rho).solve_radial

omit [DecidableEq ι] in
/-- `D^flat = (1/2) dW` for `D_rho = 2 rho` and `W = Re tr`. -/
theorem metric_radial_left (G : BuresWassersteinConeGeometry ι)
    (rho : PositiveDefiniteMatrix ι) (H : HermitianMatrix ι) :
    buresWassersteinMetric ι (G.solver rho) (radialVector ι rho) H =
      (1 / 2 : ℝ) * realTrace ι (H : ComplexMatrix ι) := by
  classical
  simp [buresWassersteinMetric, G.solver_radial]

omit [DecidableEq ι] in
/-- The radial norm is the mass potential: `g(D,D) = W`. -/
theorem metric_radial_radial (G : BuresWassersteinConeGeometry ι)
    (rho : PositiveDefiniteMatrix ι) :
    buresWassersteinMetric ι (G.solver rho)
      (radialVector ι rho) (radialVector ι rho) = rho.mass := by
  classical
  rw [G.metric_radial_left]
  rw [radialVector_coe]
  change (1 / 2 : ℝ) * realTrace ι ((2 : ℝ) • rho.matrix) =
    realTrace ι rho.matrix
  rw [realTrace_real_smul]
  ring

omit [DecidableEq ι] in
/-- The positive-definite mass potential never vanishes. -/
theorem mass_ne_zero [Nonempty ι]
    (rho : PositiveDefiniteMatrix ι) : rho.mass ≠ 0 :=
  ne_of_gt rho.mass_pos

end BuresWassersteinConeGeometry

/--
Certified radial derivative data for the Bures--Wasserstein metric.

The radial derivative is the only analytic input needed beyond
`BuresWassersteinConeGeometry` to state the Lie-derivative homothety.  It is
kept explicit because the present module does not build an open-cone manifold
or Fréchet derivative of matrix-valued metric fields.
-/
structure BuresWassersteinHomothetyContract
    (G : BuresWassersteinConeGeometry ι) where
  radialMetricDerivative :
    PositiveDefiniteMatrix ι → HermitianMatrix ι → HermitianMatrix ι → ℝ
  radialMetricDerivative_eq : ∀ rho H K,
    radialMetricDerivative rho H K =
      -2 * buresWassersteinMetric ι (G.solver rho) H K

namespace BuresWassersteinHomothetyContract

variable {G : BuresWassersteinConeGeometry ι}

/-- Lie derivative along `D = 2 rho`, including both tangent correction terms. -/
def radialLieDerivative (C : BuresWassersteinHomothetyContract ι G)
    (rho : PositiveDefiniteMatrix ι) (H K : HermitianMatrix ι) : ℝ :=
  C.radialMetricDerivative rho H K +
    4 * buresWassersteinMetric ι (G.solver rho) H K

omit [DecidableEq ι] in
/-- The certified radial data gives `L_D g = 2 g`. -/
theorem radialLieDerivative_eq_two
    (C : BuresWassersteinHomothetyContract ι G)
    (rho : PositiveDefiniteMatrix ι) (H K : HermitianMatrix ι) :
    radialLieDerivative ι C rho H K =
      2 * buresWassersteinMetric ι (G.solver rho) H K := by
  rw [radialLieDerivative, C.radialMetricDerivative_eq]
  ring

end BuresWassersteinHomothetyContract

/-- A certified positive square root of a Hermitian matrix. -/
structure PositiveSquareRoot (A : ComplexMatrix ι) where
  root : ComplexMatrix ι
  isHermitian : root.IsHermitian
  posSemidef : root.PosSemidef
  square_eq : root * root = A

namespace PositiveSquareRoot

/-- The continuous functional calculus constructs the positive square root. -/
def ofPosDef (rho : PositiveDefiniteMatrix ι) :
    PositiveSquareRoot ι rho.matrix where
  root := CFC.sqrt rho.matrix
  isHermitian := (CFC.sqrt_nonneg rho.matrix).isSelfAdjoint
  posSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg rho.matrix)
  square_eq := CFC.sqrt_mul_sqrt_self rho.matrix rho.posDef.posSemidef.nonneg

end PositiveSquareRoot

/-- The positive-definite sandwich used by the canonical root fidelity. -/
def fidelitySandwich (rho sigma : PositiveDefiniteMatrix ι) :
    PositiveDefiniteMatrix ι where
  matrix := CFC.sqrt rho.matrix * sigma.matrix * CFC.sqrt rho.matrix
  posDef := by
    have hs : (CFC.sqrt rho.matrix).IsHermitian :=
      (CFC.sqrt_nonneg rho.matrix).isSelfAdjoint
    have hunit : IsUnit (CFC.sqrt rho.matrix) :=
      (CFC.isUnit_sqrt_iff rho.matrix rho.posDef.posSemidef.nonneg).mpr
        rho.posDef.isUnit
    have hpos := sigma.posDef.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
    simpa only [hs.eq] using hpos

/--
Square-root data needed by the root fidelity.  This is intentionally a
witness: `FidelityWitness.ofPosDef` supplies the canonical CFC construction,
while the indexed form keeps alternative certified square-root models
explicit.
-/
structure FidelityWitness
    (rho sigma : PositiveDefiniteMatrix ι) where
  sqrtRho : PositiveSquareRoot ι rho.matrix
  sqrtSandwich : PositiveSquareRoot ι
    (sqrtRho.root * sigma.matrix * sqrtRho.root)
  root_nonneg : 0 ≤ realTrace ι sqrtSandwich.root

namespace FidelityWitness

/-- CFC square roots canonically inhabit the fidelity witness. -/
def ofPosDef (rho sigma : PositiveDefiniteMatrix ι) :
    FidelityWitness ι rho sigma where
  sqrtRho := PositiveSquareRoot.ofPosDef ι rho
  sqrtSandwich := PositiveSquareRoot.ofPosDef ι (fidelitySandwich ι rho sigma)
  root_nonneg := by
    exact (RCLike.nonneg_iff.mp
      (PositiveSquareRoot.ofPosDef ι (fidelitySandwich ι rho sigma)).posSemidef.trace_nonneg).1

end FidelityWitness

/-- The unsquared Uhlmann fidelity convention. -/
def rootFidelity {rho sigma : PositiveDefiniteMatrix ι}
    (F : FidelityWitness ι rho sigma) : ℝ :=
  realTrace ι F.sqrtSandwich.root

/-- Canonical root fidelity selected by continuous functional calculus. -/
def canonicalRootFidelity (rho sigma : PositiveDefiniteMatrix ι) : ℝ :=
  rootFidelity ι (FidelityWitness.ofPosDef ι rho sigma)

/-- The squared fidelity convention. -/
def squaredFidelity {rho sigma : PositiveDefiniteMatrix ι}
    (F : FidelityWitness ι rho sigma) : ℝ :=
  (rootFidelity ι F) ^ 2

omit [DecidableEq ι] in
@[simp]
theorem squaredFidelity_eq_sq {rho sigma : PositiveDefiniteMatrix ι}
    (F : FidelityWitness ι rho sigma) :
    squaredFidelity ι F = (rootFidelity ι F) ^ 2 :=
  rfl

/-- Fidelity data on the trace-one slice, including the sharp upper bound. -/
structure FaithfulFidelityWitness
    (rho sigma : FaithfulDensityMatrix ι) where
  toFidelityWitness : FidelityWitness ι
    rho.toPositiveDefinite sigma.toPositiveDefinite
  root_le_one : rootFidelity ι toFidelityWitness ≤ 1

namespace FaithfulFidelityWitness

variable {rho sigma : FaithfulDensityMatrix ι}

/-- The Bures angle `arccos F_root`. -/
def buresAngle (F : FaithfulFidelityWitness ι rho sigma) : ℝ :=
  Real.arccos (rootFidelity ι F.toFidelityWitness)

/-- The Bures chord distance `sqrt (2 - 2 F_root)`. -/
def buresChordDistance (F : FaithfulFidelityWitness ι rho sigma) : ℝ :=
  Real.sqrt (2 - 2 * rootFidelity ι F.toFidelityWitness)

omit [DecidableEq ι] in
theorem rootFidelity_mem_unitInterval (F : FaithfulFidelityWitness ι rho sigma) :
    rootFidelity ι F.toFidelityWitness ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨F.toFidelityWitness.root_nonneg, F.root_le_one⟩

omit [DecidableEq ι] in
theorem buresAngle_nonneg (F : FaithfulFidelityWitness ι rho sigma) :
    0 ≤ F.buresAngle :=
  Real.arccos_nonneg _

omit [DecidableEq ι] in
theorem buresChordDistance_nonneg (F : FaithfulFidelityWitness ι rho sigma) :
    0 ≤ F.buresChordDistance :=
  Real.sqrt_nonneg _

end FaithfulFidelityWitness

/-- The Bures--Wasserstein trace formula attached to certified fidelity data. -/
def buresWassersteinDistanceSquared {rho sigma : PositiveDefiniteMatrix ι}
    (F : FidelityWitness ι rho sigma) : ℝ :=
  rho.mass + sigma.mass - 2 * rootFidelity ι F

omit [DecidableEq ι] in
theorem density_distanceSquared_eq_chord_radicand
    {rho sigma : FaithfulDensityMatrix ι}
    (F : FaithfulFidelityWitness ι rho sigma) :
    buresWassersteinDistanceSquared ι F.toFidelityWitness =
      2 - 2 * rootFidelity ι F.toFidelityWitness := by
  simp [buresWassersteinDistanceSquared]
  ring

end
end InformationGeometry
end LeanPlayground

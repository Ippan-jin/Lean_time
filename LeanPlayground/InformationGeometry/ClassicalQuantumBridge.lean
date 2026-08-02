/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.InformationGeometry.ClassicalFinite
import LeanPlayground.InformationGeometry.BuresWasserstein

/-!
# Diagonal classical--quantum compatibility

This file fixes the normalization between classical Fisher geometry and the
diagonal restriction of Bures--Wasserstein geometry.  Metric compatibility is
proved from the concrete diagonal Lyapunov solver.  Fidelity compatibility is
kept as an explicit witness because the general positive square-root
construction belongs to the spectral layer.
-/

namespace LeanPlayground
namespace InformationGeometry

open scoped BigOperators ComplexOrder

universe u

noncomputable section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The diagonal BW metric is exactly the quarter-normalized Fisher metric. -/
theorem diagonal_buresWasserstein_eq_quarterFisherMetric
    (p : PositiveMeasure ι) (h k : ι → ℝ) :
    buresWassersteinMetric ι
        (diagonalLyapunovSolver ι p p.positive)
        (realDiagonalHermitian ι h) (realDiagonalHermitian ι k) =
      quarterFisherMetric p h k := by
  simpa [quarterFisherMetric, fisherMetric] using
    diagonal_buresWasserstein_eq_quarter_fisher ι p p.positive h k

/-- A strictly positive probability distribution as a faithful diagonal state. -/
def ProbabilitySimplex.toFaithfulDiagonal (p : ProbabilitySimplex ι) :
    FaithfulDensityMatrix ι where
  matrix := (positiveDiagonal ι p p.positive).matrix
  posDef := (positiveDiagonal ι p p.positive).posDef
  trace_eq_one := by
    simp only [positiveDiagonal, Matrix.trace_diagonal]
    exact_mod_cast p.mass_eq

@[simp]
theorem ProbabilitySimplex.toFaithfulDiagonal_matrix
    (p : ProbabilitySimplex ι) :
    p.toFaithfulDiagonal.matrix = Matrix.diagonal (fun i ↦ (p i : ℂ)) :=
  rfl

/-- A probability-simplex tangent as a trace-zero diagonal Hermitian tangent. -/
def ProbabilityTangent.toTraceZeroDiagonal (u : ProbabilityTangent ι) :
    TraceZeroHermitian ι := by
  refine ⟨realDiagonalHermitian ι u, ?_⟩
  change Matrix.trace
    ((realDiagonalHermitian ι u : HermitianMatrix ι) : ComplexMatrix ι) = 0
  simp only [realDiagonalHermitian, Matrix.trace_diagonal]
  exact_mod_cast u.mass_eq

@[simp]
theorem ProbabilityTangent.toTraceZeroDiagonal_coe
    (u : ProbabilityTangent ι) :
    (u.toTraceZeroDiagonal.1 : ComplexMatrix ι) =
      Matrix.diagonal (fun i ↦ (u i : ℂ)) :=
  rfl

/-- The diagonal metric theorem restricted to the trace-one tangent space. -/
theorem diagonal_buresWasserstein_probabilityTangent_eq_quarterFisher
    (p : ProbabilitySimplex ι) (u v : ProbabilityTangent ι) :
    buresWassersteinMetric ι
        (diagonalLyapunovSolver ι p p.positive)
        u.toTraceZeroDiagonal.1 v.toTraceZeroDiagonal.1 =
      quarterFisherMetric p.toPositive u v :=
  diagonal_buresWasserstein_eq_quarterFisherMetric p.toPositive u v

/--
Spectral square-root data certifying that diagonal root fidelity is the
classical Hellinger coefficient.
-/
structure DiagonalFidelityCompatibility
    (ι : Type u) [Fintype ι] [DecidableEq ι]
    (p q : ProbabilitySimplex ι) where
  witness : FaithfulFidelityWitness ι
    p.toFaithfulDiagonal q.toFaithfulDiagonal
  root_eq_hellinger :
    rootFidelity ι witness.toFidelityWitness =
      hellingerCoefficient p.toPositive q.toPositive

namespace DiagonalFidelityCompatibility

variable {p q : ProbabilitySimplex ι}

/-- Diagonal Bures angle is the classical square-root-amplitude angle. -/
theorem buresAngle_eq_fisherAngle
    (F : DiagonalFidelityCompatibility ι p q) :
    F.witness.buresAngle = fisherAngle p q := by
  rw [FaithfulFidelityWitness.buresAngle, F.root_eq_hellinger]
  rfl

/-- Diagonal Bures chord distance is the classical Hellinger chord. -/
theorem buresChordDistance_eq_hellingerChordDistance
    (F : DiagonalFidelityCompatibility ι p q) :
    F.witness.buresChordDistance = hellingerChordDistance p q := by
  rw [FaithfulFidelityWitness.buresChordDistance, F.root_eq_hellinger]
  rfl

/-- On diagonal states, the Bures angle is half the standard Fisher distance. -/
theorem buresAngle_eq_half_fisherDistance
    (F : DiagonalFidelityCompatibility ι p q) :
    F.witness.buresAngle = (1 / 2 : ℝ) * fisherDistance p q := by
  rw [FaithfulFidelityWitness.buresAngle, F.root_eq_hellinger]
  simp only [fisherDistance, fisherAngle]
  ring

/-- Equivalent division form of the angle normalization. -/
theorem buresAngle_eq_fisherDistance_div_two
    (F : DiagonalFidelityCompatibility ι p q) :
    F.witness.buresAngle = fisherDistance p q / 2 := by
  rw [F.buresAngle_eq_half_fisherDistance]
  ring

/-- On diagonal states, the Bures chord is the sine transform of Fisher distance. -/
theorem buresChordDistance_eq_two_sin_fisherDistance_div_four
    [Nonempty ι]
    (F : DiagonalFidelityCompatibility ι p q) :
    F.witness.buresChordDistance =
      2 * Real.sin (fisherDistance p q / 4) := by
  rw [FaithfulFidelityWitness.buresChordDistance, F.root_eq_hellinger]
  let c := hellingerCoefficient p.toPositive q.toPositive
  have hcpos : 0 < c := probability_hellingerCoefficient_pos p q
  have hcle : c ≤ 1 := probability_hellingerCoefficient_le_one p q
  have hcos : Real.cos (Real.arccos c) = c :=
    Real.cos_arccos (by linarith) hcle
  have hhalf : Real.sin (Real.arccos c / 2) = Real.sqrt ((1 - c) / 2) := by
    have h := Real.sin_half_eq_sqrt (Real.arccos_nonneg c)
      (by linarith [Real.arccos_le_pi c, Real.pi_pos] :
        Real.arccos c ≤ 2 * Real.pi)
    rw [hcos] at h
    exact h
  simp only [fisherDistance, fisherAngle]
  change Real.sqrt (2 - 2 * c) =
    2 * Real.sin ((2 * Real.arccos c) / 4)
  calc
    Real.sqrt (2 - 2 * c) =
        Real.sqrt (4 * ((1 - c) / 2)) := by
      congr 1
      ring_nf
    _ = Real.sqrt 4 * Real.sqrt ((1 - c) / 2) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    _ = 2 * Real.sqrt ((1 - c) / 2) := by norm_num
    _ = 2 * Real.sin (Real.arccos c / 2) := by rw [hhalf]
    _ = 2 * Real.sin ((2 * Real.arccos c) / 4) := by ring_nf

end DiagonalFidelityCompatibility

end

end InformationGeometry
end LeanPlayground

/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.InformationGeometry.Purification
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Quantum metric families and monotonicity contracts

This file separates three levels of structure:

* a concrete completely-positive trace-preserving matrix map,
* an abstract monotone quantum metric family, and
* certified SLD/Bures and BKM realizations.

Petz classification and Grasselli--Streater uniqueness are not asserted.
Their hypotheses are exposed as proof-carrying contracts, preventing the
different quantum Fisher metrics from being identified without evidence.
-/

namespace LeanPlayground
namespace InformationGeometry

open scoped CStarAlgebra ComplexOrder

universe u

noncomputable section

variable (ι : Type u) [Fintype ι] [DecidableEq ι]

/-- The C-star-algebra type copy used by Mathlib's completely-positive maps. -/
abbrev QuantumCStarMatrix := CStarMatrix ι ι ℂ

/-- A finite completely-positive trace-preserving matrix map.

The completely-positive map lives on `CStarMatrix`; `QuantumChannel` exposes a
raw-matrix action through the canonical type-copy equivalence used elsewhere
in this project.
-/
structure QuantumChannel where
  toCP : CompletelyPositiveMap (QuantumCStarMatrix ι) (QuantumCStarMatrix ι)
  trace_preserving : ∀ A : ComplexMatrix ι,
    Matrix.trace (CStarMatrix.ofMatrix.symm
      (toCP (CStarMatrix.ofMatrix A))) = Matrix.trace A

namespace QuantumChannel

instance : CoeFun (QuantumChannel ι) fun _ ↦
    ComplexMatrix ι → ComplexMatrix ι :=
  ⟨fun Phi A ↦ CStarMatrix.ofMatrix.symm
    (Phi.toCP (CStarMatrix.ofMatrix A))⟩

omit [DecidableEq ι] in
theorem map_trace (Phi : QuantumChannel ι) (A : ComplexMatrix ι) :
    Matrix.trace (Phi A) = Matrix.trace A :=
  Phi.trace_preserving A

end QuantumChannel

/-- A positive symmetric real-bilinear metric family on faithful states. -/
structure QuantumMetricFamily where
  metric : FaithfulDensityMatrix ι →
    TraceZeroHermitian ι →ₗ[ℝ] TraceZeroHermitian ι →ₗ[ℝ] ℝ
  symmetric : ∀ rho H K, metric rho H K = metric rho K H
  positive : ∀ rho H, H ≠ 0 → 0 < metric rho H H

/-- Certified channel images of a state and one tangent vector. -/
structure ChannelTangentImage
    (Phi : QuantumChannel ι)
    (rho : FaithfulDensityMatrix ι)
    (H : TraceZeroHermitian ι) where
  state : FaithfulDensityMatrix ι
  tangent : TraceZeroHermitian ι
  state_eq : Phi rho.matrix = state.matrix
  tangent_eq : Phi (H.1 : ComplexMatrix ι) =
    (tangent.1 : ComplexMatrix ι)

/-- Contractivity under every certified CPTP image. -/
def IsMonotoneMetric (G : QuantumMetricFamily ι) : Prop :=
  ∀ (Phi : QuantumChannel ι) (rho : FaithfulDensityMatrix ι)
    (H : TraceZeroHermitian ι) (I : ChannelTangentImage ι Phi rho H),
    G.metric I.state I.tangent I.tangent ≤ G.metric rho H H

/-- A finite-dimensional order-preserving matrix extension of a scalar kernel.

The diagonal law ties `evaluate` to the scalar function.  The final field is
the Löwner-order monotonicity statement on every finite matrix size.  This is
kept distinct from a full functional-calculus theorem.
-/
structure FiniteOrderMonotoneModel (kernel : ℝ → ℝ) where
  evaluate : ∀ n : ℕ,
    PositiveDefiniteMatrix (Fin n) → HermitianMatrix (Fin n)
  diagonal : ∀ (n : ℕ) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i),
    evaluate n (positiveDiagonal (Fin n) d hd) =
      realDiagonalHermitian (Fin n) (fun i ↦ kernel (d i))
  monotone : ∀ (n : ℕ)
      (A B : PositiveDefiniteMatrix (Fin n)),
    Matrix.PosSemidef (B.matrix - A.matrix) →
      Matrix.PosSemidef
        ((evaluate n B : ComplexMatrix (Fin n)) -
          (evaluate n A : ComplexMatrix (Fin n)))

/-- The scalar function admits a finite-dimensional order-monotone extension. -/
def HasFiniteOrderMonotoneModel (kernel : ℝ → ℝ) : Prop :=
  Nonempty (FiniteOrderMonotoneModel kernel)

/--
A normalized symmetric Petz-kernel candidate with a finite order-monotone
surrogate tied to the supplied kernel.  A genuine functional-calculus
operator-monotonicity certificate and Petz classification are not claimed in
this milestone.
-/
structure PetzKernelContract where
  kernel : ℝ → ℝ
  normalized : kernel 1 = 1
  positive : ∀ x, 0 < x → 0 < kernel x
  symmetric : ∀ x, 0 < x → kernel x = x * kernel (x⁻¹)
  finiteOrderMonotone : HasFiniteOrderMonotoneModel kernel

/-- The SLD Fisher form is four times the Bures--Wasserstein form. -/
def sldMetric {rho : PositiveDefiniteMatrix ι}
    (L : LyapunovSolver ι rho) (H K : HermitianMatrix ι) : ℝ :=
  4 * buresWassersteinMetric ι L H K

/-- On diagonal matrices, SLD is exactly the standard finite Fisher form. -/
theorem diagonal_sld_eq_fisher
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) (h k : ι → ℝ) :
    sldMetric ι (diagonalLyapunovSolver ι d hd)
        (realDiagonalHermitian ι h) (realDiagonalHermitian ι k) =
      ∑ i, h i * k i / d i := by
  rw [sldMetric, diagonal_buresWasserstein_eq_quarter_fisher]
  ring

/-- A chosen matrix-logarithm model and an ambient Hermitian extension.

The positive-diagonal law prevents the cone function from being an unrelated
placeholder.  Unitary functional-calculus compatibility remains a later
spectral-theorem milestone.
-/
structure ChosenMatrixLogModel where
  logOnCone : PositiveDefiniteMatrix ι → HermitianMatrix ι
  ambientExtension : HermitianMatrix ι → HermitianMatrix ι
  agreesOnCone : ∀ sigma,
    ambientExtension sigma.toHermitian = logOnCone sigma
  diagonal_log : ∀ (d : ι → ℝ) (hd : ∀ i, 0 < d i),
    logOnCone (positiveDiagonal ι d hd) =
      realDiagonalHermitian ι (fun i ↦ Real.log (d i))

/-- The supplied map is the Fréchet derivative of the chosen log model. -/
def IsChosenLogFrechetDifferential
    (rho : FaithfulDensityMatrix ι) (M : ChosenMatrixLogModel ι)
    (dlog : HermitianMatrix ι →L[ℝ] HermitianMatrix ι) : Prop :=
  HasFDerivAt M.ambientExtension dlog rho.toPositiveDefinite.toHermitian

/--
A proof-carrying Fréchet differential assumption for matrix logarithm at one
state.  The analytic logarithm construction is intentionally not hidden
behind an unrelated proposition.
-/
structure LogDifferentialAssumptionContract
    (rho : FaithfulDensityMatrix ι) where
  model : ChosenMatrixLogModel ι
  dlog : HermitianMatrix ι →L[ℝ] HermitianMatrix ι
  isFrechetDifferential : IsChosenLogFrechetDifferential ι rho model dlog
  tracePairing_symmetric : ∀ H K : HermitianMatrix ι,
    realTrace ι ((dlog H : ComplexMatrix ι) * (K : ComplexMatrix ι)) =
      realTrace ι ((dlog K : ComplexMatrix ι) * (H : ComplexMatrix ι))
  positive : ∀ H : HermitianMatrix ι, H ≠ 0 →
    0 < realTrace ι ((dlog H : ComplexMatrix ι) * (H : ComplexMatrix ι))

/-- The Bogoliubov--Kubo--Mori form from a certified log differential. -/
def bkmMetric {rho : FaithfulDensityMatrix ι}
    (L : LogDifferentialAssumptionContract ι rho)
    (H K : HermitianMatrix ι) : ℝ :=
  realTrace ι ((L.dlog H : ComplexMatrix ι) * (K : ComplexMatrix ι))

theorem bkmMetric_symmetric {rho : FaithfulDensityMatrix ι}
    (L : LogDifferentialAssumptionContract ι rho)
    (H K : HermitianMatrix ι) :
    bkmMetric ι L H K = bkmMetric ι L K H :=
  L.tracePairing_symmetric H K

theorem bkmMetric_pos {rho : FaithfulDensityMatrix ι}
    (L : LogDifferentialAssumptionContract ι rho)
    (H : HermitianMatrix ι)
    (hH : H ≠ 0) : 0 < bkmMetric ι L H H :=
  L.positive H hH

/-- A diagonal log differential, supplied together with its analytic proof. -/
structure DiagonalLogDifferentialAssumptionContract
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) (hmass : ∑ i, d i = 1)
    extends LogDifferentialAssumptionContract ι
      (faithfulDiagonal ι d hd hmass) where
  diagonal_action : ∀ h : ι → ℝ,
    dlog (realDiagonalHermitian ι h) =
      realDiagonalHermitian ι (fun i ↦ h i / d i)

/-- A certified diagonal BKM differential reduces to the Fisher form. -/
theorem diagonal_bkm_eq_fisher
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) (hmass : ∑ i, d i = 1)
    (L : DiagonalLogDifferentialAssumptionContract ι d hd hmass)
    (h k : ι → ℝ) :
    bkmMetric ι L.toLogDifferentialAssumptionContract
        (realDiagonalHermitian ι h) (realDiagonalHermitian ι k) =
      ∑ i, h i * k i / d i := by
  rw [bkmMetric, L.diagonal_action, realTrace_realDiagonal_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/--
The mixture/exponential duality identity required by the
Grasselli--Streater characterization.  It is data, not a global uniqueness
claim.
-/
structure DualConnectionContract (G : QuantumMetricFamily ι) where
  /-- Supplied directional-derivative data; analytic derivation is external. -/
  metricDirectionalDerivativeAssumption : FaithfulDensityMatrix ι →
    TraceZeroHermitian ι → TraceZeroHermitian ι →
      TraceZeroHermitian ι → ℝ
  mixtureChristoffel : FaithfulDensityMatrix ι →
    TraceZeroHermitian ι → TraceZeroHermitian ι →
      TraceZeroHermitian ι
  exponentialChristoffel : FaithfulDensityMatrix ι →
    TraceZeroHermitian ι → TraceZeroHermitian ι →
      TraceZeroHermitian ι
  duality : ∀ rho X Y Z,
    metricDirectionalDerivativeAssumption rho X Y Z =
      G.metric rho (mixtureChristoffel rho X Y) Z +
        G.metric rho Y (exponentialChristoffel rho X Z)

/--
Concrete input data witnessing that two metric families differ at a
noncommuting faithful state/tangent pair.
-/
structure NoncommutativeMetricSeparationWitness
    (G₁ G₂ : QuantumMetricFamily (Fin 2)) where
  state : FaithfulDensityMatrix (Fin 2)
  tangent : TraceZeroHermitian (Fin 2)
  noncommuting :
    state.matrix * (tangent.1 : ComplexMatrix (Fin 2)) ≠
      (tangent.1 : ComplexMatrix (Fin 2)) * state.matrix
  different : G₁.metric state tangent tangent ≠
    G₂.metric state tangent tangent

/-- A supplied noncommuting witness rules out equality of the two metrics. -/
theorem metric_ne_of_separationWitness
    {G₁ G₂ : QuantumMetricFamily (Fin 2)}
    (W : NoncommutativeMetricSeparationWitness G₁ G₂) : G₁ ≠ G₂ := by
  intro h
  subst G₂
  exact W.different rfl

/-- In particular, a supplied noncommuting SLD/BKM witness separates them. -/
theorem sld_ne_bkm_of_noncommutativeWitness
    {SLD BKM : QuantumMetricFamily (Fin 2)}
    (W : NoncommutativeMetricSeparationWitness SLD BKM) : SLD ≠ BKM :=
  metric_ne_of_separationWitness W

end
end InformationGeometry
end LeanPlayground

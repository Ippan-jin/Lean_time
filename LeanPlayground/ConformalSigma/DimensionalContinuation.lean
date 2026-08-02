/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConformalSigma.Bosonic
import LeanPlayground.TwoTime.CurvedBackground

/-!
# Formal continuation to the worldline equations

The natural-number worldvolume dimension and the real continuation parameter
are deliberately distinct.  Evaluation at `s = 0` is therefore a chosen
algebraic continuation of renormalized target data, not an analytic limit of
manifolds of varying dimension.

The zero-dimensional evaluation is converted to the proof-carrying curved
two-time background.  This exposes the normalized and Bars-normalized
`𝔰𝔭(2, ℝ)` bracket relations without asserting a finite linear `Sp2R` action
on a curved cotangent bundle.
-/

namespace LeanPlayground
namespace ConformalSigma

open ContinuousLinearMap
open LinearMap (BilinForm)

universe u

noncomputable section

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace VectorField

/-- Scalar multiplication of a certified vector field. -/
def scale (c : ℝ) (X : VectorField V) : VectorField V where
  toFun := fun x ↦ c • X x
  derivative := fun x ↦ c • X.derivative x
  hasFDerivAt := fun x ↦ (X.hasFDerivAt x).const_smul c

@[simp]
theorem scale_apply (c : ℝ) (X : VectorField V) (x : V) :
    X.scale c x = c • X x :=
  rfl

@[simp]
theorem scale_derivative (c : ℝ) (X : VectorField V) (x : V) :
    (X.scale c).derivative x = c • X.derivative x :=
  rfl

end VectorField

/-- The metric Lie derivative is linear in the vector field. -/
theorem lieDerivativeMetric_scale
    (G : AffinePseudoMetric V) (X : VectorField V)
    (c : ℝ) (x u w : V) :
    lieDerivativeMetric G (X.scale c) x u w =
      c * lieDerivativeMetric G X x u w := by
  simp [lieDerivativeMetric]
  ring

/-- Renormalized target data at a real formal dimension parameter `s`. -/
structure RenormalizedTargetConditions
    (s : ℝ) (V : Type u)
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  metric : AffinePseudoMetric V
  vector : VectorField V
  potential : ScalarField V
  scalarPotential : ScalarField V
  metric_homothetic :
    ∀ x u w,
      lieDerivativeMetric metric vector x u w =
        (2 * (1 - s)) * metric.form x u w
  vector_exact :
    ∀ x u,
      metric.form x (vector x) u =
        (1 / 2 : ℝ) * potential.directionalDerivative x u
  potential_weight :
    ∀ x,
      potential.directionalDerivative x (vector x) =
        (2 * (1 - s)) * potential x
  scalarPotential_weight :
    ∀ x,
      scalarPotential.directionalDerivative x (vector x) =
        (-2 * (s + 1)) * scalarPotential x

namespace RenormalizedTargetConditions

/--
Package a weight-one closed homothety and a weight-minus-two scalar potential
as the formal `s = 0` target equations.
-/
def ofClosedHomothety
    (H : ClosedHomothety V) (U : ScalarField V)
    (hU :
      ∀ x,
        U.directionalDerivative x (H.vector x) = -2 * U x) :
    RenormalizedTargetConditions 0 V where
  metric := H.metric
  vector := H.vector
  potential := H.potential
  scalarPotential := U
  metric_homothetic := by
    intro x u w
    simpa using H.homothetic x u w
  vector_exact := H.exact
  potential_weight := by
    intro x
    simpa using H.weight x
  scalarPotential_weight := by
    intro x
    simpa using hU x

/--
Renormalize a positive-dimensional target by
`V = -v` and `W = -4p𝒱`.

The nonzero-dimensional hypothesis prevents this constructor from being used
as a disguised direct substitution into the unrenormalized `p = 0` equations.
-/
def ofBosonic
    (p : ℕ) (hp : p ≠ 0)
    (target : BosonicTargetConditions p V) :
    RenormalizedTargetConditions (p : ℝ) V where
  metric := target.metric
  vector := target.vector.scale (-1)
  potential :=
    target.curvaturePotential.scale (-4 * (p : ℝ))
  scalarPotential := target.interactionPotential
  metric_homothetic := by
    intro x u w
    rw [lieDerivativeMetric_scale, target.metric_homothetic]
    ring
  vector_exact := by
    have _hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
    intro x u
    calc
      target.metric.form x (target.vector.scale (-1) x) u =
          -target.metric.form x (target.vector x) u := by
            simp [VectorField.scale]
      _ = -((2 * (p : ℝ)) *
          target.curvaturePotential.directionalDerivative x u) := by
            rw [target.vector_exact]
      _ = (1 / 2 : ℝ) *
          (target.curvaturePotential.scale
            (-4 * (p : ℝ))).directionalDerivative x u := by
            simp [ScalarField.scale, ScalarField.directionalDerivative]
            ring
  potential_weight := by
    intro x
    calc
      (target.curvaturePotential.scale
          (-4 * (p : ℝ))).directionalDerivative x
          (target.vector.scale (-1) x) =
          (-4 * (p : ℝ)) *
            (-target.curvaturePotential.directionalDerivative x
              (target.vector x)) := by
            simp [ScalarField.scale, VectorField.scale,
              ScalarField.directionalDerivative]
      _ = (-4 * (p : ℝ)) *
          (-((2 * ((p : ℝ) - 1)) *
            target.curvaturePotential x)) := by
            rw [target.curvaturePotential_weight]
      _ = (2 * (1 - (p : ℝ))) *
          (target.curvaturePotential.scale (-4 * (p : ℝ)) x) := by
            simp [ScalarField.scale]
            ring
  scalarPotential_weight := by
    intro x
    calc
      target.interactionPotential.directionalDerivative x
          (target.vector.scale (-1) x) =
          -target.interactionPotential.directionalDerivative x
            (target.vector x) := by
            simp [VectorField.scale, ScalarField.directionalDerivative]
      _ = -((2 * ((p : ℝ) + 1)) *
          target.interactionPotential x) := by
            rw [target.interaction_weight]
      _ = (-2 * ((p : ℝ) + 1)) *
          target.interactionPotential x := by ring

/-- The weight-one closed homothety contained in the `s = 0` equations. -/
def toClosedHomothety
    (target : RenormalizedTargetConditions 0 V) :
    ClosedHomothety V where
  metric := target.metric
  vector := target.vector
  potential := target.potential
  homothetic := by
    intro x u w
    simpa using target.metric_homothetic x u w
  exact := target.vector_exact
  weight := by
    intro x
    simpa using target.potential_weight x

end RenormalizedTargetConditions

/--
A selected real family of renormalized target equations together with its
agreement with physical positive-dimensional models.
-/
structure FormalDimensionalContinuation
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  family : ∀ s : ℝ, RenormalizedTargetConditions s V
  physicalTarget :
    ∀ p : ℕ, p ≠ 0 → BosonicTargetConditions p V
  agrees_at_physical_dimension :
    ∀ (p : ℕ) (hp : p ≠ 0),
      family (p : ℝ) =
        RenormalizedTargetConditions.ofBosonic p hp
          (physicalTarget p hp)

namespace FormalDimensionalContinuation

/-- Formal worldline data are obtained by evaluating the selected family. -/
def atZero (continuation : FormalDimensionalContinuation V) :
    RenormalizedTargetConditions 0 V :=
  continuation.family 0

theorem atZero_metric_homothetic
    (continuation : FormalDimensionalContinuation V) (x u w : V) :
    lieDerivativeMetric continuation.atZero.metric
        continuation.atZero.vector x u w =
      2 * continuation.atZero.metric.form x u w := by
  simpa using continuation.atZero.metric_homothetic x u w

theorem atZero_vector_exact
    (continuation : FormalDimensionalContinuation V) (x u : V) :
    continuation.atZero.metric.form x
        (continuation.atZero.vector x) u =
      (1 / 2 : ℝ) *
        continuation.atZero.potential.directionalDerivative x u :=
  continuation.atZero.vector_exact x u

theorem atZero_potential_weight
    (continuation : FormalDimensionalContinuation V) (x : V) :
    continuation.atZero.potential.directionalDerivative x
        (continuation.atZero.vector x) =
      2 * continuation.atZero.potential x := by
  simpa using continuation.atZero.potential_weight x

theorem atZero_scalarPotential_weight
    (continuation : FormalDimensionalContinuation V) (x : V) :
    continuation.atZero.scalarPotential.directionalDerivative x
        (continuation.atZero.vector x) =
      -2 * continuation.atZero.scalarPotential x := by
  simpa using continuation.atZero.scalarPotential_weight x

/-- The selected `s = 0` equations form a closed homothety. -/
def atZeroClosedHomothety
    (continuation : FormalDimensionalContinuation V) :
    ClosedHomothety V :=
  continuation.atZero.toClosedHomothety

end FormalDimensionalContinuation

namespace RenormalizedTargetConditions

variable [FiniteDimensional ℝ V]

/--
Directional derivative of the inverse metric in affine coordinates.

This is the algebraic identity
`D(G⁻¹)[u] = -G⁻¹ (DG[u]) G⁻¹`.
-/
def inverseMetricDerivative
    (target : RenormalizedTargetConditions 0 V) (x : V) :
    V →ₗ[ℝ] BilinForm ℝ (Module.Dual ℝ V) where
  toFun u :=
    -((ContinuousBilinForm.toBilinForm
      (target.metric.field.derivative x u)).comp
        (target.metric.lowerEquiv x).symm.toLinearMap
        (target.metric.lowerEquiv x).symm.toLinearMap)
  map_add' u w := by
    ext p q
    simp
    abel
  map_smul' c u := by
    ext p q
    simp

@[simp]
theorem inverseMetricDerivative_apply
    (target : RenormalizedTargetConditions 0 V)
    (x u : V) (p q : Module.Dual ℝ V) :
    target.inverseMetricDerivative x u p q =
      -target.metric.field.derivative x u
        ((target.metric.lowerEquiv x).symm p)
        ((target.metric.lowerEquiv x).symm q) :=
  rfl

/--
The extra inverse-metric and scalar-potential data needed by the curved
Hamiltonian contract.
-/
def toClosedHomothetySp2Contract
    (target : RenormalizedTargetConditions 0 V) :
    TwoTime.CurvedSp2Background.ClosedHomothetySp2Contract
      target.toClosedHomothety where
  scalarPotential := target.scalarPotential
  inverseMetricDerivative := target.inverseMetricDerivative
  inverseMetricLieDerivative := by
    intro x p
    rw [WeightedClosedHomothety.inverseLieDerivative_apply]
    simp only [inverseMetricDerivative_apply, lieDerivativeMetric]
    simp only [toClosedHomothety]
    have hlower :=
      target.metric.lowerEquiv_symm_apply x p
        (target.vector.derivative x
          ((target.metric.lowerEquiv x).symm p))
    have hlower' :=
      target.metric.lowerEquiv_symm_apply x p
        (target.vector.derivative x
          ((target.metric.lowerEquiv x).symm p))
    rw [target.metric.form_symmetric] at hlower
    rw [hlower, hlower']
    ring
  scalarPotential_weight := by
    intro x
    simpa [ScalarField.directionalDerivative] using
      target.scalarPotential_weight x

/-- Convert the formal worldline equations into the curved 2T contract. -/
def toCurvedSp2Background
    (target : RenormalizedTargetConditions 0 V) :
    TwoTime.CurvedSp2Background V :=
  TwoTime.CurvedSp2Background.ofClosedHomothety
    target.toClosedHomothety target.toClosedHomothetySp2Contract

end RenormalizedTargetConditions

namespace FormalDimensionalContinuation

variable [FiniteDimensional ℝ V]

/-- Curved two-time background selected by the formal `s = 0` evaluation. -/
def atZeroCurvedSp2Background
    (continuation : FormalDimensionalContinuation V) :
    TwoTime.CurvedSp2Background V :=
  continuation.atZero.toCurvedSp2Background

/-- First normalized curved `𝔰𝔭(2, ℝ)` relation at formal dimension zero. -/
theorem atZero_bracket_q11_q22
    (continuation : FormalDimensionalContinuation V)
    (z : TwoTime.CotangentPhasePoint V) :
    TwoTime.CurvedSp2Background.chargeBracket
        TwoTime.CurvedSp2Background.dq11
        TwoTime.CurvedSp2Background.dq22
        continuation.atZeroCurvedSp2Background z =
      2 * TwoTime.CurvedSp2Background.q12
        continuation.atZeroCurvedSp2Background z :=
  TwoTime.CurvedSp2Background.bracket_q11_q22
    continuation.atZeroCurvedSp2Background z

/-- Second normalized curved `𝔰𝔭(2, ℝ)` relation at formal dimension zero. -/
theorem atZero_bracket_q11_q12
    (continuation : FormalDimensionalContinuation V)
    (z : TwoTime.CotangentPhasePoint V) :
    TwoTime.CurvedSp2Background.chargeBracket
        TwoTime.CurvedSp2Background.dq11
        TwoTime.CurvedSp2Background.dq12
        continuation.atZeroCurvedSp2Background z =
      TwoTime.CurvedSp2Background.q11
        continuation.atZeroCurvedSp2Background z :=
  TwoTime.CurvedSp2Background.bracket_q11_q12
    continuation.atZeroCurvedSp2Background z

/-- Third normalized curved `𝔰𝔭(2, ℝ)` relation at formal dimension zero. -/
theorem atZero_bracket_q22_q12
    (continuation : FormalDimensionalContinuation V)
    (z : TwoTime.CotangentPhasePoint V) :
    TwoTime.CurvedSp2Background.chargeBracket
        TwoTime.CurvedSp2Background.dq22
        TwoTime.CurvedSp2Background.dq12
        continuation.atZeroCurvedSp2Background z =
      -TwoTime.CurvedSp2Background.q22
        continuation.atZeroCurvedSp2Background z :=
  TwoTime.CurvedSp2Background.bracket_q22_q12
    continuation.atZeroCurvedSp2Background z

/-- Bars-normalized first curved bracket relation at formal dimension zero. -/
theorem atZero_bars_bracket_q11_q22
    (continuation : FormalDimensionalContinuation V)
    (z : TwoTime.CotangentPhasePoint V) :
    TwoTime.CurvedSp2Background.chargeBracket
        TwoTime.CurvedSp2Background.dBarsQ11
        TwoTime.CurvedSp2Background.dBarsQ22
        continuation.atZeroCurvedSp2Background z =
      4 * TwoTime.CurvedSp2Background.barsQ12
        continuation.atZeroCurvedSp2Background z :=
  TwoTime.CurvedSp2Background.bars_bracket_q11_q22
    continuation.atZeroCurvedSp2Background z

/-- Bars-normalized second curved bracket relation at formal dimension zero. -/
theorem atZero_bars_bracket_q11_q12
    (continuation : FormalDimensionalContinuation V)
    (z : TwoTime.CotangentPhasePoint V) :
    TwoTime.CurvedSp2Background.chargeBracket
        TwoTime.CurvedSp2Background.dBarsQ11
        TwoTime.CurvedSp2Background.dBarsQ12
        continuation.atZeroCurvedSp2Background z =
      2 * TwoTime.CurvedSp2Background.barsQ11
        continuation.atZeroCurvedSp2Background z :=
  TwoTime.CurvedSp2Background.bars_bracket_q11_q12
    continuation.atZeroCurvedSp2Background z

/-- Bars-normalized third curved bracket relation at formal dimension zero. -/
theorem atZero_bars_bracket_q22_q12
    (continuation : FormalDimensionalContinuation V)
    (z : TwoTime.CotangentPhasePoint V) :
    TwoTime.CurvedSp2Background.chargeBracket
        TwoTime.CurvedSp2Background.dBarsQ22
        TwoTime.CurvedSp2Background.dBarsQ12
        continuation.atZeroCurvedSp2Background z =
      -2 * TwoTime.CurvedSp2Background.barsQ22
        continuation.atZeroCurvedSp2Background z :=
  TwoTime.CurvedSp2Background.bars_bracket_q22_q12
    continuation.atZeroCurvedSp2Background z

end FormalDimensionalContinuation

end

end ConformalSigma
end LeanPlayground

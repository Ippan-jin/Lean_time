/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConformalSigma.Geometry
import LeanPlayground.ConformalSigma.Worldvolume

/-!
# Bosonic conformal sigma models

The four Sezgin--Tanii target residuals are defined explicitly in this file.
Their vanishing is proved from `BosonicTargetConditions`; it is not included
as an opaque action-invariance assumption.

Analytic integration-by-parts work is isolated in
`BosonicConformalVariationContract`.  The contract identifies the derivative
of the actual sigma action with the integral of a divergence plus a linear
contraction of the four residuals.  Consequently, invariance is derived from
the target equations and Stokes' theorem.
-/

namespace LeanPlayground
namespace ConformalSigma

open LinearMap (BilinForm)
open MeasureTheory

universe u v w

noncomputable section

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace ScalarField

/-- Scalar multiplication of a certified scalar field. -/
def scale (c : ℝ) (f : ScalarField V) : ScalarField V where
  toFun := fun x ↦ c * f x
  derivative := fun x ↦ c • f.derivative x
  hasFDerivAt := fun x ↦ (f.hasFDerivAt x).const_smul c

@[simp]
theorem scale_apply (c : ℝ) (f : ScalarField V) (x : V) :
    f.scale c x = c * f x :=
  rfl

@[simp]
theorem scale_directionalDerivative
    (c : ℝ) (f : ScalarField V) (x u : V) :
    (f.scale c).directionalDerivative x u =
      c * f.directionalDerivative x u := by
  simp [scale, directionalDerivative]

end ScalarField

/-- Target fields before imposing the conformal-weight equations. -/
structure BosonicTargetData
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  metric : AffinePseudoMetric V
  vector : VectorField V
  curvaturePotential : ScalarField V
  interactionPotential : ScalarField V

/--
The four target-space equations for a conformal sigma model on a
`(p + 1)`-dimensional worldvolume.
-/
structure BosonicTargetConditions
    (p : ℕ) (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    extends BosonicTargetData V where
  metric_homothetic :
    ∀ x u w,
      lieDerivativeMetric metric vector x u w =
        (2 * ((p : ℝ) - 1)) * metric.form x u w
  vector_exact :
    ∀ x u,
      metric.form x (vector x) u =
        (2 * (p : ℝ)) *
          curvaturePotential.directionalDerivative x u
  interaction_weight :
    ∀ x,
      interactionPotential.directionalDerivative x (vector x) =
        (2 * ((p : ℝ) + 1)) * interactionPotential x
  curvaturePotential_weight :
    ∀ x,
      curvaturePotential.directionalDerivative x (vector x) =
        (2 * ((p : ℝ) - 1)) * curvaturePotential x

namespace BosonicTargetData

/-- Residual of `ℒ_v G = 2(p-1)G`. -/
def metricResidual (p : ℕ) (target : BosonicTargetData V)
    (x u w : V) : ℝ :=
  lieDerivativeMetric target.metric target.vector x u w -
    (2 * ((p : ℝ) - 1)) * target.metric.form x u w

/-- Residual of `v♭ = 2p d𝒱`. -/
def exactResidual (p : ℕ) (target : BosonicTargetData V)
    (x u : V) : ℝ :=
  target.metric.form x (target.vector x) u -
    (2 * (p : ℝ)) *
      target.curvaturePotential.directionalDerivative x u

/-- Residual of `v(U) = 2(p+1)U`. -/
def interactionWeightResidual (p : ℕ) (target : BosonicTargetData V)
    (x : V) : ℝ :=
  target.interactionPotential.directionalDerivative x (target.vector x) -
    (2 * ((p : ℝ) + 1)) * target.interactionPotential x

/-- Residual of `v(𝒱) = 2(p-1)𝒱`. -/
def curvatureWeightResidual (p : ℕ) (target : BosonicTargetData V)
    (x : V) : ℝ :=
  target.curvaturePotential.directionalDerivative x (target.vector x) -
    (2 * ((p : ℝ) - 1)) * target.curvaturePotential x

end BosonicTargetData

namespace BosonicTargetConditions

variable {p : ℕ}

@[simp]
theorem metricResidual_eq_zero
    (target : BosonicTargetConditions p V) (x u w : V) :
    target.toBosonicTargetData.metricResidual p x u w = 0 := by
  simp [BosonicTargetData.metricResidual, target.metric_homothetic]

@[simp]
theorem exactResidual_eq_zero
    (target : BosonicTargetConditions p V) (x u : V) :
    target.toBosonicTargetData.exactResidual p x u = 0 := by
  unfold BosonicTargetData.exactResidual
  rw [target.vector_exact]
  ring

@[simp]
theorem interactionWeightResidual_eq_zero
    (target : BosonicTargetConditions p V) (x : V) :
    target.toBosonicTargetData.interactionWeightResidual p x = 0 := by
  simp [BosonicTargetData.interactionWeightResidual,
    target.interaction_weight]

@[simp]
theorem curvatureWeightResidual_eq_zero
    (target : BosonicTargetConditions p V) (x : V) :
    target.toBosonicTargetData.curvatureWeightResidual p x = 0 := by
  simp [BosonicTargetData.curvatureWeightResidual,
    target.curvaturePotential_weight]

/--
A weight-`p-1` closed homothety gives the bosonic target equations for
`p ≠ 0`, with `𝒱 = W/(4p)` and zero interaction potential.
-/
def ofWeightedClosedHomothety
    (p : ℕ) (hp : p ≠ 0)
    (H : WeightedClosedHomothety V ((p : ℝ) - 1)) :
    BosonicTargetConditions p V where
  metric := H.metric
  vector := H.vector
  curvaturePotential :=
    H.potential.scale (1 / (4 * (p : ℝ)))
  interactionPotential := ScalarField.const 0
  metric_homothetic := H.homothetic
  vector_exact := by
    intro x u
    rw [H.exact]
    simp only [ScalarField.scale_directionalDerivative]
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
    field_simp
    ring
  interaction_weight := by simp
  curvaturePotential_weight := by
    intro x
    simp only [ScalarField.scale_directionalDerivative,
      ScalarField.scale_apply, H.weight]
    ring

/--
For `p = 1`, zero target vector and zero potentials solve the target
conditions for any affine pseudo-metric without division by `p`.
-/
def pOneTrivial (metric : AffinePseudoMetric V) :
    BosonicTargetConditions 1 V where
  metric := metric
  vector := VectorField.const 0
  curvaturePotential := ScalarField.const 0
  interactionPotential := ScalarField.const 0
  metric_homothetic := by
    intro x u w
    simp [lieDerivativeMetric, VectorField.const]
  vector_exact := by simp [VectorField.const]
  interaction_weight := by simp [VectorField.const]
  curvaturePotential_weight := by simp [VectorField.const]

end BosonicTargetConditions

/--
A sigma-model field in the abstract worldvolume chart, together with its
worldvolume differential.
-/
structure SigmaField
    (World : Type v) (TWorld : World → Type w)
    (V : Type u) [∀ x, AddCommGroup (TWorld x)]
    [∀ x, Module ℝ (TWorld x)]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  toFun : World → V
  differential : ∀ x, TWorld x →ₗ[ℝ] V

namespace SigmaField

instance
    {World : Type v} {TWorld : World → Type w}
    [∀ x, AddCommGroup (TWorld x)] [∀ x, Module ℝ (TWorld x)] :
    CoeFun (SigmaField World TWorld V) fun _ ↦ World → V :=
  ⟨SigmaField.toFun⟩

end SigmaField

variable
    {p : ℕ} {World : Type v} {TWorld : World → Type w}
    [∀ x, AddCommGroup (TWorld x)] [∀ x, Module ℝ (TWorld x)]
    [MeasurableSpace World]

/-- Pull back the target metric along a sigma field. -/
def pullbackMetric
    (target : BosonicTargetData V)
    (φ : SigmaField World TWorld V) (x : World) :
    BilinForm ℝ (TWorld x) :=
  (target.metric.algebraicForm (φ x)).comp
    (φ.differential x) (φ.differential x)

/-- The kinetic contraction `hⁱʲ G_ab ∂ᵢφᵃ ∂ⱼφᵇ`. -/
def kineticDensity
    (world : WorldvolumeGeometry p World TWorld)
    (target : BosonicTargetData V)
    (φ : SigmaField World TWorld V) (x : World) : ℝ :=
  world.metricTrace x (pullbackMetric target φ x)

/-- Bosonic sigma-model Lagrangian density inside the overall `-1/2`. -/
def bosonicLagrangianDensity
    (world : WorldvolumeGeometry p World TWorld)
    (target : BosonicTargetData V)
    (φ : SigmaField World TWorld V) (x : World) : ℝ :=
  kineticDensity world target φ x +
    world.scalarCurvature x * target.curvaturePotential (φ x) +
    target.interactionPotential (φ x)

/-- The global bosonic sigma action. -/
def sigmaAction
    (world : WorldvolumeGeometry p World TWorld)
    (target : BosonicTargetData V)
    (φ : SigmaField World TWorld V) : ℝ :=
  -(1 / 2 : ℝ) *
    world.integrate (bosonicLagrangianDensity world target φ)

/-- Infinitesimal conformal transformation of the target-valued field. -/
def conformalFieldVariation
    (target : BosonicTargetData V)
    (φ : SigmaField World TWorld V)
    {world : WorldvolumeGeometry p World TWorld}
    (ck : ConformalKillingData world) (x : World) : V :=
  φ.differential x (ck.vector x) +
    ck.omega x • target.vector (φ x)

/--
The coefficient fields multiplying the four target residuals in the local
variation formula.  They are exposed so that no target equation is hidden
inside the proof contract.
-/
structure BosonicResidualContraction where
  metricLeft : World → V
  metricRight : World → V
  exactDirection : World → V
  metricCoefficient : WorldvolumeScalar World
  exactCoefficient : WorldvolumeScalar World
  interactionCoefficient : WorldvolumeScalar World
  curvatureCoefficient : WorldvolumeScalar World

namespace BosonicResidualContraction

/-- Explicit linear contraction of all four Sezgin--Tanii residuals. -/
def density
    (coeff : BosonicResidualContraction
      (World := World) (V := V))
    (target : BosonicTargetData V)
    (φ : SigmaField World TWorld V)
    (p : ℕ) (x : World) : ℝ :=
  coeff.metricCoefficient x *
      target.metricResidual p (φ x)
        (coeff.metricLeft x) (coeff.metricRight x) +
    coeff.exactCoefficient x *
      target.exactResidual p (φ x) (coeff.exactDirection x) +
    coeff.interactionCoefficient x *
      target.interactionWeightResidual p (φ x) +
    coeff.curvatureCoefficient x *
      target.curvatureWeightResidual p (φ x)

omit [MeasurableSpace World] in
@[simp]
theorem density_eq_zero
    (coeff : BosonicResidualContraction
      (World := World) (V := V))
    (target : BosonicTargetConditions p V)
    (φ : SigmaField World TWorld V) (x : World) :
    coeff.density target.toBosonicTargetData φ p x = 0 := by
  simp [density]

end BosonicResidualContraction

/--
The local analytic calculation for a one-parameter conformal deformation.

The final invariance statement is intentionally absent.  This contract only
certifies the infinitesimal field deformation and the local
divergence-plus-residual decomposition of the derivative of the actual
global action.
-/
structure BosonicConformalVariationContract
    (world : WorldvolumeGeometry p World TWorld)
    (target : BosonicTargetConditions p V)
    (φ : SigmaField World TWorld V)
    (ck : ConformalKillingData world) where
  deformation : ℝ → SigmaField World TWorld V
  deformation_zero : deformation 0 = φ
  deformation_hasDerivAt :
    ∀ x,
      HasDerivAt (fun t ↦ deformation t x)
        (conformalFieldVariation target.toBosonicTargetData φ ck x) 0
  residualContraction :
    BosonicResidualContraction (World := World) (V := V)
  boundaryCurrent : WorldvolumeVector World TWorld
  actionDerivative : ℝ
  action_hasDerivAt :
    HasDerivAt
      (fun t ↦ sigmaAction world target.toBosonicTargetData (deformation t))
      actionDerivative 0
  actionDerivative_eq_localIntegral :
    actionDerivative =
      world.integrate
        (fun x ↦
          world.divergence boundaryCurrent x +
            residualContraction.density
              target.toBosonicTargetData φ p x)

namespace BosonicConformalVariationContract

theorem actionDerivative_eq_boundaryFlux
    {world : WorldvolumeGeometry p World TWorld}
    {target : BosonicTargetConditions p V}
    {φ : SigmaField World TWorld V}
    {ck : ConformalKillingData world}
    (variation : BosonicConformalVariationContract world target φ ck) :
    variation.actionDerivative =
      world.boundaryFlux variation.boundaryCurrent := by
  rw [variation.actionDerivative_eq_localIntegral]
  have hfun :
      (fun x ↦
        world.divergence variation.boundaryCurrent x +
          variation.residualContraction.density
            target.toBosonicTargetData φ p x) =
        world.divergence variation.boundaryCurrent := by
    funext x
    rw [variation.residualContraction.density_eq_zero target φ x]
    ring
  rw [hfun, world.integrate_divergence]

/-- Zero boundary flux makes the global action derivative vanish. -/
theorem actionDerivative_eq_zero_of_boundary
    {world : WorldvolumeGeometry p World TWorld}
    {target : BosonicTargetConditions p V}
    {φ : SigmaField World TWorld V}
    {ck : ConformalKillingData world}
    (variation : BosonicConformalVariationContract world target φ ck)
    (hboundary :
      HasZeroBoundaryFlux world variation.boundaryCurrent) :
    variation.actionDerivative = 0 := by
  rw [variation.actionDerivative_eq_boundaryFlux, hboundary]

/-- The action is infinitesimally conformally invariant at zero flux. -/
theorem action_hasDerivAt_zero_of_boundary
    {world : WorldvolumeGeometry p World TWorld}
    {target : BosonicTargetConditions p V}
    {φ : SigmaField World TWorld V}
    {ck : ConformalKillingData world}
    (variation : BosonicConformalVariationContract world target φ ck)
    (hboundary :
      HasZeroBoundaryFlux world variation.boundaryCurrent) :
    HasDerivAt
      (fun t ↦
        sigmaAction world target.toBosonicTargetData
          (variation.deformation t))
      0 0 := by
  simpa [variation.actionDerivative_eq_zero_of_boundary hboundary] using
    variation.action_hasDerivAt

/-- Every closed worldvolume satisfies the boundary hypothesis. -/
theorem action_hasDerivAt_zero_of_closed
    {world : WorldvolumeGeometry p World TWorld}
    {target : BosonicTargetConditions p V}
    {φ : SigmaField World TWorld V}
    {ck : ConformalKillingData world}
    (variation : BosonicConformalVariationContract world target φ ck)
    (closed : ClosedWorldvolume world) :
    HasDerivAt
      (fun t ↦
        sigmaAction world target.toBosonicTargetData
          (variation.deformation t))
      0 0 :=
  variation.action_hasDerivAt_zero_of_boundary
    (closed.hasZeroBoundaryFlux variation.boundaryCurrent)

end BosonicConformalVariationContract

end

end ConformalSigma
end LeanPlayground

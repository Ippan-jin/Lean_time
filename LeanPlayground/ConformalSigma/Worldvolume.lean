/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib

/-!
# Proof-carrying worldvolume geometry

This file records the geometric input needed by the conformal sigma-model
formalization.  It deliberately does not construct a Levi-Civita connection
or curvature tensor from a metric.  Instead, a concrete worldvolume supplies
those objects together with their compatibility laws.

The global integration API uses an honest `MeasureTheory.Measure`.  Stokes'
theorem is an explicit field of the contract, so boundary hypotheses remain
visible in all subsequent invariance theorems.
-/

namespace LeanPlayground
namespace ConformalSigma

open LinearMap (BilinForm)
open MeasureTheory

universe u v

/-- A scalar field on a worldvolume. -/
abbrev WorldvolumeScalar (World : Type u) :=
  World → ℝ

/-- A section of the chosen tangent-space family. -/
abbrev WorldvolumeVector (World : Type u) (TWorld : World → Type v) :=
  ∀ x, TWorld x

/--
A proof-carrying pseudo-Riemannian worldvolume contract.

`p` is the spatial worldvolume dimension, so each tangent space has declared
dimension `p + 1`.  The metric trace is kept as a primitive operation because
the implementation is independent of a choice of frame.
-/
structure WorldvolumeGeometry
    (p : ℕ) (World : Type u) (TWorld : World → Type v)
    [∀ x, AddCommGroup (TWorld x)] [∀ x, Module ℝ (TWorld x)]
    [MeasurableSpace World] where
  finiteDimensional : ∀ x, FiniteDimensional ℝ (TWorld x)
  tangent_finrank : ∀ x, Module.finrank ℝ (TWorld x) = p + 1
  metric : ∀ x, BilinForm ℝ (TWorld x)
  metric_symmetric : ∀ x, (metric x).IsSymm
  lowerEquiv : ∀ x, TWorld x ≃ₗ[ℝ] Module.Dual ℝ (TWorld x)
  lowerEquiv_apply :
    ∀ x u w, lowerEquiv x u w = metric x u w
  inverseMetric : ∀ x, BilinForm ℝ (Module.Dual ℝ (TWorld x))
  inverseMetric_lower :
    ∀ x u w,
      inverseMetric x (lowerEquiv x u) (lowerEquiv x w) =
        metric x u w
  covariantDerivative :
    WorldvolumeVector World TWorld →
      ∀ x, TWorld x →ₗ[ℝ] TWorld x
  lieBracket :
    WorldvolumeVector World TWorld →
      WorldvolumeVector World TWorld →
        WorldvolumeVector World TWorld
  directionalDerivative :
    WorldvolumeVector World TWorld →
      WorldvolumeScalar World →
        WorldvolumeScalar World
  torsion_free :
    ∀ X Y x,
      covariantDerivative Y x (X x) -
          covariantDerivative X x (Y x) =
        lieBracket X Y x
  metric_compatible :
    ∀ X Y Z x,
      directionalDerivative X
          (fun y ↦ metric y (Y y) (Z y)) x =
        metric x (covariantDerivative Y x (X x)) (Z x) +
          metric x (Y x) (covariantDerivative Z x (X x))
  ricci : ∀ x, BilinForm ℝ (TWorld x)
  ricci_symmetric : ∀ x, (ricci x).IsSymm
  scalarCurvature : WorldvolumeScalar World
  metricTrace : ∀ x, BilinForm ℝ (TWorld x) →ₗ[ℝ] ℝ
  scalarCurvature_eq_trace :
    ∀ x, metricTrace x (ricci x) = scalarCurvature x
  laplacian : WorldvolumeScalar World → WorldvolumeScalar World
  divergence :
    WorldvolumeVector World TWorld → WorldvolumeScalar World
  volumeMeasure : Measure World
  boundaryFlux : WorldvolumeVector World TWorld → ℝ
  divergenceTheorem :
    ∀ J,
      ∫ x, divergence J x ∂volumeMeasure = boundaryFlux J
  /--
  The contracted-Bianchi consequence used for conformal Killing data.

  This law is recorded at the geometric-contract boundary: proving it from a
  concrete connection and curvature is the responsibility of a concrete
  worldvolume implementation.
  -/
  conformalBianchi :
    ∀ (ξ : WorldvolumeVector World TWorld) (Ω : WorldvolumeScalar World),
      (∀ x u w,
        metric x (covariantDerivative ξ x u) w +
            metric x (covariantDerivative ξ x w) u =
          4 * Ω x * metric x u w) →
      ∀ x,
        (p : ℝ) * laplacian Ω x +
            scalarCurvature x * Ω x +
            (1 / 4 : ℝ) *
              directionalDerivative ξ scalarCurvature x =
          0

namespace WorldvolumeGeometry

variable
    {p : ℕ} {World : Type u} {TWorld : World → Type v}
    [∀ x, AddCommGroup (TWorld x)] [∀ x, Module ℝ (TWorld x)]
    [MeasurableSpace World]

/-- The covariant derivative of a vector field along another vector field. -/
def covariantAlong
    (world : WorldvolumeGeometry p World TWorld)
    (X Y : WorldvolumeVector World TWorld) :
    WorldvolumeVector World TWorld :=
  fun x ↦ world.covariantDerivative Y x (X x)

/-- The integral determined by the volume measure of the worldvolume. -/
noncomputable def integrate
    (world : WorldvolumeGeometry p World TWorld)
    (f : WorldvolumeScalar World) : ℝ :=
  ∫ x, f x ∂world.volumeMeasure

theorem integrate_divergence
    (world : WorldvolumeGeometry p World TWorld)
    (J : WorldvolumeVector World TWorld) :
    world.integrate (world.divergence J) = world.boundaryFlux J :=
  world.divergenceTheorem J

end WorldvolumeGeometry

/-- Conformal Killing vector and Weyl-factor data on a fixed worldvolume. -/
structure ConformalKillingData
    {p : ℕ} {World : Type u} {TWorld : World → Type v}
    [∀ x, AddCommGroup (TWorld x)] [∀ x, Module ℝ (TWorld x)]
    [MeasurableSpace World]
    (world : WorldvolumeGeometry p World TWorld) where
  vector : WorldvolumeVector World TWorld
  omega : WorldvolumeScalar World
  conformalKilling :
    ∀ x u w,
      world.metric x (world.covariantDerivative vector x u) w +
          world.metric x (world.covariantDerivative vector x w) u =
        4 * omega x * world.metric x u w

namespace ConformalKillingData

variable
    {p : ℕ} {World : Type u} {TWorld : World → Type v}
    [∀ x, AddCommGroup (TWorld x)] [∀ x, Module ℝ (TWorld x)]
    [MeasurableSpace World]
    {world : WorldvolumeGeometry p World TWorld}

/--
The curvature identity forced by the contracted Bianchi law and the
conformal-Killing equation.
-/
theorem curvature_identity (ck : ConformalKillingData world) (x : World) :
    (p : ℝ) * world.laplacian ck.omega x +
        world.scalarCurvature x * ck.omega x +
        (1 / 4 : ℝ) *
          world.directionalDerivative ck.vector
            world.scalarCurvature x =
      0 :=
  world.conformalBianchi ck.vector ck.omega ck.conformalKilling x

end ConformalKillingData

/-- A worldvolume whose boundary flux vanishes for every current. -/
structure ClosedWorldvolume
    {p : ℕ} {World : Type u} {TWorld : World → Type v}
    [∀ x, AddCommGroup (TWorld x)] [∀ x, Module ℝ (TWorld x)]
    [MeasurableSpace World]
    (world : WorldvolumeGeometry p World TWorld) : Prop where
  boundaryFlux_eq_zero :
    ∀ J : WorldvolumeVector World TWorld, world.boundaryFlux J = 0

/-- The explicit boundary condition needed for a specified current. -/
def HasZeroBoundaryFlux
    {p : ℕ} {World : Type u} {TWorld : World → Type v}
    [∀ x, AddCommGroup (TWorld x)] [∀ x, Module ℝ (TWorld x)]
    [MeasurableSpace World]
    (world : WorldvolumeGeometry p World TWorld)
    (J : WorldvolumeVector World TWorld) : Prop :=
  world.boundaryFlux J = 0

theorem ClosedWorldvolume.hasZeroBoundaryFlux
    {p : ℕ} {World : Type u} {TWorld : World → Type v}
    [∀ x, AddCommGroup (TWorld x)] [∀ x, Module ℝ (TWorld x)]
    [MeasurableSpace World]
    {world : WorldvolumeGeometry p World TWorld}
    (closed : ClosedWorldvolume world)
    (J : WorldvolumeVector World TWorld) :
    HasZeroBoundaryFlux world J :=
  closed.boundaryFlux_eq_zero J

end ConformalSigma
end LeanPlayground

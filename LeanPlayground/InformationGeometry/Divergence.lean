/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.InformationGeometry.Domain

/-!
# Contrast divergences and Eguchi geometry

A contrast divergence is a two-point scalar field.  Its mixed second
derivative gives a metric, while its two pure/mixed third derivatives give a
pair of dual torsion-free connections.  The analytic derivatives and the
resulting geometric tensors are both retained as certified data.  This makes
the precise Eguchi sign convention visible without requiring a general
manifold connection library.
-/

namespace LeanPlayground
namespace InformationGeometry

open ContinuousLinearMap
open LeanPlayground.ConformalSigma

universe u

noncomputable section

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {Ω : OpenAffineDomain V}

/-- Continuous trilinear forms, represented in curried form. -/
abbrev ContinuousTrilinForm
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ

/-- First derivatives on the product affine space. -/
abbrev ProductFirstDerivative
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  (V × V) →L[ℝ] ℝ

/-- Second derivatives on the product affine space. -/
abbrev ProductSecondDerivative
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  (V × V) →L[ℝ] ProductFirstDerivative V

/-- Third derivatives on the product affine space. -/
abbrev ProductThirdDerivative
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  (V × V) →L[ℝ] ProductSecondDerivative V

/--
A two-point field whose first three Fréchet derivatives are certified on the
product of an open domain with itself.
-/
structure CertifiedTwoPointField (Ω : OpenAffineDomain V) where
  toFun : (V × V) → ℝ
  first : (V × V) → ProductFirstDerivative V
  second : (V × V) → ProductSecondDerivative V
  third : (V × V) → ProductThirdDerivative V
  hasFirstWithinAt : ∀ z, z ∈ Ω.prod Ω →
    HasFDerivWithinAt toFun (first z) (Ω.prod Ω).carrier z
  hasSecondWithinAt : ∀ z, z ∈ Ω.prod Ω →
    HasFDerivWithinAt first (second z) (Ω.prod Ω).carrier z
  hasThirdWithinAt : ∀ z, z ∈ Ω.prod Ω →
    HasFDerivWithinAt second (third z) (Ω.prod Ω).carrier z

namespace CertifiedTwoPointField

instance : CoeFun (CertifiedTwoPointField Ω) fun _ ↦ (V × V) → ℝ :=
  ⟨CertifiedTwoPointField.toFun⟩

/-- Evaluate a two-point field with two separate arguments. -/
def value (F : CertifiedTwoPointField Ω) (p q : V) : ℝ :=
  F (p, q)

/-- A tangent vector in the first argument. -/
def leftDirection (u : V) : V × V :=
  (u, 0)

/-- A tangent vector in the second argument. -/
def rightDirection (u : V) : V × V :=
  (0, u)

/-- The diagonal tangent direction induced by `u`. -/
def diagonalDirection (u : V) : V × V :=
  (u, u)

/-- Eguchi's mixed second derivative with its conventional minus sign. -/
def mixedSecond (F : CertifiedTwoPointField Ω) (x u v : V) : ℝ :=
  -F.second (x, x) (leftDirection u) (rightDirection v)

/-- Lowered coefficients of the primal Eguchi connection. -/
def primalThird (F : CertifiedTwoPointField Ω) (x u v w : V) : ℝ :=
  -F.third (x, x) (leftDirection u) (leftDirection v) (rightDirection w)

/-- Lowered coefficients of the dual Eguchi connection. -/
def dualThird (F : CertifiedTwoPointField Ω) (x u v w : V) : ℝ :=
  -F.third (x, x) (rightDirection u) (rightDirection v) (leftDirection w)

/-- Diagonal derivative of the mixed second derivative. -/
def mixedSecondDerivative
    (F : CertifiedTwoPointField Ω) (x u v w : V) : ℝ :=
  -F.third (x, x) (diagonalDirection u) (leftDirection v) (rightDirection w)

end CertifiedTwoPointField

/-- A nonnegative two-point contrast that vanishes on the diagonal. -/
structure ContrastDivergence (Ω : OpenAffineDomain V) where
  field : CertifiedTwoPointField Ω
  diagonal_zero : ∀ x, x ∈ Ω → field.value x x = 0
  nonnegative : ∀ p, p ∈ Ω → ∀ q, q ∈ Ω → 0 ≤ field.value p q

namespace ContrastDivergence

/-- Evaluate a contrast divergence. -/
def value (D : ContrastDivergence Ω) (p q : V) : ℝ :=
  D.field.value p q

@[simp]
theorem value_self (D : ContrastDivergence Ω) {x : V} (hx : x ∈ Ω) :
    D.value x x = 0 :=
  D.diagonal_zero x hx

theorem value_nonnegative (D : ContrastDivergence Ω)
    {p q : V} (hp : p ∈ Ω) (hq : q ∈ Ω) :
    0 ≤ D.value p q :=
  D.nonnegative p hp q hq

end ContrastDivergence

/--
The finite-coordinate geometric data extracted from a contrast divergence.

The `metric_eq`, `primal_eq`, and `dual_eq` fields certify that the displayed
tensors really are the appropriate second and third derivatives.  The final
three fields state torsion freeness and metric duality in lowered-index form.
-/
structure EguchiGeometry (D : ContrastDivergence Ω) where
  metric : DomainBilinearField Ω
  primalLower : V → ContinuousTrilinForm V
  dualLower : V → ContinuousTrilinForm V
  metric_eq : ∀ x, x ∈ Ω → ∀ u v,
    metric x u v = D.field.mixedSecond x u v
  metric_derivative_eq : ∀ x, x ∈ Ω → ∀ u v w,
    metric.derivative x u v w = D.field.mixedSecondDerivative x u v w
  primal_eq : ∀ x, x ∈ Ω → ∀ u v w,
    primalLower x u v w = D.field.primalThird x u v w
  dual_eq : ∀ x, x ∈ Ω → ∀ u v w,
    dualLower x u v w = D.field.dualThird x u v w
  metric_symmetric : ∀ x, x ∈ Ω → ∀ u v,
    metric x u v = metric x v u
  primal_torsion_free : ∀ x, x ∈ Ω → ∀ u v w,
    primalLower x u v w = primalLower x v u w
  dual_torsion_free : ∀ x, x ∈ Ω → ∀ u v w,
    dualLower x u v w = dualLower x v u w
  duality : ∀ x, x ∈ Ω → ∀ u v w,
    metric.derivative x u v w =
      primalLower x u v w + dualLower x u w v

namespace EguchiGeometry

theorem form_symmetric {D : ContrastDivergence Ω} (E : EguchiGeometry D)
    {x : V} (hx : x ∈ Ω) (u v : V) :
    E.metric x u v = E.metric x v u :=
  E.metric_symmetric x hx u v

theorem primal_symmetric {D : ContrastDivergence Ω} (E : EguchiGeometry D)
    {x : V} (hx : x ∈ Ω) (u v w : V) :
    E.primalLower x u v w = E.primalLower x v u w :=
  E.primal_torsion_free x hx u v w

theorem dual_symmetric {D : ContrastDivergence Ω} (E : EguchiGeometry D)
    {x : V} (hx : x ∈ Ω) (u v w : V) :
    E.dualLower x u v w = E.dualLower x v u w :=
  E.dual_torsion_free x hx u v w

theorem metric_duality {D : ContrastDivergence Ω} (E : EguchiGeometry D)
    {x : V} (hx : x ∈ Ω) (u v w : V) :
    E.metric.derivative x u v w =
      E.primalLower x u v w + E.dualLower x u w v :=
  E.duality x hx u v w

end EguchiGeometry

/-- Eguchi geometry whose mixed Hessian is a genuine Riemannian metric. -/
structure PositiveDivergenceGeometry (D : ContrastDivergence Ω) where
  eguchi : EguchiGeometry D
  positive : ∀ x, x ∈ Ω → ∀ u, u ≠ 0 → 0 < eguchi.metric x u u
  nondegenerate : ∀ x, x ∈ Ω →
    (eguchi.metric x).toBilinForm.Nondegenerate

namespace PositiveDivergenceGeometry

/-- The Riemannian metric induced by a positive contrast divergence. -/
def riemannianMetric {D : ContrastDivergence Ω}
    (E : PositiveDivergenceGeometry D) : DomainRiemannianMetric Ω where
  field := E.eguchi.metric
  symmetric := by
    intro x hx
    constructor
    intro u v
    exact E.eguchi.metric_symmetric x hx u v
  positive := E.positive
  nondegenerate := E.nondegenerate

@[simp]
theorem riemannianMetric_form {D : ContrastDivergence Ω}
    (E : PositiveDivergenceGeometry D) (x u v : V) :
    E.riemannianMetric.form x u v = E.eguchi.metric x u v :=
  rfl

end PositiveDivergenceGeometry

end

end InformationGeometry
end LeanPlayground

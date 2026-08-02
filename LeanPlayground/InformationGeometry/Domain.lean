/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConformalSigma.Geometry

/-!
# Open affine domains and certified tensor fields

Information geometry naturally lives on open cones rather than on an entire
vector space.  This file supplies a coordinate-level API for such domains.
Fields are ambient functions, but their displayed derivatives are certified
only within the chosen open set.  This keeps later formulas elementary while
making every regularity assumption explicit.
-/

namespace LeanPlayground
namespace InformationGeometry

open ContinuousLinearMap
open LeanPlayground.ConformalSigma

universe u v

noncomputable section

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- An open subset of a real normed vector space, regarded as one affine chart. -/
structure OpenAffineDomain
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  carrier : Set V
  isOpen_carrier : IsOpen carrier

namespace OpenAffineDomain

instance : SetLike (OpenAffineDomain V) V where
  coe := carrier
  coe_injective' := by
    intro Ω Λ h
    cases Ω with
    | mk Ω hΩ =>
      cases Λ with
      | mk Λ hΛ =>
        change Ω = Λ at h
        subst Λ
        rfl

@[simp]
theorem mem_carrier {x : V} {Ω : OpenAffineDomain V} :
    x ∈ Ω.carrier ↔ x ∈ Ω :=
  Iff.rfl

/-- Points of an open affine domain. -/
abbrev Point (Ω : OpenAffineDomain V) := {x : V // x ∈ Ω}

/-- The whole ambient affine space. -/
def univ : OpenAffineDomain V where
  carrier := Set.univ
  isOpen_carrier := isOpen_univ

@[simp]
theorem mem_univ (x : V) : x ∈ (univ : OpenAffineDomain V) :=
  Set.mem_univ x

/-- The product of two open affine domains. -/
def prod (Ω : OpenAffineDomain V) (Λ : OpenAffineDomain W) :
    OpenAffineDomain (V × W) where
  carrier := Ω.carrier ×ˢ Λ.carrier
  isOpen_carrier := Ω.isOpen_carrier.prod Λ.isOpen_carrier

@[simp]
theorem mem_prod {x : V} {y : W} {Ω : OpenAffineDomain V}
    {Λ : OpenAffineDomain W} :
    (x, y) ∈ Ω.prod Λ ↔ x ∈ Ω ∧ y ∈ Λ :=
  Iff.rfl

end OpenAffineDomain

variable (Ω : OpenAffineDomain V)

/-- A scalar field with a first derivative certified on an open domain. -/
structure DomainScalarField where
  toFun : V → ℝ
  derivative : V → (V →L[ℝ] ℝ)
  hasFDerivWithinAt :
    ∀ x, x ∈ Ω → _root_.HasFDerivWithinAt toFun (derivative x) Ω.carrier x

namespace DomainScalarField

instance : CoeFun (DomainScalarField Ω) fun _ ↦ V → ℝ :=
  ⟨DomainScalarField.toFun⟩

/-- A constant scalar field on an open domain. -/
def const (c : ℝ) : DomainScalarField Ω where
  toFun := fun _ ↦ c
  derivative := fun _ ↦ 0
  hasFDerivWithinAt := fun x _ ↦ (hasFDerivAt_const c x).hasFDerivWithinAt

@[simp]
theorem const_apply (c : ℝ) (x : V) : (const Ω c) x = c :=
  rfl

@[simp]
theorem const_derivative (c : ℝ) (x u : V) :
    (const Ω c).derivative x u = 0 :=
  rfl

/-- On an open domain, the certified within derivative is the ordinary derivative. -/
theorem hasFDerivAt (f : DomainScalarField Ω) {x : V} (hx : x ∈ Ω) :
    HasFDerivAt f.toFun (f.derivative x) x :=
  (f.hasFDerivWithinAt x hx).hasFDerivAt (Ω.isOpen_carrier.mem_nhds hx)

end DomainScalarField

/-- A vector field with a first derivative certified on an open domain. -/
structure DomainVectorField where
  toFun : V → V
  derivative : V → (V →L[ℝ] V)
  hasFDerivWithinAt :
    ∀ x, x ∈ Ω → _root_.HasFDerivWithinAt toFun (derivative x) Ω.carrier x

namespace DomainVectorField

instance : CoeFun (DomainVectorField Ω) fun _ ↦ V → V :=
  ⟨DomainVectorField.toFun⟩

/-- The Euler vector field restricted to an open domain. -/
def identity : DomainVectorField Ω where
  toFun := id
  derivative := fun _ ↦ ContinuousLinearMap.id ℝ V
  hasFDerivWithinAt := fun x _ ↦ (hasFDerivAt_id x).hasFDerivWithinAt

/-- A constant vector field on an open domain. -/
def const (v : V) : DomainVectorField Ω where
  toFun := fun _ ↦ v
  derivative := fun _ ↦ 0
  hasFDerivWithinAt := fun x _ ↦ (hasFDerivAt_const v x).hasFDerivWithinAt

@[simp]
theorem identity_apply (x : V) : identity Ω x = x :=
  rfl

@[simp]
theorem identity_derivative (x : V) :
    (identity Ω).derivative x = ContinuousLinearMap.id ℝ V :=
  rfl

end DomainVectorField

/-- A bilinear-form field with a first derivative certified on an open domain. -/
structure DomainBilinearField where
  toFun : V → ContinuousBilinForm V
  derivative : V → (V →L[ℝ] ContinuousBilinForm V)
  hasFDerivWithinAt :
    ∀ x, x ∈ Ω → _root_.HasFDerivWithinAt toFun (derivative x) Ω.carrier x

namespace DomainBilinearField

instance : CoeFun (DomainBilinearField Ω) fun _ ↦ V → ContinuousBilinForm V :=
  ⟨DomainBilinearField.toFun⟩

/-- A constant bilinear field on an open domain. -/
def const (B : ContinuousBilinForm V) : DomainBilinearField Ω where
  toFun := fun _ ↦ B
  derivative := fun _ ↦ 0
  hasFDerivWithinAt := fun x _ ↦ (hasFDerivAt_const B x).hasFDerivWithinAt

@[simp]
theorem const_apply (B : ContinuousBilinForm V) (x : V) :
    const Ω B x = B :=
  rfl

@[simp]
theorem const_derivative (B : ContinuousBilinForm V) (x u : V) :
    (const Ω B).derivative x u = 0 :=
  rfl

end DomainBilinearField

/-- A positive Riemannian metric in one open affine chart. -/
structure DomainRiemannianMetric where
  field : DomainBilinearField Ω
  symmetric : ∀ x, x ∈ Ω → (field x).toBilinForm.IsSymm
  positive : ∀ x, x ∈ Ω → ∀ u, u ≠ 0 → 0 < field x u u
  nondegenerate : ∀ x, x ∈ Ω → (field x).toBilinForm.Nondegenerate

namespace DomainRiemannianMetric

/-- Metric evaluation in affine coordinates. -/
def form {Ω : OpenAffineDomain V} (G : DomainRiemannianMetric Ω)
    (x u v : V) : ℝ :=
  G.field x u v

@[simp]
theorem form_eq {Ω : OpenAffineDomain V} (G : DomainRiemannianMetric Ω)
    (x u v : V) :
    G.form x u v = G.field x u v :=
  rfl

theorem form_symmetric {Ω : OpenAffineDomain V}
    (G : DomainRiemannianMetric Ω) {x : V}
    (hx : x ∈ Ω) (u v : V) :
    G.form x u v = G.form x v u :=
  (G.symmetric x hx).eq u v

end DomainRiemannianMetric

/-- Coordinate Lie derivative of a domain Riemannian metric. -/
def domainLieDerivativeMetric {Ω : OpenAffineDomain V}
    (G : DomainRiemannianMetric Ω)
    (X : DomainVectorField Ω) (x u v : V) : ℝ :=
  G.field.derivative x (X x) u v
    + G.form x (X.derivative x u) v
    + G.form x u (X.derivative x v)

/-- A weighted closed homothety on an open information-geometric domain. -/
structure DomainWeightedClosedHomothety (κ : ℝ) where
  metric : DomainRiemannianMetric Ω
  vector : DomainVectorField Ω
  potential : DomainScalarField Ω
  homothetic : ∀ x, x ∈ Ω → ∀ u v,
    domainLieDerivativeMetric metric vector x u v =
      2 * κ * metric.form x u v
  exact : ∀ x, x ∈ Ω → ∀ u,
    metric.form x (vector x) u = (1 / 2 : ℝ) * potential.derivative x u
  weight : ∀ x, x ∈ Ω →
    potential.derivative x (vector x) = 2 * κ * potential x

/-- A closed homothety uses weight one. -/
abbrev DomainClosedHomothety := DomainWeightedClosedHomothety Ω 1

namespace DomainWeightedClosedHomothety

/-- The squared homothetic vector equals `κ W`. -/
theorem metric_vector_self (H : DomainWeightedClosedHomothety Ω κ)
    {x : V} (hx : x ∈ Ω) :
    H.metric.form x (H.vector x) (H.vector x) = κ * H.potential x := by
  rw [H.exact x hx, H.weight x hx]
  ring

end DomainWeightedClosedHomothety

end

end InformationGeometry
end LeanPlayground

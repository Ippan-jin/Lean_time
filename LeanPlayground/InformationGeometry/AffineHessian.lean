/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.InformationGeometry.Divergence

/-!
# Affine Hessian metrics and Bregman recovery

This file formalizes a Hessian potential through its third derivative.  The
potential is remembered only up to equality of Hessians when geometric data
are compared.  A certified Bregman construction then recovers the Hessian
metric, the flat primal connection, and its dual connection with lowered
coefficients given by the cubic Amari--Chentsov tensor.
-/

namespace LeanPlayground
namespace InformationGeometry

open ContinuousLinearMap
open LeanPlayground.ConformalSigma

universe u

noncomputable section

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {Ω : OpenAffineDomain V}

/-- A scalar potential with certified Hessian and third derivative. -/
structure CertifiedHessianPotential (Ω : OpenAffineDomain V) where
  field : DomainScalarField Ω
  hessian : V → ContinuousBilinForm V
  third : V → ContinuousTrilinForm V
  hasHessianWithinAt : ∀ x, x ∈ Ω →
    HasFDerivWithinAt field.derivative (hessian x) Ω.carrier x
  hasThirdWithinAt : ∀ x, x ∈ Ω →
    HasFDerivWithinAt hessian (third x) Ω.carrier x
  hessian_symmetric : ∀ x, x ∈ Ω → ∀ u v,
    hessian x u v = hessian x v u
  third_swap_first : ∀ x, x ∈ Ω → ∀ u v w,
    third x u v w = third x v u w
  third_swap_last : ∀ x, x ∈ Ω → ∀ u v w,
    third x u v w = third x u w v

namespace CertifiedHessianPotential

/-- The Hessian as a certified bilinear field. -/
def hessianField (P : CertifiedHessianPotential Ω) :
    DomainBilinearField Ω where
  toFun := P.hessian
  derivative := P.third
  hasFDerivWithinAt := P.hasThirdWithinAt

@[simp]
theorem hessianField_apply (P : CertifiedHessianPotential Ω)
    (x u v : V) : P.hessianField x u v = P.hessian x u v :=
  rfl

@[simp]
theorem hessianField_derivative (P : CertifiedHessianPotential Ω)
    (x u v w : V) :
    P.hessianField.derivative x u v w = P.third x u v w :=
  rfl

/-- Total symmetry consequence needed to reorder the cubic tensor. -/
theorem third_rotate (P : CertifiedHessianPotential Ω)
    {x : V} (hx : x ∈ Ω) (u v w : V) :
    P.third x u v w = P.third x w u v := by
  rw [P.third_swap_last x hx u v w]
  exact P.third_swap_first x hx u w v

end CertifiedHessianPotential

/-- A positive affine Hessian metric. -/
structure AffineHessianMetric (Ω : OpenAffineDomain V) where
  potential : CertifiedHessianPotential Ω
  positive : ∀ x, x ∈ Ω → ∀ u, u ≠ 0 →
    0 < potential.hessian x u u
  nondegenerate : ∀ x, x ∈ Ω →
    (potential.hessian x).toBilinForm.Nondegenerate

namespace AffineHessianMetric

/-- The Riemannian metric defined by the Hessian. -/
def riemannianMetric (H : AffineHessianMetric Ω) :
    DomainRiemannianMetric Ω where
  field := H.potential.hessianField
  symmetric := by
    intro x hx
    constructor
    intro u v
    exact H.potential.hessian_symmetric x hx u v
  positive := H.positive
  nondegenerate := H.nondegenerate

/-- The Amari--Chentsov cubic tensor of a Hessian metric. -/
def amariChentsov (H : AffineHessianMetric Ω) (x : V) :
    ContinuousTrilinForm V :=
  H.potential.third x

@[simp]
theorem form_eq_hessian (H : AffineHessianMetric Ω) (x u v : V) :
    H.riemannianMetric.form x u v = H.potential.hessian x u v :=
  rfl

@[simp]
theorem metric_derivative_eq_amariChentsov
    (H : AffineHessianMetric Ω) (x u v w : V) :
    H.riemannianMetric.field.derivative x u v w =
      H.amariChentsov x u v w :=
  rfl

theorem amariChentsov_swap_first (H : AffineHessianMetric Ω)
    {x : V} (hx : x ∈ Ω) (u v w : V) :
    H.amariChentsov x u v w = H.amariChentsov x v u w :=
  H.potential.third_swap_first x hx u v w

theorem amariChentsov_swap_last (H : AffineHessianMetric Ω)
    {x : V} (hx : x ∈ Ω) (u v w : V) :
    H.amariChentsov x u v w = H.amariChentsov x u w v :=
  H.potential.third_swap_last x hx u v w

end AffineHessianMetric

/-- Two potentials are gauge-equivalent when they have the same Hessian. -/
def HessianGaugeEquivalent
    (P Q : CertifiedHessianPotential Ω) : Prop :=
  ∀ x, x ∈ Ω → P.hessian x = Q.hessian x

namespace HessianGaugeEquivalent

theorem refl (P : CertifiedHessianPotential Ω) :
    HessianGaugeEquivalent P P := by
  intro x hx
  rfl

theorem symm {P Q : CertifiedHessianPotential Ω}
    (h : HessianGaugeEquivalent P Q) :
    HessianGaugeEquivalent Q P := by
  intro x hx
  exact (h x hx).symm

theorem trans {P Q R : CertifiedHessianPotential Ω}
    (hPQ : HessianGaugeEquivalent P Q)
    (hQR : HessianGaugeEquivalent Q R) :
    HessianGaugeEquivalent P R := by
  intro x hx
  exact (hPQ x hx).trans (hQR x hx)

end HessianGaugeEquivalent

/--
Potentials modulo equality of Hessians.

On a connected convex domain the difference is affine-linear.  No such
global conclusion is built into an arbitrary `OpenAffineDomain`; on a
disconnected domain it is only locally affine on each component.
-/
def hessianPotentialSetoid (Ω : OpenAffineDomain V) :
    Setoid (CertifiedHessianPotential Ω) where
  r := HessianGaugeEquivalent
  iseqv := ⟨HessianGaugeEquivalent.refl,
    HessianGaugeEquivalent.symm, HessianGaugeEquivalent.trans⟩

theorem metric_eq_of_hessianGaugeEquivalent
    {P Q : CertifiedHessianPotential Ω}
    (h : HessianGaugeEquivalent P Q) {x : V} (hx : x ∈ Ω) (u v : V) :
    P.hessian x u v = Q.hessian x u v := by
  rw [h x hx]

/-- The Bregman expression associated with a differentiable potential. -/
def bregmanValue (P : CertifiedHessianPotential Ω) (p q : V) : ℝ :=
  P.field p - P.field q - P.field.derivative q (p - q)

@[simp]
theorem bregmanValue_self (P : CertifiedHessianPotential Ω) (x : V) :
    bregmanValue P x x = 0 := by
  simp [bregmanValue]

/-!
Certifying the full third derivative of a Bregman expression away from the
diagonal requires one more derivative of the potential.  Rather than conceal
that regularity, `BregmanConstruction` records a certified two-point field and
the four diagonal derivative identities used by information geometry.
-/

/-- A certified Bregman divergence for a positive Hessian metric. -/
structure BregmanConstruction (H : AffineHessianMetric Ω) where
  certified : CertifiedTwoPointField Ω
  value_eq : ∀ p, p ∈ Ω → ∀ q, q ∈ Ω →
    certified.value p q = bregmanValue H.potential p q
  nonnegative : ∀ p, p ∈ Ω → ∀ q, q ∈ Ω →
    0 ≤ certified.value p q
  mixedSecond_eq : ∀ x, x ∈ Ω → ∀ u v,
    certified.mixedSecond x u v = H.potential.hessian x u v
  mixedSecondDerivative_eq : ∀ x, x ∈ Ω → ∀ u v w,
    certified.mixedSecondDerivative x u v w = H.potential.third x u v w
  primalThird_eq_zero : ∀ x, x ∈ Ω → ∀ u v w,
    certified.primalThird x u v w = 0
  dualThird_eq : ∀ x, x ∈ Ω → ∀ u v w,
    certified.dualThird x u v w = H.potential.third x u v w

namespace BregmanConstruction

/-- A certified Bregman field is a contrast divergence. -/
def toContrastDivergence {H : AffineHessianMetric Ω}
    (B : BregmanConstruction H) : ContrastDivergence Ω where
  field := B.certified
  diagonal_zero := by
    intro x hx
    rw [B.value_eq x hx x hx]
    exact bregmanValue_self H.potential x
  nonnegative := B.nonnegative

@[simp]
theorem toContrastDivergence_value {H : AffineHessianMetric Ω}
    (B : BregmanConstruction H) {p q : V} (hp : p ∈ Ω) (hq : q ∈ Ω) :
    B.toContrastDivergence.value p q = bregmanValue H.potential p q :=
  B.value_eq p hp q hq

/-- Eguchi geometry recovered from a certified Bregman divergence. -/
def eguchiGeometry {H : AffineHessianMetric Ω}
    (B : BregmanConstruction H) : EguchiGeometry B.toContrastDivergence where
  metric := H.potential.hessianField
  primalLower := fun _ ↦ 0
  dualLower := H.potential.third
  metric_eq := by
    intro x hx u v
    exact (B.mixedSecond_eq x hx u v).symm
  metric_derivative_eq := by
    intro x hx u v w
    exact (B.mixedSecondDerivative_eq x hx u v w).symm
  primal_eq := by
    intro x hx u v w
    exact (B.primalThird_eq_zero x hx u v w).symm
  dual_eq := by
    intro x hx u v w
    exact (B.dualThird_eq x hx u v w).symm
  metric_symmetric := H.potential.hessian_symmetric
  primal_torsion_free := by
    intros
    rfl
  dual_torsion_free := H.potential.third_swap_first
  duality := by
    intro x hx u v w
    simp only [CertifiedHessianPotential.hessianField_derivative, zero_apply,
      zero_add]
    exact H.potential.third_swap_last x hx u v w

/-- A certified Bregman divergence recovers the original positive geometry. -/
def positiveGeometry {H : AffineHessianMetric Ω}
    (B : BregmanConstruction H) :
    PositiveDivergenceGeometry B.toContrastDivergence where
  eguchi := B.eguchiGeometry
  positive := H.positive
  nondegenerate := H.nondegenerate

@[simp]
theorem recovers_hessian {H : AffineHessianMetric Ω}
    (B : BregmanConstruction H) (x u v : V) :
    B.positiveGeometry.riemannianMetric.form x u v =
      H.potential.hessian x u v :=
  rfl

@[simp]
theorem recovers_riemannian_metric {H : AffineHessianMetric Ω}
    (B : BregmanConstruction H) :
    B.positiveGeometry.riemannianMetric = H.riemannianMetric :=
  rfl

@[simp]
theorem primal_connection_is_flat {H : AffineHessianMetric Ω}
    (B : BregmanConstruction H) (x u v w : V) :
    B.eguchiGeometry.primalLower x u v w = 0 :=
  rfl

@[simp]
theorem dual_connection_is_amariChentsov
    {H : AffineHessianMetric Ω} (B : BregmanConstruction H)
    (x u v w : V) :
    B.eguchiGeometry.dualLower x u v w = H.amariChentsov x u v w :=
  rfl

end BregmanConstruction

end

end InformationGeometry
end LeanPlayground

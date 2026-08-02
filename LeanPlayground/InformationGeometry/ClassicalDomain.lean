/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.InformationGeometry.Divergence
import LeanPlayground.InformationGeometry.ClassicalFinite

/-!
# The finite classical information cone as an open affine domain

The strictly positive orthant is the natural affine chart for finite
unnormalized measures.  This file identifies its domain points with
`PositiveMeasure` and states the compatibility contract needed to upgrade the
formula-level quarter-Fisher identities to a certified
`DomainClosedHomothety`.

The derivative of the reciprocal-coordinate metric is an analytic obligation,
so it is retained in the contract rather than replaced by an unproved global
smoothness claim.
-/

namespace LeanPlayground
namespace InformationGeometry

open LeanPlayground.ConformalSigma

noncomputable section

universe u

variable {ι : Type u} [Fintype ι]

/-- The open positive orthant in the finite real coordinate space. -/
def classicalPositiveCone (ι : Type u) [Fintype ι] :
    OpenAffineDomain (ι → ℝ) where
  carrier := {p | ∀ i, 0 < p i}
  isOpen_carrier := by
    have heq : {p : ι → ℝ | ∀ i, 0 < p i} =
        ⋂ i, {p : ι → ℝ | (0 : ℝ) < p i} := by
      ext p
      simp
    rw [heq]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt continuous_const (continuous_apply i)

@[simp]
theorem mem_classicalPositiveCone {p : ι → ℝ} :
    p ∈ classicalPositiveCone ι ↔ ∀ i, 0 < p i :=
  Iff.rfl

/-- A positive measure determines a point of the open positive orthant. -/
def PositiveMeasure.toConePoint (p : PositiveMeasure ι) :
    OpenAffineDomain.Point (classicalPositiveCone ι) :=
  ⟨p, p.positive⟩

@[simp]
theorem PositiveMeasure.coe_toConePoint (p : PositiveMeasure ι) :
    (p.toConePoint : ι → ℝ) = p :=
  rfl

/-- A point of the positive orthant determines a strictly positive measure. -/
def PositiveMeasure.ofConePoint
    (p : OpenAffineDomain.Point (classicalPositiveCone ι)) : PositiveMeasure ι where
  toFun := p
  positive := p.property

@[simp]
theorem PositiveMeasure.ofConePoint_apply
    (p : OpenAffineDomain.Point (classicalPositiveCone ι)) (i : ι) :
    PositiveMeasure.ofConePoint p i = (p : ι → ℝ) i :=
  rfl

@[simp]
theorem PositiveMeasure.ofConePoint_toConePoint (p : PositiveMeasure ι) :
    PositiveMeasure.ofConePoint p.toConePoint = p := by
  ext i
  rfl

@[simp]
theorem PositiveMeasure.toConePoint_ofConePoint
    (p : OpenAffineDomain.Point (classicalPositiveCone ι)) :
    (PositiveMeasure.ofConePoint p).toConePoint = p := by
  apply Subtype.ext
  rfl

/-- Positive measures and points of the positive affine cone are equivalent. -/
def positiveMeasureConeEquiv :
    PositiveMeasure ι ≃ OpenAffineDomain.Point (classicalPositiveCone ι) where
  toFun := PositiveMeasure.toConePoint
  invFun := PositiveMeasure.ofConePoint
  left_inv := PositiveMeasure.ofConePoint_toConePoint
  right_inv := PositiveMeasure.toConePoint_ofConePoint

/--
A certified generalized-KL field whose actual mixed second derivative is the
finite Fisher metric.

This contract is intentionally stronger than the formula-level definition
`klEguchiMetric`: `field` carries three certified Fréchet derivatives on the
product positive cone, and `mixedSecond_eq` identifies the resulting Eguchi
tensor with the displayed finite sum.
-/
structure GeneralizedKLEguchiRecoveryContract (ι : Type u)
    [Fintype ι] where
  field : CertifiedTwoPointField (classicalPositiveCone ι)
  value_eq : ∀ (p : ι → ℝ) (hp : p ∈ classicalPositiveCone ι)
      (q : ι → ℝ) (hq : q ∈ classicalPositiveCone ι),
    field.value p q = generalizedKLDivergence ⟨p, hp⟩ ⟨q, hq⟩
  mixedSecond_eq : ∀ (p : ι → ℝ) (hp : p ∈ classicalPositiveCone ι)
      (u v : ι → ℝ),
    field.mixedSecond p u v = klEguchiMetric ⟨p, hp⟩ u v

namespace GeneralizedKLEguchiRecoveryContract

/-- The certified generalized-KL mixed Hessian recovers the Fisher metric. -/
theorem recovers_fisher (C : GeneralizedKLEguchiRecoveryContract ι)
    (p : ι → ℝ) (hp : p ∈ classicalPositiveCone ι) (u v : ι → ℝ) :
    C.field.mixedSecond p u v = fisherMetric ⟨p, hp⟩ u v := by
  rw [C.mixedSecond_eq p hp]
  exact klEguchiMetric_eq_fisherMetric ⟨p, hp⟩ u v

end GeneralizedKLEguchiRecoveryContract

/-- The formula-level dilation vector on the ambient positive orthant. -/
def classicalDomainDilation (p : ι → ℝ) : ι → ℝ :=
  fun i ↦ 2 * p i

/-- The formula-level mass potential on the ambient positive orthant. -/
def classicalDomainMass (p : ι → ℝ) : ℝ :=
  InformationGeometry.mass p

/--
A certified domain closed homothety compatible with the finite quarter-Fisher
formulas.

This is the exact interface between the elementary finite-sum development and
the domain differential geometry.  In particular, `metric_formula` does not
assert smoothness: smoothness is already certified inside `homothety.metric`.
-/
structure ClassicalDomainHomothetyContract (ι : Type u)
    [Fintype ι] [Nonempty ι] where
  homothety : DomainClosedHomothety (classicalPositiveCone ι)
  metric_formula : ∀ (p : ι → ℝ) (hp : p ∈ classicalPositiveCone ι) (u v : ι → ℝ),
    homothety.metric.form p u v =
      quarterFisherMetric ⟨p, hp⟩ u v
  vector_formula : ∀ (p : ι → ℝ) (_hp : p ∈ classicalPositiveCone ι),
    homothety.vector p = classicalDomainDilation p
  potential_formula : ∀ (p : ι → ℝ) (_hp : p ∈ classicalPositiveCone ι),
    homothety.potential p = classicalDomainMass p

namespace ClassicalDomainHomothetyContract

variable [Nonempty ι]

/-- The metric-dual identity `D^flat = (1/2) dW` in finite-sum form. -/
theorem metric_dilation (C : ClassicalDomainHomothetyContract ι)
    (p : ι → ℝ) (hp : p ∈ classicalPositiveCone ι) (u : ι → ℝ) :
    C.homothety.metric.form p (C.homothety.vector p) u =
      (1 / 2 : ℝ) * InformationGeometry.mass u := by
  rw [C.vector_formula p hp, C.metric_formula p hp]
  exact quarterFisher_flat_dilation ⟨p, hp⟩ u

/-- The squared dilation equals the mass potential. -/
theorem metric_dilation_self (C : ClassicalDomainHomothetyContract ι)
    (p : ι → ℝ) (hp : p ∈ classicalPositiveCone ι) :
    C.homothety.metric.form p
        (C.homothety.vector p) (C.homothety.vector p) =
      classicalDomainMass p := by
  rw [C.vector_formula p hp, C.metric_formula p hp]
  exact quarterFisher_dilation_self ⟨p, hp⟩

/-- The certified Lie derivative is twice the quarter-Fisher metric. -/
theorem lieDerivative_eq_two (C : ClassicalDomainHomothetyContract ι)
    (p : ι → ℝ) (hp : p ∈ classicalPositiveCone ι) (u v : ι → ℝ) :
    domainLieDerivativeMetric C.homothety.metric C.homothety.vector p u v =
      2 * quarterFisherMetric ⟨p, hp⟩ u v := by
  rw [C.homothety.homothetic p hp u v, C.metric_formula p hp]
  ring

/-- The certified potential agrees with total mass. -/
theorem potential_eq_mass (C : ClassicalDomainHomothetyContract ι)
    (p : ι → ℝ) (hp : p ∈ classicalPositiveCone ι) :
    C.homothety.potential p = InformationGeometry.mass p := by
  exact C.potential_formula p hp

/-- The mass potential is strictly positive throughout the information cone. -/
theorem potential_pos (C : ClassicalDomainHomothetyContract ι)
    (p : ι → ℝ) (hp : p ∈ classicalPositiveCone ι) :
    0 < C.homothety.potential p := by
  rw [C.potential_eq_mass p hp]
  exact PositiveMeasure.mass_pos ⟨p, hp⟩

/-- Consequently the positive information cone has no `W = 0` point. -/
theorem potential_ne_zero (C : ClassicalDomainHomothetyContract ι)
    (p : ι → ℝ) (hp : p ∈ classicalPositiveCone ι) :
    C.homothety.potential p ≠ 0 :=
  ne_of_gt (C.potential_pos p hp)

end ClassicalDomainHomothetyContract

end

end InformationGeometry
end LeanPlayground

/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConformalSigma.Geometry

/-!
# Basic closed-homothety models

This file connects the coordinate pseudo-metric API to the existing constant
`TwoTimeMetric` and supplies a genuinely position-dependent one-dimensional
example.
-/

namespace LeanPlayground
namespace ConformalSigma

open ContinuousLinearMap
open LinearMap (BilinForm)

universe u

noncomputable section

namespace AffinePseudoMetric

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Regard an existing constant two-time metric as an affine pseudo-metric. -/
def ofTwoTimeMetric (η : TwoTime.TwoTimeMetric V) : AffinePseudoMetric V where
  field := BilinearField.const (ContinuousBilinForm.ofBilinForm η.form)
  symmetric := fun _ ↦ by
    simpa using η.symmetric
  nondegenerate := fun _ ↦ by
    simpa using η.nondegenerate

@[simp]
theorem ofTwoTimeMetric_form
    (η : TwoTime.TwoTimeMetric V) (x u v : V) :
    (ofTwoTimeMetric η).form x u v = η.form u v :=
  rfl

@[simp]
theorem ofTwoTimeMetric_field_derivative
    (η : TwoTime.TwoTimeMetric V) (x u : V) :
    (ofTwoTimeMetric η).field.derivative x u = 0 :=
  rfl

end AffinePseudoMetric

namespace Flat

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

variable (η : TwoTime.TwoTimeMetric V)

/-- The quadratic potential `W(x)=η(x,x)` as a certified scalar field. -/
def quadraticPotential : ScalarField V where
  toFun := fun x ↦ η.form x x
  derivative := fun x ↦
    let B := ContinuousBilinForm.ofBilinForm η.form
    B.precompR V x (ContinuousLinearMap.id ℝ V)
      + B.precompL V (ContinuousLinearMap.id ℝ V) x
  hasFDerivAt := fun x ↦ by
    let B := ContinuousBilinForm.ofBilinForm η.form
    simpa only [B] using
      B.hasFDerivAt_of_bilinear
        (hasFDerivAt_id x) (hasFDerivAt_id x)

@[simp]
theorem quadraticPotential_apply (x : V) :
    quadraticPotential η x = η.form x x :=
  rfl

@[simp]
theorem quadraticPotential_directionalDerivative (x u : V) :
    (quadraticPotential η).directionalDerivative x u =
      η.form x u + η.form u x := by
  simp [quadraticPotential, ScalarField.directionalDerivative]

/-- The constant Hessian of the quadratic potential. -/
def quadraticHessian : ContinuousBilinForm V :=
  let B := ContinuousBilinForm.ofBilinForm η.form
  B + B.flip

@[simp]
theorem quadraticHessian_apply (u v : V) :
    quadraticHessian η u v = η.form u v + η.form v u := by
  simp [quadraticHessian]

/-- The quadratic potential has the expected symmetric constant Hessian. -/
def quadraticPotential_hasSymmetricHessian :
    HasSymmetricHessian V (quadraticPotential η) where
  hessian := fun _ ↦ quadraticHessian η
  hasFDerivAt_derivative := fun x ↦ by
    have heq :
        (quadraticPotential η).derivative =
          fun y ↦ quadraticHessian η y := by
      funext y
      ext u
      simp [quadraticPotential, quadraticHessian]
    rw [heq]
    exact (quadraticHessian η).hasFDerivAt
  symmetric := by
    intro x u v
    simp only [quadraticHessian_apply]
    ring

/-- The weighted radial vector field `x ↦ κx`. -/
def radialVector (κ : ℝ) : VectorField V where
  toFun := fun x ↦ (κ • ContinuousLinearMap.id ℝ V) x
  derivative := fun _ ↦ κ • ContinuousLinearMap.id ℝ V
  hasFDerivAt := fun _ ↦
    (κ • ContinuousLinearMap.id ℝ V).hasFDerivAt

omit [FiniteDimensional ℝ V] in
  @[simp]
  theorem radialVector_apply (κ : ℝ) (x : V) :
      radialVector κ x = κ • x := by
    simp [radialVector]

omit [FiniteDimensional ℝ V] in
  @[simp]
  theorem radialVector_derivative (κ : ℝ) (x u : V) :
      (radialVector κ).derivative x u = κ • u := by
    simp [radialVector]

/-- The weighted potential `Wκ(x)=κ η(x,x)`. -/
def scaledQuadraticPotential (κ : ℝ) : ScalarField V where
  toFun := fun x ↦ κ * η.form x x
  derivative := fun x ↦ κ • (quadraticPotential η).derivative x
  hasFDerivAt := fun x ↦ by
    simpa [smul_eq_mul] using
      (quadraticPotential η).hasFDerivAt x |>.const_smul κ

@[simp]
theorem scaledQuadraticPotential_apply (κ : ℝ) (x : V) :
    scaledQuadraticPotential η κ x = κ * η.form x x :=
  rfl

@[simp]
theorem scaledQuadraticPotential_directionalDerivative
    (κ : ℝ) (x u : V) :
    (scaledQuadraticPotential η κ).directionalDerivative x u =
      κ * (η.form x u + η.form u x) := by
  change κ * (quadraticPotential η).directionalDerivative x u =
    κ * (η.form x u + η.form u x)
  rw [quadraticPotential_directionalDerivative]

/--
Every constant symmetric nondegenerate form has a radial closed homothety of
arbitrary weight `κ`, with `Vκ(x)=κx` and `Wκ(x)=κ η(x,x)`.
-/
def weightedClosedHomothety (κ : ℝ) : WeightedClosedHomothety V κ where
  metric := AffinePseudoMetric.ofTwoTimeMetric η
  vector := radialVector κ
  potential := scaledQuadraticPotential η κ
  homothetic := by
    intro x u v
    change
      0 + η.form (κ • u) v + η.form u (κ • v) =
        (2 * κ) * η.form u v
    simp only [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
      zero_add]
    ring
  exact := by
    intro x u
    rw [AffinePseudoMetric.ofTwoTimeMetric_form, radialVector_apply,
      scaledQuadraticPotential_directionalDerivative,
      LinearMap.BilinForm.smul_left]
    rw [η.symmetric.eq u x]
    ring
  weight := by
    intro x
    rw [scaledQuadraticPotential_directionalDerivative, radialVector_apply,
      scaledQuadraticPotential_apply, LinearMap.BilinForm.smul_right,
      LinearMap.BilinForm.smul_left]
    rw [η.symmetric.eq x x]
    ring

/-- The canonical weight-one specialization, using the unscaled potential. -/
def closedHomothety : ClosedHomothety V where
  metric := AffinePseudoMetric.ofTwoTimeMetric η
  vector := VectorField.identity
  potential := quadraticPotential η
  homothetic := by
    intro x u v
    change 0 + η.form u v + η.form u v = (2 * 1) * η.form u v
    ring
  exact := by
    intro x u
    simp only [VectorField.identity_apply]
    rw [AffinePseudoMetric.ofTwoTimeMetric_form,
      quadraticPotential_directionalDerivative]
    rw [η.symmetric.eq u x]
    ring
  weight := by
    intro x
    rw [quadraticPotential_directionalDerivative]
    simp only [VectorField.identity_apply, quadraticPotential_apply]
    ring

@[simp]
theorem weightedClosedHomothety_metric_form (κ : ℝ) (x u v : V) :
    (weightedClosedHomothety η κ).metric.form x u v = η.form u v :=
  rfl

@[simp]
theorem weightedClosedHomothety_vector (κ : ℝ) (x : V) :
    (weightedClosedHomothety η κ).vector x = κ • x :=
  radialVector_apply κ x

@[simp]
theorem weightedClosedHomothety_potential (κ : ℝ) (x : V) :
    (weightedClosedHomothety η κ).potential x = κ * η.form x x :=
  rfl

@[simp]
theorem closedHomothety_metric_form (x u v : V) :
    (closedHomothety η).metric.form x u v = η.form u v :=
  rfl

@[simp]
theorem closedHomothety_vector (x : V) :
    (closedHomothety η).vector x = x :=
  rfl

@[simp]
theorem closedHomothety_potential (x : V) :
    (closedHomothety η).potential x = η.form x x :=
  rfl

theorem closedHomothety_norm_sq (x : V) :
    (closedHomothety η).metric.form x
        ((closedHomothety η).vector x)
        ((closedHomothety η).vector x) =
      (closedHomothety η).potential x :=
  by
    simpa using (closedHomothety η).norm_sq_eq_weight_potential x

/-- The canonical flat lower one-form is closed, with C² supplied explicitly. -/
theorem closedHomothety_lowerOneForm_isClosed :
    IsClosedOneForm V
      (lowerOneForm (closedHomothety η).metric (closedHomothety η).vector) :=
  (closedHomothety η).lowerOneForm_isClosed
    (quadraticPotential_hasSymmetricHessian η)

end Flat

namespace ExpLine

/-- The standard multiplication bilinear form on `ℝ`. -/
def baseForm : ContinuousBilinForm ℝ :=
  ContinuousLinearMap.mul ℝ ℝ

@[simp]
theorem baseForm_apply (u v : ℝ) :
    baseForm u v = u * v :=
  rfl

/-- The coefficient `e^(2x)` and its certified derivative. -/
def coefficient : ScalarField ℝ where
  toFun := fun x ↦ Real.exp (2 * x)
  derivative := fun x ↦
    Real.exp (2 * x) • ContinuousLinearMap.toSpanSingleton ℝ 2
  hasFDerivAt := fun x ↦ by
    simpa [mul_comm] using
      (hasDerivAt_const_mul (x := x) 2).hasFDerivAt.exp

@[simp]
theorem coefficient_apply (x : ℝ) :
    coefficient x = Real.exp (2 * x) :=
  rfl

@[simp]
theorem coefficient_directionalDerivative (x u : ℝ) :
    coefficient.directionalDerivative x u =
      2 * Real.exp (2 * x) * u := by
  simp [coefficient, ScalarField.directionalDerivative]
  ring

/-- The nonconstant metric `Gₓ(u,v)=e^(2x)uv`. -/
def scaleBase : ℝ →L[ℝ] ContinuousBilinForm ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight baseForm

@[simp]
theorem scaleBase_apply (a u v : ℝ) :
    scaleBase a u v = a * u * v := by
  simp [scaleBase, baseForm]
  ring

def metricField : BilinearField ℝ where
  toFun := fun x ↦ scaleBase (coefficient x)
  derivative := fun x ↦
    scaleBase.comp (coefficient.derivative x)
  hasFDerivAt := fun x ↦ by
    have hout :
        HasFDerivAt (fun a : ℝ ↦ scaleBase a) scaleBase (coefficient x) :=
      scaleBase.hasFDerivAt
    simpa only [Function.comp_apply] using
      HasFDerivAt.comp (f := coefficient.toFun)
        (g := fun a : ℝ ↦ scaleBase a) x hout
        (coefficient.hasFDerivAt x)

@[simp]
theorem metricField_apply (x u v : ℝ) :
    metricField x u v = Real.exp (2 * x) * u * v := by
  simp [metricField]

@[simp]
theorem metricField_derivative_apply (x a u v : ℝ) :
    metricField.derivative x a u v =
      2 * Real.exp (2 * x) * a * u * v := by
  simp [metricField, coefficient, scaleBase]
  ring

/-- The one-dimensional exponential pseudo-metric. -/
def metric : AffinePseudoMetric ℝ where
  field := metricField
  symmetric := fun x ↦ by
    constructor
    intro u v
    simp [metricField_apply]
    ring
  nondegenerate := fun x ↦ by
    constructor
    · intro u hu
      have h := hu 1
      simp only [ContinuousBilinForm.toBilinForm_apply,
        metricField_apply, mul_one] at h
      exact (mul_eq_zero.mp h).resolve_left (Real.exp_ne_zero _)
    · intro v hv
      have h := hv 1
      simp only [ContinuousBilinForm.toBilinForm_apply,
        metricField_apply, mul_one] at h
      exact (mul_eq_zero.mp h).resolve_left (Real.exp_ne_zero _)

@[simp]
theorem metric_form (x u v : ℝ) :
    metric.form x u v = Real.exp (2 * x) * u * v :=
  metricField_apply x u v

/-- The constant unit homothetic vector field. -/
def vector : VectorField ℝ :=
  VectorField.const 1

@[simp]
theorem vector_apply (x : ℝ) :
    vector x = 1 :=
  rfl

@[simp]
theorem vector_derivative (x u : ℝ) :
    vector.derivative x u = 0 :=
  rfl

/-- The potential `W(x)=e^(2x)`. -/
def potential : ScalarField ℝ :=
  coefficient

/-- Scaling a real number into the derivative covector `u ↦ 2au`. -/
def derivativeScale : ℝ →L[ℝ] Covector ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight
    (ContinuousLinearMap.toSpanSingleton ℝ 2)

@[simp]
theorem derivativeScale_apply (a u : ℝ) :
    derivativeScale a u = 2 * a * u := by
  simp [derivativeScale]
  ring

/-- The Hessian `4 e^(2x) du dv` of the exponential potential. -/
def potentialHessian (x : ℝ) : ContinuousBilinForm ℝ :=
  derivativeScale.comp (coefficient.derivative x)

@[simp]
theorem potentialHessian_apply (x u v : ℝ) :
    potentialHessian x u v = 4 * Real.exp (2 * x) * u * v := by
  simp [potentialHessian, derivativeScale, coefficient]
  ring

/-- The exponential potential has its explicit symmetric Hessian. -/
def potential_hasSymmetricHessian :
    HasSymmetricHessian ℝ potential where
  hessian := potentialHessian
  hasFDerivAt_derivative := fun x ↦ by
    have heq :
        potential.derivative =
          fun y ↦ derivativeScale (coefficient y) := by
      funext y
      apply ContinuousLinearMap.ext
      intro u
      simp [potential, derivativeScale, coefficient]
    rw [heq]
    have hout :
        HasFDerivAt (fun a : ℝ ↦ derivativeScale a)
          derivativeScale (coefficient x) :=
      derivativeScale.hasFDerivAt
    simpa only [Function.comp_apply, potentialHessian] using
      HasFDerivAt.comp (f := coefficient.toFun)
        (g := fun a : ℝ ↦ derivativeScale a) x hout
        (coefficient.hasFDerivAt x)
  symmetric := by
    intro x u v
    simp only [potentialHessian_apply]
    ring

/--
The nonconstant model
`Gₓ=e^(2x)`, `V=1`, `W=e^(2x)` is a closed homothety.
-/
def closedHomothety : ClosedHomothety ℝ where
  metric := metric
  vector := vector
  potential := potential
  homothetic := by
    intro x u v
    change
      metricField.derivative x 1 u v
        + metricField x 0 v + metricField x u 0 =
      (2 * 1) * (metricField x u v)
    rw [metricField_derivative_apply, metricField_apply,
      metricField_apply, metricField_apply]
    ring
  exact := by
    intro x u
    change metric.form x 1 u =
      (1 / 2 : ℝ) * coefficient.directionalDerivative x u
    rw [metric_form, coefficient_directionalDerivative]
    ring
  weight := by
    intro x
    change coefficient.directionalDerivative x 1 =
      (2 * 1) * coefficient x
    rw [coefficient_directionalDerivative, coefficient_apply]
    ring

@[simp]
theorem closedHomothety_homothetic (x u v : ℝ) :
    lieDerivativeMetric closedHomothety.metric closedHomothety.vector x u v =
      2 * closedHomothety.metric.form x u v :=
  by
    simpa using closedHomothety.homothetic x u v

@[simp]
theorem closedHomothety_exact (x u : ℝ) :
    closedHomothety.metric.form x (closedHomothety.vector x) u =
      (1 / 2 : ℝ) *
        closedHomothety.potential.directionalDerivative x u :=
  closedHomothety.exact x u

@[simp]
theorem closedHomothety_norm_sq (x : ℝ) :
    closedHomothety.metric.form x
        (closedHomothety.vector x) (closedHomothety.vector x) =
      closedHomothety.potential x :=
  by
    simpa using closedHomothety.norm_sq_eq_weight_potential x

/-- The exponential model's lower one-form is closed with its explicit C² witness. -/
theorem closedHomothety_lowerOneForm_isClosed :
    IsClosedOneForm ℝ
      (lowerOneForm closedHomothety.metric closedHomothety.vector) :=
  closedHomothety.lowerOneForm_isClosed potential_hasSymmetricHessian

end ExpLine

end

end ConformalSigma
end LeanPlayground

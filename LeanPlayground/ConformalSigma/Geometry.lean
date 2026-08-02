/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.Basic

/-!
# Coordinate pseudo-Riemannian geometry for conformal sigma models

This file provides a deliberately coordinate-level foundation for target
geometry.  The target is a finite-dimensional real normed vector space, so
ordinary Fréchet derivatives can be used without introducing a manifold or
bundle API.  Scalar, vector, and bilinear fields carry both their derivative
and a proof that it is the actual Fréchet derivative.

The main structure is `WeightedClosedHomothety`.  It packages

* `ℒ_V G = 2 κ G`,
* `G(V, -) = (1 / 2) dW`, and
* `dW(V) = 2 κ W`.

Exactness is part of the data.  The theorem that the corresponding one-form is
closed additionally records the genuinely required second-derivative
regularity, rather than hiding it in the definition.
-/

namespace LeanPlayground
namespace ConformalSigma

open ContinuousLinearMap
open LinearMap (BilinForm)

universe u

noncomputable section

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Continuous covectors on a real normed vector space. -/
abbrev Covector (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V →L[ℝ] ℝ

/-- Continuous bilinear forms, curried as continuous linear maps. -/
abbrev ContinuousBilinForm
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V →L[ℝ] Covector V

namespace ContinuousBilinForm

/-- Forget continuity and regard a continuous bilinear form as an algebraic one. -/
def toBilinForm (B : ContinuousBilinForm V) : BilinForm ℝ V where
  toFun u := (B u).toLinearMap
  map_add' u v := by
    ext w
    simp
  map_smul' c u := by
    ext w
    simp

@[simp]
theorem toBilinForm_apply (B : ContinuousBilinForm V) (u v : V) :
    B.toBilinForm u v = B u v :=
  rfl

/--
Upgrade an algebraic bilinear form on a finite-dimensional normed space to a
continuous bilinear form.
-/
def ofBilinForm [FiniteDimensional ℝ V] (B : BilinForm ℝ V) :
    ContinuousBilinForm V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap (B u)
      map_add' := by
        intro u v
        ext w
        simp
      map_smul' := by
        intro c u
        ext w
        simp }

@[simp]
theorem ofBilinForm_apply [FiniteDimensional ℝ V]
    (B : BilinForm ℝ V) (u v : V) :
    ofBilinForm B u v = B u v :=
  rfl

@[simp]
theorem toBilinForm_ofBilinForm [FiniteDimensional ℝ V]
    (B : BilinForm ℝ V) :
    (ofBilinForm B).toBilinForm = B :=
  rfl

end ContinuousBilinForm

/--
A scalar field together with a certified first Fréchet derivative.

Keeping the derivative as data makes tensor formulas stable under later
changes of coordinates while `hasFDerivAt` prevents inconsistent derivatives
from being supplied.
-/
structure ScalarField
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  toFun : V → ℝ
  derivative : V → (V →L[ℝ] ℝ)
  hasFDerivAt : ∀ x, HasFDerivAt toFun (derivative x) x

namespace ScalarField

instance : CoeFun (ScalarField V) fun _ ↦ V → ℝ :=
  ⟨ScalarField.toFun⟩

/-- The directional derivative `dfₓ(u)`. -/
def directionalDerivative (f : ScalarField V) (x u : V) : ℝ :=
  f.derivative x u

@[simp]
theorem derivative_eq_fderiv (f : ScalarField V) (x : V) :
    fderiv ℝ f.toFun x = f.derivative x :=
  (f.hasFDerivAt x).fderiv

/-- A constant scalar field. -/
def const (c : ℝ) : ScalarField V where
  toFun := fun _ ↦ c
  derivative := fun _ ↦ 0
  hasFDerivAt := fun x ↦ hasFDerivAt_const c x

@[simp]
theorem const_apply (c : ℝ) (x : V) :
    const (V := V) c x = c :=
  rfl

@[simp]
theorem const_directionalDerivative (c : ℝ) (x u : V) :
    (const (V := V) c).directionalDerivative x u = 0 :=
  rfl

end ScalarField

/-- A vector field together with a certified first Fréchet derivative. -/
structure VectorField
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  toFun : V → V
  derivative : V → (V →L[ℝ] V)
  hasFDerivAt : ∀ x, HasFDerivAt toFun (derivative x) x

namespace VectorField

instance : CoeFun (VectorField V) fun _ ↦ V → V :=
  ⟨VectorField.toFun⟩

@[simp]
theorem derivative_eq_fderiv (X : VectorField V) (x : V) :
    fderiv ℝ X.toFun x = X.derivative x :=
  (X.hasFDerivAt x).fderiv

/-- The identity, or Euler, vector field. -/
def identity : VectorField V where
  toFun := id
  derivative := fun _ ↦ ContinuousLinearMap.id ℝ V
  hasFDerivAt := fun x ↦ hasFDerivAt_id x

@[simp]
theorem identity_apply (x : V) :
    identity (V := V) x = x :=
  rfl

@[simp]
theorem identity_derivative (x : V) :
    (identity (V := V)).derivative x = ContinuousLinearMap.id ℝ V :=
  rfl

/-- A constant vector field. -/
def const (v : V) : VectorField V where
  toFun := fun _ ↦ v
  derivative := fun _ ↦ 0
  hasFDerivAt := fun x ↦ hasFDerivAt_const v x

end VectorField

/-- A bilinear-form field together with a certified first Fréchet derivative. -/
structure BilinearField
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  toFun : V → ContinuousBilinForm V
  derivative : V → (V →L[ℝ] ContinuousBilinForm V)
  hasFDerivAt : ∀ x, HasFDerivAt toFun (derivative x) x

namespace BilinearField

instance : CoeFun (BilinearField V) fun _ ↦ V → ContinuousBilinForm V :=
  ⟨BilinearField.toFun⟩

@[simp]
theorem derivative_eq_fderiv (G : BilinearField V) (x : V) :
    fderiv ℝ G.toFun x = G.derivative x :=
  (G.hasFDerivAt x).fderiv

/-- A constant bilinear-form field. -/
def const (B : ContinuousBilinForm V) : BilinearField V where
  toFun := fun _ ↦ B
  derivative := fun _ ↦ 0
  hasFDerivAt := fun x ↦ hasFDerivAt_const B x

@[simp]
theorem const_apply (B : ContinuousBilinForm V) (x : V) :
    const (V := V) B x = B :=
  rfl

@[simp]
theorem const_derivative (B : ContinuousBilinForm V) (x u : V) :
    (const (V := V) B).derivative x u = 0 :=
  rfl

end BilinearField

/--
A smooth-enough pseudo-metric in one global affine coordinate chart.

Only first differentiability is required at this layer.  Symmetry and
nondegeneracy refer to the underlying algebraic bilinear form at each point.
-/
structure AffinePseudoMetric
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  field : BilinearField V
  symmetric : ∀ x, (field x).toBilinForm.IsSymm
  nondegenerate : ∀ x, (field x).toBilinForm.Nondegenerate

namespace AffinePseudoMetric

/-- The metric evaluated at a point and two tangent vectors. -/
def form (G : AffinePseudoMetric V) (x u v : V) : ℝ :=
  G.field x u v

@[simp]
theorem form_eq (G : AffinePseudoMetric V) (x u v : V) :
    G.form x u v = G.field x u v :=
  rfl

theorem form_symmetric (G : AffinePseudoMetric V) (x u v : V) :
    G.form x u v = G.form x v u :=
  (G.symmetric x).eq u v

/-- The algebraic bilinear form at `x`. -/
def algebraicForm (G : AffinePseudoMetric V) (x : V) : BilinForm ℝ V :=
  (G.field x).toBilinForm

@[simp]
theorem algebraicForm_apply (G : AffinePseudoMetric V) (x u v : V) :
    G.algebraicForm x u v = G.form x u v :=
  rfl

/-- Metric lowering as an algebraic linear equivalence to the finite dual. -/
noncomputable def lowerEquiv [FiniteDimensional ℝ V]
    (G : AffinePseudoMetric V) (x : V) :
    V ≃ₗ[ℝ] Module.Dual ℝ V :=
  (G.algebraicForm x).toDual (G.nondegenerate x)

@[simp]
theorem lowerEquiv_apply_apply [FiniteDimensional ℝ V]
    (G : AffinePseudoMetric V) (x u v : V) :
    G.lowerEquiv x u v = G.form x u v :=
  rfl

@[simp]
theorem lowerEquiv_symm_apply [FiniteDimensional ℝ V]
    (G : AffinePseudoMetric V) (x : V) (p : Module.Dual ℝ V) (v : V) :
    G.form x ((G.lowerEquiv x).symm p) v = p v :=
  LinearMap.BilinForm.apply_toDual_symm_apply
    (B := G.algebraicForm x) (hB := G.nondegenerate x) p v

/-- The inverse metric on algebraic covectors. -/
noncomputable def inverseForm [FiniteDimensional ℝ V]
    (G : AffinePseudoMetric V) (x : V) :
    BilinForm ℝ (Module.Dual ℝ V) :=
  (G.algebraicForm x).comp
    (G.lowerEquiv x).symm.toLinearMap
    (G.lowerEquiv x).symm.toLinearMap

@[simp]
theorem inverseForm_apply [FiniteDimensional ℝ V]
    (G : AffinePseudoMetric V) (x : V)
    (p q : Module.Dual ℝ V) :
    G.inverseForm x p q =
      G.form x ((G.lowerEquiv x).symm p) ((G.lowerEquiv x).symm q) := by
  simp [inverseForm]

@[simp]
theorem inverseForm_lower_lower [FiniteDimensional ℝ V]
    (G : AffinePseudoMetric V) (x u v : V) :
    G.inverseForm x (G.lowerEquiv x u) (G.lowerEquiv x v) = G.form x u v := by
  simp

theorem inverseForm_symmetric [FiniteDimensional ℝ V]
    (G : AffinePseudoMetric V) (x : V) :
    (G.inverseForm x).IsSymm := by
  constructor
  intro p q
  simpa only [inverseForm_apply] using
    G.form_symmetric x ((G.lowerEquiv x).symm p) ((G.lowerEquiv x).symm q)

end AffinePseudoMetric

/--
The coordinate Lie derivative of a covariant metric:

`(ℒ_X G)ₓ(u,v) = DGₓ(Xₓ)(u,v) + Gₓ(DXₓu,v) + Gₓ(u,DXₓv)`.
-/
def lieDerivativeMetric (G : AffinePseudoMetric V) (X : VectorField V)
    (x u v : V) : ℝ :=
  G.field.derivative x (X x) u v
    + G.form x (X.derivative x u) v
    + G.form x u (X.derivative x v)

/-- The metric-lowered one-form `G(V, -)`. -/
def lowerOneForm (G : AffinePseudoMetric V) (X : VectorField V) :
    V → Covector V :=
  fun x ↦ G.field x (X x)

/--
A closed homothety with an arbitrary weight `κ`.

The normalization agrees with the two-time convention:
`G(V, -) = (1 / 2) dW`.
-/
structure WeightedClosedHomothety
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] (κ : ℝ) where
  metric : AffinePseudoMetric V
  vector : VectorField V
  potential : ScalarField V
  homothetic :
    ∀ x u v, lieDerivativeMetric metric vector x u v =
      (2 * κ) * metric.form x u v
  exact :
    ∀ x u, metric.form x (vector x) u =
      (1 / 2 : ℝ) * potential.directionalDerivative x u
  weight :
    ∀ x, potential.directionalDerivative x (vector x) =
      (2 * κ) * potential x

/-- The usual weight-one closed homothety. -/
abbrev ClosedHomothety
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  WeightedClosedHomothety V (1 : ℝ)

namespace WeightedClosedHomothety

/-- Evaluating exactness along the homothetic vector gives `G(V,V)=κW`. -/
theorem norm_sq_eq_weight_potential {κ : ℝ}
    (H : WeightedClosedHomothety V κ) (x : V) :
    H.metric.form x (H.vector x) (H.vector x) = κ * H.potential x := by
  rw [H.exact, H.weight]
  ring

/-- The lower one-form is pointwise exactly half of `dW`. -/
theorem lowerOneForm_eq_half_differential {κ : ℝ}
    (H : WeightedClosedHomothety V κ) :
    lowerOneForm H.metric H.vector =
      fun x ↦ (1 / 2 : ℝ) • H.potential.derivative x := by
  funext x
  ext u
  simpa [lowerOneForm, ScalarField.directionalDerivative] using H.exact x u

/--
The Lie derivative induced on the inverse metric.

This algebraic definition is the derivative-of-inverse identity.  It avoids
claiming differentiability of the inverse field before that regularity is
available.
-/
noncomputable def inverseLieDerivative [FiniteDimensional ℝ V] {κ : ℝ}
    (H : WeightedClosedHomothety V κ) (x : V) :
    BilinForm ℝ (Module.Dual ℝ V) :=
  -((ContinuousBilinForm.toBilinForm
      (H.metric.field.derivative x (H.vector x))).comp
        (H.metric.lowerEquiv x).symm.toLinearMap
        (H.metric.lowerEquiv x).symm.toLinearMap
    + (H.metric.algebraicForm x).comp
        ((H.vector.derivative x).toLinearMap.comp
          (H.metric.lowerEquiv x).symm.toLinearMap)
        (H.metric.lowerEquiv x).symm.toLinearMap
    + (H.metric.algebraicForm x).comp
        (H.metric.lowerEquiv x).symm.toLinearMap
        ((H.vector.derivative x).toLinearMap.comp
          (H.metric.lowerEquiv x).symm.toLinearMap))

@[simp]
theorem inverseLieDerivative_apply [FiniteDimensional ℝ V] {κ : ℝ}
    (H : WeightedClosedHomothety V κ) (x : V)
    (p q : Module.Dual ℝ V) :
    H.inverseLieDerivative x p q =
      -lieDerivativeMetric H.metric H.vector x
        ((H.metric.lowerEquiv x).symm p)
        ((H.metric.lowerEquiv x).symm q) := by
  simp [inverseLieDerivative, lieDerivativeMetric, AffinePseudoMetric.algebraicForm,
    AffinePseudoMetric.form]

/-- A homothety of `G` induces weight `-2κ` on the inverse metric. -/
theorem inverseLieDerivative_eq [FiniteDimensional ℝ V] {κ : ℝ}
    (H : WeightedClosedHomothety V κ) (x : V) :
    H.inverseLieDerivative x = (-2 * κ) • H.metric.inverseForm x := by
  ext p q
  rw [inverseLieDerivative_apply, H.homothetic]
  simp [AffinePseudoMetric.inverseForm_apply]

end WeightedClosedHomothety

/-- A scalar field whose certified differential is itself differentiable with symmetric Hessian. -/
structure HasSymmetricHessian
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ScalarField V) where
  hessian : V → ContinuousBilinForm V
  hasFDerivAt_derivative :
    ∀ x, HasFDerivAt f.derivative (hessian x) x
  symmetric :
    ∀ x u v, hessian x u v = hessian x v u

/-- Coordinate closedness of a differentiable one-form. -/
def IsClosedOneForm
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : V → Covector V) : Prop :=
  Differentiable ℝ α ∧
    ∀ x u v, fderiv ℝ α x u v = fderiv ℝ α x v u

namespace WeightedClosedHomothety

/--
Exactness implies closedness once the potential has the explicit second
regularity needed for equality of mixed derivatives.
-/
theorem lowerOneForm_isClosed {κ : ℝ}
    (H : WeightedClosedHomothety V κ)
    (hW : HasSymmetricHessian V H.potential) :
    IsClosedOneForm V (lowerOneForm H.metric H.vector) := by
  have heq := H.lowerOneForm_eq_half_differential
  have hderiv :
      ∀ x, HasFDerivAt (lowerOneForm H.metric H.vector)
        ((1 / 2 : ℝ) • hW.hessian x) x := by
    intro x
    rw [heq]
    exact (hW.hasFDerivAt_derivative x).const_smul (1 / 2 : ℝ)
  refine ⟨fun x ↦ (hderiv x).differentiableAt, ?_⟩
  intro x u v
  rw [(hderiv x).fderiv]
  simp only [smul_apply, smul_eq_mul]
  rw [hW.symmetric x u v]

end WeightedClosedHomothety

end

end ConformalSigma
end LeanPlayground

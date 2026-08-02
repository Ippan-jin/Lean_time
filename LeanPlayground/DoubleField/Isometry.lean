/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DoubleField.Geometry
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv

/-!
# Coordinate-free doubled isometries

`DoubledIsometry η` is the continuous real form of the `O(D,D)` symmetry
attached to an existing `DoubledMetric`.  Besides the group action on doubled
space, this file supplies certified pullback of scalar fields and proves
covariance of the strong section constraint.
-/

namespace LeanPlayground
namespace DoubleField

open ConformalSigma

universe u

noncomputable section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous linear automorphism preserving a doubled metric. -/
structure DoubledIsometry (η : DoubledMetric E) where
  toContinuousLinearEquiv : E ≃L[ℝ] E
  map_form' : ∀ u v, η.form (toContinuousLinearEquiv u)
    (toContinuousLinearEquiv v) = η.form u v

namespace DoubledIsometry

variable {η : DoubledMetric E}

instance : CoeFun (DoubledIsometry η) (fun _ ↦ E → E) :=
  ⟨fun g ↦ g.toContinuousLinearEquiv⟩

@[simp]
theorem map_form (g : DoubledIsometry η) (u v : E) :
    η.form (g u) (g v) = η.form u v :=
  g.map_form' u v

@[ext]
theorem ext {g h : DoubledIsometry η} (hfun : ∀ x, g x = h x) : g = h := by
  cases g with
  | mk ge gp =>
    cases h with
    | mk he hp =>
      have hge : ge = he := by
        apply ContinuousLinearEquiv.ext
        funext x
        exact hfun x
      subst he
      rfl

instance : One (DoubledIsometry η) where
  one :=
    { toContinuousLinearEquiv := ContinuousLinearEquiv.refl ℝ E
      map_form' := fun _ _ ↦ rfl }

instance : Mul (DoubledIsometry η) where
  mul g h :=
    { toContinuousLinearEquiv := h.toContinuousLinearEquiv.trans
        g.toContinuousLinearEquiv
      map_form' := by
        intro u v
        change η.form (g (h u)) (g (h v)) = η.form u v
        rw [g.map_form, h.map_form] }

instance : Inv (DoubledIsometry η) where
  inv g :=
    { toContinuousLinearEquiv := g.toContinuousLinearEquiv.symm
      map_form' := by
        intro u v
        calc
          η.form (g.toContinuousLinearEquiv.symm u)
              (g.toContinuousLinearEquiv.symm v) =
              η.form (g (g.toContinuousLinearEquiv.symm u))
                (g (g.toContinuousLinearEquiv.symm v)) :=
            (g.map_form (g.toContinuousLinearEquiv.symm u)
              (g.toContinuousLinearEquiv.symm v)).symm
          _ = η.form u v := by
            rw [g.toContinuousLinearEquiv.apply_symm_apply,
              g.toContinuousLinearEquiv.apply_symm_apply] }

@[simp]
theorem one_apply (x : E) : (1 : DoubledIsometry η) x = x :=
  rfl

@[simp]
theorem mul_apply (g h : DoubledIsometry η) (x : E) :
    (g * h) x = g (h x) :=
  rfl

@[simp]
theorem inv_apply_apply (g : DoubledIsometry η) (x : E) :
    g⁻¹ (g x) = x :=
  g.toContinuousLinearEquiv.symm_apply_apply x

@[simp]
theorem apply_inv_apply (g : DoubledIsometry η) (x : E) :
    g (g⁻¹ x) = x :=
  g.toContinuousLinearEquiv.apply_symm_apply x

instance : Group (DoubledIsometry η) where
  mul_assoc _ _ _ := by apply ext; intro x; rfl
  one_mul _ := by apply ext; intro x; rfl
  mul_one _ := by apply ext; intro x; rfl
  inv_mul_cancel g := by apply ext; intro x; exact inv_apply_apply g x

instance : MulAction (DoubledIsometry η) E where
  smul g x := g x
  one_smul := one_apply
  mul_smul := mul_apply

@[simp]
theorem smul_eq_apply (g : DoubledIsometry η) (x : E) : g • x = g x :=
  rfl

/-- Move an isometry from the left slot to an inverse in the right slot. -/
theorem map_form_left (g : DoubledIsometry η) (u v : E) :
    η.form (g u) v = η.form u (g⁻¹ v) := by
  rw [← g.map_form u (g⁻¹ v), g.apply_inv_apply]

/-- Move an isometry from the right slot to an inverse in the left slot. -/
theorem map_form_right (g : DoubledIsometry η) (u v : E) :
    η.form u (g v) = η.form (g⁻¹ u) v := by
  rw [← g.map_form (g⁻¹ u) v, g.apply_inv_apply]

/-- Forget continuity to obtain Mathlib's bilinear-form isometry equivalence. -/
def toBilinFormIsometryEquiv (g : DoubledIsometry η) :
    η.form.toBilinForm.IsometryEquiv η.form.toBilinForm where
  toLinearEquiv := g.toContinuousLinearEquiv.toLinearEquiv
  map_app' := by
    intro u v
    exact g.map_form u v

/-- Pull a covector back along the underlying linear equivalence. -/
def covectorPullback (g : DoubledIsometry η) (a : Covector E) : Covector E :=
  a.comp g.toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem covectorPullback_apply (g : DoubledIsometry η)
    (a : Covector E) (x : E) :
    g.covectorPullback a x = a (g x) :=
  rfl

/-- Raising a pulled-back covector is equivariant under an isometry. -/
theorem sharp_covectorPullback (g : DoubledIsometry η) (a : Covector E) :
    η.sharp (g.covectorPullback a) = g⁻¹ (η.sharp a) := by
  apply η.lowerEquiv.injective
  ext u
  rw [η.lower_sharp]
  change a (g u) = η.form (g⁻¹ (η.sharp a)) u
  calc
    a (g u) = η.form (η.sharp a) (g u) := by
      rw [← congrArg (fun b : Covector E ↦ b (g u)) (η.lower_sharp a)]
      rfl
    _ = η.form (g (g⁻¹ (η.sharp a))) (g u) := by
      rw [g.apply_inv_apply]
    _ = η.form (g⁻¹ (η.sharp a)) u := g.map_form _ _

/-- Inverse-metric contraction is invariant under covector pullback. -/
theorem contract_covectorPullback (g : DoubledIsometry η)
    (a b : Covector E) :
    η.contract (g.covectorPullback a) (g.covectorPullback b) =
      η.contract a b := by
  simp [DoubledMetric.contract, sharp_covectorPullback]

end DoubledIsometry

namespace ScalarField

/-- Certified precomposition of a scalar field by a continuous linear equivalence. -/
def linearPullback (e : E ≃L[ℝ] E) (f : ScalarField E) : ScalarField E where
  toFun := fun x ↦ f (e x)
  derivative := fun x ↦
    (f.derivative (e x)).comp e.toContinuousLinearMap
  hasFDerivAt := by
    intro x
    exact (f.hasFDerivAt (e x)).comp x e.hasFDerivAt

@[simp]
theorem linearPullback_apply (e : E ≃L[ℝ] E) (f : ScalarField E) (x : E) :
    linearPullback e f x = f (e x) :=
  rfl

@[simp]
theorem linearPullback_derivative_apply
    (e : E ≃L[ℝ] E) (f : ScalarField E) (x u : E) :
    (linearPullback e f).derivative x u = f.derivative (e x) (e u) :=
  rfl

@[ext]
theorem ext_fun {f g : ScalarField E} (h : ∀ x, f x = g x) : f = g := by
  cases f with
  | mk ff df hf =>
    cases g with
    | mk gg dg hg =>
      have hfg : ff = gg := funext h
      subst gg
      have hdf : df = dg := funext fun x ↦ (hf x).unique (hg x)
      subst dg
      rfl

end ScalarField

namespace DoubledIsometry

variable {η : DoubledMetric E}

/-- The contragredient action on scalar fields, `g ⋅ f = f ∘ g⁻¹`. -/
def pullback (g : DoubledIsometry η) (f : ScalarField E) : ScalarField E :=
  ScalarField.linearPullback g.toContinuousLinearEquiv.symm f

@[simp]
theorem pullback_apply (g : DoubledIsometry η) (f : ScalarField E) (x : E) :
    g.pullback f x = f (g⁻¹ x) :=
  rfl

@[simp]
theorem pullback_derivative_apply (g : DoubledIsometry η)
    (f : ScalarField E) (x u : E) :
    (g.pullback f).derivative x u = f.derivative (g⁻¹ x) (g⁻¹ u) :=
  rfl

instance : MulAction (DoubledIsometry η) (ScalarField E) where
  smul := pullback
  one_smul f := by
    apply ScalarField.ext_fun
    intro x
    rfl
  mul_smul g h f := by
    apply ScalarField.ext_fun
    intro x
    rfl

@[simp]
theorem smul_scalarField_eq_pullback (g : DoubledIsometry η)
    (f : ScalarField E) : g • f = g.pullback f :=
  rfl

/-- Strong-section covariance for direct precomposition by an isometry. -/
theorem strongSectionPair_linearPullback (g : DoubledIsometry η)
    {f h : ScalarField E} (hs : StrongSectionPair η f h) :
    StrongSectionPair η
      (ScalarField.linearPullback g.toContinuousLinearEquiv f)
      (ScalarField.linearPullback g.toContinuousLinearEquiv h) := by
  intro x
  change η.contract
    (g.covectorPullback (f.derivative (g x)))
    (g.covectorPullback (h.derivative (g x))) = 0
  rw [g.contract_covectorPullback]
  exact hs (g x)

/-- The strong section constraint is covariant under the scalar-field action. -/
theorem strongSectionPair_smul (g : DoubledIsometry η)
    {f h : ScalarField E} (hs : StrongSectionPair η f h) :
    StrongSectionPair η (g • f) (g • h) := by
  exact strongSectionPair_linearPullback (g := g⁻¹) hs

end DoubledIsometry

end


end DoubleField
end LeanPlayground

/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DoubleField.GaugeFlow
import LeanPlayground.DoubleField.Isometry
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The standard split section of doubled space

This file realizes the constant `O(D,D)` pairing on an `L²` product.  It
also embeds ordinary scalar fields as fields that depend only on the first
coordinate and proves the strong section constraint for every pair of such
fields.
-/

namespace LeanPlayground
namespace DoubleField
namespace SplitSection

open ConformalSigma
open scoped InnerProductSpace NNReal

universe u

noncomputable section

variable (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The normed doubled space with its Hilbert-product norm. -/
abbrev Space := WithLp 2 (W × W)

/-- Exchange physical and dual coordinates. -/
def swap : Space W ≃L[ℝ] Space W :=
  (LinearIsometryEquiv.withLpProdComm 2 ℝ W W).toContinuousLinearEquiv

@[simp]
theorem swap_apply (z : Space W) :
    swap W z = WithLp.toLp 2 (z.snd, z.fst) :=
  rfl

/-- The standard split pairing, obtained by lowering after exchanging factors. -/
def metric [CompleteSpace W] : DoubledMetric (Space W) where
  lowerEquiv :=
    (swap W).trans
      (InnerProductSpace.toDual ℝ (Space W)).toContinuousLinearEquiv
  symmetric := by
    intro u v
    change ⟪swap W u, v⟫_ℝ = ⟪swap W v, u⟫_ℝ
    simp [swap, WithLp.prod_inner_apply, real_inner_comm, add_comm]

@[simp]
theorem metric_form_apply [CompleteSpace W] (u v : Space W) :
    (metric W).form u v =
      ⟪u.snd, v.fst⟫_ℝ + ⟪u.fst, v.snd⟫_ℝ := by
  change ⟪swap W u, v⟫_ℝ = _
  simp [swap, WithLp.prod_inner_apply]

/-- Lift a scalar field from the physical factor to doubled space. -/
def physicalLift (f : ScalarField W) : ScalarField (Space W) where
  toFun := fun z ↦ f z.fst
  derivative := fun z ↦ (f.derivative z.fst).comp (WithLp.fstL 2 ℝ W W)
  hasFDerivAt := by
    intro z
    exact (f.hasFDerivAt z.fst).comp z
      ((WithLp.fstL 2 ℝ W W).hasFDerivAt)

@[simp]
theorem physicalLift_apply (f : ScalarField W) (z : Space W) :
    physicalLift W f z = f z.fst :=
  rfl

@[simp]
theorem physicalLift_derivative_apply
    (f : ScalarField W) (z u : Space W) :
    (physicalLift W f).derivative z u = f.derivative z.fst u.fst :=
  rfl

/-- Lift a scalar field from the dual factor to doubled space. -/
def dualLift (f : ScalarField W) : ScalarField (Space W) where
  toFun := fun z ↦ f z.snd
  derivative := fun z ↦ (f.derivative z.snd).comp (WithLp.sndL 2 ℝ W W)
  hasFDerivAt := by
    intro z
    exact (f.hasFDerivAt z.snd).comp z
      ((WithLp.sndL 2 ℝ W W).hasFDerivAt)

@[simp]
theorem dualLift_apply (f : ScalarField W) (z : Space W) :
    dualLift W f z = f z.snd :=
  rfl

@[simp]
theorem dualLift_derivative_apply
    (f : ScalarField W) (z u : Space W) :
    (dualLift W f).derivative z u = f.derivative z.snd u.snd :=
  rfl

/-- Coordinate exchange is a continuous `O(D,D)` isometry of the split metric. -/
def swapIsometry [CompleteSpace W] : DoubledIsometry (metric W) where
  toContinuousLinearEquiv := swap W
  map_form' := by
    intro u v
    simp only [metric_form_apply]
    simp [swap, add_comm]

@[simp]
theorem swapIsometry_apply [CompleteSpace W] (z : Space W) :
    swapIsometry W z = swap W z :=
  rfl

@[simp]
theorem swapIsometry_sq [CompleteSpace W] :
    (swapIsometry W : DoubledIsometry (metric W)) * swapIsometry W = 1 := by
  apply DoubledIsometry.ext
  intro z
  rfl

/-- Pulling a physical field through coordinate exchange gives its dual lift. -/
theorem linearPullback_swap_physicalLift [CompleteSpace W]
    (f : ScalarField W) :
    ScalarField.linearPullback (swap W) (physicalLift W f) = dualLift W f := by
  apply ScalarField.ext_fun
  intro z
  rfl

/-- Pulling a dual field through coordinate exchange gives its physical lift. -/
theorem linearPullback_swap_dualLift [CompleteSpace W]
    (f : ScalarField W) :
    ScalarField.linearPullback (swap W) (dualLift W f) = physicalLift W f := by
  apply ScalarField.ext_fun
  intro z
  rfl

/-- The scalar-field `O(D,D)` action exchanges the two polarizations. -/
theorem swapIsometry_smul_physicalLift [CompleteSpace W]
    (f : ScalarField W) :
    swapIsometry W • physicalLift W f = dualLift W f := by
  apply ScalarField.ext_fun
  intro z
  rfl

/-- The scalar-field `O(D,D)` action exchanges dual and physical lifts. -/
theorem swapIsometry_smul_dualLift [CompleteSpace W]
    (f : ScalarField W) :
    swapIsometry W • dualLift W f = physicalLift W f := by
  apply ScalarField.ext_fun
  intro z
  rfl

/-- Precompose a physical covector with projection to the physical factor. -/
def physicalCovectorLift : Covector W →L[ℝ] Covector (Space W) :=
  (ContinuousLinearMap.compL ℝ (Space W) W ℝ).flip
    (WithLp.fstL 2 ℝ W W)

@[simp]
theorem physicalCovectorLift_apply (p : Covector W) (u : Space W) :
    physicalCovectorLift W p u = p u.fst :=
  rfl

/-- A certified physical Hessian lifts to the doubled space. -/
def physicalLiftHasSymmetricHessian
    (f : ScalarField W) (hf : HasSymmetricHessian W f) :
    HasSymmetricHessian (Space W) (physicalLift W f) where
  hessian := fun z ↦
    (physicalCovectorLift W).comp
      ((hf.hessian z.fst).comp (WithLp.fstL 2 ℝ W W))
  hasFDerivAt_derivative := by
    intro z
    have hProjected :
        HasFDerivAt (fun y : Space W ↦ f.derivative y.fst)
          ((hf.hessian z.fst).comp (WithLp.fstL 2 ℝ W W)) z :=
      (hf.hasFDerivAt_derivative z.fst).comp z
        ((WithLp.fstL 2 ℝ W W).hasFDerivAt)
    exact (physicalCovectorLift W).hasFDerivAt.comp z hProjected
  symmetric := by
    intro z u v
    exact hf.symmetric z.fst u.fst v.fst

@[simp]
theorem physicalLift_hessian_apply
    (f : ScalarField W) (hf : HasSymmetricHessian W f)
    (z u v : Space W) :
    (physicalLiftHasSymmetricHessian W f hf).hessian z u v =
      hf.hessian z.fst u.fst v.fst :=
  rfl

/-- Raising a physical covector produces a purely dual vector. -/
@[simp]
theorem metric_sharp_physical_derivative
    [CompleteSpace W]
    (f : ScalarField W) (z : Space W) :
    (metric W).sharp ((physicalLift W f).derivative z) =
      WithLp.toLp 2 (0, (InnerProductSpace.toDual ℝ W).symm (f.derivative z.fst)) := by
  apply (metric W).lowerEquiv.injective
  rw [(metric W).lower_sharp]
  ext u
  change f.derivative z.fst u.fst =
    ⟪swap W
      (WithLp.toLp 2
        (0, (InnerProductSpace.toDual ℝ W).symm (f.derivative z.fst))), u⟫_ℝ
  simp [swap, WithLp.prod_inner_apply]

/-- Fields depending only on one common physical section satisfy the strong constraint. -/
theorem strongSectionPair_physicalLift [CompleteSpace W] (f g : ScalarField W) :
    StrongSectionPair (metric W) (physicalLift W f) (physicalLift W g) := by
  intro z
  rw [DoubledMetric.contract]
  rw [metric_sharp_physical_derivative]
  simp

/-- Fields depending only on one common dual section also satisfy the constraint. -/
theorem strongSectionPair_dualLift [CompleteSpace W] (f g : ScalarField W) :
    StrongSectionPair (metric W) (dualLift W f) (dualLift W g) := by
  have h := (swapIsometry W).strongSectionPair_smul
    (strongSectionPair_physicalLift W f g)
  rw [swapIsometry_smul_physicalLift, swapIsometry_smul_physicalLift] at h
  exact h

/-- A physical-section coordinate-gauge vector points only in the dual factor. -/
@[simp]
theorem coordinateGaugeVector_physicalLift
    [CompleteSpace W]
    (chi psi : ScalarField W) (hpsi : HasSymmetricHessian W psi)
    (z : Space W) :
    coordinateGaugeVector (metric W)
        (physicalLift W chi) (physicalLift W psi)
        (physicalLiftHasSymmetricHessian W psi hpsi) z =
      chi z.fst •
        WithLp.toLp 2
          (0, (InnerProductSpace.toDual ℝ W).symm (psi.derivative z.fst)) := by
  rw [coordinateGaugeVector_apply]
  rw [metric_sharp_physical_derivative]
  rfl

/-- Physical-section coordinate-gauge generators are self-parallel. -/
theorem coordinateGaugeVector_physicalLift_isSelfParallel
    [CompleteSpace W]
    (chi psi : ScalarField W) (hpsi : HasSymmetricHessian W psi) :
    IsSelfParallel
      (coordinateGaugeVector (metric W)
        (physicalLift W chi) (physicalLift W psi)
        (physicalLiftHasSymmetricHessian W psi hpsi)) := by
  intro z
  let X := coordinateGaugeVector (metric W)
    (physicalLift W chi) (physicalLift W psi)
    (physicalLiftHasSymmetricHessian W psi hpsi)
  have hXfst : (X z).fst = 0 := by
    simp [X]
  have hhessian :
      (physicalLiftHasSymmetricHessian W psi hpsi).hessian z (X z) = 0 := by
    ext u
    simp [hXfst]
  have hcoefficient :
      (physicalLift W chi).derivative z (X z) = 0 := by
    simp [hXfst]
  change X.derivative z (X z) = 0
  rw [coordinateGaugeVector_derivative_apply]
  rw [hhessian, hcoefficient]
  simp

/-- The physical-section generator is unchanged by its own affine shift. -/
theorem coordinateGaugeVector_physicalLift_affine_constant
    [CompleteSpace W]
    (chi psi : ScalarField W) (hpsi : HasSymmetricHessian W psi)
    (t : ℝ) (z : Space W) :
    let X := coordinateGaugeVector (metric W)
      (physicalLift W chi) (physicalLift W psi)
      (physicalLiftHasSymmetricHessian W psi hpsi)
    X (z + t • X z) = X z := by
  dsimp only
  simp

/--
The explicit global coordinate-gauge flow on the standard physical section.
It is the affine shift itself because the generator has no physical component.
-/
def physicalCoordinateGaugeFlow
    [CompleteSpace W]
    (chi psi : ScalarField W) (hpsi : HasSymmetricHessian W psi) :
    GeneratedGaugeFlow
      (coordinateGaugeVector (metric W)
        (physicalLift W chi) (physicalLift W psi)
        (physicalLiftHasSymmetricHessian W psi hpsi)) := by
  let X := coordinateGaugeVector (metric W)
    (physicalLift W chi) (physicalLift W psi)
    (physicalLiftHasSymmetricHessian W psi hpsi)
  have hXcontinuous : Continuous X :=
    continuous_iff_continuousAt.mpr fun z ↦ (X.hasFDerivAt z).continuousAt
  refine
    { toFlow :=
        { toFun := fun t z ↦ z + t • X z
          cont' := continuous_snd.add
            (continuous_fst.smul (hXcontinuous.comp continuous_snd))
          map_add' := by
            intro t s z
            rw [coordinateGaugeVector_physicalLift_affine_constant
              W chi psi hpsi s z]
            module
          map_zero' := by
            intro z
            simp }
      generated := ?_ }
  intro t z
  have hline : HasDerivAt (fun s : ℝ ↦ z + s • X z) (X z) t :=
    by simpa only [one_smul] using
      ((hasDerivAt_id' t).smul_const (X z)).const_add z
  exact hline.congr_deriv (by
    rw [coordinateGaugeVector_physicalLift_affine_constant
      W chi psi hpsi t z])

@[simp]
theorem physicalCoordinateGaugeFlow_apply
    [CompleteSpace W]
    (chi psi : ScalarField W) (hpsi : HasSymmetricHessian W psi)
    (t : ℝ) (z : Space W) :
    physicalCoordinateGaugeFlow W chi psi hpsi t z =
      z + t •
        coordinateGaugeVector (metric W)
          (physicalLift W chi) (physicalLift W psi)
          (physicalLiftHasSymmetricHessian W psi hpsi) z :=
  rfl

/-- Every physical-section scalar is invariant under the explicit finite flow. -/
theorem physicalLift_flowInvariant
    [CompleteSpace W]
    (chi psi f : ScalarField W) (hpsi : HasSymmetricHessian W psi) :
    FlowInvariant (physicalCoordinateGaugeFlow W chi psi hpsi)
      (physicalLift W f) :=
  flowInvariant_coordinateGauge_of_strongSection
    (metric W) (physicalLift W chi) (physicalLift W psi) (physicalLift W f)
    (physicalLiftHasSymmetricHessian W psi hpsi)
    (physicalCoordinateGaugeFlow W chi psi hpsi)
    (strongSectionPair_physicalLift W psi f)

/-- The same invariance stated directly for the paper's affine shift. -/
theorem physicalLift_affineInvariant
    [CompleteSpace W]
    (chi psi f : ScalarField W) (hpsi : HasSymmetricHessian W psi) :
    AffineInvariant
      (coordinateGaugeVector (metric W)
        (physicalLift W chi) (physicalLift W psi)
        (physicalLiftHasSymmetricHessian W psi hpsi))
      (physicalLift W f) :=
  affineInvariant_coordinateGauge_of_strongSection
    (metric W) (physicalLift W chi) (physicalLift W psi) (physicalLift W f)
    (physicalLiftHasSymmetricHessian W psi hpsi)
    (physicalCoordinateGaugeFlow W chi psi hpsi)
    (coordinateGaugeVector_physicalLift_isSelfParallel W chi psi hpsi)
    (strongSectionPair_physicalLift W psi f)

end

end SplitSection
end DoubleField
end LeanPlayground

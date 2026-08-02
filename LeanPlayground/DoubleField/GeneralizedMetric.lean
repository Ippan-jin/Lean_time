/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DoubleField.Isometry

/-!
# Generalized metrics and `O(D,D)` covariance

A generalized metric is represented by the involution
`J = η⁻¹ ∘ ℼ`.  Its lowering equivalence is recovered as `η ∘ J`.
This presentation makes transport by a doubled isometry the conjugation
`J ↦ g J g⁻¹`, without finite-dimensional or matrix assumptions.
-/

namespace LeanPlayground
namespace DoubleField

open ConformalSigma

universe u

noncomputable section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positive generalized metric compatible with the split metric `η`.

The stored involution is exactly the mixed-index operator `J = η⁻¹ℼ`.
Symmetry and positivity are stated for `ℼ(u,v) = η(Ju,v)`.
-/
structure DoubledGeneralizedMetric (η : DoubledMetric E) where
  involution : E ≃L[ℝ] E
  involution_apply_apply : ∀ x, involution (involution x) = x
  symmetric : ∀ u v, η.form (involution u) v = η.form (involution v) u
  positive : ∀ u, u ≠ 0 → 0 < η.form (involution u) u

namespace DoubledGeneralizedMetric

variable {η : DoubledMetric E}

@[ext]
theorem ext {H K : DoubledGeneralizedMetric η}
    (hJ : H.involution = K.involution) : H = K := by
  cases H
  cases K
  cases hJ
  rfl

/-- The symmetric positive lowering equivalence `ℼ : E ≃ E*`. -/
def lowerEquiv (H : DoubledGeneralizedMetric η) : E ≃L[ℝ] Covector E :=
  H.involution.trans η.lowerEquiv

/-- The bilinear form of a generalized metric. -/
def form (H : DoubledGeneralizedMetric η) : ContinuousBilinForm E :=
  H.lowerEquiv.toContinuousLinearMap

@[simp]
theorem lowerEquiv_apply (H : DoubledGeneralizedMetric η) (u v : E) :
    H.lowerEquiv u v = η.form (H.involution u) v :=
  rfl

@[simp]
theorem form_apply (H : DoubledGeneralizedMetric η) (u v : E) :
    H.form u v = η.form (H.involution u) v :=
  rfl

/-- Symmetry of the recovered generalized metric. -/
theorem form_symmetric (H : DoubledGeneralizedMetric η) (u v : E) :
    H.form u v = H.form v u :=
  H.symmetric u v

/-- Positive definiteness of the recovered generalized metric. -/
theorem form_pos (H : DoubledGeneralizedMetric η) {u : E} (hu : u ≠ 0) :
    0 < H.form u u :=
  H.positive u hu

/-- Recompute the mixed-index operator as `η⁻¹ ∘ ℼ`. -/
def mixedInvolution (H : DoubledGeneralizedMetric η) : E ≃L[ℝ] E :=
  H.lowerEquiv.trans η.sharp

@[simp]
theorem mixedInvolution_apply (H : DoubledGeneralizedMetric η) (u : E) :
    H.mixedInvolution u = H.involution u := by
  simp [mixedInvolution, lowerEquiv]

/-- The reconstructed operator `η⁻¹ℼ` squares to the identity. -/
theorem mixedInvolution_apply_apply (H : DoubledGeneralizedMetric η) (u : E) :
    H.mixedInvolution (H.mixedInvolution u) = u := by
  simp [H.involution_apply_apply]

/-- Transport a generalized metric by `g ∈ O(D,D)` via `J ↦ g J g⁻¹`. -/
def transport (g : DoubledIsometry η) (H : DoubledGeneralizedMetric η) :
    DoubledGeneralizedMetric η where
  involution := g.toContinuousLinearEquiv.symm.trans H.involution |>.trans
    g.toContinuousLinearEquiv
  involution_apply_apply := by
    intro x
    change g (H.involution (g⁻¹ (g (H.involution (g⁻¹ x))))) = x
    rw [g.inv_apply_apply, H.involution_apply_apply, g.apply_inv_apply]
  symmetric := by
    intro u v
    change η.form (g (H.involution (g⁻¹ u))) v =
      η.form (g (H.involution (g⁻¹ v))) u
    rw [g.map_form_left, g.map_form_left]
    exact H.symmetric (g⁻¹ u) (g⁻¹ v)
  positive := by
    intro u hu
    change 0 < η.form (g (H.involution (g⁻¹ u))) u
    rw [g.map_form_left]
    apply H.positive
    intro hzero
    apply hu
    rw [← g.apply_inv_apply u, hzero, map_zero]

@[simp]
theorem transport_involution_apply (g : DoubledIsometry η)
    (H : DoubledGeneralizedMetric η) (u : E) :
    (H.transport g).involution u = g (H.involution (g⁻¹ u)) :=
  rfl

/-- The defining `O(D,D)` covariance equation for generalized metrics. -/
theorem transport_form_map (g : DoubledIsometry η)
    (H : DoubledGeneralizedMetric η) (u v : E) :
    (H.transport g).form (g u) (g v) = H.form u v := by
  change η.form (g (H.involution (g⁻¹ (g u)))) (g v) =
    η.form (H.involution u) v
  rw [g.inv_apply_apply, g.map_form]

/-- Equivalently, transport is pullback by `g⁻¹`. -/
theorem transport_form (g : DoubledIsometry η)
    (H : DoubledGeneralizedMetric η) (u v : E) :
    (H.transport g).form u v = H.form (g⁻¹ u) (g⁻¹ v) := by
  rw [← H.transport_form_map g (g⁻¹ u) (g⁻¹ v)]
  rw [g.apply_inv_apply, g.apply_inv_apply]

instance : MulAction (DoubledIsometry η) (DoubledGeneralizedMetric η) where
  smul := transport
  one_smul H := by
    apply ext
    apply ContinuousLinearEquiv.ext
    funext x
    rfl
  mul_smul g h H := by
    apply ext
    apply ContinuousLinearEquiv.ext
    funext x
    rfl

@[simp]
theorem smul_eq_transport (g : DoubledIsometry η)
    (H : DoubledGeneralizedMetric η) : g • H = H.transport g :=
  rfl

end DoubledGeneralizedMetric

end


end DoubleField
end LeanPlayground

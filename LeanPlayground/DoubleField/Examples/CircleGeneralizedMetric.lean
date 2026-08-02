/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DoubleField.GeneralizedMetric
import LeanPlayground.DoubleField.Examples.SplitSection
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The `D = 1`, `B = 0` generalized metric

This file realizes the abstract `DoubledGeneralizedMetric` on the standard
split space over `ℝ`.  For positive `α'` and `R`, its form is

`α' / R² * n*n' + R² / α' * w*w'`.

Thus the matrix formula used by the circle zero-mode model is connected to
the coordinate-free `O(D,D)` transport API.
-/

namespace LeanPlayground
namespace DoubleField
namespace SplitSection
namespace CircleGeneralizedMetric

noncomputable section

/-- The mixed-index involution `(n,w) ↦ (a⁻¹ w, a n)`. -/
def scaledInvolutionLinearEquiv (a : ℝ) (ha : a ≠ 0) :
    Space ℝ ≃ₗ[ℝ] Space ℝ where
  toFun z := WithLp.toLp 2 (a⁻¹ * z.snd, a * z.fst)
  invFun z := WithLp.toLp 2 (a⁻¹ * z.snd, a * z.fst)
  left_inv z := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;>
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_fst,
        WithLp.ofLp_snd] <;> field_simp
  right_inv z := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;>
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_fst,
        WithLp.ofLp_snd] <;> field_simp
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp <;> ring
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp <;> ring

/-- Continuous form of the scaled involution. -/
def scaledInvolution (a : ℝ) (ha : a ≠ 0) : Space ℝ ≃L[ℝ] Space ℝ :=
  (scaledInvolutionLinearEquiv a ha).toContinuousLinearEquiv

@[simp]
theorem scaledInvolution_apply (a : ℝ) (ha : a ≠ 0) (z : Space ℝ) :
    scaledInvolution a ha z = WithLp.toLp 2 (a⁻¹ * z.snd, a * z.fst) :=
  rfl

/-- A positive diagonal generalized metric with reciprocal coefficients. -/
def scaled (a : ℝ) (ha : 0 < a) :
    DoubledGeneralizedMetric (metric ℝ) where
  involution := scaledInvolution a (ne_of_gt ha)
  involution_apply_apply := by
    intro z
    change scaledInvolution a (ne_of_gt ha)
      (scaledInvolution a (ne_of_gt ha) z) = z
    rw [scaledInvolution_apply, scaledInvolution_apply]
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;>
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_fst,
        WithLp.ofLp_snd] <;> field_simp
  symmetric := by
    intro u v
    simp only [metric_form_apply, scaledInvolution_apply]
    simp only [WithLp.toLp_snd, RCLike.inner_apply, Real.ringHom_apply,
      WithLp.toLp_fst]
    ring
  positive := by
    intro u hu
    simp only [metric_form_apply, scaledInvolution_apply]
    simp only [WithLp.toLp_snd, RCLike.inner_apply, Real.ringHom_apply,
      WithLp.toLp_fst]
    have hainv : 0 < a⁻¹ := inv_pos.mpr ha
    by_cases hfst : u.fst = 0
    · have hsnd : u.snd ≠ 0 := by
        intro hsnd
        apply hu
        apply WithLp.ofLp_injective 2
        exact Prod.ext hfst hsnd
      have hsndSq : 0 < u.snd ^ 2 := sq_pos_of_ne_zero hsnd
      rw [hfst]
      simp only [mul_zero]
      nlinarith
    · have hfstSq : 0 < u.fst ^ 2 := sq_pos_of_ne_zero hfst
      nlinarith [sq_nonneg u.snd]

@[simp]
theorem scaled_form_apply (a : ℝ) (ha : 0 < a) (u v : Space ℝ) :
    (scaled a ha).form u v =
      a * u.fst * v.fst + a⁻¹ * u.snd * v.snd := by
  change (metric ℝ).form (scaledInvolution a (ne_of_gt ha) u) v = _
  rw [metric_form_apply]
  simp only [scaledInvolution_apply]
  simp
  ring

/-- The concrete circle generalized metric for positive `α'` and `R`. -/
def circle (alphaPrime radius : ℝ)
    (hAlpha : 0 < alphaPrime) (hRadius : 0 < radius) :
    DoubledGeneralizedMetric (metric ℝ) :=
  scaled (alphaPrime / radius ^ 2)
    (div_pos hAlpha (pow_pos hRadius 2))

/-- The abstract generalized metric reproduces the standard circle formula. -/
theorem circle_form_apply (alphaPrime radius : ℝ)
    (hAlpha : 0 < alphaPrime) (hRadius : 0 < radius)
    (u v : Space ℝ) :
    (circle alphaPrime radius hAlpha hRadius).form u v =
      alphaPrime / radius ^ 2 * u.fst * v.fst +
        radius ^ 2 / alphaPrime * u.snd * v.snd := by
  rw [circle, scaled_form_apply]
  congr 1
  field_simp [ne_of_gt hAlpha, ne_of_gt hRadius]

/-- Circle-radius duality is precisely covariance under coordinate exchange. -/
theorem circle_dual_swap_form (alphaPrime radius : ℝ)
    (hAlpha : 0 < alphaPrime) (hRadius : 0 < radius)
    (u v : Space ℝ) :
    (circle alphaPrime (alphaPrime / radius) hAlpha
      (div_pos hAlpha hRadius)).form (swap ℝ u) (swap ℝ v) =
      (circle alphaPrime radius hAlpha hRadius).form u v := by
  rw [circle_form_apply, circle_form_apply]
  simp only [swap_apply, WithLp.toLp_fst, WithLp.toLp_snd]
  field_simp [ne_of_gt hAlpha, ne_of_gt hRadius]
  ring

end


end CircleGeneralizedMetric
end SplitSection
end DoubleField
end LeanPlayground

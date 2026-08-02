/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib

/-!
# Closed strings on a circle

This file isolates the algebraic zero-mode sector of a closed string on a
circle.  A background carries positive `alphaPrime` and radius, and T-duality
sends `R` to `alphaPrime / R` while exchanging momentum and winding.

The left/right momentum convention is

`pL = n / R + w * R / alphaPrime`,
`pR = n / R - w * R / alphaPrime`.

The circle generalized metric is a genuine real bilinear form on the charge
space `ℝ × ℝ`.  Integral string modes embed into that charge space.  No
worldsheet conformal or quantum-state assumptions are made here.
-/

namespace LeanPlayground
namespace ClosedString

noncomputable section

/-- Positive string scale and positive radius for a circle compactification. -/
structure CircleBackground where
  alphaPrime : ℝ
  alphaPrime_pos : 0 < alphaPrime
  radius : ℝ
  radius_pos : 0 < radius

namespace CircleBackground

@[ext]
theorem ext {C C' : CircleBackground}
    (hAlpha : C.alphaPrime = C'.alphaPrime)
    (hRadius : C.radius = C'.radius) : C = C' := by
  cases C
  cases C'
  simp_all

/-- The T-dual circle has radius `alphaPrime / R`. -/
def dual (C : CircleBackground) : CircleBackground where
  alphaPrime := C.alphaPrime
  alphaPrime_pos := C.alphaPrime_pos
  radius := C.alphaPrime / C.radius
  radius_pos := div_pos C.alphaPrime_pos C.radius_pos

@[simp]
theorem dual_alphaPrime (C : CircleBackground) :
    C.dual.alphaPrime = C.alphaPrime :=
  rfl

@[simp]
theorem dual_radius (C : CircleBackground) :
    C.dual.radius = C.alphaPrime / C.radius :=
  rfl

@[simp]
theorem dual_dual (C : CircleBackground) : C.dual.dual = C := by
  apply ext
  · rfl
  · dsimp [dual]
    field_simp [ne_of_gt C.alphaPrime_pos]

end CircleBackground

/-- Integral momentum and winding numbers of a closed-string zero mode. -/
structure ClosedStringMode where
  momentum : ℤ
  winding : ℤ
  deriving DecidableEq

namespace ClosedStringMode

@[ext]
theorem ext {m m' : ClosedStringMode}
    (hMomentum : m.momentum = m'.momentum)
    (hWinding : m.winding = m'.winding) : m = m' := by
  cases m
  cases m'
  simp_all

/-- T-duality exchanges momentum and winding. -/
def tDual (m : ClosedStringMode) : ClosedStringMode where
  momentum := m.winding
  winding := m.momentum

@[simp]
theorem tDual_momentum (m : ClosedStringMode) :
    m.tDual.momentum = m.winding :=
  rfl

@[simp]
theorem tDual_winding (m : ClosedStringMode) :
    m.tDual.winding = m.momentum :=
  rfl

@[simp]
theorem tDual_tDual (m : ClosedStringMode) : m.tDual.tDual = m := by
  ext <;> rfl

/-- Momentum--winding exchange as an equivalence of the integral lattice. -/
def tDualEquiv : ClosedStringMode ≃ ClosedStringMode where
  toFun := tDual
  invFun := tDual
  left_inv := tDual_tDual
  right_inv := tDual_tDual

@[simp]
theorem tDualEquiv_apply (m : ClosedStringMode) : tDualEquiv m = m.tDual :=
  rfl

end ClosedStringMode

/-- Left-moving compact momentum. -/
def leftMomentum (C : CircleBackground) (m : ClosedStringMode) : ℝ :=
  (m.momentum : ℝ) / C.radius +
    (m.winding : ℝ) * C.radius / C.alphaPrime

/-- Right-moving compact momentum. -/
def rightMomentum (C : CircleBackground) (m : ClosedStringMode) : ℝ :=
  (m.momentum : ℝ) / C.radius -
    (m.winding : ℝ) * C.radius / C.alphaPrime

/-- The left-moving momentum is fixed by circle T-duality. -/
@[simp]
theorem leftMomentum_dual_tDual (C : CircleBackground) (m : ClosedStringMode) :
    leftMomentum C.dual m.tDual = leftMomentum C m := by
  simp only [leftMomentum, CircleBackground.dual_alphaPrime,
    CircleBackground.dual_radius, ClosedStringMode.tDual_momentum,
    ClosedStringMode.tDual_winding]
  field_simp [ne_of_gt C.alphaPrime_pos, ne_of_gt C.radius_pos]
  ring

/-- The right-moving momentum changes sign under circle T-duality. -/
@[simp]
theorem rightMomentum_dual_tDual (C : CircleBackground) (m : ClosedStringMode) :
    rightMomentum C.dual m.tDual = -rightMomentum C m := by
  simp only [rightMomentum, CircleBackground.dual_alphaPrime,
    CircleBackground.dual_radius, ClosedStringMode.tDual_momentum,
    ClosedStringMode.tDual_winding]
  field_simp [ne_of_gt C.alphaPrime_pos, ne_of_gt C.radius_pos]
  ring

/-- The compact zero-mode mass contribution in the `pL^2 + pR^2` convention. -/
def compactMass (C : CircleBackground) (m : ClosedStringMode) : ℝ :=
  leftMomentum C m ^ 2 + rightMomentum C m ^ 2

/-- The compact mass contribution is T-duality invariant. -/
@[simp]
theorem compactMass_dual_tDual (C : CircleBackground) (m : ClosedStringMode) :
    compactMass C.dual m.tDual = compactMass C m := by
  simp [compactMass]

/-- Left- and right-moving oscillator occupation levels. -/
structure OscillatorLevels where
  left : ℕ
  right : ℕ
  deriving DecidableEq

/-- The signed level mismatch in the convention `N - Nbar + n*w`. -/
def levelMismatch (m : ClosedStringMode) (N : OscillatorLevels) : ℤ :=
  (N.left : ℤ) - (N.right : ℤ) + m.momentum * m.winding

/-- The closed-string level-matching condition. -/
def LevelMatched (m : ClosedStringMode) (N : OscillatorLevels) : Prop :=
  levelMismatch m N = 0

/-- T-duality preserves the numerical level mismatch. -/
@[simp]
theorem levelMismatch_tDual (m : ClosedStringMode) (N : OscillatorLevels) :
    levelMismatch m.tDual N = levelMismatch m N := by
  simp only [levelMismatch, ClosedStringMode.tDual_momentum,
    ClosedStringMode.tDual_winding]
  rw [mul_comm]

/-- T-duality preserves level matching. -/
@[simp]
theorem levelMatched_tDual_iff (m : ClosedStringMode) (N : OscillatorLevels) :
    LevelMatched m.tDual N ↔ LevelMatched m N := by
  simp [LevelMatched]

/-- Real momentum--winding charge space. -/
abbrev CircleCharge := ℝ × ℝ

namespace CircleCharge

/-- Exchange momentum and winding coordinates over the real charge space. -/
def tDual : CircleCharge ≃ₗ[ℝ] CircleCharge where
  toFun z := (z.2, z.1)
  invFun z := (z.2, z.1)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp
  left_inv x := by ext <;> rfl
  right_inv x := by ext <;> rfl

@[simp]
theorem tDual_apply (z : CircleCharge) : tDual z = (z.2, z.1) :=
  rfl

@[simp]
theorem tDual_tDual (z : CircleCharge) : tDual (tDual z) = z :=
  tDual.symm_apply_apply z

end CircleCharge

/-- Embed an integral closed-string mode into the real charge space. -/
def ClosedStringMode.toCharge (m : ClosedStringMode) : CircleCharge :=
  ((m.momentum : ℝ), (m.winding : ℝ))

@[simp]
theorem ClosedStringMode.toCharge_tDual (m : ClosedStringMode) :
    m.tDual.toCharge = CircleCharge.tDual m.toCharge :=
  rfl

/--
The positive circle generalized metric
`alphaPrime / R^2 * n*n' + R^2 / alphaPrime * w*w'`.
-/
def circleGeneralizedMetric (C : CircleBackground) :
    LinearMap.BilinForm ℝ CircleCharge where
  toFun z :=
    { toFun := fun z' ↦
        C.alphaPrime / C.radius ^ 2 * z.1 * z'.1 +
          C.radius ^ 2 / C.alphaPrime * z.2 * z'.2
      map_add' := by
        intro x y
        dsimp
        ring
      map_smul' := by
        intro c x
        dsimp
        ring }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    dsimp
    ring
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    dsimp
    ring

@[simp]
theorem circleGeneralizedMetric_apply
    (C : CircleBackground) (z z' : CircleCharge) :
    circleGeneralizedMetric C z z' =
      C.alphaPrime / C.radius ^ 2 * z.1 * z'.1 +
        C.radius ^ 2 / C.alphaPrime * z.2 * z'.2 :=
  rfl

/-- The circle generalized metric is symmetric. -/
theorem circleGeneralizedMetric_isSymm (C : CircleBackground) :
    (circleGeneralizedMetric C).IsSymm := by
  refine ⟨?_⟩
  intro z z'
  simp only [circleGeneralizedMetric_apply]
  ring

/-- The generalized metric quadratic form is nonnegative. -/
theorem circleGeneralizedMetric_self_nonneg
    (C : CircleBackground) (z : CircleCharge) :
    0 ≤ circleGeneralizedMetric C z z := by
  rw [circleGeneralizedMetric_apply]
  have hRadiusSq : 0 < C.radius ^ 2 := pow_pos C.radius_pos 2
  have hA : 0 ≤ C.alphaPrime / C.radius ^ 2 :=
    (div_pos C.alphaPrime_pos hRadiusSq).le
  have hB : 0 ≤ C.radius ^ 2 / C.alphaPrime :=
    (div_pos hRadiusSq C.alphaPrime_pos).le
  nlinarith [sq_nonneg z.1, sq_nonneg z.2]

/-- The generalized metric is strictly positive away from the zero charge. -/
theorem circleGeneralizedMetric_self_pos
    (C : CircleBackground) {z : CircleCharge} (hz : z ≠ 0) :
    0 < circleGeneralizedMetric C z z := by
  rw [circleGeneralizedMetric_apply]
  have hRadiusSq : 0 < C.radius ^ 2 := pow_pos C.radius_pos 2
  have hA : 0 < C.alphaPrime / C.radius ^ 2 :=
    div_pos C.alphaPrime_pos hRadiusSq
  have hB : 0 < C.radius ^ 2 / C.alphaPrime :=
    div_pos hRadiusSq C.alphaPrime_pos
  by_cases hz1 : z.1 = 0
  · have hz2 : z.2 ≠ 0 := by
      intro hz2
      apply hz
      exact Prod.ext hz1 hz2
    have hs2 : 0 < z.2 ^ 2 := sq_pos_of_ne_zero hz2
    nlinarith [sq_nonneg z.1]
  · have hs1 : 0 < z.1 ^ 2 := sq_pos_of_ne_zero hz1
    nlinarith [sq_nonneg z.2]

/-- Circle T-duality transports the generalized metric covariantly. -/
@[simp]
theorem circleGeneralizedMetric_dual_tDual
    (C : CircleBackground) (z z' : CircleCharge) :
    circleGeneralizedMetric C.dual (CircleCharge.tDual z) (CircleCharge.tDual z') =
      circleGeneralizedMetric C z z' := by
  simp only [circleGeneralizedMetric_apply, CircleBackground.dual_alphaPrime,
    CircleBackground.dual_radius, CircleCharge.tDual_apply]
  field_simp [ne_of_gt C.alphaPrime_pos, ne_of_gt C.radius_pos]
  ring

/-- Evaluate the circle generalized metric on two integral modes. -/
def circleModeMetric
    (C : CircleBackground) (m m' : ClosedStringMode) : ℝ :=
  circleGeneralizedMetric C m.toCharge m'.toCharge

@[simp]
theorem circleModeMetric_apply
    (C : CircleBackground) (m m' : ClosedStringMode) :
    circleModeMetric C m m' =
      C.alphaPrime / C.radius ^ 2 * (m.momentum : ℝ) * (m'.momentum : ℝ) +
        C.radius ^ 2 / C.alphaPrime * (m.winding : ℝ) * (m'.winding : ℝ) :=
  rfl

/-- Integral-mode covariance of the circle generalized metric. -/
@[simp]
theorem circleModeMetric_dual_tDual
    (C : CircleBackground) (m m' : ClosedStringMode) :
    circleModeMetric C.dual m.tDual m'.tDual = circleModeMetric C m m' := by
  unfold circleModeMetric
  rw [ClosedStringMode.toCharge_tDual, ClosedStringMode.toCharge_tDual,
    circleGeneralizedMetric_dual_tDual]

/-- The generalized-metric norm is `alphaPrime / 2` times `pL^2 + pR^2`. -/
theorem circleModeMetric_self_eq_compactMass
    (C : CircleBackground) (m : ClosedStringMode) :
    circleModeMetric C m m = C.alphaPrime / 2 * compactMass C m := by
  simp only [circleModeMetric_apply, compactMass, leftMomentum, rightMomentum]
  field_simp [ne_of_gt C.alphaPrime_pos, ne_of_gt C.radius_pos]
  ring

/-- The mode generalized-metric norm is nonnegative. -/
theorem circleModeMetric_self_nonneg
    (C : CircleBackground) (m : ClosedStringMode) :
    0 ≤ circleModeMetric C m m :=
  circleGeneralizedMetric_self_nonneg C m.toCharge

end

end ClosedString
end LeanPlayground

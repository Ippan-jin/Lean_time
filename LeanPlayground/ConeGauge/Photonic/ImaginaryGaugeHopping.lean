/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Local hopping with an imaginary gauge strength

The right and left nearest-neighbor hoppings are

`tR = t * exp g` and `tL = t * exp (-g)`.

This module treats the imaginary gauge strength as a transport parameter.  It
does not identify it with an optical eigenvalue or with the imaginary part of
pseudo entropy.
-/

namespace LeanPlayground
namespace ConeGauge
namespace Photonic

noncomputable section

/-- Local two-direction hopping data with imaginary gauge strength. -/
structure ImaginaryGaugeHopping where
  base : ℝ
  strength : ℝ

namespace ImaginaryGaugeHopping

/-- Right-directed hopping `t * exp g`. -/
def right (H : ImaginaryGaugeHopping) : ℝ :=
  H.base * Real.exp H.strength

/-- Left-directed hopping `t * exp (-g)`. -/
def left (H : ImaginaryGaugeHopping) : ℝ :=
  H.base * Real.exp (-H.strength)

/-- Normalized right amplification factor. -/
def rightMultiplier (g : ℝ) : ℝ :=
  Real.exp g

/-- Normalized left amplification factor. -/
def leftMultiplier (g : ℝ) : ℝ :=
  Real.exp (-g)

/-- Local reciprocity means equality of the two directed hoppings. -/
def IsReciprocal (H : ImaginaryGaugeHopping) : Prop :=
  H.right = H.left

/-- Reverse the propagation direction by changing `g` to `-g`. -/
def reverse (H : ImaginaryGaugeHopping) : ImaginaryGaugeHopping where
  base := H.base
  strength := -H.strength

@[simp]
theorem right_strength_zero (t : ℝ) :
    (ImaginaryGaugeHopping.mk t 0).right = t := by
  simp [right]

@[simp]
theorem left_strength_zero (t : ℝ) :
    (ImaginaryGaugeHopping.mk t 0).left = t := by
  simp [left]

theorem reciprocal_strength_zero (t : ℝ) :
    (ImaginaryGaugeHopping.mk t 0).IsReciprocal := by
  simp [IsReciprocal]

/-- The product of directed hoppings is independent of the gauge strength. -/
theorem right_mul_left (H : ImaginaryGaugeHopping) :
    H.right * H.left = H.base ^ 2 := by
  calc
    H.right * H.left =
        H.base ^ 2 * (Real.exp H.strength * Real.exp (-H.strength)) := by
      simp [right, left]
      ring
    _ = H.base ^ 2 * Real.exp (H.strength + -H.strength) := by
      rw [Real.exp_add]
    _ = H.base ^ 2 := by simp

/--
For nonzero base hopping, reciprocity is equivalent to zero gauge strength.
The base assumption is necessary because both directed hoppings vanish when
`base = 0`.
-/
theorem reciprocal_iff_strength_zero {H : ImaginaryGaugeHopping}
    (hbase : H.base ≠ 0) :
    H.IsReciprocal ↔ H.strength = 0 := by
  constructor
  · intro hrec
    have hexp : Real.exp H.strength = Real.exp (-H.strength) := by
      apply mul_left_cancel₀ hbase
      exact hrec
    have hstrength : H.strength = -H.strength :=
      Real.exp_injective hexp
    linarith
  · intro hstrength
    simp [IsReciprocal, right, left, hstrength]

theorem directedHopping_ne_of_strength_ne_zero {H : ImaginaryGaugeHopping}
    (hbase : H.base ≠ 0) (hstrength : H.strength ≠ 0) :
    H.right ≠ H.left := by
  intro h
  exact hstrength ((reciprocal_iff_strength_zero hbase).mp h)

@[simp]
theorem reverse_base (H : ImaginaryGaugeHopping) :
    H.reverse.base = H.base :=
  rfl

@[simp]
theorem reverse_strength (H : ImaginaryGaugeHopping) :
    H.reverse.strength = -H.strength :=
  rfl

@[simp]
theorem reverse_right (H : ImaginaryGaugeHopping) :
    H.reverse.right = H.left := by
  simp [reverse, right, left]

@[simp]
theorem reverse_left (H : ImaginaryGaugeHopping) :
    H.reverse.left = H.right := by
  simp [reverse, right, left]

@[simp]
theorem reverse_reverse (H : ImaginaryGaugeHopping) :
    H.reverse.reverse = H := by
  cases H
  simp [reverse]

theorem reverse_preserves_product (H : ImaginaryGaugeHopping) :
    H.reverse.right * H.reverse.left = H.base ^ 2 := by
  simpa using H.reverse.right_mul_left

theorem rightMultiplier_pos (g : ℝ) :
    0 < rightMultiplier g :=
  Real.exp_pos g

theorem leftMultiplier_pos (g : ℝ) :
    0 < leftMultiplier g :=
  Real.exp_pos (-g)

theorem rightMultiplier_gt_one {g : ℝ} (hg : 0 < g) :
    1 < rightMultiplier g := by
  exact Real.one_lt_exp_iff.2 hg

theorem leftMultiplier_lt_one {g : ℝ} (hg : 0 < g) :
    leftMultiplier g < 1 := by
  exact Real.exp_lt_one_iff.2 (neg_neg_of_pos hg)

theorem positiveStrength_multiplier_regime {g : ℝ} (hg : 0 < g) :
    1 < rightMultiplier g ∧
      0 < leftMultiplier g ∧ leftMultiplier g < 1 :=
  ⟨rightMultiplier_gt_one hg, leftMultiplier_pos g,
    leftMultiplier_lt_one hg⟩

theorem rightMultiplier_lt_one {g : ℝ} (hg : g < 0) :
    rightMultiplier g < 1 := by
  exact Real.exp_lt_one_iff.2 hg

theorem leftMultiplier_gt_one {g : ℝ} (hg : g < 0) :
    1 < leftMultiplier g := by
  exact Real.one_lt_exp_iff.2 (neg_pos.2 hg)

theorem negativeStrength_multiplier_regime {g : ℝ} (hg : g < 0) :
    0 < rightMultiplier g ∧ rightMultiplier g < 1 ∧
      1 < leftMultiplier g :=
  ⟨rightMultiplier_pos g, rightMultiplier_lt_one hg,
    leftMultiplier_gt_one hg⟩

theorem right_gt_base {H : ImaginaryGaugeHopping}
    (hbase : 0 < H.base) (hstrength : 0 < H.strength) :
    H.base < H.right := by
  simpa [right, rightMultiplier] using
    (mul_lt_mul_of_pos_left (rightMultiplier_gt_one hstrength) hbase)

theorem left_pos {H : ImaginaryGaugeHopping} (hbase : 0 < H.base) :
    0 < H.left :=
  mul_pos hbase (Real.exp_pos (-H.strength))

theorem left_lt_base {H : ImaginaryGaugeHopping}
    (hbase : 0 < H.base) (hstrength : 0 < H.strength) :
    H.left < H.base := by
  simpa [left, leftMultiplier] using
    (mul_lt_mul_of_pos_left (leftMultiplier_lt_one hstrength) hbase)

theorem positiveStrength_hopping_regime {H : ImaginaryGaugeHopping}
    (hbase : 0 < H.base) (hstrength : 0 < H.strength) :
    H.base < H.right ∧ 0 < H.left ∧ H.left < H.base :=
  ⟨right_gt_base hbase hstrength, left_pos hbase,
    left_lt_base hbase hstrength⟩

theorem right_pos {H : ImaginaryGaugeHopping} (hbase : 0 < H.base) :
    0 < H.right :=
  mul_pos hbase (Real.exp_pos H.strength)

theorem right_lt_base {H : ImaginaryGaugeHopping}
    (hbase : 0 < H.base) (hstrength : H.strength < 0) :
    H.right < H.base := by
  simpa [right, rightMultiplier] using
    (mul_lt_mul_of_pos_left (rightMultiplier_lt_one hstrength) hbase)

theorem left_gt_base {H : ImaginaryGaugeHopping}
    (hbase : 0 < H.base) (hstrength : H.strength < 0) :
    H.base < H.left := by
  simpa [left, leftMultiplier] using
    (mul_lt_mul_of_pos_left (leftMultiplier_gt_one hstrength) hbase)

theorem negativeStrength_hopping_regime {H : ImaginaryGaugeHopping}
    (hbase : 0 < H.base) (hstrength : H.strength < 0) :
    0 < H.right ∧ H.right < H.base ∧ H.base < H.left :=
  ⟨right_pos hbase, right_lt_base hbase hstrength,
    left_gt_base hbase hstrength⟩

/-- Boundary case showing why `base ≠ 0` is needed for asymmetry. -/
theorem zeroBase_reciprocal (g : ℝ) :
    (ImaginaryGaugeHopping.mk 0 g).IsReciprocal := by
  simp [IsReciprocal, right, left]

@[simp]
theorem zeroBase_right (g : ℝ) :
    (ImaginaryGaugeHopping.mk 0 g).right = 0 := by
  simp [right]

@[simp]
theorem zeroBase_left (g : ℝ) :
    (ImaginaryGaugeHopping.mk 0 g).left = 0 := by
  simp [left]

end ImaginaryGaugeHopping

end

end Photonic
end ConeGauge
end LeanPlayground

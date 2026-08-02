/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.Sp2
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# The abstract orbital bivector

This file realizes the gauge-invariant angular momentum `X ∧ P` in the
universal exterior algebra.  It is independent of coordinates and of the
choice of two-time metric.
-/

namespace LeanPlayground
namespace TwoTime

open ExteriorAlgebra

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- The exterior algebra in which abstract spacetime multivectors live. -/
abbrev TwoTimeExterior (V : Type u) [AddCommGroup V] [Module ℝ V] :=
  ExteriorAlgebra ℝ V

/-- The decomposable orbital bivector `X ∧ P`. -/
noncomputable def orbitalBivector (z : PhasePoint V) : TwoTimeExterior V :=
  ExteriorAlgebra.ι ℝ z.position * ExteriorAlgebra.ι ℝ z.momentum

@[simp]
theorem orbitalBivector_sp2_smul (g : Sp2R) (z : PhasePoint V) :
    orbitalBivector (g • z) = orbitalBivector z := by
  induction g using Matrix.SpecialLinearGroup.fin_two_induction with
  | h a b c d hdet =>
      let X : TwoTimeExterior V := ExteriorAlgebra.ι ℝ z.position
      let P : TwoTimeExterior V := ExteriorAlgebra.ι ℝ z.momentum
      have hXX : X * X = 0 := ExteriorAlgebra.ι_sq_zero z.position
      have hPP : P * P = 0 := ExteriorAlgebra.ι_sq_zero z.momentum
      have hXP : X * P + P * X = 0 :=
        ExteriorAlgebra.ι_add_mul_swap z.position z.momentum
      have hPX : P * X = -(X * P) := by
        exact eq_neg_of_add_eq_zero_right hXP
      simp only [orbitalBivector, sp2_smul_position, sp2_smul_momentum,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one, LinearMap.map_add,
        LinearMap.map_smul]
      change
        (a • X + b • P) * (c • X + d • P) = X * P
      simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hXX, hPP,
        smul_zero, add_zero, zero_add, hPX, smul_neg]
      have hcoef : -(c * b) + d * a = 1 := by
        calc
          -(c * b) + d * a = a * d - b * c := by ring
          _ = 1 := hdet
      simp [smul_smul, ← neg_smul, ← add_smul, hcoef]

/-- A decomposable orbital bivector has vanishing exterior square. -/
@[simp]
theorem orbitalBivector_wedge_self_eq_zero (z : PhasePoint V) :
    orbitalBivector z * orbitalBivector z = 0 := by
  let X : TwoTimeExterior V := ExteriorAlgebra.ι ℝ z.position
  let P : TwoTimeExterior V := ExteriorAlgebra.ι ℝ z.momentum
  have hXP : X * P + P * X = 0 :=
    ExteriorAlgebra.ι_add_mul_swap z.position z.momentum
  have hPX : P * X = -(X * P) :=
    eq_neg_of_add_eq_zero_right hXP
  have hPP : P * P = 0 :=
    ExteriorAlgebra.ι_sq_zero z.momentum
  change (X * P) * (X * P) = 0
  rw [mul_assoc, ← mul_assoc P X P, hPX]
  simp [mul_assoc, hPP]

end TwoTime
end LeanPlayground

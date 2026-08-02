/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib

/-!
# Algebraic core of two-time phase space

This file packages the symmetric nondegenerate form on the extended spacetime,
the position-momentum doublet, the three `Sp(2, ℝ)` constraints, and the
primitive quartic polynomial.  No gauge fixing or physical-clock
interpretation is imposed here.
-/

namespace LeanPlayground
namespace TwoTime

open Matrix
open LinearMap (BilinForm)

universe u

/-- A real symmetric nondegenerate bilinear form used as the extended metric. -/
structure TwoTimeMetric (V : Type u) [AddCommGroup V] [Module ℝ V] where
  form : BilinForm ℝ V
  symmetric : form.IsSymm
  nondegenerate : form.Nondegenerate

/-- The extended phase point, with index `0` for position and `1` for momentum. -/
abbrev PhasePoint (V : Type u) :=
  Fin 2 → V

namespace PhasePoint

variable {V : Type u}

/-- Position component of the phase-space doublet. -/
def position (z : PhasePoint V) : V :=
  z 0

/-- Momentum component of the phase-space doublet. -/
def momentum (z : PhasePoint V) : V :=
  z 1

@[ext]
theorem ext {z w : PhasePoint V}
    (hX : z.position = w.position) (hP : z.momentum = w.momentum) :
    z = w := by
  funext i
  fin_cases i
  · exact hX
  · exact hP

end PhasePoint

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- Gram matrix of the position-momentum doublet. -/
def gram (η : TwoTimeMetric V) (z : PhasePoint V) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ η.form (z i) (z j)

/-- The quadratic position constraint. -/
noncomputable def q11 (η : TwoTimeMetric V) (z : PhasePoint V) : ℝ :=
  (1 / 2 : ℝ) * η.form z.position z.position

/-- The mixed quadratic constraint, normalized as in the target paper. -/
noncomputable def q12 (η : TwoTimeMetric V) (z : PhasePoint V) : ℝ :=
  (1 / 2 : ℝ) * η.form z.position z.momentum

/-- The quadratic momentum constraint. -/
noncomputable def q22 (η : TwoTimeMetric V) (z : PhasePoint V) : ℝ :=
  (1 / 2 : ℝ) * η.form z.momentum z.momentum

/-- The three first-class algebraic constraints of two-time physics. -/
def SatisfiesSp2Constraints (η : TwoTimeMetric V) (z : PhasePoint V) : Prop :=
  η.form z.position z.position = 0 ∧
    η.form z.momentum z.momentum = 0 ∧
    η.form z.position z.momentum = 0

/-- The primitive quartic polynomial of the position-momentum doublet. -/
def quarticInvariant (η : TwoTimeMetric V) (z : PhasePoint V) : ℝ :=
  η.form z.position z.position * η.form z.momentum z.momentum -
    η.form z.position z.momentum ^ 2

/-- The phase-space symplectic form induced by the extended metric. -/
def symplecticForm (η : TwoTimeMetric V) (z w : PhasePoint V) : ℝ :=
  η.form z.position w.momentum - η.form z.momentum w.position

@[simp]
theorem gram_zero_zero (η : TwoTimeMetric V) (z : PhasePoint V) :
    gram η z 0 0 = η.form z.position z.position :=
  rfl

@[simp]
theorem gram_zero_one (η : TwoTimeMetric V) (z : PhasePoint V) :
    gram η z 0 1 = η.form z.position z.momentum :=
  rfl

@[simp]
theorem gram_one_zero (η : TwoTimeMetric V) (z : PhasePoint V) :
    gram η z 1 0 = η.form z.momentum z.position :=
  rfl

@[simp]
theorem gram_one_one (η : TwoTimeMetric V) (z : PhasePoint V) :
    gram η z 1 1 = η.form z.momentum z.momentum :=
  rfl

theorem quarticInvariant_eq_det_gram (η : TwoTimeMetric V) (z : PhasePoint V) :
    quarticInvariant η z = Matrix.det (gram η z) := by
  rw [Matrix.det_fin_two]
  simp only [gram_zero_zero, gram_zero_one, gram_one_zero, gram_one_one]
  rw [η.symmetric.eq z.momentum z.position]
  simp only [quarticInvariant]
  ring

theorem satisfiesSp2Constraints_iff_gram_eq_zero
    (η : TwoTimeMetric V) (z : PhasePoint V) :
    SatisfiesSp2Constraints η z ↔ gram η z = 0 := by
  constructor
  · rintro ⟨hXX, hPP, hXP⟩
    ext i j
    fin_cases i <;> fin_cases j
    · exact hXX
    · exact hXP
    · simpa [η.symmetric.eq z.momentum z.position] using hXP
    · exact hPP
  · intro h
    have h00 := congrFun₂ h (0 : Fin 2) (0 : Fin 2)
    have h11 := congrFun₂ h (1 : Fin 2) (1 : Fin 2)
    have h01 := congrFun₂ h (0 : Fin 2) (1 : Fin 2)
    exact ⟨by simpa using h00, by simpa using h11, by simpa using h01⟩

theorem constraints_imply_quartic_eq_zero
    {η : TwoTimeMetric V} {z : PhasePoint V}
    (h : SatisfiesSp2Constraints η z) :
    quarticInvariant η z = 0 := by
  rcases h with ⟨hXX, hPP, hXP⟩
  simp [quarticInvariant, hXX, hPP, hXP]

theorem symplecticForm_self (η : TwoTimeMetric V) (z : PhasePoint V) :
    symplecticForm η z z = 0 := by
  simp [symplecticForm, η.symmetric.eq z.position z.momentum]

theorem symplecticForm_skew
    (η : TwoTimeMetric V) (z w : PhasePoint V) :
    symplecticForm η z w = -symplecticForm η w z := by
  simp only [symplecticForm]
  rw [η.symmetric.eq w.position z.momentum, η.symmetric.eq w.momentum z.position]
  ring

end TwoTime
end LeanPlayground

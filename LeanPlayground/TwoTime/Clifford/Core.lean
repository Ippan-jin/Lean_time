/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic

/-!
# Universal Clifford realization of the two-time constraints

The symmetric form carried by `TwoTimeMetric` determines a quadratic form and
hence a universal Clifford algebra.  Position and momentum are sent to its
canonical degree-one generators.  The three `Sp(2, ℝ)` constraints then imply
that the two slash elements square to zero and anticommute.

This module deliberately stays representation-free: no concrete gamma
matrices, basis, orientation, or chirality convention is chosen.
-/

namespace LeanPlayground
namespace TwoTime

noncomputable section

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

namespace TwoTimeMetric

/-- The quadratic form `x ↦ η(x,x)` associated with a two-time metric. -/
def quadraticForm (η : TwoTimeMetric V) : QuadraticForm ℝ V :=
  η.form.toQuadraticMap

@[simp]
theorem quadraticForm_apply (η : TwoTimeMetric V) (x : V) :
    η.quadraticForm x = η.form x x :=
  rfl

end TwoTimeMetric

/-- The universal real Clifford algebra of a two-time metric. -/
abbrev TwoTimeClifford (η : TwoTimeMetric V) :=
  CliffordAlgebra η.quadraticForm

/-- Universal slash map; concrete gamma matrices are representations of this map. -/
def slash (η : TwoTimeMetric V) (x : V) : TwoTimeClifford η :=
  CliffordAlgebra.ι η.quadraticForm x

@[simp]
theorem slash_zero (η : TwoTimeMetric V) :
    slash η (0 : V) = 0 := by
  simp [slash]

@[simp]
theorem slash_add (η : TwoTimeMetric V) (x y : V) :
    slash η (x + y) = slash η x + slash η y := by
  simp [slash]

@[simp]
theorem slash_smul (η : TwoTimeMetric V) (a : ℝ) (x : V) :
    slash η (a • x) = a • slash η x := by
  simp [slash]

/-- The defining Clifford square relation in the normalization `Q(x)=η(x,x)`. -/
theorem slash_sq (η : TwoTimeMetric V) (x : V) :
    slash η x * slash η x =
      algebraMap ℝ (TwoTimeClifford η) (η.form x x) := by
  simp [slash]

/-- The Clifford anticommutator is twice the symmetric metric pairing. -/
theorem slash_anticommutator (η : TwoTimeMetric V) (x y : V) :
    slash η x * slash η y + slash η y * slash η x =
      algebraMap ℝ (TwoTimeClifford η) (2 * η.form x y) := by
  rw [show slash η x = CliffordAlgebra.ι η.quadraticForm x by rfl,
    show slash η y = CliffordAlgebra.ι η.quadraticForm y by rfl,
    CliffordAlgebra.ι_mul_ι_add_swap]
  congr 1
  simp only [TwoTimeMetric.quadraticForm, LinearMap.BilinMap.polar_toQuadraticMap]
  rw [η.symmetric.eq y x]
  ring

/-- Slash image of the position component. -/
def slashPosition (η : TwoTimeMetric V) (z : PhasePoint V) :
    TwoTimeClifford η :=
  slash η z.position

/-- Slash image of the momentum component. -/
def slashMomentum (η : TwoTimeMetric V) (z : PhasePoint V) :
    TwoTimeClifford η :=
  slash η z.momentum

/-- Clifford form of the three null and orthogonality constraints. -/
def SatisfiesCliffordConstraints
    (η : TwoTimeMetric V) (z : PhasePoint V) : Prop :=
  slashPosition η z * slashPosition η z = 0 ∧
    slashMomentum η z * slashMomentum η z = 0 ∧
    slashPosition η z * slashMomentum η z +
      slashMomentum η z * slashPosition η z = 0

/--
The classical `Sp(2, ℝ)` constraints give two nilpotent, mutually
anticommuting universal gamma contractions.
-/
theorem constraints_imply_slash_relations
    (η : TwoTimeMetric V) (z : PhasePoint V)
    (h : SatisfiesSp2Constraints η z) :
    SatisfiesCliffordConstraints η z := by
  rcases h with ⟨hXX, hPP, hXP⟩
  constructor
  · simpa [slashPosition, hXX] using slash_sq η z.position
  constructor
  · simpa [slashMomentum, hPP] using slash_sq η z.momentum
  · simpa [slashPosition, slashMomentum, hXP] using
      slash_anticommutator η z.position z.momentum

end

end TwoTime
end LeanPlayground

/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.Concrete
import LeanPlayground.TwoTime.OrbitalBivector
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.StdBasis

/-!
# Ambient orientation in two-time geometry

The ambient orientation is deliberately separate from `TwoTimeMetric`: a
nondegenerate symmetric form does not select either of the two orientations.
The two-index `internalLeviCivita` belongs instead to the `Sp(2, ℝ)` doublet.

For signature `(2, 4)` we select the coordinate order

`time₀, time₁, space₀, space₁, space₂, space₃`

and construct its six-dimensional volume form from the determinant.
-/

namespace LeanPlayground
namespace TwoTime

open Matrix

universe u

/--
A chosen nonzero `n`-alternating form, kept independent of the metric.

When `V` has dimension `n` this is a chosen representative of a top
volume-form ray, including an arbitrary nonzero scale.  The structure retains
that scale; `toOrientation` forgets it and remembers only the ray.
-/
@[ext]
structure TwoTimeOrientation (V : Type u) [AddCommGroup V] [Module ℝ V] (n : ℕ) where
  volumeForm : V [⋀^Fin n]→ₗ[ℝ] ℝ
  volumeForm_ne_zero : volumeForm ≠ 0

namespace TwoTimeOrientation

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {n : ℕ}

/-- The ray orientation represented by the chosen volume form. -/
noncomputable def toOrientation (o : TwoTimeOrientation V n) :
    Orientation ℝ V (Fin n) :=
  rayOfNeZero ℝ o.volumeForm o.volumeForm_ne_zero

/-- Reversal of ambient orientation. -/
def reverse (o : TwoTimeOrientation V n) : TwoTimeOrientation V n where
  volumeForm := -o.volumeForm
  volumeForm_ne_zero := neg_ne_zero.mpr o.volumeForm_ne_zero

@[simp]
theorem reverse_volumeForm (o : TwoTimeOrientation V n) :
    o.reverse.volumeForm = -o.volumeForm :=
  rfl

@[simp]
theorem reverse_apply (o : TwoTimeOrientation V n) (v : Fin n → V) :
    o.reverse.volumeForm v = -o.volumeForm v :=
  rfl

@[simp]
theorem reverse_reverse (o : TwoTimeOrientation V n) :
    o.reverse.reverse = o := by
  ext v
  simp

end TwoTimeOrientation

/-- The internal two-dimensional Levi-Civita tensor of the `Sp(2, ℝ)` doublet.

This is not the ambient spacetime volume form: its indices label `X` and `P`.
-/
abbrev internalLeviCivita : Matrix (Fin 2) (Fin 2) ℝ :=
  epsilon

@[simp]
theorem internalLeviCivita_zero_zero : internalLeviCivita 0 0 = 0 := by
  simp [internalLeviCivita, epsilon]

@[simp]
theorem internalLeviCivita_zero_one : internalLeviCivita 0 1 = 1 := by
  simp [internalLeviCivita, epsilon]

@[simp]
theorem internalLeviCivita_one_zero : internalLeviCivita 1 0 = -1 := by
  simp [internalLeviCivita, epsilon]

@[simp]
theorem internalLeviCivita_one_one : internalLeviCivita 1 1 = 0 := by
  simp [internalLeviCivita, epsilon]

/-- The internal Levi-Civita tensor is preserved by the local gauge group. -/
theorem sp2_preserves_internalLeviCivita (g : Sp2R) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) * internalLeviCivita *
        (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      internalLeviCivita :=
  sp2_preserves_epsilon_left g

namespace Signature24

open Concrete

/-- Signature `(2, 4)` ambient vectors. -/
abbrev Vector :=
  ExtendedVector 4

/-- Coordinate reindexing to the ordered six-component convention. -/
def coordinates : Vector →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun x i := x (finSumFinEquiv.symm i)
  map_add' x y := by
    funext i
    rfl
  map_smul' r x := by
    funext i
    rfl

/-- The canonical coordinate basis in the ordered six-component convention. -/
def basisVector (i : Fin 6) : Vector :=
  fun j ↦ if finSumFinEquiv j = i then 1 else 0

@[simp]
theorem coordinates_basisVector (i : Fin 6) :
    coordinates (basisVector i) = Pi.single i 1 := by
  funext j
  simp [coordinates, basisVector, Pi.single_apply, eq_comm]

/-- The standard basis reindexed by `Fin 6` in the chosen coordinate order. -/
noncomputable def coordinateBasis : Module.Basis (Fin 6) ℝ Vector :=
  (Pi.basisFun ℝ (ExtendedIndex 4)).reindex finSumFinEquiv

@[simp]
theorem coordinateBasis_apply (i : Fin 6) :
    coordinateBasis i = basisVector i := by
  funext j
  by_cases h : j = finSumFinEquiv.symm i
  · subst j
    simp [coordinateBasis, basisVector, Module.Basis.reindex_apply,
      Pi.basisFun_apply]
  · have h' : i ≠ finSumFinEquiv j := by
      intro hij
      apply h
      exact finSumFinEquiv.injective (by simpa using hij.symm)
    have h'' : finSumFinEquiv j ≠ i := Ne.symm h'
    simp [coordinateBasis, basisVector, Module.Basis.reindex_apply,
      Pi.basisFun_apply, h, h'']

@[simp]
theorem coordinateBasis_repr_basisVector (i j : Fin 6) :
    coordinateBasis.repr (basisVector j) i =
      if i = j then 1 else 0 := by
  calc
    coordinateBasis.repr (basisVector j) i =
        coordinateBasis.repr (coordinateBasis j) i := by
      rw [coordinateBasis_apply]
    _ = if i = j then 1 else 0 := by
      simpa only [eq_comm] using coordinateBasis.repr_self_apply j i

/-- The ordered coordinate volume form in signature `(2, 4)`. -/
noncomputable def volumeForm : Vector [⋀^Fin 6]→ₗ[ℝ] ℝ :=
  coordinateBasis.det

/-- The canonical ordered frame. -/
noncomputable def standardFrame : Fin 6 → Vector :=
  coordinateBasis

/-- Metric pairings of the ordered signature `(2,4)` coordinate frame. -/
@[simp]
theorem metric_standardFrame (i j : Fin 6) :
    (metric 4).form (standardFrame i) (standardFrame j) =
      if i = j then
        signatureWeight
          ((finSumFinEquiv : ExtendedIndex 4 ≃ Fin 6).symm i)
      else 0 := by
  classical
  rw [show (metric 4).form = extendedForm 4 by rfl, extendedForm_apply]
  simp only [standardFrame, coordinateBasis_apply, basisVector]
  have heq (k : ExtendedIndex 4) (a : Fin 6) :
      ((finSumFinEquiv : ExtendedIndex 4 ≃ Fin 6) k = a) ↔
        k = (finSumFinEquiv : ExtendedIndex 4 ≃ Fin 6).symm a :=
    (finSumFinEquiv : ExtendedIndex 4 ≃ Fin 6).apply_eq_iff_eq_symm_apply
  simp_rw [heq]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij, Ne.symm hij]

@[simp] theorem signatureWeight_coordinate_zero :
    signatureWeight
      ((finSumFinEquiv : ExtendedIndex 4 ≃ Fin 6).symm 0) = -1 := by
  rfl

@[simp] theorem signatureWeight_coordinate_one :
    signatureWeight
      ((finSumFinEquiv : ExtendedIndex 4 ≃ Fin 6).symm 1) = -1 := by
  rfl

@[simp] theorem signatureWeight_coordinate_two :
    signatureWeight
      ((finSumFinEquiv : ExtendedIndex 4 ≃ Fin 6).symm 2) = 1 := by
  rfl

@[simp] theorem signatureWeight_coordinate_three :
    signatureWeight
      ((finSumFinEquiv : ExtendedIndex 4 ≃ Fin 6).symm 3) = 1 := by
  rfl

@[simp] theorem signatureWeight_coordinate_four :
    signatureWeight
      ((finSumFinEquiv : ExtendedIndex 4 ≃ Fin 6).symm 4) = 1 := by
  rfl

@[simp] theorem signatureWeight_coordinate_five :
    signatureWeight
      ((finSumFinEquiv : ExtendedIndex 4 ≃ Fin 6).symm 5) = 1 := by
  rfl

@[simp]
theorem volumeForm_standardFrame :
    volumeForm standardFrame = 1 := by
  change coordinateBasis.det coordinateBasis = 1
  exact Module.Basis.det_self coordinateBasis

theorem volumeForm_ne_zero : volumeForm ≠ 0 :=
  Module.Basis.det_ne_zero coordinateBasis

/-- The standard ambient orientation for signature `(2, 4)`. -/
noncomputable def orientation : TwoTimeOrientation Vector 6 where
  volumeForm := volumeForm
  volumeForm_ne_zero := volumeForm_ne_zero

@[simp]
theorem orientation_volumeForm :
    orientation.volumeForm = volumeForm :=
  rfl

/-- The six-dimensional volume form vanishes when two slots coincide. -/
theorem volumeForm_eq_zero_of_eq
    (v : Fin 6 → Vector) {i j : Fin 6} (hij : i ≠ j) (h : v i = v j) :
    volumeForm v = 0 :=
  volumeForm.map_eq_zero_of_eq v h hij

/-- Swapping two ambient slots reverses the sign of the volume form. -/
theorem volumeForm_swap
    (v : Fin 6 → Vector) {i j : Fin 6} (hij : i ≠ j) :
    volumeForm (v ∘ Equiv.swap i j) = -volumeForm v :=
  volumeForm.map_swap v hij

end Signature24

end TwoTime
end LeanPlayground

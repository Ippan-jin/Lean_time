/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.Clifford.Orbital
import LeanPlayground.TwoTime.Orientation
import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange

/-!
# Clifford volume and chirality in signature `(2, 4)`

This file fixes the ordered, positively oriented frame

`time₀, time₁, space₀, space₁, space₂, space₃`

selected in `TwoTime.Orientation`.  Its Clifford product is the real volume
element.  For the convention

`Γ(v)² = η(v,v)`

and signature `(-,-,+,+,+,+)`, the real volume squares to `-1`.  After
complexification we therefore define

`Γ_* = i ωΓ`,

so that `Γ_*² = 1`.  Mathematically, changing the ambient orientation changes
the sign of both `ωΓ` and `Γ_*`, but not any of the structural identities
proved below.  This module fixes the standard orientation; an explicit
orientation-reversal action on the volume element is not part of its API.

No concrete matrix representation is chosen here.  The complexified
Clifford algebra is the scalar extension

`ℂ ⊗[ℝ] Cl(2,4)`.
-/

namespace LeanPlayground
namespace TwoTime

noncomputable section

open scoped TensorProduct ComplexConjugate

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

private theorem list_prod_mul_eq_sign
    {A : Type*} [Ring A] [Algebra ℝ A]
    (l : List A) (x : A)
    (h : ∀ y ∈ l, y * x = -(x * y)) :
    l.prod * x = (-1 : ℝ) ^ l.length • (x * l.prod) := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ha : a * x = -(x * a) := h a (by simp)
      have hl : ∀ y ∈ l, y * x = -(x * y) := by
        intro y hy
        exact h y (by simp [hy])
      rw [List.prod_cons, mul_assoc, ih hl, Algebra.mul_smul_comm]
      calc
        (-1 : ℝ) ^ l.length • (a * (x * l.prod)) =
            (-1 : ℝ) ^ l.length • ((a * x) * l.prod) := by
              rw [mul_assoc]
        _ = (-1 : ℝ) ^ l.length • ((-(x * a)) * l.prod) := by rw [ha]
        _ = (-1 : ℝ) ^ (a :: l).length • (x * (a * l.prod)) := by
          simp [List.length_cons, pow_succ, mul_assoc]

private theorem mul_list_prod_eq_sign
    {A : Type*} [Ring A] [Algebra ℝ A]
    (l : List A) (x : A)
    (h : ∀ y ∈ l, x * y = -(y * x)) :
    x * l.prod = (-1 : ℝ) ^ l.length • (l.prod * x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ha : x * a = -(a * x) := h a (by simp)
      have hl : ∀ y ∈ l, x * y = -(y * x) := by
        intro y hy
        exact h y (by simp [hy])
      rw [List.prod_cons, ← mul_assoc, ha, neg_mul, mul_assoc, ih hl,
        Algebra.mul_smul_comm]
      simp [List.length_cons, pow_succ, mul_assoc]

private theorem inserted_product_anticommutes
    {A : Type*} [Ring A] [Algebra ℝ A]
    (pre suf : List A) (x : A) (q : ℝ)
    (hpre : ∀ y ∈ pre, x * y = -(y * x))
    (hsuf : ∀ y ∈ suf, y * x = -(x * y))
    (hx : x * x = algebraMap ℝ A q)
    (hsign :
      (-1 : ℝ) ^ suf.length = -((-1 : ℝ) ^ pre.length)) :
    (pre.prod * x * suf.prod) * x =
      -(x * (pre.prod * x * suf.prod)) := by
  have hr := list_prod_mul_eq_sign suf x hsuf
  have hl := mul_list_prod_eq_sign pre x hpre
  have hright :
      (pre.prod * x * suf.prod) * x =
        (-1 : ℝ) ^ suf.length • (q • (pre.prod * suf.prod)) := by
    calc
      (pre.prod * x * suf.prod) * x =
          pre.prod * x * (suf.prod * x) := by
            simp only [mul_assoc]
      _ = pre.prod * x *
          (((-1 : ℝ) ^ suf.length) • (x * suf.prod)) := by rw [hr]
      _ = (-1 : ℝ) ^ suf.length •
          (pre.prod * (x * x) * suf.prod) := by
            simp only [Algebra.mul_smul_comm, mul_assoc]
      _ = (-1 : ℝ) ^ suf.length •
          (q • (pre.prod * suf.prod)) := by
            rw [hx, ← Algebra.commutes, ← Algebra.smul_def]
            simp only [smul_mul_assoc]
  have hleft :
      x * (pre.prod * x * suf.prod) =
        (-1 : ℝ) ^ pre.length • (q • (pre.prod * suf.prod)) := by
    calc
      x * (pre.prod * x * suf.prod) =
          (x * pre.prod) * x * suf.prod := by
            simp only [mul_assoc]
      _ = (((-1 : ℝ) ^ pre.length) •
          (pre.prod * x)) * x * suf.prod := by rw [hl]
      _ = (-1 : ℝ) ^ pre.length •
          (pre.prod * (x * x) * suf.prod) := by
            simp only [smul_mul_assoc, mul_assoc]
      _ = (-1 : ℝ) ^ pre.length •
          (q • (pre.prod * suf.prod)) := by
            rw [hx, ← Algebra.commutes, ← Algebra.smul_def]
            simp only [smul_mul_assoc]
  rw [hright, hleft, hsign]
  module

private def listProductSquareScalar {ι : Type*}
    (q : ι → ℝ) : List ι → ℝ
  | [] => 1
  | i :: tail =>
      (-1 : ℝ) ^ tail.length * q i * listProductSquareScalar q tail

private theorem mapped_list_product_sq
    {ι A : Type*} [Ring A] [Algebra ℝ A]
    (g : ι → A) (q : ι → ℝ) (indices : List ι)
    (hanti :
      ∀ i ∈ indices, ∀ j ∈ indices, i ≠ j →
        g j * g i = -(g i * g j))
    (hsq : ∀ i ∈ indices, g i * g i = algebraMap ℝ A (q i))
    (hnodup : indices.Nodup) :
    (indices.map g).prod * (indices.map g).prod =
      algebraMap ℝ A (listProductSquareScalar q indices) := by
  induction indices with
  | nil => simp [listProductSquareScalar]
  | cons i tail ih =>
      have hiNotMem : i ∉ tail := (List.nodup_cons.mp hnodup).1
      have htailNodup : tail.Nodup := (List.nodup_cons.mp hnodup).2
      have htailAnti :
          ∀ j ∈ tail, ∀ k ∈ tail, j ≠ k →
            g k * g j = -(g j * g k) := by
        intro j hj k hk hjk
        exact hanti j (by simp [hj]) k (by simp [hk]) hjk
      have htailSq :
          ∀ j ∈ tail, g j * g j = algebraMap ℝ A (q j) := by
        intro j hj
        exact hsq j (by simp [hj])
      have ih' := ih htailAnti htailSq htailNodup
      have hmove :
          (tail.map g).prod * g i =
            (-1 : ℝ) ^ tail.length •
              (g i * (tail.map g).prod) := by
        simpa using list_prod_mul_eq_sign (tail.map g) (g i) (by
          intro y hy
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
          exact hanti i (by simp) j (by simp [hj]) (by
            intro hij
            subst j
            exact hiNotMem hj))
      have hi : g i * g i = algebraMap ℝ A (q i) :=
        hsq i (by simp)
      simp only [List.map_cons, List.prod_cons]
      calc
        (g i * (tail.map g).prod) * (g i * (tail.map g).prod) =
            g i * ((tail.map g).prod * g i) * (tail.map g).prod := by
              simp only [mul_assoc]
        _ = g i *
            (((-1 : ℝ) ^ tail.length) •
              (g i * (tail.map g).prod)) *
                (tail.map g).prod := by rw [hmove]
        _ = (-1 : ℝ) ^ tail.length •
            ((g i * g i) *
              ((tail.map g).prod * (tail.map g).prod)) := by
                simp only [Algebra.mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = (-1 : ℝ) ^ tail.length •
            (algebraMap ℝ A (q i) *
              algebraMap ℝ A (listProductSquareScalar q tail)) := by
                rw [hi, ih']
        _ = algebraMap ℝ A
            (listProductSquareScalar q (i :: tail)) := by
              simp [listProductSquareScalar, Algebra.smul_def, mul_assoc]

/-- Scalar extension of the universal real Clifford algebra to `ℂ`. -/
abbrev ComplexifiedTwoTimeClifford (η : TwoTimeMetric V) :=
  ℂ ⊗[ℝ] TwoTimeClifford η

/-- Canonical inclusion of the real Clifford algebra into its complexification. -/
def complexifyClifford (η : TwoTimeMetric V) :
    TwoTimeClifford η →ₐ[ℝ] ComplexifiedTwoTimeClifford η :=
  Algebra.TensorProduct.includeRight

/-- Complexified universal slash element. -/
def complexSlash (η : TwoTimeMetric V) (v : V) :
    ComplexifiedTwoTimeClifford η :=
  complexifyClifford η (slash η v)

/-- Complexification of the universal Clifford representative of a bivector. -/
def complexCliffordBivector (η : TwoTimeMetric V) (x y : V) :
    ComplexifiedTwoTimeClifford η :=
  complexifyClifford η (cliffordBivector η x y)

@[simp]
theorem complexSlash_zero (η : TwoTimeMetric V) :
    complexSlash η (0 : V) = 0 := by
  simp [complexSlash]

@[simp]
theorem complexSlash_add (η : TwoTimeMetric V) (x y : V) :
    complexSlash η (x + y) = complexSlash η x + complexSlash η y := by
  simp [complexSlash]

@[simp]
theorem complexSlash_smul_real (η : TwoTimeMetric V) (a : ℝ) (x : V) :
    complexSlash η (a • x) = a • complexSlash η x := by
  simp [complexSlash]

/-- Product of six slash vectors in the displayed order. -/
def orderedSixCliffordProduct
    (η : TwoTimeMetric V) (frame : Fin 6 → V) : TwoTimeClifford η :=
  slash η (frame 0) * slash η (frame 1) *
    slash η (frame 2) * slash η (frame 3) *
      slash η (frame 4) * slash η (frame 5)

namespace Signature24

open Concrete

/-- Slash of the `i`th vector in the standard oriented `(2,4)` frame. -/
abbrev standardSlash (i : Fin 6) :
    TwoTimeClifford (metric 4) :=
  slash (metric 4) (standardFrame i)

/--
The real Clifford volume associated with the normalized orientation
`orientation.volumeForm standardFrame = 1`.
-/
def realCliffordVolume : TwoTimeClifford (metric 4) :=
  orderedSixCliffordProduct (metric 4) standardFrame

@[simp]
theorem standardSlash_sq (i : Fin 6) :
    standardSlash i * standardSlash i =
      algebraMap ℝ (TwoTimeClifford (metric 4))
        (Concrete.signatureWeight
          ((finSumFinEquiv : Concrete.ExtendedIndex 4 ≃ Fin 6).symm i)) := by
  rw [slash_sq]
  simp

theorem standardSlash_mul_swap {i j : Fin 6} (hij : i ≠ j) :
    standardSlash i * standardSlash j =
      -(standardSlash j * standardSlash i) := by
  have h := slash_anticommutator (metric 4)
    (standardFrame i) (standardFrame j)
  have hzero :
      standardSlash i * standardSlash j +
          standardSlash j * standardSlash i = 0 := by
    simpa [metric_standardFrame, hij] using h
  exact eq_neg_of_add_eq_zero_left hzero

private theorem standardSlash_anticommutes_mapped_left
    (i : Fin 6) (indices : List (Fin 6))
    (h : ∀ j ∈ indices, i ≠ j) :
    ∀ y ∈ indices.map standardSlash,
      standardSlash i * y = -(y * standardSlash i) := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  exact standardSlash_mul_swap (h j hj)

private theorem standardSlash_anticommutes_mapped_right
    (i : Fin 6) (indices : List (Fin 6))
    (h : ∀ j ∈ indices, j ≠ i) :
    ∀ y ∈ indices.map standardSlash,
      y * standardSlash i = -(standardSlash i * y) := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  exact standardSlash_mul_swap (h j hj)

/-- The real six-dimensional volume element anticommutes with every frame gamma. -/
theorem realCliffordVolume_anticommutes_standardSlash (i : Fin 6) :
    realCliffordVolume * standardSlash i =
      -(standardSlash i * realCliffordVolume) := by
  fin_cases i
  · have h := inserted_product_anticommutes
      ([] : List (TwoTimeClifford (metric 4)))
      ([1, 2, 3, 4, 5].map standardSlash)
      (standardSlash 0) (-1)
      (standardSlash_anticommutes_mapped_left 0 [] (by simp))
      (standardSlash_anticommutes_mapped_right 0 [1, 2, 3, 4, 5] (by decide))
      (by simp)
      (by norm_num)
    simpa [realCliffordVolume, orderedSixCliffordProduct, mul_assoc] using h
  · have h := inserted_product_anticommutes
      ([0].map standardSlash)
      ([2, 3, 4, 5].map standardSlash)
      (standardSlash 1) (-1)
      (standardSlash_anticommutes_mapped_left 1 [0] (by decide))
      (standardSlash_anticommutes_mapped_right 1 [2, 3, 4, 5] (by decide))
      (by simp)
      (by norm_num)
    simpa [realCliffordVolume, orderedSixCliffordProduct, mul_assoc] using h
  · have h := inserted_product_anticommutes
      ([0, 1].map standardSlash)
      ([3, 4, 5].map standardSlash)
      (standardSlash 2) 1
      (standardSlash_anticommutes_mapped_left 2 [0, 1] (by decide))
      (standardSlash_anticommutes_mapped_right 2 [3, 4, 5] (by decide))
      (by simp)
      (by norm_num)
    simpa [realCliffordVolume, orderedSixCliffordProduct, mul_assoc] using h
  · have h := inserted_product_anticommutes
      ([0, 1, 2].map standardSlash)
      ([4, 5].map standardSlash)
      (standardSlash 3) 1
      (standardSlash_anticommutes_mapped_left 3 [0, 1, 2] (by decide))
      (standardSlash_anticommutes_mapped_right 3 [4, 5] (by decide))
      (by simp)
      (by norm_num)
    simpa [realCliffordVolume, orderedSixCliffordProduct, mul_assoc] using h
  · have h := inserted_product_anticommutes
      ([0, 1, 2, 3].map standardSlash)
      ([5].map standardSlash)
      (standardSlash 4) 1
      (standardSlash_anticommutes_mapped_left 4 [0, 1, 2, 3] (by decide))
      (standardSlash_anticommutes_mapped_right 4 [5] (by decide))
      (by simp)
      (by norm_num)
    simpa [realCliffordVolume, orderedSixCliffordProduct, mul_assoc] using h
  · have h := inserted_product_anticommutes
      ([0, 1, 2, 3, 4].map standardSlash)
      ([] : List (TwoTimeClifford (metric 4)))
      (standardSlash 5) 1
      (standardSlash_anticommutes_mapped_left 5 [0, 1, 2, 3, 4] (by decide))
      (standardSlash_anticommutes_mapped_right 5 [] (by simp))
      (by simp)
      (by norm_num)
    simpa [realCliffordVolume, orderedSixCliffordProduct, mul_assoc] using h

/-- The real volume element anticommutes with the slash of every ambient vector. -/
theorem realCliffordVolume_anticommutes_slash (v : Vector) :
    realCliffordVolume * slash (metric 4) v =
      -(slash (metric 4) v * realCliffordVolume) := by
  rw [← coordinateBasis.sum_repr v]
  simp only [slash, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show CliffordAlgebra.ι (metric 4).quadraticForm (coordinateBasis i) =
      standardSlash i by rfl,
    realCliffordVolume_anticommutes_standardSlash]
  module

/--
With `Γ(v)² = η(v,v)` and signs `(-,-,+,+,+,+)`, the ordered real volume
element squares to `-1`.
-/
theorem realCliffordVolume_sq :
    realCliffordVolume * realCliffordVolume = -1 := by
  let q : Fin 6 → ℝ := fun i ↦
    Concrete.signatureWeight
      ((finSumFinEquiv : Concrete.ExtendedIndex 4 ≃ Fin 6).symm i)
  have h := mapped_list_product_sq standardSlash q [0, 1, 2, 3, 4, 5]
    (by
      intro i _ j _ hij
      exact standardSlash_mul_swap hij.symm)
    (by
      intro i _
      exact standardSlash_sq i)
    (by decide)
  norm_num [q, listProductSquareScalar] at h
  simpa [realCliffordVolume, orderedSixCliffordProduct, q,
    listProductSquareScalar, mul_assoc] using h

/-- The real volume element commutes with every Clifford bivector. -/
theorem realCliffordVolume_commutes_bivector (x y : Vector) :
    realCliffordVolume * cliffordBivector (metric 4) x y =
      cliffordBivector (metric 4) x y * realCliffordVolume := by
  have hx := realCliffordVolume_anticommutes_slash x
  have hy := realCliffordVolume_anticommutes_slash y
  rw [cliffordBivector, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  apply congrArg ((1 / 2 : ℝ) • ·)
  calc
    realCliffordVolume *
          (slash (metric 4) x * slash (metric 4) y -
            slash (metric 4) y * slash (metric 4) x) =
        (realCliffordVolume * slash (metric 4) x) * slash (metric 4) y -
          (realCliffordVolume * slash (metric 4) y) * slash (metric 4) x := by
            simp only [mul_sub, mul_assoc]
    _ =
        (-(slash (metric 4) x * realCliffordVolume)) * slash (metric 4) y -
          (-(slash (metric 4) y * realCliffordVolume)) *
            slash (metric 4) x := by rw [hx, hy]
    _ =
        -(slash (metric 4) x *
            (realCliffordVolume * slash (metric 4) y)) +
          slash (metric 4) y *
            (realCliffordVolume * slash (metric 4) x) := by
              noncomm_ring
    _ =
        -(slash (metric 4) x *
            (-(slash (metric 4) y * realCliffordVolume))) +
          slash (metric 4) y *
            (-(slash (metric 4) x * realCliffordVolume)) := by rw [hx, hy]
    _ =
        (slash (metric 4) x * slash (metric 4) y -
          slash (metric 4) y * slash (metric 4) x) *
            realCliffordVolume := by
              noncomm_ring

/--
The six-dimensional volume element commutes with every element of the real
even Clifford subalgebra, not only with decomposable bivector generators.
-/
theorem realCliffordVolume_commutes_even
    (a : TwoTimeClifford (metric 4))
    (ha : a ∈ CliffordAlgebra.even (metric 4).quadraticForm) :
    realCliffordVolume * a = a * realCliffordVolume := by
  change
    a ∈ CliffordAlgebra.evenOdd (metric 4).quadraticForm 0 at ha
  induction a, ha using CliffordAlgebra.even_induction with
  | algebraMap r =>
      exact (Algebra.commutes r realCliffordVolume).symm
  | add x y _hx _hy ihx ihy =>
      simp only [mul_add, add_mul, ihx, ihy]
  | ι_mul_ι_mul x y a _ha iha =>
      change
        realCliffordVolume *
            (slash (metric 4) x * slash (metric 4) y * a) =
          slash (metric 4) x * slash (metric 4) y * a *
            realCliffordVolume
      have hx := realCliffordVolume_anticommutes_slash x
      have hy := realCliffordVolume_anticommutes_slash y
      calc
        realCliffordVolume *
              (slash (metric 4) x * slash (metric 4) y * a) =
            (realCliffordVolume * slash (metric 4) x) *
              slash (metric 4) y * a := by
                simp only [mul_assoc]
        _ =
            (-(slash (metric 4) x * realCliffordVolume)) *
              slash (metric 4) y * a := by rw [hx]
        _ =
            slash (metric 4) x *
              (-(realCliffordVolume * slash (metric 4) y)) * a := by
                noncomm_ring
        _ =
            slash (metric 4) x *
              (slash (metric 4) y * realCliffordVolume) * a := by
                rw [hy]
                simp
        _ =
            slash (metric 4) x * slash (metric 4) y *
              (realCliffordVolume * a) := by
                simp only [mul_assoc]
        _ =
            slash (metric 4) x * slash (metric 4) y *
              (a * realCliffordVolume) := by rw [iha]
        _ =
            slash (metric 4) x * slash (metric 4) y * a *
              realCliffordVolume := by
                simp only [mul_assoc]

/-- The real volume element included in the complexified Clifford algebra. -/
def complexCliffordVolume :
    ComplexifiedTwoTimeClifford (metric 4) :=
  complexifyClifford (metric 4) realCliffordVolume

/--
Complex chirality convention for signature `(2,4)`:

`Γ_* = i ωΓ`.

The factor `i` compensates `ωΓ² = -1`.
-/
def chirality : ComplexifiedTwoTimeClifford (metric 4) :=
  Complex.I • complexCliffordVolume

@[simp]
theorem complexCliffordVolume_sq :
    complexCliffordVolume * complexCliffordVolume = -1 := by
  simpa [complexCliffordVolume] using
    congrArg (complexifyClifford (metric 4)) realCliffordVolume_sq

theorem complexCliffordVolume_anticommutes_slash (v : Vector) :
    complexCliffordVolume * complexSlash (metric 4) v =
      -(complexSlash (metric 4) v * complexCliffordVolume) := by
  simpa [complexCliffordVolume, complexSlash] using
    congrArg (complexifyClifford (metric 4))
      (realCliffordVolume_anticommutes_slash v)

theorem complexCliffordVolume_commutes_bivector (x y : Vector) :
    complexCliffordVolume * complexCliffordBivector (metric 4) x y =
      complexCliffordBivector (metric 4) x y * complexCliffordVolume := by
  simpa [complexCliffordVolume, complexCliffordBivector] using
    congrArg (complexifyClifford (metric 4))
      (realCliffordVolume_commutes_bivector x y)

/-- The complex chirality operator has eigenvalues in `{+1,-1}` algebraically. -/
@[simp]
theorem chirality_sq :
    chirality * chirality = 1 := by
  rw [chirality]
  calc
    (Complex.I • complexCliffordVolume) *
          (Complex.I • complexCliffordVolume) =
        Complex.I •
          (complexCliffordVolume *
            (Complex.I • complexCliffordVolume)) :=
      Algebra.smul_mul_assoc Complex.I complexCliffordVolume
        (Complex.I • complexCliffordVolume)
    _ = Complex.I •
        (Complex.I •
          (complexCliffordVolume * complexCliffordVolume)) := by
            exact congrArg (Complex.I • ·)
              (Algebra.mul_smul_comm Complex.I complexCliffordVolume
                complexCliffordVolume)
    _ = (Complex.I * Complex.I) •
        (complexCliffordVolume * complexCliffordVolume) := by
          rw [mul_smul]
    _ = 1 := by rw [complexCliffordVolume_sq]; simp

/-- Chirality anticommutes with every degree-one slash element. -/
theorem chirality_anticommutes_slash (v : Vector) :
    chirality * complexSlash (metric 4) v =
      -(complexSlash (metric 4) v * chirality) := by
  calc
    chirality * complexSlash (metric 4) v =
        Complex.I •
          (complexCliffordVolume * complexSlash (metric 4) v) := by
            rw [chirality]
            exact Algebra.smul_mul_assoc Complex.I complexCliffordVolume
              (complexSlash (metric 4) v)
    _ = Complex.I •
        (-(complexSlash (metric 4) v * complexCliffordVolume)) := by
          rw [complexCliffordVolume_anticommutes_slash]
    _ = -(Complex.I •
        (complexSlash (metric 4) v * complexCliffordVolume)) := by
          module
    _ = -(complexSlash (metric 4) v * chirality) := by
      rw [chirality]
      exact congrArg Neg.neg
        (Algebra.mul_smul_comm Complex.I
          (complexSlash (metric 4) v) complexCliffordVolume).symm

/-- Chirality commutes with all universal bivector (hence infinitesimal Spin) generators. -/
theorem chirality_commutes_bivector (x y : Vector) :
    chirality * complexCliffordBivector (metric 4) x y =
      complexCliffordBivector (metric 4) x y * chirality := by
  calc
    chirality * complexCliffordBivector (metric 4) x y =
        Complex.I •
          (complexCliffordVolume *
            complexCliffordBivector (metric 4) x y) := by
              rw [chirality]
              exact Algebra.smul_mul_assoc Complex.I complexCliffordVolume
                (complexCliffordBivector (metric 4) x y)
    _ = Complex.I •
        (complexCliffordBivector (metric 4) x y *
          complexCliffordVolume) := by
            rw [complexCliffordVolume_commutes_bivector]
    _ = complexCliffordBivector (metric 4) x y * chirality := by
      rw [chirality]
      exact (Algebra.mul_smul_comm Complex.I
        (complexCliffordBivector (metric 4) x y) complexCliffordVolume).symm

/--
Complex chirality commutes with the image of every real even Clifford
element.  In particular, this applies to all real Spin-group elements.
-/
theorem chirality_commutes_complexify_even
    (a : TwoTimeClifford (metric 4))
    (ha : a ∈ CliffordAlgebra.even (metric 4).quadraticForm) :
    chirality * complexifyClifford (metric 4) a =
      complexifyClifford (metric 4) a * chirality := by
  have hreal := realCliffordVolume_commutes_even a ha
  have hcomplex :
      complexCliffordVolume * complexifyClifford (metric 4) a =
        complexifyClifford (metric 4) a * complexCliffordVolume := by
    simpa [complexCliffordVolume] using
      congrArg (complexifyClifford (metric 4)) hreal
  calc
    chirality * complexifyClifford (metric 4) a =
        Complex.I •
          (complexCliffordVolume * complexifyClifford (metric 4) a) := by
            rw [chirality]
            exact Algebra.smul_mul_assoc Complex.I complexCliffordVolume
              (complexifyClifford (metric 4) a)
    _ = Complex.I •
        (complexifyClifford (metric 4) a * complexCliffordVolume) := by
          rw [hcomplex]
    _ = complexifyClifford (metric 4) a * chirality := by
      rw [chirality]
      exact (Algebra.mul_smul_comm Complex.I
        (complexifyClifford (metric 4) a) complexCliffordVolume).symm

end Signature24

end

end TwoTime
end LeanPlayground

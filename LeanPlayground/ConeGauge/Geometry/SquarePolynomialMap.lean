/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Square complex polynomial maps

This module separates pointwise Jacobian behavior from global fiber behavior.
It supplies vocabulary only: no version of the Jacobian conjecture is assumed
or proved.
-/

namespace LeanPlayground
namespace ConeGauge

/-- A map has a global multiple sheet when one fiber contains distinct points. -/
def HasGlobalMultipleSheet {X Y : Type*} (f : X → Y) : Prop :=
  ∃ x y, x ≠ y ∧ f x = f y

/--
Compatibility name for an explicit pair of distinct points in one fiber.
This is definitionally the same predicate as `HasGlobalMultipleSheet`.
-/
abbrev HasDistinctFiberPair {X Y : Type*} (f : X → Y) : Prop :=
  HasGlobalMultipleSheet f

theorem hasDistinctFiberPair_iff {X Y : Type*} (f : X → Y) :
    HasDistinctFiberPair f ↔ ∃ x y, x ≠ y ∧ f x = f y :=
  Iff.rfl

theorem hasGlobalMultipleSheet_iff_not_injective {X Y : Type*} (f : X → Y) :
    HasGlobalMultipleSheet f ↔ ¬ Function.Injective f := by
  constructor
  · rintro ⟨x, y, hxy, hmap⟩ hinj
    exact hxy (hinj hmap)
  · intro hn
    obtain ⟨x, y, hmap, hxy⟩ := Function.not_injective_iff.mp hn
    exact ⟨x, y, hxy, hmap⟩

theorem hasDistinctFiberPair_iff_not_injective {X Y : Type*} (f : X → Y) :
    HasDistinctFiberPair f ↔ ¬ Function.Injective f :=
  hasGlobalMultipleSheet_iff_not_injective f

/-- A square polynomial map on `n` complex coordinates. -/
structure SquareComplexPolynomialMap (n : ℕ) where
  component : Fin n → MvPolynomial (Fin n) ℂ

namespace SquareComplexPolynomialMap

noncomputable section

/-- Evaluate all components of a square polynomial map. -/
def eval {n : ℕ} (F : SquareComplexPolynomialMap n)
    (x : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ MvPolynomial.eval x (F.component i)

/-- The formal Jacobian matrix, with output coordinates indexing rows. -/
def jacobianPolynomial {n : ℕ} (F : SquareComplexPolynomialMap n) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
  fun i j ↦ MvPolynomial.pderiv j (F.component i)

/-- The formal polynomial Jacobian determinant. -/
def jacobianDeterminant {n : ℕ} (F : SquareComplexPolynomialMap n) :
    MvPolynomial (Fin n) ℂ :=
  F.jacobianPolynomial.det

/-- Evaluate the formal Jacobian matrix at a point. -/
def jacobianMatrixAt {n : ℕ} (F : SquareComplexPolynomialMap n)
    (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦ MvPolynomial.eval x (MvPolynomial.pderiv j (F.component i))

/-- Evaluate the formal Jacobian determinant at a point. -/
def jacobianDeterminantAt {n : ℕ} (F : SquareComplexPolynomialMap n)
    (x : Fin n → ℂ) : ℂ :=
  MvPolynomial.eval x F.jacobianDeterminant

/-- The formal Jacobian is degenerate at a given point. -/
def JacobianDegenerateAt {n : ℕ} (F : SquareComplexPolynomialMap n)
    (x : Fin n → ℂ) : Prop :=
  F.jacobianDeterminantAt x = 0

/-- The formal Jacobian is nondegenerate at a given point. -/
def JacobianNondegenerateAt {n : ℕ} (F : SquareComplexPolynomialMap n)
    (x : Fin n → ℂ) : Prop :=
  F.jacobianDeterminantAt x ≠ 0

/-- A Keller witness: the formal determinant is a fixed nonzero constant. -/
def IsKeller {n : ℕ} (F : SquareComplexPolynomialMap n) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ F.jacobianDeterminant = MvPolynomial.C c

/-- The evaluated polynomial map has a global multiple sheet. -/
def HasGlobalMultipleSheet {n : ℕ} (F : SquareComplexPolynomialMap n) : Prop :=
  ConeGauge.HasGlobalMultipleSheet F.eval

/-- Compatibility API for an explicit distinct pair in an evaluated fiber. -/
abbrev HasDistinctFiberPair {n : ℕ} (F : SquareComplexPolynomialMap n) : Prop :=
  F.HasGlobalMultipleSheet

theorem jacobianNondegenerateAt_iff_not_degenerateAt {n : ℕ}
    (F : SquareComplexPolynomialMap n) (x : Fin n → ℂ) :
    F.JacobianNondegenerateAt x ↔ ¬ F.JacobianDegenerateAt x :=
  Iff.rfl

theorem isKeller_jacobianNondegenerateAt {n : ℕ}
    {F : SquareComplexPolynomialMap n} (h : F.IsKeller) (x : Fin n → ℂ) :
    F.JacobianNondegenerateAt x := by
  obtain ⟨c, hc, hdet⟩ := h
  simp [JacobianNondegenerateAt, jacobianDeterminantAt, hdet, hc]

theorem hasGlobalMultipleSheet_iff_not_injective {n : ℕ}
    (F : SquareComplexPolynomialMap n) :
    F.HasGlobalMultipleSheet ↔ ¬ Function.Injective F.eval :=
  ConeGauge.hasGlobalMultipleSheet_iff_not_injective F.eval

theorem hasDistinctFiberPair_iff_hasGlobalMultipleSheet {n : ℕ}
    (F : SquareComplexPolynomialMap n) :
    F.HasDistinctFiberPair ↔ F.HasGlobalMultipleSheet :=
  Iff.rfl

theorem hasDistinctFiberPair_iff_not_injective {n : ℕ}
    (F : SquareComplexPolynomialMap n) :
    F.HasDistinctFiberPair ↔ ¬ Function.Injective F.eval :=
  F.hasGlobalMultipleSheet_iff_not_injective

end

end SquareComplexPolynomialMap

end ConeGauge
end LeanPlayground

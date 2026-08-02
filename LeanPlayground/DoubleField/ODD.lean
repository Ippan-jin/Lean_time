/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# The split orthogonal group `O(D,D)`

This file gives an algebraic, coordinate-level model of the split pairing on
`(D → R) × (D → R)`.  It works both over `ℝ`, for the usual continuous
duality group, and over `ℤ`, for the momentum--winding lattice.
-/

namespace LeanPlayground
namespace DoubleField

open scoped BigOperators

universe u v

noncomputable section

/-- Momentum and winding coordinates over a coefficient ring. -/
abbrev SplitSpace (R : Type u) (D : Type v) := (D → R) × (D → R)

namespace SplitSpace

variable (R : Type u) (D : Type v) [CommRing R] [Fintype D]

/-- The standard split bilinear pairing
`((n,w),(n',w')) ↦ ∑ i, (n i * w' i + w i * n' i)`. -/
def pairing : LinearMap.BilinForm R (SplitSpace R D) :=
  LinearMap.mk₂ R
    (fun (x y : SplitSpace R D) ↦
      ∑ i, (x.1 i * y.2 i + x.2 i * y.1 i))
    (by
      intro x y z
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change (x.1 i + y.1 i) * z.2 i + (x.2 i + y.2 i) * z.1 i = _
      ring)
    (by
      intro c x y
      change (∑ i, ((c • x).1 i * y.2 i + (c • x).2 i * y.1 i)) =
        c • ∑ i, (x.1 i * y.2 i + x.2 i * y.1 i)
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [smul_eq_mul]
      ring)
    (by
      intro x y z
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change x.1 i * (y.2 i + z.2 i) + x.2 i * (y.1 i + z.1 i) = _
      ring)
    (by
      intro c x y
      change (∑ i, (x.1 i * (c • y).2 i + x.2 i * (c • y).1 i)) =
        c • ∑ i, (x.1 i * y.2 i + x.2 i * y.1 i)
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [smul_eq_mul]
      ring)

@[simp]
theorem pairing_apply (x y : SplitSpace R D) :
    pairing R D x y = ∑ i, (x.1 i * y.2 i + x.2 i * y.1 i) :=
  by simp [pairing]

/-- Symmetry of the split pairing. -/
theorem pairing_symmetric (x y : SplitSpace R D) :
    pairing R D x y = pairing R D y x := by
  simp only [pairing_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

end SplitSpace

/-- The split orthogonal group, represented by bilinear-form isometries. -/
abbrev SplitOrthogonalGroup
    (R : Type u) (D : Type v) [CommRing R] [Fintype D] :=
  (SplitSpace.pairing R D).IsometryEquiv (SplitSpace.pairing R D)

/-- The real split orthogonal group `O(D,D;ℝ)`. -/
abbrev ODDReal (D : Type v) [Fintype D] := SplitOrthogonalGroup ℝ D

/-- The integral split orthogonal group `O(D,D;ℤ)`. -/
abbrev ODDIntegral (D : Type v) [Fintype D] := SplitOrthogonalGroup ℤ D

namespace SplitOrthogonalGroup

variable {R : Type u} {D : Type v} [CommRing R] [Fintype D]

@[ext]
theorem ext {g h : SplitOrthogonalGroup R D}
    (hfun : ∀ x, g x = h x) : g = h := by
  cases g with
  | mk ge gp =>
    cases h with
    | mk he hp =>
      have hge : ge = he := LinearEquiv.ext hfun
      subst he
      rfl

instance : One (SplitOrthogonalGroup R D) :=
  ⟨LinearMap.BilinForm.IsometryEquiv.refl (SplitSpace.pairing R D)⟩

instance : Mul (SplitOrthogonalGroup R D) where
  mul g h := h.trans g

instance : Inv (SplitOrthogonalGroup R D) :=
  ⟨LinearMap.BilinForm.IsometryEquiv.symm⟩

@[simp]
theorem one_apply (x : SplitSpace R D) :
    (1 : SplitOrthogonalGroup R D) x = x :=
  rfl

@[simp]
theorem mul_apply (g h : SplitOrthogonalGroup R D) (x : SplitSpace R D) :
    (g * h) x = g (h x) :=
  rfl

@[simp]
theorem inv_apply_apply (g : SplitOrthogonalGroup R D) (x : SplitSpace R D) :
    g⁻¹ (g x) = x :=
  g.toLinearEquiv.symm_apply_apply x

@[simp]
theorem apply_inv_apply (g : SplitOrthogonalGroup R D) (x : SplitSpace R D) :
    g (g⁻¹ x) = x :=
  g.toLinearEquiv.apply_symm_apply x

instance : Group (SplitOrthogonalGroup R D) where
  mul_assoc _ _ _ := by apply ext; intro x; rfl
  one_mul _ := by apply ext; intro x; rfl
  mul_one _ := by apply ext; intro x; rfl
  inv_mul_cancel g := by apply ext; intro x; exact inv_apply_apply g x

instance : MulAction (SplitOrthogonalGroup R D) (SplitSpace R D) where
  smul g x := g x
  one_smul := one_apply
  mul_smul := mul_apply

@[simp]
theorem smul_eq_apply (g : SplitOrthogonalGroup R D) (x : SplitSpace R D) :
    g • x = g x :=
  rfl

/-- Every element preserves the standard split pairing. -/
theorem pairing_map (g : SplitOrthogonalGroup R D) (x y : SplitSpace R D) :
    SplitSpace.pairing R D (g x) (g y) = SplitSpace.pairing R D x y :=
  g.map_app y x

/-- Simultaneously exchange all momentum and winding coordinates. -/
def fullSwapLinearEquiv : SplitSpace R D ≃ₗ[R] SplitSpace R D where
  toFun z := (z.2, z.1)
  invFun z := (z.2, z.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The full momentum--winding exchange as an element of `O(D,D)`. -/
def fullSwap : SplitOrthogonalGroup R D where
  toLinearEquiv := fullSwapLinearEquiv
  map_app' := by
    intro x y
    simp only [SplitSpace.pairing_apply, fullSwapLinearEquiv]
    apply Finset.sum_congr rfl
    intro i _
    ring

@[simp]
theorem fullSwap_apply (x : SplitSpace R D) :
    fullSwap (R := R) (D := D) x = (x.2, x.1) :=
  rfl

@[simp]
theorem fullSwap_smul (x : SplitSpace R D) :
    (fullSwap (R := R) (D := D)) • x = (x.2, x.1) :=
  rfl

theorem fullSwap_involutive : Function.Involutive
    (fullSwap (R := R) (D := D) : SplitSpace R D → SplitSpace R D) := by
  intro x
  rfl

@[simp]
theorem fullSwap_sq :
    (fullSwap (R := R) (D := D) : SplitOrthogonalGroup R D) * fullSwap = 1 := by
  apply ext
  intro x
  rfl

section Factorized

variable [DecidableEq D]

/-- Exchange momentum and winding only in coordinates belonging to `s`. -/
def factorizedLinearEquiv (s : Finset D) :
    SplitSpace R D ≃ₗ[R] SplitSpace R D := by
  exact {
  toFun z :=
    (fun i ↦ if i ∈ s then z.2 i else z.1 i,
      fun i ↦ if i ∈ s then z.1 i else z.2 i)
  invFun z :=
    (fun i ↦ if i ∈ s then z.2 i else z.1 i,
      fun i ↦ if i ∈ s then z.1 i else z.2 i)
  left_inv z := by
    ext i <;> by_cases hi : i ∈ s <;> simp [hi]
  right_inv z := by
    ext i <;> by_cases hi : i ∈ s <;> simp [hi]
  map_add' x y := by
    ext i <;> by_cases hi : i ∈ s <;> simp [hi]
  map_smul' c x := by
    ext i <;> by_cases hi : i ∈ s <;> simp [hi]
  }

/-- A factorized T-duality in the coordinates selected by `s`. -/
def factorizedDuality (s : Finset D) : SplitOrthogonalGroup R D := by
  exact {
    toLinearEquiv := factorizedLinearEquiv s
    map_app' := by
      intro x y
      simp only [SplitSpace.pairing_apply]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ s
      · simp [factorizedLinearEquiv, hi]
        ring
      · simp [factorizedLinearEquiv, hi]
  }

@[simp]
theorem factorizedDuality_apply_fst (s : Finset D) (x : SplitSpace R D) (i : D) :
    (factorizedDuality s x).1 i = if i ∈ s then x.2 i else x.1 i :=
  rfl

@[simp]
theorem factorizedDuality_apply_snd (s : Finset D) (x : SplitSpace R D) (i : D) :
    (factorizedDuality s x).2 i = if i ∈ s then x.1 i else x.2 i :=
  rfl

theorem factorizedDuality_involutive (s : Finset D) : Function.Involutive
    (factorizedDuality s : SplitSpace R D → SplitSpace R D) := by
  intro x
  change factorizedLinearEquiv s (factorizedLinearEquiv s x) = x
  exact (factorizedLinearEquiv s).left_inv x

@[simp]
theorem factorizedDuality_sq (s : Finset D) :
    (factorizedDuality (R := R) s : SplitOrthogonalGroup R D) *
      factorizedDuality s = 1 := by
  apply ext
  intro x
  exact factorizedDuality_involutive s x

end Factorized

/-- Relabel both halves of doubled space by the same coordinate permutation. -/
def coordinatePermutationLinearEquiv (e : D ≃ D) :
    SplitSpace R D ≃ₗ[R] SplitSpace R D where
  toFun z := (z.1 ∘ e, z.2 ∘ e)
  invFun z := (z.1 ∘ e.symm, z.2 ∘ e.symm)
  left_inv z := by
    ext i <;> simp
  right_inv z := by
    ext i <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Simultaneous coordinate permutation as an `O(D,D)` element. -/
def coordinatePermutation (e : D ≃ D) : SplitOrthogonalGroup R D where
  toLinearEquiv := coordinatePermutationLinearEquiv e
  map_app' := by
    intro x y
    simpa only [SplitSpace.pairing_apply, coordinatePermutationLinearEquiv] using
      (e.sum_comp
        (fun i : D ↦ x.1 i * y.2 i + x.2 i * y.1 i))

@[simp]
theorem coordinatePermutation_apply_fst (e : D ≃ D)
    (x : SplitSpace R D) (i : D) :
    (coordinatePermutation e x).1 i = x.1 (e i) :=
  rfl

@[simp]
theorem coordinatePermutation_apply_snd (e : D ≃ D)
    (x : SplitSpace R D) (i : D) :
    (coordinatePermutation e x).2 i = x.2 (e i) :=
  rfl

@[simp]
theorem coordinatePermutation_refl :
    coordinatePermutation (R := R) (Equiv.refl D) =
      (1 : SplitOrthogonalGroup R D) := by
  ext x <;> rfl

theorem coordinatePermutation_trans (e f : D ≃ D) :
    coordinatePermutation (R := R) (e.trans f) =
      coordinatePermutation e * coordinatePermutation f := by
  ext x i <;> rfl

end SplitOrthogonalGroup

end

end DoubleField
end LeanPlayground

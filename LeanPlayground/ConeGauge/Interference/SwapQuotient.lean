/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import LeanPlayground.ConeGauge.Geometry.SquarePolynomialMap
import LeanPlayground.ConeGauge.Interference.TwoPath

/-!
# The arm-swap quotient

The elementary symmetric map `E(a,b) = (a+b, a*b)` has two ordered
preimages away from the diagonal, but becomes injective after quotienting by
the arm exchange `(a,b) ↔ (b,a)`.  Its Jacobian determinant is `a-b`, so this
finite symmetry is deliberately kept separate from the Keller condition.
-/

namespace LeanPlayground
namespace ConeGauge

noncomputable section

open scoped ComplexConjugate Matrix

/-- The unordered pair of arm amplitudes. -/
abbrev UnlabeledTwoPath := Sym2 ℂ

namespace TwoPathInterferometer

/-- Forget which amplitude was called arm zero or arm one. -/
def forgetOrdering (I : TwoPathInterferometer) : UnlabeledTwoPath :=
  s(I.arm₀, I.arm₁)

@[simp]
theorem forgetOrdering_swap (I : TwoPathInterferometer) :
    I.swap.forgetOrdering = I.forgetOrdering :=
  Sym2.eq_swap

/-- Regard the two ordered arms as a point of `ℂ²`. -/
def coordinates (I : TwoPathInterferometer) : Fin 2 → ℂ :=
  ![I.arm₀, I.arm₁]

@[simp]
theorem coordinates_zero (I : TwoPathInterferometer) : I.coordinates 0 = I.arm₀ :=
  rfl

@[simp]
theorem coordinates_one (I : TwoPathInterferometer) : I.coordinates 1 = I.arm₁ :=
  rfl

theorem coordinates_injective : Function.Injective coordinates := by
  intro I J h
  ext
  · exact congrFun h 0
  · exact congrFun h 1

theorem coordinates_swap_ne {I : TwoPathInterferometer} (h : I.arm₀ ≠ I.arm₁) :
    I.coordinates ≠ I.swap.coordinates := by
  intro heq
  exact h (congrFun heq 0)

end TwoPathInterferometer

/-- The polynomial map `E(a,b) = (a+b, a*b)`. -/
def elementarySymmetricPolynomialMap : SquareComplexPolynomialMap 2 where
  component := ![
    MvPolynomial.X 0 + MvPolynomial.X 1,
    MvPolynomial.X 0 * MvPolynomial.X 1]

@[simp]
theorem elementarySymmetricPolynomialMap_eval
    (I : TwoPathInterferometer) :
    elementarySymmetricPolynomialMap.eval I.coordinates =
      ![I.arm₀ + I.arm₁, I.arm₀ * I.arm₁] := by
  funext i
  fin_cases i <;>
    simp [SquareComplexPolynomialMap.eval,
      elementarySymmetricPolynomialMap, TwoPathInterferometer.coordinates]

theorem elementarySymmetricPolynomialMap_jacobianDeterminant :
    elementarySymmetricPolynomialMap.jacobianDeterminant =
      MvPolynomial.X 0 - MvPolynomial.X 1 := by
  simp [SquareComplexPolynomialMap.jacobianDeterminant,
    SquareComplexPolynomialMap.jacobianPolynomial,
    elementarySymmetricPolynomialMap, Matrix.det_fin_two]

/-- The comparison map is explicitly not a Keller map. -/
theorem elementarySymmetricPolynomialMap_not_isKeller :
    ¬ elementarySymmetricPolynomialMap.IsKeller := by
  rintro ⟨c, hc, hdet⟩
  rw [elementarySymmetricPolynomialMap_jacobianDeterminant] at hdet
  have hzero := congrArg (MvPolynomial.eval (fun _ ↦ (0 : ℂ))) hdet
  simp at hzero
  exact hc hzero.symm

@[simp]
theorem elementarySymmetricPolynomialMap_jacobianDeterminantAt
    (I : TwoPathInterferometer) :
    elementarySymmetricPolynomialMap.jacobianDeterminantAt I.coordinates =
      I.arm₀ - I.arm₁ := by
  rw [SquareComplexPolynomialMap.jacobianDeterminantAt,
    elementarySymmetricPolynomialMap_jacobianDeterminant]
  simp [TwoPathInterferometer.coordinates]

theorem elementarySymmetricPolynomialMap_degenerateAt_iff
    (I : TwoPathInterferometer) :
  elementarySymmetricPolynomialMap.JacobianDegenerateAt I.coordinates ↔
      I.arm₀ = I.arm₁ := by
  simp [SquareComplexPolynomialMap.JacobianDegenerateAt, sub_eq_zero]

theorem elementarySymmetricPolynomialMap_nondegenerateAt_iff
    (I : TwoPathInterferometer) :
  elementarySymmetricPolynomialMap.JacobianNondegenerateAt I.coordinates ↔
      I.arm₀ ≠ I.arm₁ := by
  simp [SquareComplexPolynomialMap.JacobianNondegenerateAt, sub_eq_zero]

theorem elementarySymmetricPolynomialMap_swap_eval
    (I : TwoPathInterferometer) :
    elementarySymmetricPolynomialMap.eval I.swap.coordinates =
      elementarySymmetricPolynomialMap.eval I.coordinates := by
  funext i
  fin_cases i <;> simp [elementarySymmetricPolynomialMap_eval, add_comm, mul_comm]

/-- The ordered polynomial map has a genuine two-point fiber. -/
theorem elementarySymmetricPolynomialMap_hasGlobalMultipleSheet :
    elementarySymmetricPolynomialMap.HasGlobalMultipleSheet := by
  let I : TwoPathInterferometer := ⟨0, 1⟩
  refine ⟨I.coordinates, I.swap.coordinates, ?_, ?_⟩
  · exact I.coordinates_swap_ne (by norm_num [I])
  · exact elementarySymmetricPolynomialMap_swap_eval I |>.symm

/--
Away from the diagonal the Jacobian is nondegenerate even though the ordered
map still has a global multiple sheet.  This is not a Keller map: its
determinant is the nonconstant polynomial `X₀-X₁`.
-/
theorem elementarySymmetric_offDiagonal_nondegenerate_and_multipleSheet
    {I : TwoPathInterferometer} (h : I.arm₀ ≠ I.arm₁) :
    elementarySymmetricPolynomialMap.JacobianNondegenerateAt I.coordinates ∧
      elementarySymmetricPolynomialMap.HasGlobalMultipleSheet := by
  exact ⟨(elementarySymmetricPolynomialMap_nondegenerateAt_iff I).2 h,
    elementarySymmetricPolynomialMap_hasGlobalMultipleSheet⟩

/-- The elementary symmetric coordinates on the arm-swap quotient. -/
def elementarySymmetricQuotient : UnlabeledTwoPath → ℂ × ℂ :=
  Sym2.lift ⟨fun a b ↦ (a + b, a * b), by
    intro a b
    change (a + b, a * b) = (b + a, b * a)
    rw [add_comm, mul_comm]⟩

@[simp]
theorem elementarySymmetricQuotient_mk (a b : ℂ) :
    elementarySymmetricQuotient s(a, b) = (a + b, a * b) :=
  rfl

theorem elementarySymmetricQuotient_forgetOrdering
    (I : TwoPathInterferometer) :
    elementarySymmetricQuotient I.forgetOrdering =
      (I.arm₀ + I.arm₁, I.arm₀ * I.arm₁) :=
  rfl

/-- Elementary symmetric coordinates separate unordered complex pairs. -/
theorem elementarySymmetricQuotient_injective :
    Function.Injective elementarySymmetricQuotient := by
  intro x y
  refine Sym2.inductionOn₂ x y ?_
  intro a b c d h
  simp only [elementarySymmetricQuotient_mk, Prod.mk.injEq] at h
  rcases h with ⟨hsum, hprod⟩
  have hfactor : (c - a) * (c - b) = 0 := by
    calc
      (c - a) * (c - b) = c * c - c * (a + b) + a * b := by ring
      _ = c * c - c * (c + d) + c * d := by rw [hsum, hprod]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hfactor with hca | hcb
  · have hca' : c = a := sub_eq_zero.mp hca
    apply Sym2.eq_iff.mpr
    left
    refine ⟨hca'.symm, ?_⟩
    calc
      b = (a + b) - a := by ring
      _ = (c + d) - c := by rw [hsum, hca']
      _ = d := by ring
  · have hcb' : c = b := sub_eq_zero.mp hcb
    apply Sym2.eq_iff.mpr
    right
    refine ⟨?_, hcb'.symm⟩
    calc
      a = (a + b) - b := by ring
      _ = (c + d) - c := by rw [hsum, hcb']
      _ = d := by ring

/-- The unordered correlation pair `{C, conj C}` survives arm exchange. -/
def correlationOrbit : UnlabeledTwoPath → Sym2 ℂ :=
  Sym2.lift ⟨fun a b ↦ s(conj a * b, conj b * a), by
    intro a b
    exact Sym2.eq_swap⟩

@[simp]
theorem correlationOrbit_mk (a b : ℂ) :
    correlationOrbit s(a, b) = s(conj a * b, conj b * a) :=
  rfl

theorem correlationOrbit_forgetOrdering (I : TwoPathInterferometer) :
    correlationOrbit I.forgetOrdering =
      s(I.crossCorrelation, conj I.crossCorrelation) := by
  simp [correlationOrbit, TwoPathInterferometer.forgetOrdering,
    TwoPathInterferometer.crossCorrelation, mul_comm]

end


end ConeGauge
end LeanPlayground

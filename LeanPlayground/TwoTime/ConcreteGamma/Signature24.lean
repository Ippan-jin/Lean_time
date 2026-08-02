/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.Clifford.Volume
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Concrete complex gamma matrices in signature `(2, 4)`

This is the convention-dependent representation layer.  The abstract Clifford
algebra in `TwoTime.Clifford.Core` remains independent of the choices made
here.

We use an eight-dimensional complex spinor space, indexed as a tensor product
of three two-dimensional factors.  Starting from the Pauli matrices, the
Euclidean six-dimensional Jordan--Wigner representation is modified by a
factor of `i` in the first two directions.  Consequently the ordered metric
has signs

`(-1, -1, +1, +1, +1, +1)`.

The concrete chirality convention is

`Γ⋆ = i Γ⁰ Γ¹ Γ² Γ³ Γ⁴ Γ⁵`.
-/

namespace LeanPlayground
namespace TwoTime
namespace ConcreteGamma
namespace Signature24

noncomputable section

open Matrix
open scoped ComplexConjugate Kronecker

/-- A two-dimensional complex matrix. -/
abbrev Matrix2 :=
  Matrix (Fin 2) (Fin 2) ℂ

/-- The eight components of the concrete Dirac spinor. -/
abbrev SpinorIndex :=
  (Fin 2 × Fin 2) × Fin 2

/-- Endomorphisms of the concrete eight-dimensional spinor space. -/
abbrev SpinMatrix :=
  Matrix SpinorIndex SpinorIndex ℂ

/-- Threefold Kronecker product in the fixed left-associated convention. -/
def tensor3 (a b c : Matrix2) : SpinMatrix :=
  (a ⊗ₖ b) ⊗ₖ c

theorem tensor3_mul (a b c d e f : Matrix2) :
    tensor3 a b c * tensor3 d e f =
      tensor3 (a * d) (b * e) (c * f) := by
  simp only [tensor3, ← Matrix.mul_kronecker_mul]

@[simp]
theorem tensor3_smul_first (r : ℂ) (a b c : Matrix2) :
    tensor3 (r • a) b c = r • tensor3 a b c := by
  simp [tensor3, Matrix.smul_kronecker]

@[simp]
theorem tensor3_smul_second (r : ℂ) (a b c : Matrix2) :
    tensor3 a (r • b) c = r • tensor3 a b c := by
  simp [tensor3, Matrix.smul_kronecker, Matrix.kronecker_smul]

@[simp]
theorem tensor3_smul_third (r : ℂ) (a b c : Matrix2) :
    tensor3 a b (r • c) = r • tensor3 a b c := by
  simp [tensor3, Matrix.kronecker_smul]

@[simp]
theorem tensor3_neg_first (a b c : Matrix2) :
    tensor3 (-a) b c = -tensor3 a b c := by
  simpa only [neg_one_smul] using tensor3_smul_first (-1) a b c

@[simp]
theorem tensor3_neg_second (a b c : Matrix2) :
    tensor3 a (-b) c = -tensor3 a b c := by
  simpa only [neg_one_smul] using tensor3_smul_second (-1) a b c

@[simp]
theorem tensor3_neg_third (a b c : Matrix2) :
    tensor3 a b (-c) = -tensor3 a b c := by
  simpa only [neg_one_smul] using tensor3_smul_third (-1) a b c

@[simp]
theorem tensor3_one :
    tensor3 (1 : Matrix2) 1 1 = 1 := by
  simp [tensor3]

/-- The first Pauli matrix. -/
def pauliX : Matrix2 :=
  !![0, 1; 1, 0]

/-- The second Pauli matrix. -/
def pauliY : Matrix2 :=
  !![0, -Complex.I; Complex.I, 0]

/-- The third Pauli matrix. -/
def pauliZ : Matrix2 :=
  !![1, 0; 0, -1]

@[simp]
theorem pauliX_sq : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem pauliY_sq : pauliY * pauliY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliY, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

@[simp]
theorem pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem pauliX_mul_pauliY :
    pauliX * pauliY = Complex.I • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_mul_I]

@[simp]
theorem pauliY_mul_pauliX :
    pauliY * pauliX = -Complex.I • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_mul_I]

@[simp]
theorem pauliY_mul_pauliZ :
    pauliY * pauliZ = Complex.I • pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_mul_I]

@[simp]
theorem pauliZ_mul_pauliY :
    pauliZ * pauliY = -Complex.I • pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_mul_I]

@[simp]
theorem pauliZ_mul_pauliX :
    pauliZ * pauliX = Complex.I • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_mul_I]

@[simp]
theorem pauliX_mul_pauliZ :
    pauliX * pauliZ = -Complex.I • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_mul_I]

/-- First tensor factor of the six gamma matrices. -/
def firstFactor : Fin 6 → Matrix2 :=
  ![Complex.I • pauliX, Complex.I • pauliY, pauliZ, pauliZ, pauliZ, pauliZ]

/-- Second tensor factor of the six gamma matrices. -/
def secondFactor : Fin 6 → Matrix2 :=
  ![1, 1, pauliX, pauliY, pauliZ, pauliZ]

/-- Third tensor factor of the six gamma matrices. -/
def thirdFactor : Fin 6 → Matrix2 :=
  ![1, 1, 1, 1, pauliX, pauliY]

/-- The six concrete gamma matrices in the ambient coordinate order. -/
def gamma (i : Fin 6) : SpinMatrix :=
  tensor3 (firstFactor i) (secondFactor i) (thirdFactor i)

/-- First time-like gamma matrix. -/
abbrev gamma0 : SpinMatrix :=
  gamma 0

/-- Second time-like gamma matrix. -/
abbrev gamma1 : SpinMatrix :=
  gamma 1

/-- First space-like gamma matrix. -/
abbrev gamma2 : SpinMatrix :=
  gamma 2

/-- Second space-like gamma matrix. -/
abbrev gamma3 : SpinMatrix :=
  gamma 3

/-- Third space-like gamma matrix. -/
abbrev gamma4 : SpinMatrix :=
  gamma 4

/-- Fourth space-like gamma matrix. -/
abbrev gamma5 : SpinMatrix :=
  gamma 5

/-- Diagonal coordinate signs of the concrete `(2,4)` convention. -/
def coordinateSign : Fin 6 → ℝ :=
  ![-1, -1, 1, 1, 1, 1]

@[simp]
theorem coordinateSign_eq_signatureWeight (i : Fin 6) :
    coordinateSign i =
      Concrete.signatureWeight
        ((finSumFinEquiv : Concrete.ExtendedIndex 4 ≃ Fin 6).symm i) := by
  fin_cases i <;> rfl

/-- The concrete gamma matrices realize the signature `(2,4)` Clifford relations. -/
theorem gamma_anticommutator (i j : Fin 6) :
    gamma i * gamma j + gamma j * gamma i =
      if i = j then (2 * coordinateSign i) • (1 : SpinMatrix) else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp_rw [gamma] <;>
    simp_rw [tensor3_mul] <;>
    simp [firstFactor, secondFactor, thirdFactor, coordinateSign, smul_smul,
      Complex.I_mul_I, two_smul ℝ]

@[simp]
theorem gamma_sq (i : Fin 6) :
    gamma i * gamma i = coordinateSign i • (1 : SpinMatrix) := by
  have h := gamma_anticommutator i i
  simp only [if_pos] at h
  have h' := congrArg (fun m : SpinMatrix => (1 / 2 : ℝ) • m) h
  simp only [smul_add, smul_smul] at h'
  rw [← add_smul] at h'
  norm_num at h'
  ring_nf at h'
  simpa only [coordinateSign_eq_signatureWeight] using h'

/--
The convention-dependent concrete chirality matrix
`i Γ⁰ Γ¹ Γ² Γ³ Γ⁴ Γ⁵`.
-/
def chirality : SpinMatrix :=
  Complex.I •
    (gamma0 * gamma1 * gamma2 * gamma3 * gamma4 * gamma5)

/-- In this convention chirality is the negative triple `σ₃` tensor. -/
theorem chirality_eq :
    chirality = -tensor3 pauliZ pauliZ pauliZ := by
  simp only [chirality, gamma0, gamma1, gamma2, gamma3, gamma4, gamma5]
  simp_rw [gamma]
  simp_rw [tensor3_mul]
  simp [firstFactor, secondFactor, thirdFactor, smul_smul, Complex.I_mul_I]

/-- Concrete chirality is an involution. -/
theorem concrete_chirality_sq :
    chirality * chirality = 1 := by
  rw [chirality_eq]
  simp only [neg_mul_neg, tensor3_mul, pauliZ_sq, tensor3_one]

/-- Concrete chirality anticommutes with every degree-one gamma matrix. -/
theorem chirality_anticommutes_gamma (i : Fin 6) :
    chirality * gamma i + gamma i * chirality = 0 := by
  fin_cases i <;>
    rw [chirality_eq] <;>
    simp_rw [gamma] <;>
    simp only [neg_mul, mul_neg] <;>
    simp_rw [tensor3_mul] <;>
    simp [firstFactor, secondFactor, thirdFactor, smul_smul]

/-- Gamma contraction with a real ambient vector. -/
def gammaSlash :
    TwoTime.Signature24.Vector →ₗ[ℝ] SpinMatrix where
  toFun x := ∑ i, TwoTime.Signature24.coordinates x i • gamma i
  map_add' x y := by
    simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [LinearMapClass.map_smul, Pi.smul_apply, RingHom.id_apply, smul_smul,
      Finset.smul_sum, smul_eq_mul]

@[simp]
theorem gammaSlash_basisVector (i : Fin 6) :
    gammaSlash (TwoTime.Signature24.basisVector i) = gamma i := by
  classical
  simp [gammaSlash, TwoTime.Signature24.coordinates_basisVector, Pi.single_apply]

/-- Concrete chirality anticommutes with every real gamma contraction. -/
theorem chirality_anticommutes_gammaSlash (x : TwoTime.Signature24.Vector) :
    chirality * gammaSlash x + gammaSlash x * chirality = 0 := by
  change
    chirality * (∑ i, TwoTime.Signature24.coordinates x i • gamma i) +
        (∑ i, TwoTime.Signature24.coordinates x i • gamma i) * chirality =
      0
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_add_distrib, ← smul_add, chirality_anticommutes_gamma, smul_zero,
    Finset.sum_const_zero]

theorem metric_apply_coordinates (x y : TwoTime.Signature24.Vector) :
    (Concrete.metric 4).form x y =
      ∑ i : Fin 6,
        coordinateSign i *
          TwoTime.Signature24.coordinates x i *
          TwoTime.Signature24.coordinates y i := by
  rw [show (Concrete.metric 4).form = Concrete.extendedForm 4 by rfl,
    Concrete.extendedForm_apply]
  rw [← (finSumFinEquiv : Concrete.ExtendedIndex 4 ≃ Fin 6).symm.sum_comp]
  apply Fintype.sum_congr
  intro i
  rw [coordinateSign_eq_signatureWeight]
  rfl

private theorem gammaSlash_mul_expand (x : TwoTime.Signature24.Vector) :
    gammaSlash x * gammaSlash x =
      ∑ i, ∑ j,
        (TwoTime.Signature24.coordinates x i *
            TwoTime.Signature24.coordinates x j) •
          (gamma j * gamma i) := by
  change
    (∑ i, TwoTime.Signature24.coordinates x i • gamma i) *
        (∑ j, TwoTime.Signature24.coordinates x j • gamma j) =
      _
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, smul_smul]

/-- The concrete slash matrix squares to the ambient quadratic form. -/
theorem gammaSlash_sq (x : TwoTime.Signature24.Vector) :
    gammaSlash x * gammaSlash x =
      (Concrete.metric 4).form x x • (1 : SpinMatrix) := by
  classical
  rw [gammaSlash_mul_expand]
  let c : Fin 6 → ℝ := fun i => TwoTime.Signature24.coordinates x i
  change (∑ i, ∑ j, (c i * c j) • (gamma j * gamma i)) = _
  have hswap :
      (∑ i, ∑ j, (c i * c j) • (gamma i * gamma j)) =
        ∑ i, ∑ j, (c i * c j) • (gamma j * gamma i) := by
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have hsym :
      (∑ i, ∑ j, (c i * c j) • (gamma j * gamma i)) +
          (∑ i, ∑ j, (c i * c j) • (gamma j * gamma i)) =
        ∑ i, ∑ j,
          (c i * c j) •
            (gamma j * gamma i + gamma i * gamma j) := by
    calc
      _ = (∑ i, ∑ j, (c i * c j) • (gamma j * gamma i)) +
          (∑ i, ∑ j, (c i * c j) • (gamma i * gamma j)) := by
            rw [hswap]
      _ = _ := by
        symm
        simp only [smul_add, Finset.sum_add_distrib]
  have hanti :
      (∑ i, ∑ j,
          (c i * c j) •
            (gamma j * gamma i + gamma i * gamma j)) =
        ∑ i, (c i * c i * (2 * coordinateSign i)) •
          (1 : SpinMatrix) := by
    simp_rw [gamma_anticommutator]
    simp [smul_smul]
  have hhalf := congrArg (fun m : SpinMatrix => (1 / 2 : ℝ) • m)
    (hsym.trans hanti)
  simp only [smul_add] at hhalf
  rw [← add_smul] at hhalf
  norm_num at hhalf
  simp only [Finset.smul_sum, smul_smul] at hhalf
  ring_nf at hhalf
  rw [metric_apply_coordinates, Finset.sum_smul]
  simpa [c, pow_two, mul_assoc, mul_left_comm, mul_comm] using hhalf

/-- The real universal Clifford algebra represented on eight complex spinors. -/
def cliffordRepresentation :
    TwoTimeClifford (Concrete.metric 4) →ₐ[ℝ] SpinMatrix :=
  CliffordAlgebra.lift (Concrete.metric 4).quadraticForm
    ⟨gammaSlash, fun x => by
      rw [gammaSlash_sq]
      rw [Algebra.smul_def]
      simp [TwoTimeMetric.quadraticForm_apply]⟩

/--
The concrete representation sends the abstract universal slash generator to
the explicit gamma contraction.
-/
theorem concrete_realizes_abstract_clifford
    (x : TwoTime.Signature24.Vector) :
    cliffordRepresentation (slash (Concrete.metric 4) x) = gammaSlash x := by
  exact CliffordAlgebra.lift_ι_apply _ _ x

/--
Complex-linear extension of `cliffordRepresentation` to the scalar extension
`ℂ ⊗[ℝ] Cl(2,4)`.
-/
def complexCliffordRepresentation :
    ComplexifiedTwoTimeClifford (Concrete.metric 4) →ₐ[ℂ] SpinMatrix :=
  cliffordRepresentation.liftEquiv ℝ ℂ
    (TwoTimeClifford (Concrete.metric 4)) SpinMatrix

@[simp]
theorem complexCliffordRepresentation_complexifyClifford
    (a : TwoTimeClifford (Concrete.metric 4)) :
    complexCliffordRepresentation
        (complexifyClifford (Concrete.metric 4) a) =
      cliffordRepresentation a := by
  simp [complexCliffordRepresentation, complexifyClifford,
    Algebra.TensorProduct.includeRight_apply]

/-- The complex representation sends the abstract complex slash to `gammaSlash`. -/
@[simp]
theorem complexCliffordRepresentation_complexSlash
    (x : TwoTime.Signature24.Vector) :
    complexCliffordRepresentation
        (complexSlash (Concrete.metric 4) x) =
      gammaSlash x := by
  simp [complexSlash, concrete_realizes_abstract_clifford]

/--
The convention-dependent concrete chirality matrix is exactly the image of
the representation-independent abstract chirality element.
-/
theorem complexCliffordRepresentation_chirality :
    complexCliffordRepresentation TwoTime.Signature24.chirality =
      chirality := by
  simp [TwoTime.Signature24.chirality,
    TwoTime.Signature24.complexCliffordVolume,
    TwoTime.Signature24.realCliffordVolume,
    orderedSixCliffordProduct,
    concrete_realizes_abstract_clifford,
    TwoTime.Signature24.standardFrame,
    chirality]

end

end Signature24
end ConcreteGamma
end TwoTime
end LeanPlayground

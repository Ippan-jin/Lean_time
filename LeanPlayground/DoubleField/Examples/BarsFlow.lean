/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DoubleField.GaugeFlow
import LeanPlayground.TwoTime.Hamiltonian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Bars Hamiltonian generators as certified gauge flows

The three flat `Sp(2, ℝ)` Hamiltonian vector fields provide concrete tests
for the flow abstraction.  The two shear generators are self-parallel and
have affine flows.  The mixed generator has an exponential scaling flow and
is not self-parallel, showing why the affine theorem needs its hypothesis.
-/

namespace LeanPlayground
namespace DoubleField
namespace BarsFlow

open ConformalSigma TwoTime

universe u

noncomputable section

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
@[simp]
theorem phasePoint_position_mk (x p : V) :
    PhasePoint.position ![x, p] = x :=
  rfl

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
@[simp]
theorem phasePoint_momentum_mk (x p : V) :
    PhasePoint.momentum ![x, p] = p :=
  rfl

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
@[simp]
theorem vecHead_eq_position (z : PhasePoint V) :
    Matrix.vecHead z = z.position :=
  rfl

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
@[simp]
theorem vecHead_vecTail_eq_momentum (z : PhasePoint V) :
    Matrix.vecHead (Matrix.vecTail z) = z.momentum :=
  rfl

/-- The `Q₁₁` Hamiltonian vector field as a linear map. -/
def q11LinearMap : PhasePoint V →ₗ[ℝ] PhasePoint V where
  toFun z := ![0, -z.position]
  map_add' := by
    intro z w
    funext i
    fin_cases i
    · simp [PhasePoint.position]
    · simp [PhasePoint.position]
      abel
  map_smul' := by
    intro c z
    funext i
    fin_cases i <;> simp [PhasePoint.position]

/-- The `Q₂₂` Hamiltonian vector field as a linear map. -/
def q22LinearMap : PhasePoint V →ₗ[ℝ] PhasePoint V where
  toFun z := ![z.momentum, 0]
  map_add' := by
    intro z w
    funext i
    fin_cases i <;> simp [PhasePoint.momentum]
  map_smul' := by
    intro c z
    funext i
    fin_cases i <;> simp [PhasePoint.momentum]

/-- The `Q₁₂` Hamiltonian vector field as a linear map. -/
def q12LinearMap : PhasePoint V →ₗ[ℝ] PhasePoint V where
  toFun z := ![(1 / 2 : ℝ) • z.position, -(1 / 2 : ℝ) • z.momentum]
  map_add' := by
    intro z w
    funext i
    fin_cases i <;> simp [PhasePoint.position, PhasePoint.momentum, smul_add]
  map_smul' := by
    intro c z
    funext i
    fin_cases i
    · change (1 / 2 : ℝ) • (c • z.position) =
        c • ((1 / 2 : ℝ) • z.position)
      module
    · change (-(1 / 2 : ℝ)) • (c • z.momentum) =
        c • ((-(1 / 2 : ℝ)) • z.momentum)
      module

/-- Upgrade a finite-dimensional linear map to a certified vector field. -/
def linearVectorField (A : PhasePoint V →ₗ[ℝ] PhasePoint V) :
    VectorField (PhasePoint V) where
  toFun := A
  derivative := fun _ ↦ A.toContinuousLinearMap
  hasFDerivAt := fun _ ↦ A.toContinuousLinearMap.hasFDerivAt

def q11VectorField : VectorField (PhasePoint V) :=
  linearVectorField q11LinearMap

def q22VectorField : VectorField (PhasePoint V) :=
  linearVectorField q22LinearMap

def q12VectorField : VectorField (PhasePoint V) :=
  linearVectorField q12LinearMap

@[simp]
theorem q11VectorField_apply (z : PhasePoint V) :
    q11VectorField (V := V) z = ![0, -z.position] :=
  rfl

@[simp]
theorem q22VectorField_apply (z : PhasePoint V) :
    q22VectorField (V := V) z = ![z.momentum, 0] :=
  rfl

@[simp]
theorem q12VectorField_apply (z : PhasePoint V) :
    q12VectorField (V := V) z =
      ![(1 / 2 : ℝ) • z.position, -(1 / 2 : ℝ) • z.momentum] :=
  rfl

/-- Agreement with the existing Bars Hamiltonian-vector-field API. -/
theorem q11_eq_bars (eta : TwoTimeMetric V) (z : PhasePoint V) :
    q11VectorField (V := V) z =
      QuadraticCharge.hamiltonianVectorField eta .q11 z :=
  rfl

theorem q22_eq_bars (eta : TwoTimeMetric V) (z : PhasePoint V) :
    q22VectorField (V := V) z =
      QuadraticCharge.hamiltonianVectorField eta .q22 z :=
  rfl

theorem q12_eq_bars (eta : TwoTimeMetric V) (z : PhasePoint V) :
    q12VectorField (V := V) z =
      QuadraticCharge.hamiltonianVectorField eta .q12 z :=
  rfl

theorem q11_isSelfParallel : IsSelfParallel (q11VectorField (V := V)) := by
  intro z
  funext i
  fin_cases i <;> simp [q11VectorField, linearVectorField, q11LinearMap]

theorem q22_isSelfParallel : IsSelfParallel (q22VectorField (V := V)) := by
  intro z
  funext i
  fin_cases i <;> simp [q22VectorField, linearVectorField, q22LinearMap]

theorem q11_affine_constant (t : ℝ) (z : PhasePoint V) :
    q11VectorField (V := V)
        (z + t • q11VectorField (V := V) z) =
      q11VectorField (V := V) z := by
  funext i
  fin_cases i <;> simp [q11VectorField, linearVectorField, q11LinearMap]

theorem q22_affine_constant (t : ℝ) (z : PhasePoint V) :
    q22VectorField (V := V)
        (z + t • q22VectorField (V := V) z) =
      q22VectorField (V := V) z := by
  funext i
  fin_cases i <;> simp [q22VectorField, linearVectorField, q22LinearMap]

/-- The affine `Q₁₁` shear flow. -/
def q11Flow : GeneratedGaugeFlow (q11VectorField (V := V)) where
  toFlow :=
    { toFun := fun t z ↦ z + t • q11VectorField (V := V) z
      cont' := by fun_prop
      map_add' := by
        intro t s z
        rw [q11_affine_constant]
        module
      map_zero' := by simp }
  generated := by
    intro t z
    have hline : HasDerivAt
        (fun s : ℝ ↦ z + s • q11VectorField (V := V) z)
        (q11VectorField (V := V) z) t :=
      by simpa only [one_smul] using
        ((hasDerivAt_id' t).smul_const
          (q11VectorField (V := V) z)).const_add z
    exact hline.congr_deriv (q11_affine_constant t z).symm

/-- The affine `Q₂₂` shear flow. -/
def q22Flow : GeneratedGaugeFlow (q22VectorField (V := V)) where
  toFlow :=
    { toFun := fun t z ↦ z + t • q22VectorField (V := V) z
      cont' := by fun_prop
      map_add' := by
        intro t s z
        rw [q22_affine_constant]
        module
      map_zero' := by simp }
  generated := by
    intro t z
    have hline : HasDerivAt
        (fun s : ℝ ↦ z + s • q22VectorField (V := V) z)
        (q22VectorField (V := V) z) t :=
      by simpa only [one_smul] using
        ((hasDerivAt_id' t).smul_const
          (q22VectorField (V := V) z)).const_add z
    exact hline.congr_deriv (q22_affine_constant t z).symm

@[simp]
theorem q11Flow_affine (t : ℝ) (z : PhasePoint V) :
    q11Flow (V := V) t z = z + t • q11VectorField (V := V) z :=
  rfl

@[simp]
theorem q22Flow_affine (t : ℝ) (z : PhasePoint V) :
    q22Flow (V := V) t z = z + t • q22VectorField (V := V) z :=
  rfl

/-- The mixed Bars generator integrates to inverse position/momentum scalings. -/
def q12Flow : GeneratedGaugeFlow (q12VectorField (V := V)) where
  toFlow :=
    { toFun := fun t z ↦
        ![Real.exp (t / 2) • z 0,
          Real.exp (-t / 2) • z 1]
      cont' := by
        apply continuous_pi
        intro i
        fin_cases i <;> fun_prop
      map_add' := by
        intro t s z
        funext i
        fin_cases i
        · change Real.exp ((t + s) / 2) • z 0 =
            Real.exp (t / 2) • (Real.exp (s / 2) • z 0)
          rw [show (t + s) / 2 = t / 2 + s / 2 by ring,
            Real.exp_add, smul_smul]
        · change Real.exp (-(t + s) / 2) • z 1 =
            Real.exp (-t / 2) • (Real.exp (-s / 2) • z 1)
          rw [show -(t + s) / 2 = -t / 2 + -s / 2 by ring,
            Real.exp_add, smul_smul]
      map_zero' := by
        intro z
        funext i
        fin_cases i <;> simp }
  generated := by
    intro t z
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have hExp : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 2))
          (Real.exp (t / 2) * (1 / 2)) t := by
        simpa using (Real.hasDerivAt_exp (t / 2)).comp t
          ((hasDerivAt_id' t).div_const 2)
      change HasDerivAt (fun s : ℝ ↦ Real.exp (s / 2) • z 0)
        ((1 / 2 : ℝ) • (Real.exp (t / 2) • z 0)) t
      simpa only [smul_smul, mul_comm] using hExp.smul_const (z 0)
    · have hExp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2))
          (Real.exp (-t / 2) * (-1 / 2)) t := by
        simpa using (Real.hasDerivAt_exp (-t / 2)).comp t
          ((hasDerivAt_id' t).neg.div_const 2)
      change HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2) • z 1)
        (-(1 / 2 : ℝ) • (Real.exp (-t / 2) • z 1)) t
      simpa only [smul_smul, mul_comm, neg_div] using hExp.smul_const (z 1)

/-- The mixed scaling generator is not self-parallel, already for `V = ℝ`. -/
theorem q12_not_isSelfParallel_real :
    ¬ IsSelfParallel (q12VectorField (V := ℝ)) := by
  intro h
  have hz := congrArg PhasePoint.position (h ![(1 : ℝ), 0])
  norm_num [q12VectorField, linearVectorField, q12LinearMap,
    PhasePoint.position] at hz

end

end BarsFlow
end DoubleField
end LeanPlayground

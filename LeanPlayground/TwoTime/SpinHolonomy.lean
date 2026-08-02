/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.CPSpinBridge
import Mathlib.Algebra.Star.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Symplectic-spin tensor holonomy

The symplectic interference phase is a one-dimensional complex transport,
whereas the spin transport acts on a model-dependent spinor space.  Their
combined transport is therefore implemented literally as

`U_total = U_symplectic ⊗ U_spin`

on `ℂ ⊗[ℂ] Spinor`.  The canonical equivalence
`ℂ ⊗[ℂ] Spinor ≃ₗ[ℂ] Spinor` identifies this tensor product with scalar
multiplication of the spin transport.

The CP map on the total sector is the tensor product of complex conjugation
with the Pin-plus-charge-conjugation map supplied by `SpinorCPStructure`.
Under the explicit spin-transport reversal law, it intertwines the total
transport of a path with that of the reversed path.
-/

namespace LeanPlayground
namespace TwoTime

noncomputable section

open scoped ComplexConjugate TensorProduct

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℝ V]
variable {η : TwoTimeMetric V}
variable {Spinor : Type v} [AddCommGroup Spinor] [Module ℂ Spinor]
variable {n₀ n₁ : ℕ}

/-- The canonical inclusion of the even Spin subgroup into the Pin group. -/
def spinToPin (η : TwoTimeMetric V) : TwoTimeSpin η →* TwoTimePin η where
  toFun s := ⟨s, spinGroup.mem_pin s.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The tensor product of the one-dimensional phase sector and the spin sector. -/
abbrev TotalSpinor (Spinor : Type v) [AddCommGroup Spinor] [Module ℂ Spinor] :=
  ℂ ⊗[ℂ] Spinor

/-- The oriented symplectic holonomy attached to a two-path interference. -/
def orientedSymplecticHolonomy
    (η : TwoTimeMetric V) (hbar : ℝ)
    (interference : OrientedGaugeInterference η n₀ n₁) : ℂ :=
  Complex.exp
    (Complex.I * ((interference.relativePhase / hbar : ℝ) : ℂ))

theorem orientedSymplecticHolonomy_eq_quantumHolonomy
    (η : TwoTimeMetric V) (hbar : ℝ)
    (interference : OrientedGaugeInterference η n₀ n₁) :
    orientedSymplecticHolonomy η hbar interference =
      interference.toDiscreteInterference.quantumHolonomy η hbar :=
  rfl

/-- Reversing both paths complex-conjugates the symplectic holonomy. -/
@[simp]
theorem orientedSymplecticHolonomy_reverse
    (η : TwoTimeMetric V) (hbar : ℝ)
    (interference : OrientedGaugeInterference η n₀ n₁) :
    orientedSymplecticHolonomy η hbar interference.reverse =
      star (orientedSymplecticHolonomy η hbar interference) := by
  rw [orientedSymplecticHolonomy, orientedSymplecticHolonomy,
    OrientedGaugeInterference.relativePhase_reverse]
  change
    Complex.exp
        (Complex.I *
          ((-interference.relativePhase / hbar : ℝ) : ℂ)) =
      conj
        (Complex.exp
          (Complex.I *
            ((interference.relativePhase / hbar : ℝ) : ℂ)))
  rw [← Complex.exp_conj]
  congr 1
  simp
  ring

/-- The phase holonomy as a complex-linear endomorphism of `ℂ`. -/
def symplecticTransport
    (η : TwoTimeMetric V) (hbar : ℝ)
    (interference : OrientedGaugeInterference η n₀ n₁) :
    Module.End ℂ ℂ :=
  LinearMap.lsmul ℂ ℂ (orientedSymplecticHolonomy η hbar interference)

@[simp]
theorem symplecticTransport_apply
    (η : TwoTimeMetric V) (hbar : ℝ)
    (interference : OrientedGaugeInterference η n₀ n₁) (z : ℂ) :
    symplecticTransport η hbar interference z =
      orientedSymplecticHolonomy η hbar interference * z :=
  rfl

/--
A spin transport compatible with the Pin-plus-charge CP realization.

The positivity of `hbar` is retained as physical model data.  The
`spinTransport_reverse` field is an operator-intertwining statement and is
strictly stronger than merely naming path reversal as CP.
-/
structure SpinHolonomyModel
    (cpStructure : SpinorCPStructure η Spinor) (n₀ n₁ : ℕ) where
  hbar : ℝ
  hbar_pos : 0 < hbar
  spinLift :
    OrientedGaugeInterference η n₀ n₁ → TwoTimeSpin η
  spinTransport_reverse :
    ∀ interference ψ,
      cpStructure.cp
          (cpStructure.pinRepresentation
            (spinToPin η (spinLift interference)) ψ) =
        cpStructure.pinRepresentation
          (spinToPin η (spinLift interference.reverse))
          (cpStructure.cp ψ)

namespace SpinHolonomyModel

variable
  (cpStructure : SpinorCPStructure η Spinor)
  (model : SpinHolonomyModel cpStructure n₀ n₁)

/-- Spin transport obtained from the selected Spin-group lift of the path. -/
def spinTransport
    (interference : OrientedGaugeInterference η n₀ n₁) :
    Module.End ℂ Spinor :=
  cpStructure.pinRepresentation
    (spinToPin η (model.spinLift interference))

/-- The Spin transport is a complex-linear equivalence. -/
def spinTransportEquiv
    (interference : OrientedGaugeInterference η n₀ n₁) :
    Spinor ≃ₗ[ℂ] Spinor where
  toFun := model.spinTransport cpStructure interference
  invFun :=
    cpStructure.pinRepresentation
      (spinToPin η ((model.spinLift interference)⁻¹))
  left_inv ψ := by
    change
      cpStructure.pinRepresentation
          (spinToPin η ((model.spinLift interference)⁻¹))
          (cpStructure.pinRepresentation
            (spinToPin η (model.spinLift interference)) ψ) =
        ψ
    rw [← Module.End.mul_apply, ← map_mul]
    simp
  right_inv ψ := by
    change
      cpStructure.pinRepresentation
          (spinToPin η (model.spinLift interference))
          (cpStructure.pinRepresentation
            (spinToPin η ((model.spinLift interference)⁻¹)) ψ) =
        ψ
    rw [← Module.End.mul_apply, ← map_mul]
    simp
  map_add' := (model.spinTransport cpStructure interference).map_add
  map_smul' := (model.spinTransport cpStructure interference).map_smul

/-- Literal tensor-product realization of `U_symplectic ⊗ U_spin`. -/
def totalTransition
    (interference : OrientedGaugeInterference η n₀ n₁) :
    Module.End ℂ (TotalSpinor Spinor) :=
  TensorProduct.map
    (symplecticTransport η model.hbar interference)
    (model.spinTransport cpStructure interference)

@[simp]
theorem totalTransition_tmul
    (interference : OrientedGaugeInterference η n₀ n₁)
    (z : ℂ) (ψ : Spinor) :
    totalTransition cpStructure model interference (z ⊗ₜ[ℂ] ψ) =
      (orientedSymplecticHolonomy η model.hbar interference * z) ⊗ₜ[ℂ]
        model.spinTransport cpStructure interference ψ :=
  rfl

/--
Under `TensorProduct.lid`, the tensor transport becomes symplectic scalar
multiplication of the spin transport.
-/
theorem lid_totalTransition
    (interference : OrientedGaugeInterference η n₀ n₁)
    (Ψ : TotalSpinor Spinor) :
    TensorProduct.lid ℂ Spinor
        (totalTransition cpStructure model interference Ψ) =
      orientedSymplecticHolonomy η model.hbar interference •
        model.spinTransport cpStructure interference
          (TensorProduct.lid ℂ Spinor Ψ) := by
  refine TensorProduct.induction_on Ψ ?_ ?_ ?_
  · simp [totalTransition]
  · intro z ψ
    simp [totalTransition, symplecticTransport, mul_smul]
  · intro x y hx hy
    simp only [map_add, hx, hy, smul_add]

/-- CP on the full tensor sector: complex conjugation tensor spinorial CP. -/
def totalCP : TotalSpinor Spinor →ₗ⋆[ℂ] TotalSpinor Spinor :=
  TensorProduct.map
    (starLinearEquiv ℂ (A := ℂ)).toLinearMap
    cpStructure.cp

@[simp]
theorem totalCP_tmul (z : ℂ) (ψ : Spinor) :
    totalCP cpStructure (z ⊗ₜ[ℂ] ψ) =
      star z ⊗ₜ[ℂ] cpStructure.cp ψ :=
  rfl

/-- The tensor-product CP map is involutive. -/
theorem totalCP_involutive (Ψ : TotalSpinor Spinor) :
    totalCP cpStructure (totalCP cpStructure Ψ) = Ψ := by
  refine TensorProduct.induction_on Ψ ?_ ?_ ?_
  · simp [totalCP]
  · intro z ψ
    simp [totalCP, cpStructure.cp_involutive]
  · intro x y hx hy
    simp only [map_add, hx, hy]

/--
The canonical identification `ℂ ⊗[ℂ] Spinor ≃ Spinor` intertwines total CP
with the spinorial CP map.  Thus the tensor construction introduces no
second, unrelated notion of CP on the reduced spinor sector.
-/
theorem lid_totalCP (Ψ : TotalSpinor Spinor) :
    TensorProduct.lid ℂ Spinor (totalCP cpStructure Ψ) =
      cpStructure.cp (TensorProduct.lid ℂ Spinor Ψ) := by
  refine TensorProduct.induction_on Ψ ?_ ?_ ?_
  · simp [totalCP]
  · intro z ψ
    simp [totalCP]
  · intro x y hx hy
    simp only [map_add, hx, hy]

/--
CP intertwines the total transport with the transport of the reversed
interference.
-/
theorem totalTransition_cp
    (interference : OrientedGaugeInterference η n₀ n₁)
    (Ψ : TotalSpinor Spinor) :
    totalCP cpStructure
        (totalTransition cpStructure model interference Ψ) =
      totalTransition cpStructure model interference.reverse
        (totalCP cpStructure Ψ) := by
  refine TensorProduct.induction_on Ψ ?_ ?_ ?_
  · simp [totalTransition, totalCP]
  · intro z ψ
    simp only [totalTransition_tmul, totalCP_tmul]
    have hspin :
        cpStructure.cp
            (model.spinTransport cpStructure interference ψ) =
          model.spinTransport cpStructure interference.reverse
            (cpStructure.cp ψ) := by
      simpa [spinTransport] using
        model.spinTransport_reverse interference ψ
    rw [hspin, orientedSymplecticHolonomy_reverse]
    simp
  · intro x y hx hy
    simp only [map_add, hx, hy]

end SpinHolonomyModel

end

end TwoTime
end LeanPlayground

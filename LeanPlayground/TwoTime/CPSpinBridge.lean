/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.Clifford.Core
import LeanPlayground.TwoTime.TransitionSpectrumBridge
import Mathlib.Algebra.Module.LinearMap.Star
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup

/-!
# Pin and charge-conjugation realization of oriented-pair reversal

Parity is not represented by an element of the even Spin subgroup.  This
module therefore records, as model data, an *odd Pin lift* intended to cover
the orientation-reversing orthogonal transformation, a representation of
mathlib's `pinGroup` on a complex spinor space, and a conjugate-linear
charge-conjugation map.

The abstract CP map is required to factor as

`chargeConjugation ∘ pinRepresentation(parity)`.

Consequently, reversal of an `OrientedGaugePair` is not merely renamed "CP":
the transition representative at the reversed pair must equal the action of
that factored CP map.  The final passage from a spinor transition
representative to its two-value reduced spectrum remains model data.  Its
compatibility with CP is stated separately and is exactly the input needed to
construct a `TransitionSpectrumBridge`.

No twisted-adjoint action, concrete gamma-matrix representation, or
determinant calculation for the Pin action is chosen here.  The odd Clifford
grading is the representation-free Pin/Spin distinction; a concrete
`O(2,4)` realization must additionally prove that the recorded odd lift
covers its chosen determinant-minus-one transformation.  Likewise,
`transition_cp` and `spectrum_cp` below are explicit model contracts, not
consequences of odd grading alone.
-/

namespace LeanPlayground
namespace TwoTime

noncomputable section

open QuantumValidation

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- The Pin group of the universal real Clifford algebra of `η`. -/
abbrev TwoTimePin (η : TwoTimeMetric V) :=
  pinGroup η.quadraticForm

/-- The even Spin subgroup of the universal real Clifford algebra of `η`. -/
abbrev TwoTimeSpin (η : TwoTimeMetric V) :=
  spinGroup η.quadraticForm

/--
A candidate Pin lift for an orientation reversal, required to lie in the odd
Clifford component.  Membership in `evenOdd 1`, rather than mere
non-membership in the even part, is the algebraic datum distinguishing it
from every element of the Spin subgroup.  Its geometric action on the
ambient vector space remains additional model data.
-/
structure PinOrientationReversal (η : TwoTimeMetric V) where
  element : TwoTimePin η
  odd :
    (element : TwoTimeClifford η) ∈
      CliffordAlgebra.evenOdd η.quadraticForm 1

namespace PinOrientationReversal

variable {η : TwoTimeMetric V}

/-- The Clifford value of a Pin element is nonzero. -/
theorem element_ne_zero (parity : PinOrientationReversal η) :
    (parity.element : TwoTimeClifford η) ≠ 0 := by
  intro hzero
  have hunit :=
    pinGroup.star_mul_self_of_mem parity.element.property
  rw [hzero] at hunit
  simp at hunit

/-- A nonzero odd Pin lift does not lie in the even Clifford subalgebra. -/
theorem not_mem_even (parity : PinOrientationReversal η) :
    (parity.element : TwoTimeClifford η) ∉
      CliffordAlgebra.even η.quadraticForm := by
  intro heven
  change
    (parity.element : TwoTimeClifford η) ∈
      CliffordAlgebra.evenOdd η.quadraticForm 0 at heven
  have hbot :
      (parity.element : TwoTimeClifford η) ∈
        (⊥ : Submodule ℝ (TwoTimeClifford η)) :=
    (CliffordAlgebra.evenOdd_isCompl η.quadraticForm).disjoint.le_bot
      ⟨heven, parity.odd⟩
  exact parity.element_ne_zero (by simpa using hbot)

/-- The grading involution acts by minus one on the chosen parity lift. -/
theorem involute_eq_neg (parity : PinOrientationReversal η) :
    CliffordAlgebra.involute (parity.element : TwoTimeClifford η) =
      -(parity.element : TwoTimeClifford η) :=
  CliffordAlgebra.involute_eq_of_mem_odd parity.odd

/-- An orientation-reversing Pin lift cannot belong to the even Spin subgroup. -/
theorem not_mem_spin (parity : PinOrientationReversal η) :
    (parity.element : TwoTimeClifford η) ∉ TwoTimeSpin η := by
  intro hspin
  exact parity.not_mem_even (spinGroup.mem_even hspin)

end PinOrientationReversal

/--
Whether charge conjugation preserves or reverses the chosen chirality
operator.  The answer is representation- and convention-dependent, so it is
kept explicit instead of being hard-coded.
-/
inductive ChargeChiralityBehavior where
  | preserves
  | reverses
  deriving DecidableEq

namespace ChargeChiralityBehavior

/-- Scalar by which charge conjugation intertwines chirality. -/
def sign : ChargeChiralityBehavior → ℂ
  | preserves => 1
  | reverses => -1

@[simp]
theorem sign_preserves : sign preserves = 1 :=
  rfl

@[simp]
theorem sign_reverses : sign reverses = -1 :=
  rfl

@[simp]
theorem sign_sq (behavior : ChargeChiralityBehavior) :
    behavior.sign * behavior.sign = 1 := by
  cases behavior <;> simp

end ChargeChiralityBehavior

/--
Abstract spinorial realization of CP and of the reduced transition spectrum.

The Pin action is a genuine monoid representation, not an isolated map named
"parity".  Its distinguished odd element anticommutes with chirality.
Charge conjugation is separately conjugate-linear.  The stored `cp` map is
required to be their factorized composite and to square to the identity.

The two final fields distinguish geometric realization from spectral
reduction:

* `transition_cp` realizes oriented-pair reversal on transition data;
* `spectrum_cp` says how the model-dependent reduction behaves under CP.
-/
structure SpinorCPStructure
    (η : TwoTimeMetric V)
    (Spinor : Type v) [AddCommGroup Spinor] [Module ℂ Spinor] where
  parity : PinOrientationReversal η
  pinRepresentation : TwoTimePin η →* Module.End ℂ Spinor
  chargeConjugation : Spinor →ₗ⋆[ℂ] Spinor
  charge_involutive :
    ∀ ψ, chargeConjugation (chargeConjugation ψ) = ψ
  chirality : Module.End ℂ Spinor
  chirality_involutive :
    ∀ ψ, chirality (chirality ψ) = ψ
  parity_chirality :
    ∀ ψ,
      pinRepresentation parity.element (chirality ψ) =
        -chirality (pinRepresentation parity.element ψ)
  chargeChiralityBehavior : ChargeChiralityBehavior
  charge_chirality :
    ∀ ψ,
      chargeConjugation (chirality ψ) =
        chargeChiralityBehavior.sign • chirality (chargeConjugation ψ)
  cp : Spinor →ₗ⋆[ℂ] Spinor
  cp_factorization :
    ∀ ψ,
      cp ψ =
        chargeConjugation (pinRepresentation parity.element ψ)
  cp_involutive :
    ∀ ψ, cp (cp ψ) = ψ
  transition : OrientedGaugePair η → Spinor
  transition_cp :
    ∀ pair, transition pair.reverse = cp (transition pair)
  spectrum : Spinor → ReducedSpectrum2
  spectrum_cp :
    ∀ ψ, (spectrum (cp ψ)).ConjugateUpToSwap (spectrum ψ)

namespace SpinorCPStructure

variable {η : TwoTimeMetric V}
variable {Spinor : Type v} [AddCommGroup Spinor] [Module ℂ Spinor]

/-- Linear action of the distinguished odd Pin lift. -/
def parityAction (model : SpinorCPStructure η Spinor) :
    Module.End ℂ Spinor :=
  model.pinRepresentation model.parity.element

@[simp]
theorem parityAction_apply
    (model : SpinorCPStructure η Spinor) (ψ : Spinor) :
    model.parityAction ψ =
      model.pinRepresentation model.parity.element ψ :=
  rfl

/-- The distinguished parity action reverses the chosen chirality. -/
theorem parityAction_chirality
    (model : SpinorCPStructure η Spinor) (ψ : Spinor) :
    model.parityAction (model.chirality ψ) =
      -model.chirality (model.parityAction ψ) :=
  model.parity_chirality ψ

/--
The CP chirality sign follows from the odd Pin action and the independently
recorded charge-conjugation convention.
-/
theorem cp_chirality
    (model : SpinorCPStructure η Spinor) (ψ : Spinor) :
    model.cp (model.chirality ψ) =
      (-model.chargeChiralityBehavior.sign) •
        model.chirality (model.cp ψ) := by
  rw [model.cp_factorization, model.parity_chirality]
  rw [map_neg, model.charge_chirality]
  rw [model.cp_factorization]
  simp

/-- If charge conjugation preserves chirality, the full CP action reverses it. -/
theorem cp_chirality_of_charge_preserves
    (model : SpinorCPStructure η Spinor)
    (hbehavior :
      model.chargeChiralityBehavior =
        ChargeChiralityBehavior.preserves)
    (ψ : Spinor) :
    model.cp (model.chirality ψ) =
      -model.chirality (model.cp ψ) := by
  rw [model.cp_chirality, hbehavior]
  simp

/-- If charge conjugation reverses chirality, the two reversals cancel under CP. -/
theorem cp_chirality_of_charge_reverses
    (model : SpinorCPStructure η Spinor)
    (hbehavior :
      model.chargeChiralityBehavior =
        ChargeChiralityBehavior.reverses)
    (ψ : Spinor) :
    model.cp (model.chirality ψ) =
      model.chirality (model.cp ψ) := by
  rw [model.cp_chirality, hbehavior]
  simp

/-- An involutive CP map is injective. -/
theorem cp_injective
    (model : SpinorCPStructure η Spinor) :
    Function.Injective model.cp := by
  intro ψ φ h
  have hcp := congrArg model.cp h
  simpa only [model.cp_involutive] using hcp

/-- An involutive CP map is surjective. -/
theorem cp_surjective
    (model : SpinorCPStructure η Spinor) :
    Function.Surjective model.cp := by
  intro ψ
  exact ⟨model.cp ψ, model.cp_involutive ψ⟩

/-- The CP map is a conjugate-linear equivalence of the spinor space. -/
def cpEquiv
    (model : SpinorCPStructure η Spinor) :
    Spinor ≃ₗ⋆[ℂ] Spinor where
  toFun := model.cp
  invFun := model.cp
  left_inv := model.cp_involutive
  right_inv := model.cp_involutive
  map_add' := model.cp.map_add
  map_smul' := model.cp.map_smulₛₗ

@[simp]
theorem cpEquiv_apply
    (model : SpinorCPStructure η Spinor) (ψ : Spinor) :
    model.cpEquiv ψ = model.cp ψ :=
  rfl

/--
Given the explicit `transition_cp` and `spectrum_cp` contracts, CP realization
of pair reversal yields conjugation of the reduced spectrum, up to exchange
of its two labels.
-/
theorem cp_spectrum_conjugateUpToSwap
    (model : SpinorCPStructure η Spinor)
    (pair : OrientedGaugePair η) :
    (model.spectrum (model.transition pair.reverse)).ConjugateUpToSwap
      (model.spectrum (model.transition pair)) := by
  rw [model.transition_cp]
  exact model.spectrum_cp (model.transition pair)

/--
Forget the spinorial realization while retaining its proved spectral reversal
law in the existing transition-spectrum interface.
-/
def toTransitionSpectrumBridge
    (model : SpinorCPStructure η Spinor) :
    TransitionSpectrumBridge η where
  spectrum pair := model.spectrum (model.transition pair)
  spectrum_reverse pair :=
    model.cp_spectrum_conjugateUpToSwap pair

@[simp]
theorem toTransitionSpectrumBridge_spectrum
    (model : SpinorCPStructure η Spinor)
    (pair : OrientedGaugePair η) :
    model.toTransitionSpectrumBridge.spectrum pair =
      model.spectrum (model.transition pair) :=
  rfl

theorem toTransitionSpectrumBridge_spectrum_reverse
    (model : SpinorCPStructure η Spinor)
    (pair : OrientedGaugePair η) :
    (model.toTransitionSpectrumBridge.spectrum pair.reverse).ConjugateUpToSwap
      (model.toTransitionSpectrumBridge.spectrum pair) :=
  model.toTransitionSpectrumBridge.spectrum_reverse pair

end SpinorCPStructure

end

end TwoTime
end LeanPlayground

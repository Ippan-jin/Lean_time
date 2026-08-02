/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Quantum.Oscillator
import Mathlib.Data.Complex.Basic

/-!
# Abstract Hilbert-space proxies for Robertson-style uncertainty

This file adds a light proxy layer for states, observables, expectations, and
variance.  It deliberately does not use mathlib's Hilbert-space typeclasses or
prove Robertson's inequality from Cauchy--Schwarz; the derivation remains an
explicit witness package.
-/

namespace LeanPlayground
namespace ConeGauge

/--
Lightweight proxy for the data usually carried by a Hilbert-space model.

`State` and `Observable` are abstract carriers.  The expectation and variance
slots are real-valued model functions, with only variance nonnegativity exposed.
-/
structure AbstractHilbertSpaceProxy where
  State : Type
  Observable : Type
  stateNonempty : Nonempty State
  expectation : State → Observable → ℝ
  variance : State → Observable → ℝ
  variance_nonneg : ∀ ψ A, 0 ≤ variance ψ A

/-- An observable tagged with an explicit self-adjointness witness. -/
structure SelfAdjointObservableProxy (H : AbstractHilbertSpaceProxy) where
  observable : H.Observable
  selfAdjoint : Prop
  selfAdjoint_holds : selfAdjoint

/--
Assignment of oscillator quadrature uncertainties to variances of two
self-adjoint observable proxies in a fixed state.
-/
structure QuadratureRealizationProxy
    (H : AbstractHilbertSpaceProxy) (ψ : H.State)
    (Q P : SelfAdjointObservableProxy H)
    (U : QuadratureUncertainty) where
  deltaQ_sq_eq_variance : U.deltaQ ^ 2 = H.variance ψ Q.observable
  deltaP_sq_eq_variance : U.deltaP ^ 2 = H.variance ψ P.observable

/--
Proxy for the expectation of a commutator and the real magnitude scale read
from it.

The complex value is stored, but this layer does not prove that
`commutatorMagnitude` is the complex norm or absolute value of that expectation.
-/
structure CommutatorExpectationProxy
    (H : AbstractHilbertSpaceProxy) (ψ : H.State)
    (Q P : SelfAdjointObservableProxy H) where
  commutatorExpectation : ℂ
  commutatorMagnitude : ℝ
  commutatorMagnitude_nonneg : 0 ≤ commutatorMagnitude
  commutatorExpectationInterpreted : Prop
  commutatorExpectationInterpreted_holds : commutatorExpectationInterpreted

namespace CommutatorExpectationProxy

def toCanonicalCommutationScaleProxy {H : AbstractHilbertSpaceProxy}
    {ψ : H.State} {Q P : SelfAdjointObservableProxy H}
    {K : QuantumOscillatorConstants}
    (C : CommutatorExpectationProxy H ψ Q P)
    (h : C.commutatorMagnitude = K.hbar) :
    CanonicalCommutationScaleProxy K where
  commutatorMagnitude := C.commutatorMagnitude
  commutatorMagnitude_nonneg := C.commutatorMagnitude_nonneg
  commutatorMagnitude_eq_hbar := h

end CommutatorExpectationProxy

/--
Robertson-style derivation proxy.

This bundles the state, observable, quadrature-realization, commutator-scale,
and lower-bound data needed to produce `RobertsonUncertaintyAssumption`.
-/
structure RobertsonDerivationProxy
    (H : AbstractHilbertSpaceProxy)
    (K : QuantumOscillatorConstants)
    (U : QuadratureUncertainty)
    (ψ : H.State)
    (Q P : SelfAdjointObservableProxy H) where
  canonical : CanonicalCommutationWitness K
  quadratureRealization : QuadratureRealizationProxy H ψ Q P U
  commutator : CommutatorExpectationProxy H ψ Q P
  commutatorMagnitude_eq_hbar : commutator.commutatorMagnitude = K.hbar
  robertsonDerivation : Prop
  robertsonDerivation_holds : robertsonDerivation
  robertson_bound :
    commutator.commutatorMagnitude / 2 ≤ U.deltaQ * U.deltaP

namespace RobertsonDerivationProxy

def toRobertsonUncertaintyAssumption {H : AbstractHilbertSpaceProxy}
    {K : QuantumOscillatorConstants}
    {U : QuadratureUncertainty}
    {ψ : H.State}
    {Q P : SelfAdjointObservableProxy H}
    (D : RobertsonDerivationProxy H K U ψ Q P) :
    RobertsonUncertaintyAssumption K U where
  canonical := D.canonical
  commutationScale :=
    D.commutator.toCanonicalCommutationScaleProxy
      D.commutatorMagnitude_eq_hbar
  robertson_bound := D.robertson_bound

end RobertsonDerivationProxy

end ConeGauge
end LeanPlayground

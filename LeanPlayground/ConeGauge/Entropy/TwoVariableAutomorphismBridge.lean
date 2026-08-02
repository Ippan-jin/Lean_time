/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Algebra.MvPolynomial.Eval
import LeanPlayground.ConeGauge.Entropy.TransitionState

/-!
# Conditional two-variable polynomial-automorphism bridge

This module records only the consequence needed after a hypothetical
two-variable Jacobian-conjecture application.  A global equivalence is supplied
together with witnesses that every component of it and its inverse is the
evaluation of a bivariate polynomial.  The Jacobian conjecture and the step
from a Keller map to this polynomial automorphism are not assumed or proved.

The complex zero fiber below is stronger than the real pseudo-entropy origin:
a zero complex time coordinate has zero imaginary part, but a complex time
coordinate with nonzero real part can also have zero imaginary part.  Therefore
the bridge proves only the forward implication to `AtInternalTimeOrigin`.
-/

namespace LeanPlayground
namespace ConeGauge

/-- View a pair as its two indexed complex coordinates. -/
def complexPairCoordinates (state : ℂ × ℂ) : Fin 2 → ℂ :=
  Fin.cases state.1 (fun _ ↦ state.2)

@[simp]
theorem complexPairCoordinates_zero (state : ℂ × ℂ) :
    complexPairCoordinates state 0 = state.1 :=
  rfl

@[simp]
theorem complexPairCoordinates_one (state : ℂ × ℂ) :
    complexPairCoordinates state 1 = state.2 :=
  rfl

/--
A supplied polynomial automorphism of two complex variables.  `chart` carries
the inverse laws, while the component witnesses ensure that both directions
are genuinely polynomial maps rather than a bare equivalence of sets.
-/
structure TwoVariablePolynomialAutomorphism where
  chart : (ℂ × ℂ) ≃ (ℂ × ℂ)
  forwardPolynomials : Fin 2 → MvPolynomial (Fin 2) ℂ
  inversePolynomials : Fin 2 → MvPolynomial (Fin 2) ℂ
  forward_eq_eval : ∀ state i,
    complexPairCoordinates (chart state) i =
      MvPolynomial.eval (complexPairCoordinates state) (forwardPolynomials i)
  inverse_eq_eval : ∀ state i,
    complexPairCoordinates (chart.symm state) i =
      MvPolynomial.eval (complexPairCoordinates state) (inversePolynomials i)

namespace TwoVariablePolynomialAutomorphism

/-- The identity polynomial automorphism, included as a consistency witness. -/
noncomputable def identity : TwoVariablePolynomialAutomorphism where
  chart := Equiv.refl (ℂ × ℂ)
  forwardPolynomials := MvPolynomial.X
  inversePolynomials := MvPolynomial.X
  forward_eq_eval := by
    intro state i
    simp
  inverse_eq_eval := by
    intro state i
    simp

/-- The auxiliary complex coordinate produced by the polynomial automorphism. -/
def observable (A : TwoVariablePolynomialAutomorphism) (state : ℂ × ℂ) : ℂ :=
  (A.chart state).1

/-- The complex time coordinate produced by the polynomial automorphism. -/
def timeCoordinate (A : TwoVariablePolynomialAutomorphism)
    (state : ℂ × ℂ) : ℂ :=
  (A.chart state).2

theorem observable_eq_eval (A : TwoVariablePolynomialAutomorphism)
    (state : ℂ × ℂ) :
    A.observable state =
      MvPolynomial.eval (complexPairCoordinates state) (A.forwardPolynomials 0) := by
  simpa [observable] using A.forward_eq_eval state 0

theorem timeCoordinate_eq_eval (A : TwoVariablePolynomialAutomorphism)
    (state : ℂ × ℂ) :
    A.timeCoordinate state =
      MvPolynomial.eval (complexPairCoordinates state) (A.forwardPolynomials 1) := by
  simpa [timeCoordinate] using A.forward_eq_eval state 1

/-- The complete pair of supplied polynomial coordinates. -/
def coordinateMap (A : TwoVariablePolynomialAutomorphism) :
    ℂ × ℂ → ℂ × ℂ :=
  fun state ↦ (A.observable state, A.timeCoordinate state)

@[simp]
theorem coordinateMap_eq_chart (A : TwoVariablePolynomialAutomorphism)
    (state : ℂ × ℂ) : A.coordinateMap state = A.chart state :=
  rfl

theorem coordinateMap_injective (A : TwoVariablePolynomialAutomorphism) :
    Function.Injective A.coordinateMap := by
  simpa only [coordinateMap_eq_chart] using A.chart.injective

/-- The states whose full complex time coordinate is zero. -/
def timeOriginFiber (A : TwoVariablePolynomialAutomorphism) : Set (ℂ × ℂ) :=
  {state | A.timeCoordinate state = 0}

/-- Pull `(observable, 0)` back through the polynomial automorphism. -/
def timeOriginSection (A : TwoVariablePolynomialAutomorphism) (z : ℂ) : ℂ × ℂ :=
  A.chart.symm (z, 0)

@[simp]
theorem chart_timeOriginSection (A : TwoVariablePolynomialAutomorphism) (z : ℂ) :
    A.chart (A.timeOriginSection z) = (z, 0) :=
  A.chart.apply_symm_apply (z, 0)

@[simp]
theorem observable_timeOriginSection (A : TwoVariablePolynomialAutomorphism) (z : ℂ) :
    A.observable (A.timeOriginSection z) = z := by
  exact congrArg Prod.fst (A.chart_timeOriginSection z)

@[simp]
theorem timeCoordinate_timeOriginSection
    (A : TwoVariablePolynomialAutomorphism) (z : ℂ) :
    A.timeCoordinate (A.timeOriginSection z) = 0 := by
  exact congrArg Prod.snd (A.chart_timeOriginSection z)

theorem timeOriginSection_mem_fiber
    (A : TwoVariablePolynomialAutomorphism) (z : ℂ) :
    A.timeOriginSection z ∈ A.timeOriginFiber :=
  A.timeCoordinate_timeOriginSection z

theorem timeOriginSection_injective (A : TwoVariablePolynomialAutomorphism) :
    Function.Injective A.timeOriginSection := by
  intro z w h
  have := congrArg A.observable h
  simpa using this

theorem eq_timeOriginSection_of_mem_fiber
    (A : TwoVariablePolynomialAutomorphism) {state : ℂ × ℂ}
    (h : state ∈ A.timeOriginFiber) :
    state = A.timeOriginSection (A.observable state) := by
  apply A.chart.injective
  rw [A.chart_timeOriginSection]
  exact Prod.ext rfl h

/--
The complex zero fiber is globally equivalent to the auxiliary complex
coordinate.  This is a set-level consequence of the supplied polynomial
automorphism and does not identify the fiber with every state whose
pseudo-entropy imaginary part is zero.
-/
def timeOriginEquiv (A : TwoVariablePolynomialAutomorphism) :
    ℂ ≃ {state // state ∈ A.timeOriginFiber} where
  toFun z := ⟨A.timeOriginSection z, A.timeOriginSection_mem_fiber z⟩
  invFun state := A.observable state.1
  left_inv z := A.observable_timeOriginSection z
  right_inv state := by
    apply Subtype.ext
    exact (A.eq_timeOriginSection_of_mem_fiber state.2).symm

end TwoVariablePolynomialAutomorphism

/--
An explicit realization of a complex polynomial time coordinate by transition
states.  Only the imaginary component is identified with the real-valued
`InternalTimeReading`.
-/
structure PolynomialTimeCoordinateRealization
    (A : TwoVariablePolynomialAutomorphism) where
  stateMap : ℂ × ℂ → TransitionState
  reading_eq_timeCoordinate_im : ∀ state,
    InternalTimeReading (stateMap state) = (A.timeCoordinate state).im

namespace PolynomialTimeCoordinateRealization

/--
The canonical realization stores the full complex time coordinate as pseudo
entropy.  More specialized physical models may supply a different `stateMap`
with the same imaginary-part compatibility witness.
-/
def canonical (A : TwoVariablePolynomialAutomorphism) :
    PolynomialTimeCoordinateRealization A where
  stateMap := fun state ↦
    { nonHermitian := False
      pseudoEntropy := A.timeCoordinate state }
  reading_eq_timeCoordinate_im := fun _ ↦ rfl

/--
A state on the set-level complex zero fiber is at the real pseudo-entropy
origin.  The converse is intentionally absent: a complex coordinate may have
zero imaginary part without being the complex number zero.
-/
theorem atInternalTimeOrigin_of_mem_timeOriginFiber
    {A : TwoVariablePolynomialAutomorphism}
    (R : PolynomialTimeCoordinateRealization A) {state : ℂ × ℂ}
    (h : state ∈ A.timeOriginFiber) :
    AtInternalTimeOrigin (R.stateMap state) := by
  rw [AtInternalTimeOrigin, R.reading_eq_timeCoordinate_im state, h]
  rfl

theorem timeOriginSection_atInternalTimeOrigin
    {A : TwoVariablePolynomialAutomorphism}
    (R : PolynomialTimeCoordinateRealization A) (z : ℂ) :
    AtInternalTimeOrigin (R.stateMap (A.timeOriginSection z)) :=
  R.atInternalTimeOrigin_of_mem_timeOriginFiber
    (A.timeOriginSection_mem_fiber z)

end PolynomialTimeCoordinateRealization

end ConeGauge
end LeanPlayground

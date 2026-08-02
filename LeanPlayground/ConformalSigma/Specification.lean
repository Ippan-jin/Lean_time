/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConformalSigma.DimensionalContinuation
import LeanPlayground.ConformalSigma.GeometryExamples

/-!
# Conformal sigma-model specification guardrails

This file checks the complete flat specialization:

`TwoTimeMetric → closed homothety → renormalized s=0 target
  → curved cotangent background → existing flat charges`.

In particular, flat compatibility is proved for a constructed background and
is not left as an assumed `IsFlatSpecialization`.
-/

namespace LeanPlayground
namespace ConformalSigma

universe u

noncomputable section

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

namespace FlatContinuation

/--
The constant-metric Sezgin--Tanii target at a nonzero physical dimension.
Its homothety vector is `(p-1)x`.
-/
def physicalTarget (η : TwoTime.TwoTimeMetric V)
    (p : ℕ) (hp : p ≠ 0) :
    BosonicTargetConditions p V :=
  BosonicTargetConditions.ofWeightedClosedHomothety p hp
    (Flat.weightedClosedHomothety η ((p : ℝ) - 1))

@[simp]
theorem physicalTarget_vector
    (η : TwoTime.TwoTimeMetric V)
    (p : ℕ) (hp : p ≠ 0) (x : V) :
    (physicalTarget η p hp).vector x = ((p : ℝ) - 1) • x :=
  rfl

@[simp]
theorem physicalTarget_curvaturePotential
    (η : TwoTime.TwoTimeMetric V)
    (p : ℕ) (hp : p ≠ 0) (x : V) :
    (physicalTarget η p hp).curvaturePotential x =
      (((p : ℝ) - 1) / (4 * (p : ℝ))) * η.form x x := by
  simp [physicalTarget, BosonicTargetConditions.ofWeightedClosedHomothety,
    ScalarField.scale]
  ring

@[simp]
theorem physicalTarget_interactionPotential
    (η : TwoTime.TwoTimeMetric V)
    (p : ℕ) (hp : p ≠ 0) (x : V) :
    (physicalTarget η p hp).interactionPotential x = 0 :=
  rfl

/-- Division-free `p = 1` target used to check the exceptional presentation. -/
def pOneTarget (η : TwoTime.TwoTimeMetric V) :
    BosonicTargetConditions 1 V :=
  BosonicTargetConditions.pOneTrivial
    (AffinePseudoMetric.ofTwoTimeMetric η)

@[simp]
theorem pOneTarget_vector
    (η : TwoTime.TwoTimeMetric V) (x : V) :
    (pOneTarget η).vector x = 0 :=
  rfl

@[simp]
theorem pOneTarget_potentials
    (η : TwoTime.TwoTimeMetric V) (x : V) :
    (pOneTarget η).curvaturePotential x = 0 ∧
      (pOneTarget η).interactionPotential x = 0 :=
  ⟨rfl, rfl⟩

/-- The formal `s = 0` target selected by a constant two-time metric. -/
def target (η : TwoTime.TwoTimeMetric V) :
    RenormalizedTargetConditions 0 V :=
  RenormalizedTargetConditions.ofClosedHomothety
    (Flat.closedHomothety η) (ScalarField.const 0) (by simp)

@[simp]
theorem target_metric_form
    (η : TwoTime.TwoTimeMetric V) (x u w : V) :
    (target η).metric.form x u w = η.form u w :=
  rfl

@[simp]
theorem target_vector
    (η : TwoTime.TwoTimeMetric V) (x : V) :
    (target η).vector x = x :=
  rfl

@[simp]
theorem target_potential
    (η : TwoTime.TwoTimeMetric V) (x : V) :
    (target η).potential x = η.form x x :=
  rfl

@[simp]
theorem target_scalarPotential
    (η : TwoTime.TwoTimeMetric V) (x : V) :
    (target η).scalarPotential x = 0 :=
  rfl

/-- The actual curved-Hamiltonian contract obtained from the flat target. -/
def background (η : TwoTime.TwoTimeMetric V) :
    TwoTime.CurvedSp2Background V :=
  (target η).toCurvedSp2Background

/--
The constructed background is genuinely a specialization of the existing
flat two-time model.
-/
theorem background_isFlatSpecialization
    (η : TwoTime.TwoTimeMetric V) :
    TwoTime.CurvedSp2Background.IsFlatSpecialization
      (background η) η := by
  refine
    { vector_eq := ?_
      potential_eq := ?_
      scalarPotential_eq_zero := ?_
      inverseMetric_metricCovector := ?_ }
  · intro x
    rfl
  · intro x
    rfl
  · intro x
    rfl
  · intro x p q
    let H := Flat.closedHomothety η
    have hp :
        H.metric.lowerEquiv x p =
          TwoTime.CurvedSp2Background.metricCovector η p := by
      ext u
      rfl
    have hq :
        H.metric.lowerEquiv x q =
          TwoTime.CurvedSp2Background.metricCovector η q := by
      ext u
      rfl
    have hinv := H.metric.inverseForm_lower_lower x p q
    rw [hp, hq] at hinv
    exact hinv

/-- The constructed curved position charge is the existing flat `q11`. -/
theorem q11_eq_flat
    (η : TwoTime.TwoTimeMetric V) (z : TwoTime.PhasePoint V) :
    TwoTime.CurvedSp2Background.q11 (background η)
        (TwoTime.CurvedSp2Background.cotangentOfPhasePoint η z) =
      TwoTime.q11 η z :=
  TwoTime.CurvedSp2Background.q11_cotangentOfPhasePoint
    (background_isFlatSpecialization η) z

/-- The constructed curved mixed charge is the existing flat `q12`. -/
theorem q12_eq_flat
    (η : TwoTime.TwoTimeMetric V) (z : TwoTime.PhasePoint V) :
    TwoTime.CurvedSp2Background.q12 (background η)
        (TwoTime.CurvedSp2Background.cotangentOfPhasePoint η z) =
      TwoTime.q12 η z :=
  TwoTime.CurvedSp2Background.q12_cotangentOfPhasePoint
    (background_isFlatSpecialization η) z

/-- The constructed curved momentum charge is the existing flat `q22`. -/
theorem q22_eq_flat
    (η : TwoTime.TwoTimeMetric V) (z : TwoTime.PhasePoint V) :
    TwoTime.CurvedSp2Background.q22 (background η)
        (TwoTime.CurvedSp2Background.cotangentOfPhasePoint η z) =
      TwoTime.q22 η z :=
  TwoTime.CurvedSp2Background.q22_cotangentOfPhasePoint
    (background_isFlatSpecialization η) z

/-- The constructed curved constraint surface is exactly the flat one. -/
theorem constraints_iff_flat
    (η : TwoTime.TwoTimeMetric V) (z : TwoTime.PhasePoint V) :
    TwoTime.CurvedSp2Background.SatisfiesConstraints (background η)
        (TwoTime.CurvedSp2Background.cotangentOfPhasePoint η z) ↔
      TwoTime.SatisfiesSp2Constraints η z :=
  TwoTime.CurvedSp2Background.satisfiesConstraints_cotangentOfPhasePoint
    (background_isFlatSpecialization η) z

end FlatContinuation

omit [FiniteDimensional ℝ V] in
/--
Guardrail: the curved charge bracket is the canonical bracket of explicitly
supplied split differentials.  This is a finite Hamiltonian calculation and
does not assert a general Poisson algebra on a function space.
-/
theorem specification_curvedBracket_is_explicit
    (B : TwoTime.CurvedSp2Background V)
    (dF dG :
      TwoTime.CurvedSp2Background V →
        TwoTime.CotangentPhasePoint V →
          TwoTime.PhaseDifferential V)
    (z : TwoTime.CotangentPhasePoint V) :
    TwoTime.CurvedSp2Background.chargeBracket dF dG B z =
      TwoTime.PhaseDifferential.canonicalBracket
        (dF B z) (dG B z) :=
  rfl

/--
For a renormalized target, the homothety-potential differential in the
Hamiltonian background is sourced by the certified Fréchet derivative.
-/
theorem specification_potentialDerivative_is_certified
    (target : RenormalizedTargetConditions 0 V) (x : V) :
    target.toCurvedSp2Background.potentialDerivative x =
      target.potential.derivative x :=
  rfl

/--
The homothety-vector differential in the Hamiltonian background is likewise
the certified Fréchet derivative, rather than independent raw data.
-/
theorem specification_vectorDerivative_is_certified
    (target : RenormalizedTargetConditions 0 V) (x : V) :
    target.toCurvedSp2Background.vectorDerivative x =
      target.vector.derivative x :=
  rfl

/-- The scalar-potential differential also comes from its certified field. -/
theorem specification_scalarPotentialDerivative_is_certified
    (target : RenormalizedTargetConditions 0 V) (x : V) :
    target.toCurvedSp2Background.scalarPotentialDerivative x =
      target.scalarPotential.derivative x :=
  rfl

/-- The formal continuation supplies all three normalized local gauge brackets. -/
theorem specification_atZero_normalized_brackets
    (continuation : FormalDimensionalContinuation V)
    (z : TwoTime.CotangentPhasePoint V) :
    (TwoTime.CurvedSp2Background.chargeBracket
        TwoTime.CurvedSp2Background.dq11
        TwoTime.CurvedSp2Background.dq22
        continuation.atZeroCurvedSp2Background z =
      2 * TwoTime.CurvedSp2Background.q12
        continuation.atZeroCurvedSp2Background z) ∧
    (TwoTime.CurvedSp2Background.chargeBracket
        TwoTime.CurvedSp2Background.dq11
        TwoTime.CurvedSp2Background.dq12
        continuation.atZeroCurvedSp2Background z =
      TwoTime.CurvedSp2Background.q11
        continuation.atZeroCurvedSp2Background z) ∧
    (TwoTime.CurvedSp2Background.chargeBracket
        TwoTime.CurvedSp2Background.dq22
        TwoTime.CurvedSp2Background.dq12
        continuation.atZeroCurvedSp2Background z =
      -TwoTime.CurvedSp2Background.q22
        continuation.atZeroCurvedSp2Background z) :=
  ⟨continuation.atZero_bracket_q11_q22 z,
    continuation.atZero_bracket_q11_q12 z,
    continuation.atZero_bracket_q22_q12 z⟩

end

end ConformalSigma
end LeanPlayground

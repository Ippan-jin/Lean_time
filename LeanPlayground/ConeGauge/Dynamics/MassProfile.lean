/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Dynamics.DiracDispersion

/-!
# Dirac mass profiles

This file records the signed spatial mass field `m(x)` used in
Jackiw-Rebbi-style Dirac Hamiltonians,

`H = vF (px σx + py σy) + m(x) vF² σz`.

The local energy dispersion only sees the square `(m(x) vF²)²`, so the signed
mass profile is kept as separate data.  Boundary-state and zero-mode existence
claims need additional analytic hypotheses and are not asserted here.
-/

namespace LeanPlayground
namespace ConeGauge

/--
A one-dimensional signed effective mass profile for a Dirac-type Hamiltonian.

The sign of `mass x` is part of the data.  It is intentionally not collapsed to
the squared rest-energy slot, because Jackiw-Rebbi walls depend on sign change.
-/
structure DiracMassProfile where
  speeds : Speeds
  mass : ℝ → ℝ

namespace DiracMassProfile

/-- The local rest-energy square `(m(x) vF²)²`. -/
def localRestEnergySq (M : DiracMassProfile) (x : ℝ) : ℝ :=
  (M.mass x * M.speeds.vF ^ 2) ^ 2

/-- The local ordinary real-mass Dirac dispersion at position `x`. -/
def localDispersion
    (M : DiracMassProfile) (x momentum : ℝ) : DiracDispersion :=
  DiracDispersion.ofRealMass M.speeds (M.mass x) momentum

/-- A point where the signed mass profile vanishes. -/
def MassNode (M : DiracMassProfile) (x : ℝ) : Prop :=
  M.mass x = 0

/-- Region where the signed mass profile is positive. -/
def PositiveMassRegion (M : DiracMassProfile) (x : ℝ) : Prop :=
  0 < M.mass x

/-- Region where the signed mass profile is negative. -/
def NegativeMassRegion (M : DiracMassProfile) (x : ℝ) : Prop :=
  M.mass x < 0

/--
A local Jackiw-Rebbi-style sign wall.

This records only opposite signs on the two sides of `x₀`.  It does not assert
`M.mass x₀ = 0`; deriving that needs continuity, which is deliberately not
part of this Level 0 profile.
-/
def MassSignWall (M : DiracMassProfile) (x₀ : ℝ) : Prop :=
  (∃ ε : ℝ,
      0 < ε ∧
      (∀ x : ℝ, x₀ - ε < x → x < x₀ → M.PositiveMassRegion x) ∧
      (∀ x : ℝ, x₀ < x → x < x₀ + ε → M.NegativeMassRegion x)) ∨
  (∃ ε : ℝ,
      0 < ε ∧
      (∀ x : ℝ, x₀ - ε < x → x < x₀ → M.NegativeMassRegion x) ∧
      (∀ x : ℝ, x₀ < x → x < x₀ + ε → M.PositiveMassRegion x))

@[simp]
theorem localRestEnergySq_eq_realMassRestEnergySq
    (M : DiracMassProfile) (x : ℝ) :
    M.localRestEnergySq x =
      DiracDispersion.realMassRestEnergySq M.speeds (M.mass x) :=
  rfl

@[simp]
theorem localDispersion_restEnergySq
    (M : DiracMassProfile) (x momentum : ℝ) :
    (M.localDispersion x momentum).restEnergySq = M.localRestEnergySq x :=
  rfl

@[simp]
theorem localDispersion_energySquared
    (M : DiracMassProfile) (x momentum : ℝ) :
    (M.localDispersion x momentum).energySquared =
      M.localRestEnergySq x + (momentum * M.speeds.vF) ^ 2 :=
  rfl

theorem localRestEnergySq_nonneg (M : DiracMassProfile) (x : ℝ) :
    0 ≤ M.localRestEnergySq x :=
  sq_nonneg (M.mass x * M.speeds.vF ^ 2)

theorem localDispersion_energySquared_nonneg
    (M : DiracMassProfile) (x momentum : ℝ) :
    (M.localDispersion x momentum).HasRealEnergySquareCandidate :=
  DiracDispersion.ofRealMass_energySquared_nonneg M.speeds (M.mass x) momentum

theorem localDispersion_not_imaginaryEnergy
    (M : DiracMassProfile) (x momentum : ℝ) :
    ¬ (M.localDispersion x momentum).ImaginaryEnergyCandidate :=
  DiracDispersion.ofRealMass_not_imaginaryEnergy M.speeds (M.mass x) momentum

/--
The squared rest-energy slot cannot distinguish opposite signed masses.
-/
theorem realMassRestEnergySq_neg_eq (s : Speeds) (m : ℝ) :
    DiracDispersion.realMassRestEnergySq s (-m) =
      DiracDispersion.realMassRestEnergySq s m := by
  simp [DiracDispersion.realMassRestEnergySq]

/--
The sign-wall predicate is only the left/right sign-change datum.
-/
theorem massSignWall_iff_leftRight_signChange
    (M : DiracMassProfile) (x₀ : ℝ) :
    M.MassSignWall x₀ ↔
      (∃ ε : ℝ,
          0 < ε ∧
          (∀ x : ℝ, x₀ - ε < x → x < x₀ → M.PositiveMassRegion x) ∧
          (∀ x : ℝ, x₀ < x → x < x₀ + ε → M.NegativeMassRegion x)) ∨
      (∃ ε : ℝ,
          0 < ε ∧
          (∀ x : ℝ, x₀ - ε < x → x < x₀ → M.NegativeMassRegion x) ∧
          (∀ x : ℝ, x₀ < x → x < x₀ + ε → M.PositiveMassRegion x)) :=
  Iff.rfl

end DiracMassProfile

end ConeGauge
end LeanPlayground

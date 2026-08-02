/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.Sp2

/-!
# Quadratic Hamiltonians for the `Sp(2, ℝ)` constraints

Only the three-dimensional space of quadratic constraint generators is
formalized.  This deliberately avoids claiming a general Poisson-algebra API
for arbitrary functions on phase space.
-/

namespace LeanPlayground
namespace TwoTime

universe u

/-- The three symmetric quadratic generators. -/
inductive QuadraticCharge
  | q11
  | q12
  | q22
  deriving DecidableEq

namespace QuadraticCharge

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- Numerical value of a quadratic charge at a phase point. -/
noncomputable def value (η : TwoTimeMetric V) :
    QuadraticCharge → PhasePoint V → ℝ
  | .q11 => TwoTime.q11 η
  | .q12 => TwoTime.q12 η
  | .q22 => TwoTime.q22 η

/-- Explicit directional differential of a quadratic charge. -/
noncomputable def differential (η : TwoTimeMetric V) :
    QuadraticCharge → PhasePoint V → PhasePoint V → ℝ
  | .q11, z, δz => η.form z.position δz.position
  | .q12, z, δz =>
      (1 / 2 : ℝ) *
        (η.form δz.position z.momentum + η.form z.position δz.momentum)
  | .q22, z, δz => η.form z.momentum δz.momentum

/-- Hamiltonian vector field of a quadratic charge. -/
noncomputable def hamiltonianVectorField (_η : TwoTimeMetric V) :
    QuadraticCharge → PhasePoint V → PhasePoint V
  | .q11, z => ![0, -z.position]
  | .q12, z => ![(1 / 2 : ℝ) • z.position, -(1 / 2 : ℝ) • z.momentum]
  | .q22, z => ![z.momentum, 0]

@[simp]
theorem hamiltonianVectorField_q11_position
    (η : TwoTimeMetric V) (z : PhasePoint V) :
    (hamiltonianVectorField η .q11 z).position = 0 :=
  rfl

@[simp]
theorem hamiltonianVectorField_q11_momentum
    (η : TwoTimeMetric V) (z : PhasePoint V) :
    (hamiltonianVectorField η .q11 z).momentum = -z.position :=
  rfl

@[simp]
theorem hamiltonianVectorField_q12_position
    (η : TwoTimeMetric V) (z : PhasePoint V) :
    (hamiltonianVectorField η .q12 z).position = (1 / 2 : ℝ) • z.position :=
  rfl

@[simp]
theorem hamiltonianVectorField_q12_momentum
    (η : TwoTimeMetric V) (z : PhasePoint V) :
    (hamiltonianVectorField η .q12 z).momentum = -(1 / 2 : ℝ) • z.momentum :=
  rfl

@[simp]
theorem hamiltonianVectorField_q22_position
    (η : TwoTimeMetric V) (z : PhasePoint V) :
    (hamiltonianVectorField η .q22 z).position = z.momentum :=
  rfl

@[simp]
theorem hamiltonianVectorField_q22_momentum
    (η : TwoTimeMetric V) (z : PhasePoint V) :
    (hamiltonianVectorField η .q22 z).momentum = 0 :=
  rfl

/--
The explicit vector field is Hamiltonian for the charge differential, with
the convention `Ω(H_Q, δz) = dQ(δz)`.
-/
theorem symplecticForm_hamiltonianVectorField
    (η : TwoTimeMetric V) (Q : QuadraticCharge)
    (z δz : PhasePoint V) :
    symplecticForm η (hamiltonianVectorField η Q z) δz =
      differential η Q z δz := by
  cases Q
  · simp [symplecticForm, differential]
  · simp only [symplecticForm, differential, hamiltonianVectorField_q12_position,
      hamiltonianVectorField_q12_momentum, LinearMap.BilinForm.smul_left]
    rw [η.symmetric.eq z.momentum δz.position]
    ring
  · simp [symplecticForm, differential]

/-- Poisson bracket restricted to the three quadratic generators. -/
noncomputable def quadraticChargeBracket
    (η : TwoTimeMetric V) (Q R : QuadraticCharge) (z : PhasePoint V) : ℝ :=
  symplecticForm η
    (hamiltonianVectorField η Q z)
    (hamiltonianVectorField η R z)

theorem bracket_q11_q22
    (η : TwoTimeMetric V) (z : PhasePoint V) :
    quadraticChargeBracket η .q11 .q22 z = 2 * value η .q12 z := by
  simp [quadraticChargeBracket, symplecticForm, value, TwoTime.q12]

theorem bracket_q11_q12
    (η : TwoTimeMetric V) (z : PhasePoint V) :
    quadraticChargeBracket η .q11 .q12 z = value η .q11 z := by
  simp [quadraticChargeBracket, symplecticForm, value, TwoTime.q11]

theorem bracket_q22_q12
    (η : TwoTimeMetric V) (z : PhasePoint V) :
    quadraticChargeBracket η .q22 .q12 z = -value η .q22 z := by
  simp [quadraticChargeBracket, symplecticForm, value, TwoTime.q22]

end QuadraticCharge

end TwoTime
end LeanPlayground

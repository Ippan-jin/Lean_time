/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Entropy.TransitionState
import Mathlib.Tactic

/-!
# Effective Dirac dispersion

This file records the elementary dispersion slot

`E² = Δ² + (p vF)²`,

where `Δ = m* vF²` in the ordinary real massive case.  The formalization keeps
`Δ²` as a real parameter so that tachyonic or instability candidates can be
represented by a negative mass-gap square without treating that as an automatic
physical theorem.

Non-Hermitian transition behavior remains an explicit model assumption.
-/

namespace LeanPlayground
namespace ConeGauge

/--
Effective one-momentum Dirac dispersion data.

`restEnergySq` is the `Δ²` slot.  For an ordinary real effective mass `m*`, it
is `(m* vF²)²`; for a tachyonic model candidate it may be negative.
-/
structure DiracDispersion where
  speeds : Speeds
  restEnergySq : ℝ
  momentum : ℝ

namespace DiracDispersion

/-- The kinetic contribution `(p vF)²`. -/
def kineticEnergySq (D : DiracDispersion) : ℝ :=
  (D.momentum * D.speeds.vF) ^ 2

/-- The effective Dirac dispersion square `E² = Δ² + (p vF)²`. -/
def energySquared (D : DiracDispersion) : ℝ :=
  D.restEnergySq + D.kineticEnergySq

/-- The ordinary real-mass rest-energy square `(m* vF²)²`. -/
def realMassRestEnergySq (s : Speeds) (mEff : ℝ) : ℝ :=
  (mEff * s.vF ^ 2) ^ 2

/-- Build the ordinary massive Dirac dispersion from a real effective mass. -/
def ofRealMass (s : Speeds) (mEff momentum : ℝ) : DiracDispersion where
  speeds := s
  restEnergySq := realMassRestEnergySq s mEff
  momentum := momentum

/-- Build the massless Dirac-cone dispersion `E² = (p vF)²`. -/
def massless (s : Speeds) (momentum : ℝ) : DiracDispersion where
  speeds := s
  restEnergySq := 0
  momentum := momentum

/-- The dispersion has a nonnegative real-energy-square candidate. -/
def HasRealEnergySquareCandidate (D : DiracDispersion) : Prop :=
  0 ≤ D.energySquared

/--
The dispersion has an imaginary-energy candidate, represented by `E² < 0`.

This is a kinematic instability marker, not by itself a theorem of
non-Hermitian dynamics.
-/
def ImaginaryEnergyCandidate (D : DiracDispersion) : Prop :=
  D.energySquared < 0

/-- The mass-gap square slot is tachyonic, i.e. negative. -/
def TachyonicGapCandidate (D : DiracDispersion) : Prop :=
  D.restEnergySq < 0

@[simp]
theorem kineticEnergySq_nonneg (D : DiracDispersion) :
    0 ≤ D.kineticEnergySq :=
  sq_nonneg (D.momentum * D.speeds.vF)

theorem imaginaryEnergy_not_realEnergySquare {D : DiracDispersion}
    (h : D.ImaginaryEnergyCandidate) :
    ¬ D.HasRealEnergySquareCandidate := by
  intro hreal
  exact not_le_of_gt h hreal

/--
If `E² < 0`, then the mass-gap-square slot must be negative, since the kinetic
term is a square.
-/
theorem imaginaryEnergy_implies_tachyonicGap {D : DiracDispersion}
    (h : D.ImaginaryEnergyCandidate) :
    D.TachyonicGapCandidate := by
  rw [ImaginaryEnergyCandidate, energySquared] at h
  rw [TachyonicGapCandidate]
  have hkin : 0 ≤ D.kineticEnergySq := kineticEnergySq_nonneg D
  nlinarith

@[simp]
theorem restEnergySq_ofRealMass (s : Speeds) (mEff momentum : ℝ) :
    (ofRealMass s mEff momentum).restEnergySq = realMassRestEnergySq s mEff :=
  rfl

@[simp]
theorem kineticEnergySq_ofRealMass (s : Speeds) (mEff momentum : ℝ) :
    (ofRealMass s mEff momentum).kineticEnergySq = (momentum * s.vF) ^ 2 :=
  rfl

@[simp]
theorem energySquared_ofRealMass (s : Speeds) (mEff momentum : ℝ) :
    (ofRealMass s mEff momentum).energySquared =
      (mEff * s.vF ^ 2) ^ 2 + (momentum * s.vF) ^ 2 :=
  rfl

theorem realMassRestEnergySq_nonneg (s : Speeds) (mEff : ℝ) :
    0 ≤ realMassRestEnergySq s mEff :=
  sq_nonneg (mEff * s.vF ^ 2)

theorem ofRealMass_energySquared_nonneg (s : Speeds) (mEff momentum : ℝ) :
    (ofRealMass s mEff momentum).HasRealEnergySquareCandidate := by
  rw [HasRealEnergySquareCandidate, energySquared_ofRealMass]
  have hrest : 0 ≤ (mEff * s.vF ^ 2) ^ 2 := sq_nonneg (mEff * s.vF ^ 2)
  have hkin : 0 ≤ (momentum * s.vF) ^ 2 := sq_nonneg (momentum * s.vF)
  nlinarith

theorem ofRealMass_not_imaginaryEnergy (s : Speeds) (mEff momentum : ℝ) :
    ¬ (ofRealMass s mEff momentum).ImaginaryEnergyCandidate := by
  intro h
  exact imaginaryEnergy_not_realEnergySquare h
    (ofRealMass_energySquared_nonneg s mEff momentum)

@[simp]
theorem energySquared_massless (s : Speeds) (momentum : ℝ) :
    (massless s momentum).energySquared = (momentum * s.vF) ^ 2 :=
  by simp [energySquared, kineticEnergySq, massless]

theorem massless_energySquared_nonneg (s : Speeds) (momentum : ℝ) :
    (massless s momentum).HasRealEnergySquareCandidate := by
  rw [HasRealEnergySquareCandidate, energySquared_massless]
  exact sq_nonneg (momentum * s.vF)

theorem massless_not_imaginaryEnergy (s : Speeds) (momentum : ℝ) :
    ¬ (massless s momentum).ImaginaryEnergyCandidate := by
  intro h
  exact imaginaryEnergy_not_realEnergySquare h
    (massless_energySquared_nonneg s momentum)

end DiracDispersion

/--
Model relation: an imaginary-energy candidate may be postulated to signal
non-Hermitian transition behavior.

This is an assumption shape, not a theorem of the Level 0 formalization.
-/
def MaySignalNonHermiticity
    (D : DiracDispersion) (τ : TransitionState) : Prop :=
  D.ImaginaryEnergyCandidate → τ.nonHermitian

/--
Explicit model package connecting an imaginary-energy candidate to a
non-Hermitian transition.
-/
structure ImaginaryEnergyContribution
    (D : DiracDispersion) (τ : TransitionState) where
  imaginaryEnergy : D.ImaginaryEnergyCandidate
  contributes : MaySignalNonHermiticity D τ

theorem ImaginaryEnergyContribution.nonHermitian
    {D : DiracDispersion} {τ : TransitionState}
    (h : ImaginaryEnergyContribution D τ) : τ.nonHermitian :=
  h.contributes h.imaginaryEnergy

/--
Stronger model package for the case where an imaginary-energy contribution is
also accompanied by a nonzero internal-time reading.
-/
structure ImaginaryEnergyNonzeroInternalTimeReadingContribution
    (D : DiracDispersion) (τ : TransitionState) where
  imaginaryEnergyContribution : ImaginaryEnergyContribution D τ
  hasNonzeroInternalTimeReading : HasNonzeroInternalTimeReading τ

theorem ImaginaryEnergyNonzeroInternalTimeReadingContribution.nonHermitian
    {D : DiracDispersion} {τ : TransitionState}
    (h : ImaginaryEnergyNonzeroInternalTimeReadingContribution D τ) :
    τ.nonHermitian :=
  h.imaginaryEnergyContribution.nonHermitian

@[deprecated ImaginaryEnergyNonzeroInternalTimeReadingContribution
    (since := "2026-07-22")]
abbrev ImaginaryEnergyInternalTimeContribution :=
  ImaginaryEnergyNonzeroInternalTimeReadingContribution

@[deprecated ImaginaryEnergyNonzeroInternalTimeReadingContribution.nonHermitian
    (since := "2026-07-22")]
theorem ImaginaryEnergyInternalTimeContribution.nonHermitian
    {D : DiracDispersion} {τ : TransitionState}
    (h : ImaginaryEnergyNonzeroInternalTimeReadingContribution D τ) :
    τ.nonHermitian :=
  h.imaginaryEnergyContribution.nonHermitian

@[deprecated
    ImaginaryEnergyNonzeroInternalTimeReadingContribution.hasNonzeroInternalTimeReading
    (since := "2026-07-22")]
theorem ImaginaryEnergyInternalTimeContribution.hasInternalTime
    {D : DiracDispersion} {τ : TransitionState}
    (h : ImaginaryEnergyNonzeroInternalTimeReadingContribution D τ) :
    HasNonzeroInternalTimeReading τ :=
  h.hasNonzeroInternalTimeReading

end ConeGauge
end LeanPlayground

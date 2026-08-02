/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Basic.Speeds

/-!
# Quantum oscillator packages for electromagnetic modes

This file introduces a small, explicit interface for treating an electromagnetic
field mode as a quantum harmonic oscillator.  It deliberately does not prove
the Heisenberg uncertainty principle from Hilbert-space operator theory; the
canonical commutation relation and the uncertainty bound are model witnesses.
-/

namespace LeanPlayground
namespace ConeGauge

/-- A classical electromagnetic field mode with a positive frequency and wave speed. -/
structure EMFieldMode where
  frequency : ℝ
  frequency_pos : 0 < frequency
  waveSpeed : ℝ
  waveSpeed_pos : 0 < waveSpeed

namespace EMFieldMode

/-- An electromagnetic mode using the physical light speed `c`. -/
def physicalLight (s : Speeds) (frequency : ℝ)
    (frequency_pos : 0 < frequency) : EMFieldMode where
  frequency := frequency
  frequency_pos := frequency_pos
  waveSpeed := s.c
  waveSpeed_pos := s.hc

/-- An electromagnetic mode using the effective Dirac/Fermi speed `vF`. -/
def effectiveDirac (s : Speeds) (frequency : ℝ)
    (frequency_pos : 0 < frequency) : EMFieldMode where
  frequency := frequency
  frequency_pos := frequency_pos
  waveSpeed := s.vF
  waveSpeed_pos := s.hvF

end EMFieldMode

/-- Constants of a quantum harmonic oscillator. -/
structure QuantumOscillatorConstants where
  hbar : ℝ
  hbar_pos : 0 < hbar
  omega : ℝ
  omega_pos : 0 < omega

/-- Standard-deviation slots for conjugate oscillator quadratures. -/
structure QuadratureUncertainty where
  deltaQ : ℝ
  deltaP : ℝ
  deltaQ_nonneg : 0 ≤ deltaQ
  deltaP_nonneg : 0 ≤ deltaP

/-- Assignment of an electromagnetic mode to oscillator constants. -/
structure EMModeAsOscillator (M : EMFieldMode) where
  constants : QuantumOscillatorConstants
  omega_eq_frequency : constants.omega = M.frequency

namespace EMModeAsOscillator

theorem omega_pos {M : EMFieldMode} (A : EMModeAsOscillator M) :
    0 < A.constants.omega :=
  A.constants.omega_pos

end EMModeAsOscillator

/--
Model witness for canonical commutation.

The actual operator identity is intentionally left as an explicit proposition
until a Hilbert-space operator layer is introduced.
-/
structure CanonicalCommutationWitness (K : QuantumOscillatorConstants) where
  canonicalCommutation : Prop
  canonicalCommutation_holds : canonicalCommutation

/--
Proxy for the numerical scale of a canonical commutator.

For the usual oscillator this should be read as the magnitude scale of
`[Q, P] = iℏ`, not as an operator statement.
-/
structure CanonicalCommutationScaleProxy (K : QuantumOscillatorConstants) where
  commutatorMagnitude : ℝ
  commutatorMagnitude_nonneg : 0 ≤ commutatorMagnitude
  commutatorMagnitude_eq_hbar : commutatorMagnitude = K.hbar

namespace CanonicalCommutationScaleProxy

theorem commutatorMagnitude_pos {K : QuantumOscillatorConstants}
    (S : CanonicalCommutationScaleProxy K) :
    0 < S.commutatorMagnitude := by
  rw [S.commutatorMagnitude_eq_hbar]
  exact K.hbar_pos

end CanonicalCommutationScaleProxy

/-- Model witness that the quadrature uncertainties satisfy Heisenberg's bound. -/
structure HeisenbergUncertaintyWitness
    (K : QuantumOscillatorConstants) (U : QuadratureUncertainty) where
  uncertainty_bound : K.hbar / 2 ≤ U.deltaQ * U.deltaP

namespace HeisenbergUncertaintyWitness

theorem product_nonneg {K : QuantumOscillatorConstants}
    {U : QuadratureUncertainty}
    (_H : HeisenbergUncertaintyWitness K U) :
    0 ≤ U.deltaQ * U.deltaP :=
  mul_nonneg U.deltaQ_nonneg U.deltaP_nonneg

end HeisenbergUncertaintyWitness

/--
Robertson-style assumption package.

This records the canonical witness, its numerical commutator scale, and the
Robertson lower bound.  It is still an explicit assumption package, not a
Hilbert-space proof from Cauchy--Schwarz.
-/
structure RobertsonUncertaintyAssumption
    (K : QuantumOscillatorConstants) (U : QuadratureUncertainty) where
  canonical : CanonicalCommutationWitness K
  commutationScale : CanonicalCommutationScaleProxy K
  robertson_bound :
    commutationScale.commutatorMagnitude / 2 ≤ U.deltaQ * U.deltaP

namespace RobertsonUncertaintyAssumption

def toHeisenbergUncertaintyWitness {K : QuantumOscillatorConstants}
    {U : QuadratureUncertainty}
    (R : RobertsonUncertaintyAssumption K U) :
    HeisenbergUncertaintyWitness K U where
  uncertainty_bound := by
    simpa [R.commutationScale.commutatorMagnitude_eq_hbar]
      using R.robertson_bound

end RobertsonUncertaintyAssumption

/-- A mode equipped with the explicit data needed to read off Heisenberg's bound. -/
structure QuantizedOscillatorMode (M : EMFieldMode) where
  asOscillator : EMModeAsOscillator M
  quadrature : QuadratureUncertainty
  canonical : CanonicalCommutationWitness asOscillator.constants
  uncertainty : HeisenbergUncertaintyWitness asOscillator.constants quadrature

namespace QuantizedOscillatorMode

def ofRobertson {M : EMFieldMode}
    (A : EMModeAsOscillator M)
    (U : QuadratureUncertainty)
    (R : RobertsonUncertaintyAssumption A.constants U) :
    QuantizedOscillatorMode M where
  asOscillator := A
  quadrature := U
  canonical := R.canonical
  uncertainty := R.toHeisenbergUncertaintyWitness

theorem heisenbergUncertainty {M : EMFieldMode}
    (Q : QuantizedOscillatorMode M) :
    Q.asOscillator.constants.hbar / 2 ≤
      Q.quadrature.deltaQ * Q.quadrature.deltaP :=
  Q.uncertainty.uncertainty_bound

end QuantizedOscillatorMode

end ConeGauge
end LeanPlayground

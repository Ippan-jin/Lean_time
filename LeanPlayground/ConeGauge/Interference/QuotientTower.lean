/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.GroupTheory.GroupAction.Defs
import LeanPlayground.ConeGauge.Interference.SwapQuotient

/-!
# The phase-and-arm-label quotient tower

The first quotient removes a common global phase and retains the oriented
correlation `C`.  The second quotient removes the arm label; after that step
only the unordered orbit `{C, conj C}` is canonical.
-/

namespace LeanPlayground
namespace ConeGauge

noncomputable section

open scoped ComplexConjugate

namespace TwoPathInterferometer

/-- The common phase acts simultaneously on both arms. -/
instance : MulAction Circle TwoPathInterferometer where
  smul u I := I.globalPhase u
  one_smul I := I.globalPhase_one
  mul_smul u v I := by
    change I.globalPhase (u * v) = (I.globalPhase v).globalPhase u
    exact (I.globalPhase_mul v u).symm

@[simp]
theorem circle_smul_def (u : Circle) (I : TwoPathInterferometer) :
    u • I = I.globalPhase u :=
  rfl

end TwoPathInterferometer

/-- Identify two ordered interferometers when they differ by a common phase. -/
def globalPhaseSetoid : Setoid TwoPathInterferometer :=
  MulAction.orbitRel Circle TwoPathInterferometer

/-- Ordered arms modulo their common global phase. -/
abbrev PhaseReducedTwoPath := Quotient globalPhaseSetoid

/-- The first projection in the quotient tower. -/
def phaseProjection (I : TwoPathInterferometer) : PhaseReducedTwoPath :=
  Quotient.mk globalPhaseSetoid I

theorem phaseProjection_globalPhase (I : TwoPathInterferometer) (u : Circle) :
    phaseProjection (I.globalPhase u) = phaseProjection I := by
  apply Quotient.sound
  exact ⟨u, rfl⟩

/-- The oriented cross correlation descends through the global-phase quotient. -/
def phaseReducedCorrelation : PhaseReducedTwoPath → ℂ :=
  Quotient.lift TwoPathInterferometer.crossCorrelation (by
    intro I J h
    rcases h with ⟨u, rfl⟩
    exact TwoPathInterferometer.crossCorrelation_globalPhase J u)

@[simp]
theorem phaseReducedCorrelation_phaseProjection (I : TwoPathInterferometer) :
    phaseReducedCorrelation (phaseProjection I) = I.crossCorrelation :=
  rfl

/-- Arm exchange is well-defined after quotienting by global phase. -/
def phaseReducedSwap : PhaseReducedTwoPath → PhaseReducedTwoPath :=
  Quotient.lift (fun I ↦ phaseProjection I.swap) (by
    intro I J h
    rcases h with ⟨u, rfl⟩
    simpa using phaseProjection_globalPhase J.swap u)

@[simp]
theorem phaseReducedSwap_phaseProjection (I : TwoPathInterferometer) :
    phaseReducedSwap (phaseProjection I) = phaseProjection I.swap :=
  rfl

@[simp]
theorem phaseReducedSwap_involutive (x : PhaseReducedTwoPath) :
    phaseReducedSwap (phaseReducedSwap x) = x := by
  refine Quotient.inductionOn x ?_
  intro I
  change phaseReducedSwap (phaseReducedSwap (phaseProjection I)) =
    phaseProjection I
  rw [phaseReducedSwap_phaseProjection, phaseReducedSwap_phaseProjection,
    TwoPathInterferometer.swap_swap]

@[simp]
theorem phaseReducedCorrelation_swap (x : PhaseReducedTwoPath) :
    phaseReducedCorrelation (phaseReducedSwap x) =
      conj (phaseReducedCorrelation x) := by
  refine Quotient.inductionOn x ?_
  intro I
  exact TwoPathInterferometer.crossCorrelation_swap I

/-- On the phase quotient, identify a point with its arm exchange. -/
def phaseSwapSetoid : Setoid PhaseReducedTwoPath where
  r x y := x = y ∨ x = phaseReducedSwap y
  iseqv := by
    constructor
    · intro x
      exact Or.inl rfl
    · intro x y h
      rcases h with h | h
      · exact Or.inl h.symm
      · right
        calc
          y = phaseReducedSwap (phaseReducedSwap y) :=
            (phaseReducedSwap_involutive y).symm
          _ = phaseReducedSwap x := congrArg phaseReducedSwap h.symm
    · intro x y z hxy hyz
      rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
      · exact Or.inl (hxy.trans hyz)
      · exact Or.inr (hxy.trans hyz)
      · right
        calc
          x = phaseReducedSwap y := hxy
          _ = phaseReducedSwap z := congrArg phaseReducedSwap hyz
      · left
        calc
          x = phaseReducedSwap y := hxy
          _ = phaseReducedSwap (phaseReducedSwap z) :=
            congrArg phaseReducedSwap hyz
          _ = z := phaseReducedSwap_involutive z

/-- Ordered arms modulo both common phase and arm exchange. -/
abbrev ArmAndPhaseReducedTwoPath := Quotient phaseSwapSetoid

/-- The second projection in the quotient tower. -/
def forgetArmLabel (x : PhaseReducedTwoPath) : ArmAndPhaseReducedTwoPath :=
  Quotient.mk phaseSwapSetoid x

/-- The composite projection from ordered amplitudes. -/
def armAndPhaseProjection (I : TwoPathInterferometer) :
    ArmAndPhaseReducedTwoPath :=
  forgetArmLabel (phaseProjection I)

@[simp]
theorem forgetArmLabel_swap (x : PhaseReducedTwoPath) :
    forgetArmLabel (phaseReducedSwap x) = forgetArmLabel x := by
  apply Quotient.sound
  exact Or.inr rfl

theorem armAndPhaseProjection_globalPhase
    (I : TwoPathInterferometer) (u : Circle) :
    armAndPhaseProjection (I.globalPhase u) = armAndPhaseProjection I := by
  simp [armAndPhaseProjection, phaseProjection_globalPhase]

@[simp]
theorem armAndPhaseProjection_swap (I : TwoPathInterferometer) :
    armAndPhaseProjection I.swap = armAndPhaseProjection I := by
  exact forgetArmLabel_swap (phaseProjection I)

/-- The conjugation orbit of the correlation on the first quotient. -/
def phaseReducedCorrelationOrbit (x : PhaseReducedTwoPath) : Sym2 ℂ :=
  s(phaseReducedCorrelation x, conj (phaseReducedCorrelation x))

@[simp]
theorem phaseReducedCorrelationOrbit_swap (x : PhaseReducedTwoPath) :
    phaseReducedCorrelationOrbit (phaseReducedSwap x) =
      phaseReducedCorrelationOrbit x := by
  simp [phaseReducedCorrelationOrbit, Sym2.eq_swap]

/-- The unordered correlation orbit descends through both quotient stages. -/
def armAndPhaseReducedCorrelationOrbit :
    ArmAndPhaseReducedTwoPath → Sym2 ℂ :=
  Quotient.lift phaseReducedCorrelationOrbit (by
    intro x y h
    rcases h with h | h
    · exact congrArg phaseReducedCorrelationOrbit h
    · rw [h, phaseReducedCorrelationOrbit_swap])

@[simp]
theorem armAndPhaseReducedCorrelationOrbit_projection
    (I : TwoPathInterferometer) :
    armAndPhaseReducedCorrelationOrbit (armAndPhaseProjection I) =
      s(I.crossCorrelation, conj I.crossCorrelation) :=
  rfl

end


end ConeGauge
end LeanPlayground

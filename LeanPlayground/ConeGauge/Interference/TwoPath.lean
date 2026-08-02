/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Ring

/-!
# Two-path interference

This module records the ordered arm amplitudes of a two-path interferometer
and their gauge-invariant cross correlation `C = conj a * b`.

Three notions that all have zero imaginary part are kept distinct:

* `CorrelationAbsent`: `C = 0`;
* `AtCorrelationPhaseOrigin`: `C` is nonzero and has phase zero;
* `AtCorrelationImaginaryOrigin`: `C.im = 0`.

The explicit nonzero guard in `AtCorrelationPhaseOrigin` is essential because
Mathlib, conventionally, has `Complex.arg 0 = 0`.
-/

namespace LeanPlayground
namespace ConeGauge

noncomputable section

open scoped ComplexConjugate

/-- Ordered complex amplitudes in a two-path interferometer. -/
@[ext]
structure TwoPathInterferometer where
  arm₀ : ℂ
  arm₁ : ℂ
deriving DecidableEq

namespace TwoPathInterferometer

open Complex

/-- Exchange the two ordered arms. -/
def swap (I : TwoPathInterferometer) : TwoPathInterferometer :=
  ⟨I.arm₁, I.arm₀⟩

/-- The gauge-invariant cross correlation `C = conj a * b`. -/
def crossCorrelation (I : TwoPathInterferometer) : ℂ :=
  conj I.arm₀ * I.arm₁

/-- Squared correlation strength. -/
def correlationStrength (I : TwoPathInterferometer) : ℝ :=
  Complex.normSq I.crossCorrelation

/-- There is no two-arm cross correlation. -/
def CorrelationAbsent (I : TwoPathInterferometer) : Prop :=
  I.crossCorrelation = 0

/-- The imaginary coordinate of the cross correlation is at its origin. -/
def AtCorrelationImaginaryOrigin (I : TwoPathInterferometer) : Prop :=
  I.crossCorrelation.im = 0

/--
The nonzero correlation is at phase zero.  The nonzero guard prevents the
convention `arg 0 = 0` from identifying absence with a phase origin.
-/
def AtCorrelationPhaseOrigin (I : TwoPathInterferometer) : Prop :=
  I.crossCorrelation ≠ 0 ∧ Complex.arg I.crossCorrelation = 0

/-- Apply a common unit phase to both arms. -/
def globalPhase (I : TwoPathInterferometer) (u : Circle) :
    TwoPathInterferometer :=
  ⟨(u : ℂ) * I.arm₀, (u : ℂ) * I.arm₁⟩

@[simp]
theorem swap_arm₀ (I : TwoPathInterferometer) : I.swap.arm₀ = I.arm₁ :=
  rfl

@[simp]
theorem swap_arm₁ (I : TwoPathInterferometer) : I.swap.arm₁ = I.arm₀ :=
  rfl

@[simp]
theorem swap_swap (I : TwoPathInterferometer) : I.swap.swap = I :=
  rfl

@[simp]
theorem globalPhase_one (I : TwoPathInterferometer) :
    I.globalPhase 1 = I := by
  ext <;> simp [globalPhase]

@[simp]
theorem globalPhase_mul (I : TwoPathInterferometer) (u v : Circle) :
    (I.globalPhase u).globalPhase v = I.globalPhase (v * u) := by
  ext <;> simp [globalPhase, mul_assoc]

@[simp]
theorem swap_globalPhase (I : TwoPathInterferometer) (u : Circle) :
    (I.globalPhase u).swap = I.swap.globalPhase u :=
  rfl

@[simp]
theorem crossCorrelation_swap (I : TwoPathInterferometer) :
    I.swap.crossCorrelation = conj I.crossCorrelation := by
  simp [crossCorrelation, mul_comm]

@[simp]
theorem crossCorrelation_globalPhase (I : TwoPathInterferometer) (u : Circle) :
    (I.globalPhase u).crossCorrelation = I.crossCorrelation := by
  change conj ((u : ℂ) * I.arm₀) * ((u : ℂ) * I.arm₁) =
    conj I.arm₀ * I.arm₁
  rw [map_mul]
  have hu : conj (u : ℂ) * (u : ℂ) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self]
    simp
  calc
    (conj (u : ℂ) * conj I.arm₀) * ((u : ℂ) * I.arm₁) =
        (conj (u : ℂ) * (u : ℂ)) * (conj I.arm₀ * I.arm₁) := by
          ring
    _ = conj I.arm₀ * I.arm₁ := by rw [hu, one_mul]

theorem correlationAbsent_iff_strength_eq_zero (I : TwoPathInterferometer) :
    I.CorrelationAbsent ↔ I.correlationStrength = 0 := by
  exact Complex.normSq_eq_zero.symm

theorem atCorrelationPhaseOrigin_iff_re_pos_and_im_zero
    (I : TwoPathInterferometer) :
    I.AtCorrelationPhaseOrigin ↔
      0 < I.crossCorrelation.re ∧ I.crossCorrelation.im = 0 := by
  constructor
  · rintro ⟨hne, harg⟩
    obtain ⟨hre, him⟩ := Complex.arg_eq_zero_iff.mp harg
    refine ⟨lt_of_le_of_ne hre ?_, him⟩
    intro hre0
    apply hne
    apply Complex.ext
    · simpa using hre0.symm
    · simpa using him
  · rintro ⟨hre, him⟩
    refine ⟨?_, Complex.arg_eq_zero_iff.mpr ⟨hre.le, him⟩⟩
    intro hzero
    have : I.crossCorrelation.re = 0 := by simp [hzero]
    exact ne_of_gt hre this

theorem atCorrelationPhaseOrigin_imaginaryOrigin
    {I : TwoPathInterferometer} (h : I.AtCorrelationPhaseOrigin) :
    I.AtCorrelationImaginaryOrigin :=
  (atCorrelationPhaseOrigin_iff_re_pos_and_im_zero I).mp h |>.2

theorem atCorrelationPhaseOrigin_not_absent
    {I : TwoPathInterferometer} (h : I.AtCorrelationPhaseOrigin) :
    ¬ I.CorrelationAbsent :=
  h.1

theorem correlationAbsent_imaginaryOrigin
    {I : TwoPathInterferometer} (h : I.CorrelationAbsent) :
    I.AtCorrelationImaginaryOrigin := by
  exact congrArg Complex.im h

@[simp]
theorem correlationAbsent_swap (I : TwoPathInterferometer) :
    I.swap.CorrelationAbsent ↔ I.CorrelationAbsent := by
  simp [CorrelationAbsent]

@[simp]
theorem correlationAbsent_globalPhase (I : TwoPathInterferometer) (u : Circle) :
    (I.globalPhase u).CorrelationAbsent ↔ I.CorrelationAbsent := by
  simp [CorrelationAbsent]

@[simp]
theorem atCorrelationPhaseOrigin_swap (I : TwoPathInterferometer) :
    I.swap.AtCorrelationPhaseOrigin ↔ I.AtCorrelationPhaseOrigin := by
  rw [atCorrelationPhaseOrigin_iff_re_pos_and_im_zero,
    atCorrelationPhaseOrigin_iff_re_pos_and_im_zero]
  simp

@[simp]
theorem atCorrelationPhaseOrigin_globalPhase
    (I : TwoPathInterferometer) (u : Circle) :
    (I.globalPhase u).AtCorrelationPhaseOrigin ↔ I.AtCorrelationPhaseOrigin := by
  simp [AtCorrelationPhaseOrigin]

@[simp]
theorem atCorrelationImaginaryOrigin_swap (I : TwoPathInterferometer) :
    I.swap.AtCorrelationImaginaryOrigin ↔ I.AtCorrelationImaginaryOrigin := by
  simp [AtCorrelationImaginaryOrigin]

@[simp]
theorem atCorrelationImaginaryOrigin_globalPhase
    (I : TwoPathInterferometer) (u : Circle) :
    (I.globalPhase u).AtCorrelationImaginaryOrigin ↔
      I.AtCorrelationImaginaryOrigin := by
  simp [AtCorrelationImaginaryOrigin]

/-- A zero-correlation state: the phase is not treated as physically defined. -/
def absentExample : TwoPathInterferometer :=
  ⟨0, 1⟩

/-- A nonzero state at phase zero. -/
def phaseOriginExample : TwoPathInterferometer :=
  ⟨1, 1⟩

/-- A nonzero state at phase `π`, also on the imaginary-coordinate origin. -/
def oppositePhaseExample : TwoPathInterferometer :=
  ⟨1, -1⟩

theorem absentExample_absent : absentExample.CorrelationAbsent := by
  norm_num [absentExample, CorrelationAbsent, crossCorrelation]

theorem absentExample_not_phaseOrigin :
    ¬ absentExample.AtCorrelationPhaseOrigin := by
  exact fun h ↦ atCorrelationPhaseOrigin_not_absent h absentExample_absent

theorem phaseOriginExample_at_phaseOrigin :
    phaseOriginExample.AtCorrelationPhaseOrigin := by
  rw [atCorrelationPhaseOrigin_iff_re_pos_and_im_zero]
  norm_num [phaseOriginExample, crossCorrelation]

theorem oppositePhaseExample_imaginaryOrigin :
    oppositePhaseExample.AtCorrelationImaginaryOrigin := by
  norm_num [oppositePhaseExample, AtCorrelationImaginaryOrigin, crossCorrelation]

theorem oppositePhaseExample_not_phaseOrigin :
    ¬ oppositePhaseExample.AtCorrelationPhaseOrigin := by
  rw [atCorrelationPhaseOrigin_iff_re_pos_and_im_zero]
  norm_num [oppositePhaseExample, crossCorrelation]

end TwoPathInterferometer

end


end ConeGauge
end LeanPlayground

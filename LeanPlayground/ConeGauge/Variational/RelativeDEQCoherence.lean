/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Interference.CoherenceNullModel
import LeanPlayground.ConeGauge.Variational.RelativeDEQCocycle

/-!
# Coherence readouts for driven relative DEQs

This module reads a complex coherence from the quotient coordinate of a driven
relative DEQ.  In the intended joint-state interpretation, `Q` contains the
clock and motion degrees of freedom required for their coupled evolution.

The results are pointwise: they connect the quotient projection to exact and
quantitative rejection of an ideal scalar mean-time null model, and construct
a circle-valued phase when visibility has a positive lower bound.  They do not
assert winding, unwrapped time, monotonicity, or invariance of a visibility
safe region.
-/

namespace LeanPlayground
namespace ConeGauge

open CoherenceClock

noncomputable section

universe uP uQ uB uM

namespace DrivenRelativeDEQ

variable
    {P : Type uP} {Q : Type uQ} {B : Type uB} {M : Type uM}
    (system : DrivenRelativeDEQ P Q B M)

/--
The coherence observed after `n` updates of the external/quotient subsystem.
-/
def orbitCoherence
    (C : CoherenceReadout P Q)
    (n : ℕ) (p : P) (state : RelativeState Q B M) : ℂ :=
  C (system.quotientSystem.baseAt n p)
    (system.quotientSystem.evolve n p state.1)

/-- Visibility of the quotient coherence after `n` updates. -/
def orbitVisibility
    (C : CoherenceReadout P Q)
    (n : ℕ) (p : P) (state : RelativeState Q B M) : ℝ :=
  visibility C (system.quotientSystem.baseAt n p)
    (system.quotientSystem.evolve n p state.1)

/--
Reading coherence through the quotient evolution agrees with evolving the full
triangular state and then projecting to its quotient coordinate.
-/
theorem orbitCoherence_eq_full_evolve
    (C : CoherenceReadout P Q)
    (n : ℕ) (p : P) (state : RelativeState Q B M) :
    system.orbitCoherence C n p state =
      C (system.toDrivenSystem.baseAt n p)
        (system.toDrivenSystem.evolve n p state).1 := by
  rw [orbitCoherence, system.evolve_fst]
  rfl

theorem orbitVisibility_eq_norm_orbitCoherence
    (C : CoherenceReadout P Q)
    (n : ℕ) (p : P) (state : RelativeState Q B M) :
    system.orbitVisibility C n p state =
      ‖system.orbitCoherence C n p state‖ :=
  rfl

/--
Visibility below one along a relative-DEQ orbit rejects every deterministic
ideal mean-time prediction at that observation point.
-/
theorem orbit_rejects_ideal_null_of_visibility_lt_one
    (C : CoherenceReadout P Q)
    (n : ℕ) (p : P) (state : RelativeState Q B M) (ω : ℝ)
    (h : system.orbitVisibility C n p state < 1) :
    RejectsNull (idealMeanTimeNull ω)
      (system.orbitCoherence C n p state) := by
  apply rejectsNull_of_norm_lt_one (idealMeanTimeNull_isUnitModulus ω)
  simpa [system.orbitVisibility_eq_norm_orbitCoherence C n p state] using h

/--
A pointwise visibility deficit gives a uniform distance from all predictions
of the ideal mean-time null model.
-/
theorem orbit_separated_from_ideal_null
    (C : CoherenceReadout P Q)
    (n : ℕ) (p : P) (state : RelativeState Q B M)
    (ω δ : ℝ)
    (h : system.orbitVisibility C n p state ≤ 1 - δ) :
    IsSeparatedFromNull (idealMeanTimeNull ω) δ
      (system.orbitCoherence C n p state) := by
  apply separatedFromNull_of_norm_le_one_sub
    (idealMeanTimeNull_isUnitModulus ω)
  simpa [system.orbitVisibility_eq_norm_orbitCoherence C n p state] using h

/-- A positive orbit visibility threshold rules out zero orbit coherence. -/
theorem orbitCoherence_ne_zero_of_reliable
    (C : CoherenceReadout P Q)
    (n : ℕ) (p : P) (state : RelativeState Q B M)
    (vMin : ℝ) (hvMin : 0 < vMin)
    (hvisibility : vMin ≤ system.orbitVisibility C n p state) :
    system.orbitCoherence C n p state ≠ 0 := by
  intro hzero
  have hle : vMin ≤ 0 := by
    simpa [system.orbitVisibility_eq_norm_orbitCoherence C n p state,
      hzero] using hvisibility
  exact (not_lt_of_ge hle) hvMin

/-- The circle-valued phase of a reliably visible relative-DEQ observation. -/
def orbitPhase
    (C : CoherenceReadout P Q)
    (n : ℕ) (p : P) (state : RelativeState Q B M)
    (vMin : ℝ) (hvMin : 0 < vMin)
    (hvisibility : vMin ≤ system.orbitVisibility C n p state) : Circle :=
  normalizedPhase (system.orbitCoherence C n p state)
    (system.orbitCoherence_ne_zero_of_reliable C n p state
      vMin hvMin hvisibility)

@[simp, norm_cast]
theorem orbitPhase_coe
    (C : CoherenceReadout P Q)
    (n : ℕ) (p : P) (state : RelativeState Q B M)
    (vMin : ℝ) (hvMin : 0 < vMin)
    (hvisibility : vMin ≤ system.orbitVisibility C n p state) :
    (system.orbitPhase C n p state vMin hvMin hvisibility : ℂ) =
      system.orbitCoherence C n p state /
        ‖system.orbitCoherence C n p state‖ :=
  rfl

/--
Existence form of reliable orbit phase construction, matching the statement
that a positive visibility lower bound makes phase readout possible.
-/
theorem orbit_phase_of_reliable
    (C : CoherenceReadout P Q)
    (n : ℕ) (p : P) (state : RelativeState Q B M)
    (vMin : ℝ) (hvMin : 0 < vMin)
    (hvisibility : vMin ≤ system.orbitVisibility C n p state) :
    ∃ phase : Circle,
      (phase : ℂ) =
        system.orbitCoherence C n p state /
          ‖system.orbitCoherence C n p state‖ :=
  ⟨system.orbitPhase C n p state vMin hvMin hvisibility,
    system.orbitPhase_coe C n p state vMin hvMin hvisibility⟩

section Examples

private def identityRelativeDEQ :
    DrivenRelativeDEQ Unit ℂ Unit Unit where
  baseStep := id
  quotientStep := fun _ q => q
  branchStep := fun _ _ b => b
  historyStep := fun _ _ _ m => m

private def identityCoherence : CoherenceReadout Unit ℂ :=
  fun _ q => q

example (n : ℕ) (state : RelativeState ℂ Unit Unit) :
    identityRelativeDEQ.orbitCoherence identityCoherence n () state =
      identityCoherence
        (identityRelativeDEQ.toDrivenSystem.baseAt n ())
        (identityRelativeDEQ.toDrivenSystem.evolve n () state).1 :=
  identityRelativeDEQ.orbitCoherence_eq_full_evolve
    identityCoherence n () state

example (ω : ℝ) :
    RejectsNull (idealMeanTimeNull ω)
      (identityRelativeDEQ.orbitCoherence identityCoherence 0 ()
        ((1 / 2 : ℂ), (), ())) := by
  apply identityRelativeDEQ.orbit_rejects_ideal_null_of_visibility_lt_one
  norm_num [orbitVisibility, visibility, identityCoherence, Complex.norm_def]

end Examples

end DrivenRelativeDEQ
end
end ConeGauge
end LeanPlayground

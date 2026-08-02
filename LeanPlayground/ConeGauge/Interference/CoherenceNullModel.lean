/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic

/-!
# Coherence readouts and ideal mean-time null models

This module separates four pointwise claims that precede any assertion that an
internal time has emerged:

* a complex coherence can have visibility strictly below one;
* such a coherence is not reproduced by a deterministic unit-modulus
  mean-time null model;
* a quantitative visibility deficit gives a quantitative distance from that
  null model;
* a positive visibility threshold makes normalization to a circle-valued phase
  well-defined.

External non-factorization is also recorded explicitly.  It is relative to the
declared external type `P`: it says that the readout cannot be a function of
`P` alone.  It does not by itself assert clock monotonicity, winding, an
unwrapped time, or physical entanglement.
-/

namespace LeanPlayground
namespace ConeGauge
namespace CoherenceClock

noncomputable section

universe uP uQ uO

/-- A parameter-dependent complex readout of an internal state. -/
abbrev CoherenceReadout (P : Type uP) (Q : Type uQ) :=
  P → Q → ℂ

/-- The magnitude of a complex coherence readout. -/
def visibility
    (C : CoherenceReadout P Q) (p : P) (q : Q) : ℝ :=
  ‖C p q‖

/--
A coherence readout is normalized when every value lies in the closed unit
disc.  This is a predicate rather than an unconditional global assumption.
-/
def IsNormalized (C : CoherenceReadout P Q) : Prop :=
  ∀ p q, visibility C p q ≤ 1

/--
The readout is reliable at `(p, q)` with threshold `vMin` when that threshold
is positive and does not exceed the visibility.
-/
def IsReliableAt
    (C : CoherenceReadout P Q)
    (vMin : ℝ) (p : P) (q : Q) : Prop :=
  0 < vMin ∧ vMin ≤ visibility C p q

/-- Normalize a nonzero complex number to a point of the unit circle. -/
def normalizedPhase (z : ℂ) (hz : z ≠ 0) : Circle where
  val := z / ‖z‖
  property := by
    simp [Submonoid.unitSphere, norm_ne_zero_iff.mpr hz]

@[simp, norm_cast]
theorem normalizedPhase_coe (z : ℂ) (hz : z ≠ 0) :
    (normalizedPhase z hz : ℂ) = z / ‖z‖ :=
  rfl

@[simp]
theorem normalizedPhase_norm (z : ℂ) (hz : z ≠ 0) :
    ‖(normalizedPhase z hz : ℂ)‖ = 1 :=
  Circle.norm_coe _

/-- A positive visibility lower bound rules out zero coherence. -/
theorem coherence_ne_zero_of_reliable
    {C : CoherenceReadout P Q} {vMin : ℝ} {p : P} {q : Q}
    (h : IsReliableAt C vMin p q) :
    C p q ≠ 0 := by
  intro hzero
  have hle : vMin ≤ 0 := by
    simpa [visibility, hzero] using h.2
  exact (not_lt_of_ge hle) h.1

/-- The circle-valued phase read at a point with reliable coherence. -/
def phaseAt
    (C : CoherenceReadout P Q) (vMin : ℝ) (p : P) (q : Q)
    (h : IsReliableAt C vMin p q) : Circle :=
  normalizedPhase (C p q) (coherence_ne_zero_of_reliable h)

@[simp, norm_cast]
theorem phaseAt_coe
    (C : CoherenceReadout P Q) (vMin : ℝ) (p : P) (q : Q)
    (h : IsReliableAt C vMin p q) :
    (phaseAt C vMin p q h : ℂ) = C p q / ‖C p q‖ :=
  rfl

/-- A scalar mean-time null model predicts one complex value for each time. -/
abbrev MeanTimeNullModel :=
  ℝ → ℂ

/-- An ideal null model has unit-modulus output at every scalar time. -/
def IsUnitModulusNull (N : MeanTimeNullModel) : Prop :=
  ∀ τ, ‖N τ‖ = 1

/--
The deterministic ideal mean-time prediction with angular frequency `ω`.
Using `Circle.exp` records unit modulus in the construction itself.
-/
def idealMeanTimeNull (ω τ : ℝ) : ℂ :=
  (Circle.exp (-(ω * τ)) : ℂ)

/-- An observation is exactly reproduced by some scalar time in the null model. -/
def NullReproducible
    (N : MeanTimeNullModel) (observed : ℂ) : Prop :=
  ∃ τ, N τ = observed

/-- Exact rejection of a scalar-time null model. -/
def RejectsNull
    (N : MeanTimeNullModel) (observed : ℂ) : Prop :=
  ¬ NullReproducible N observed

/--
Every output of the null model is at least `δ` away from the observation.
This avoids introducing an infimum merely to state a usable separation
certificate.
-/
def IsSeparatedFromNull
    (N : MeanTimeNullModel) (δ : ℝ) (observed : ℂ) : Prop :=
  ∀ τ, δ ≤ dist observed (N τ)

@[simp]
theorem idealMeanTimeNull_norm (ω τ : ℝ) :
    ‖idealMeanTimeNull ω τ‖ = 1 := by
  exact Circle.norm_coe (Circle.exp (-(ω * τ)))

theorem idealMeanTimeNull_isUnitModulus (ω : ℝ) :
    IsUnitModulusNull (idealMeanTimeNull ω) :=
  idealMeanTimeNull_norm ω

/--
A value of norm strictly below one cannot be reproduced by a unit-modulus
scalar-time null model.
-/
theorem rejectsNull_of_norm_lt_one
    {N : MeanTimeNullModel} {z : ℂ}
    (hN : IsUnitModulusNull N) (hz : ‖z‖ < 1) :
    RejectsNull N z := by
  rintro ⟨τ, hτ⟩
  have hnorm := hN τ
  rw [hτ] at hnorm
  exact (ne_of_lt hz) hnorm

/-- Readout specialization of `rejectsNull_of_norm_lt_one`. -/
theorem rejects_idealMeanTimeNull_of_visibility_lt_one
    {C : CoherenceReadout P Q} {p : P} {q : Q} {ω : ℝ}
    (h : visibility C p q < 1) :
    RejectsNull (idealMeanTimeNull ω) (C p q) :=
  rejectsNull_of_norm_lt_one (idealMeanTimeNull_isUnitModulus ω) h

/--
A visibility deficit bounds the distance from every prediction of a
unit-modulus null model.
-/
theorem separatedFromNull_of_norm_le_one_sub
    {N : MeanTimeNullModel} {δ : ℝ} {z : ℂ}
    (hN : IsUnitModulusNull N) (hz : ‖z‖ ≤ 1 - δ) :
    IsSeparatedFromNull N δ z := by
  intro τ
  have hreverse : ‖N τ‖ - ‖z‖ ≤ dist z (N τ) := by
    rw [dist_comm, dist_eq_norm]
    exact norm_sub_norm_le (N τ) z
  rw [hN τ] at hreverse
  linarith

/-- Readout specialization of the quantitative unit-modulus separation bound. -/
theorem separated_idealMeanTimeNull_of_visibility_le_one_sub
    {C : CoherenceReadout P Q} {p : P} {q : Q} {ω δ : ℝ}
    (h : visibility C p q ≤ 1 - δ) :
    IsSeparatedFromNull (idealMeanTimeNull ω) δ (C p q) :=
  separatedFromNull_of_norm_le_one_sub
    (idealMeanTimeNull_isUnitModulus ω) h

/-- Positive quantitative separation implies exact null rejection. -/
theorem rejectsNull_of_positive_separation
    {N : MeanTimeNullModel} {δ : ℝ} {z : ℂ}
    (hδ : 0 < δ) (hsep : IsSeparatedFromNull N δ z) :
    RejectsNull N z := by
  rintro ⟨τ, hτ⟩
  have h := hsep τ
  rw [hτ, dist_self] at h
  exact (not_lt_of_ge h) hδ

/-- A readout factors through the external state when it ignores `q`. -/
def FactorsThroughExternal
    (readout : P → Q → O) : Prop :=
  ∃ g : P → O, ∀ p q, readout p q = g p

/-- The readout is not a function of the declared external state alone. -/
def DoesNotFactorThroughExternal
    (readout : P → Q → O) : Prop :=
  ¬ FactorsThroughExternal readout

/--
Two different readings at the same external state witness failure to factor
through that external state.
-/
theorem not_factorsThroughExternal_of_ne
    {readout : P → Q → O} {p : P} {q₁ q₂ : Q}
    (h : readout p q₁ ≠ readout p q₂) :
    DoesNotFactorThroughExternal readout := by
  rintro ⟨g, hg⟩
  apply h
  exact (hg p q₁).trans (hg p q₂).symm

section Examples

private def identityCoherence : CoherenceReadout Unit ℂ :=
  fun _ q => q

example (ω : ℝ) :
    RejectsNull (idealMeanTimeNull ω) (1 / 2 : ℂ) := by
  apply rejectsNull_of_norm_lt_one (idealMeanTimeNull_isUnitModulus ω)
  norm_num

example (ω : ℝ) :
    IsSeparatedFromNull
      (idealMeanTimeNull ω) (1 / 2 : ℝ) (1 / 2 : ℂ) := by
  apply separatedFromNull_of_norm_le_one_sub
    (idealMeanTimeNull_isUnitModulus ω)
  norm_num

example :
    DoesNotFactorThroughExternal identityCoherence := by
  apply not_factorsThroughExternal_of_ne
    (p := ()) (q₁ := (0 : ℂ)) (q₂ := 1)
  norm_num [identityCoherence]

example :
    IsReliableAt identityCoherence (1 / 4 : ℝ) () (Complex.I / 2) := by
  constructor
  · norm_num
  · norm_num [visibility, identityCoherence, Complex.norm_def]

example
    (h : IsReliableAt identityCoherence (1 / 4 : ℝ) () (Complex.I / 2)) :
    Circle :=
  phaseAt identityCoherence (1 / 4 : ℝ) () (Complex.I / 2) h

end Examples

end

end CoherenceClock
end ConeGauge
end LeanPlayground

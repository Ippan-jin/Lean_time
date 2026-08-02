/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Entropy.TransitionState

/-!
# Reality conditions for pseudo entropy

These lemmas isolate the elementary relationship between real pseudo entropy
and the origin of the internal-time reading.  They are deliberately independent
of internal components, holonomy, clock existence, and non-Hermiticity
assumptions.
-/

namespace LeanPlayground
namespace ConeGauge

/-- The pseudo entropy has zero imaginary part. -/
def IsRealPseudoEntropy (τ : TransitionState) : Prop :=
  τ.pseudoEntropy.im = 0

/-- Compatibility alias: zero is a coordinate origin, not absence of time. -/
@[deprecated AtInternalTimeOrigin (since := "2026-07-22")]
abbrev NoInternalTime (τ : TransitionState) : Prop :=
  AtInternalTimeOrigin τ

/--
The pseudo entropy has a nonzero real part.

This records a real pseudo-entropy scale independently of the internal-time
reading, which is tied only to the imaginary part in this Level 0
formalization.
-/
def HasRealPseudoEntropyScale (τ : TransitionState) : Prop :=
  τ.pseudoEntropy.re ≠ 0

theorem hasRealPseudoEntropyScale_iff_pseudoEntropy_re_ne_zero
    (τ : TransitionState) :
    HasRealPseudoEntropyScale τ ↔ τ.pseudoEntropy.re ≠ 0 :=
  Iff.rfl

theorem isRealPseudoEntropy_iff_atInternalTimeOrigin (τ : TransitionState) :
    IsRealPseudoEntropy τ ↔ AtInternalTimeOrigin τ :=
  Iff.rfl

theorem isRealPseudoEntropy_atInternalTimeOrigin {τ : TransitionState}
    (h : IsRealPseudoEntropy τ) : AtInternalTimeOrigin τ :=
  (isRealPseudoEntropy_iff_atInternalTimeOrigin τ).mp h

theorem atInternalTimeOrigin_isRealPseudoEntropy {τ : TransitionState}
    (h : AtInternalTimeOrigin τ) : IsRealPseudoEntropy τ :=
  (isRealPseudoEntropy_iff_atInternalTimeOrigin τ).mpr h

theorem atInternalTimeOrigin_not_hasNonzeroInternalTimeReading
    {τ : TransitionState} (h : AtInternalTimeOrigin τ) :
    ¬ HasNonzeroInternalTimeReading τ := by
  intro hne
  exact hne h

theorem hasNonzeroInternalTimeReading_not_atInternalTimeOrigin
    {τ : TransitionState} (h : HasNonzeroInternalTimeReading τ) :
    ¬ AtInternalTimeOrigin τ :=
  h

theorem hasNonzeroInternalTimeReading_not_isRealPseudoEntropy
    {τ : TransitionState} (h : HasNonzeroInternalTimeReading τ) :
    ¬ IsRealPseudoEntropy τ := by
  intro hreal
  exact h (isRealPseudoEntropy_atInternalTimeOrigin hreal)

theorem hasNonzeroInternalTimeReading_of_not_isRealPseudoEntropy
    {τ : TransitionState} (h : ¬ IsRealPseudoEntropy τ) :
    HasNonzeroInternalTimeReading τ := by
  intro him
  exact h (atInternalTimeOrigin_isRealPseudoEntropy him)

@[deprecated isRealPseudoEntropy_iff_atInternalTimeOrigin
  (since := "2026-07-22")]
theorem isRealPseudoEntropy_iff_internalTime_eq_zero (τ : TransitionState) :
    IsRealPseudoEntropy τ ↔ InternalTimeReading τ = 0 :=
  isRealPseudoEntropy_iff_atInternalTimeOrigin τ

@[deprecated isRealPseudoEntropy_iff_atInternalTimeOrigin
  (since := "2026-07-22")]
theorem noInternalTime_iff_internalTime_eq_zero (τ : TransitionState) :
    AtInternalTimeOrigin τ ↔ InternalTimeReading τ = 0 :=
  Iff.rfl

@[deprecated isRealPseudoEntropy_atInternalTimeOrigin
  (since := "2026-07-22")]
theorem isRealPseudoEntropy_noInternalTime {τ : TransitionState}
    (h : IsRealPseudoEntropy τ) : AtInternalTimeOrigin τ :=
  isRealPseudoEntropy_atInternalTimeOrigin h

@[deprecated hasNonzeroInternalTimeReading_not_isRealPseudoEntropy
  (since := "2026-07-22")]
theorem hasInternalTime_not_isRealPseudoEntropy {τ : TransitionState}
    (h : HasNonzeroInternalTimeReading τ) : ¬ IsRealPseudoEntropy τ :=
  hasNonzeroInternalTimeReading_not_isRealPseudoEntropy h

@[deprecated hasNonzeroInternalTimeReading_not_isRealPseudoEntropy
  (since := "2026-07-22")]
theorem not_isRealPseudoEntropy_of_internalTime_ne_zero {τ : TransitionState}
    (h : InternalTimeReading τ ≠ 0) : ¬ IsRealPseudoEntropy τ :=
  hasNonzeroInternalTimeReading_not_isRealPseudoEntropy h

@[deprecated hasNonzeroInternalTimeReading_of_not_isRealPseudoEntropy
  (since := "2026-07-22")]
theorem hasInternalTime_of_not_isRealPseudoEntropy {τ : TransitionState}
    (h : ¬ IsRealPseudoEntropy τ) : HasNonzeroInternalTimeReading τ :=
  hasNonzeroInternalTimeReading_of_not_isRealPseudoEntropy h

end ConeGauge
end LeanPlayground

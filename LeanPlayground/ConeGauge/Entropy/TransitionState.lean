/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Data.Complex.Basic
import LeanPlayground.ConeGauge.Gauge.GaugeVelocity

/-!
# Transition states and internal-time readings

The imaginary part of pseudo entropy is formalized as a designated
internal-time reading.  A zero reading is its chosen scalar origin, not by
itself the absence of time.  This file intentionally establishes neither a
global state-space coordinate nor a progressing clock; those are separate
layers requiring additional structure.
-/

namespace LeanPlayground
namespace ConeGauge

/-- A Level 0 transition state with an abstract non-Hermitian flag. -/
structure TransitionState where
  nonHermitian : Prop
  pseudoEntropy : ℂ

/-- The designated internal-time reading extracted from pseudo entropy. -/
def InternalTimeReading (τ : TransitionState) : ℝ :=
  τ.pseudoEntropy.im

/-- The designated internal-time reading is at its chosen scalar origin. -/
def AtInternalTimeOrigin (τ : TransitionState) : Prop :=
  InternalTimeReading τ = 0

/-- The internal-time reading is displaced from its chosen origin. -/
def HasNonzeroInternalTimeReading (τ : TransitionState) : Prop :=
  InternalTimeReading τ ≠ 0

/-- Compatibility alias for the former name of `InternalTimeReading`. -/
@[deprecated InternalTimeReading (since := "2026-07-22")]
abbrev InternalTime (τ : TransitionState) : ℝ :=
  InternalTimeReading τ

/-- Compatibility alias: this means a nonzero reading, not clock existence. -/
@[deprecated HasNonzeroInternalTimeReading (since := "2026-07-22")]
abbrev HasInternalTime (τ : TransitionState) : Prop :=
  HasNonzeroInternalTimeReading τ

theorem internalTimeReading_eq_pseudoEntropy_im (τ : TransitionState) :
    InternalTimeReading τ = τ.pseudoEntropy.im :=
  rfl

theorem atInternalTimeOrigin_iff_pseudoEntropy_im_eq_zero
    (τ : TransitionState) :
    AtInternalTimeOrigin τ ↔ τ.pseudoEntropy.im = 0 :=
  Iff.rfl

theorem hasNonzeroInternalTimeReading_iff_pseudoEntropy_im_ne_zero
    (τ : TransitionState) :
    HasNonzeroInternalTimeReading τ ↔ τ.pseudoEntropy.im ≠ 0 :=
  Iff.rfl

@[deprecated internalTimeReading_eq_pseudoEntropy_im (since := "2026-07-22")]
theorem internalTime_eq_pseudoEntropy_im (τ : TransitionState) :
    InternalTimeReading τ = τ.pseudoEntropy.im :=
  internalTimeReading_eq_pseudoEntropy_im τ

@[deprecated hasNonzeroInternalTimeReading_iff_pseudoEntropy_im_ne_zero
  (since := "2026-07-22")]
theorem hasInternalTime_iff_pseudoEntropy_im_ne_zero (τ : TransitionState) :
    HasNonzeroInternalTimeReading τ ↔ τ.pseudoEntropy.im ≠ 0 :=
  hasNonzeroInternalTimeReading_iff_pseudoEntropy_im_ne_zero τ

@[deprecated hasNonzeroInternalTimeReading_iff_pseudoEntropy_im_ne_zero
  (since := "2026-07-22")]
theorem has_internal_time_iff_im_ne_zero (τ : TransitionState) :
    HasNonzeroInternalTimeReading τ ↔ τ.pseudoEntropy.im ≠ 0 :=
  hasNonzeroInternalTimeReading_iff_pseudoEntropy_im_ne_zero τ

/--
Model relation: an internal component may be postulated to imply
non-Hermitian transition behavior.

This is an assumption shape, not a theorem of the Level 0 formalization.
-/
def MayContributeToNonHermiticity {𝓨 : InternalSpace}
    (v : GaugeVelocity 𝓨) (τ : TransitionState) : Prop :=
  v.hasInternalComponent → τ.nonHermitian

/--
Stronger model assumption bundling the ingredients needed for a nonzero
internal-time reading.  This is not derivable from `hasInternalComponent`
alone and supplies neither a global coordinate nor a progressing clock.
-/
def NonzeroInternalTimeReadingAssumption {𝓨 : InternalSpace}
    (v : GaugeVelocity 𝓨) (τ : TransitionState) : Prop :=
  v.hasInternalComponent ∧ τ.nonHermitian ∧ HasNonzeroInternalTimeReading τ

/-- Compatibility alias for the former assumption name. -/
@[deprecated NonzeroInternalTimeReadingAssumption (since := "2026-07-22")]
abbrev InternalTimeAssumption {𝓨 : InternalSpace}
    (v : GaugeVelocity 𝓨) (τ : TransitionState) : Prop :=
  NonzeroInternalTimeReadingAssumption v τ

theorem nonzero_internal_time_reading_assumption_has_nonzero_reading
    {𝓨 : InternalSpace} {v : GaugeVelocity 𝓨} {τ : TransitionState}
    (h : NonzeroInternalTimeReadingAssumption v τ) :
    HasNonzeroInternalTimeReading τ :=
  h.2.2

theorem nonzero_internal_time_reading_assumption_nonHermitian
    {𝓨 : InternalSpace} {v : GaugeVelocity 𝓨} {τ : TransitionState}
    (h : NonzeroInternalTimeReadingAssumption v τ) : τ.nonHermitian :=
  h.2.1

@[deprecated nonzero_internal_time_reading_assumption_has_nonzero_reading
  (since := "2026-07-22")]
theorem internal_time_assumption_has_nonzero_internal_time_reading
    {𝓨 : InternalSpace} {v : GaugeVelocity 𝓨} {τ : TransitionState}
    (h : NonzeroInternalTimeReadingAssumption v τ) :
    HasNonzeroInternalTimeReading τ :=
  h.2.2

@[deprecated nonzero_internal_time_reading_assumption_has_nonzero_reading
  (since := "2026-07-22")]
theorem internal_time_assumption_has_internal_time {𝓨 : InternalSpace}
    {v : GaugeVelocity 𝓨} {τ : TransitionState}
    (h : NonzeroInternalTimeReadingAssumption v τ) :
    HasNonzeroInternalTimeReading τ :=
  h.2.2

@[deprecated nonzero_internal_time_reading_assumption_nonHermitian
  (since := "2026-07-22")]
theorem internal_time_assumption_nonHermitian {𝓨 : InternalSpace}
    {v : GaugeVelocity 𝓨} {τ : TransitionState}
    (h : NonzeroInternalTimeReadingAssumption v τ) : τ.nonHermitian :=
  h.2.1

end ConeGauge
end LeanPlayground

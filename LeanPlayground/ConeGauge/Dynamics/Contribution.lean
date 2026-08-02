/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Entropy.TransitionState

/-!
# Internal components and transition-state assumptions

This file keeps the Level 0 causal structure modest: an internal component can
be connected to non-Hermitian transition behavior by an explicit model
assumption, but a nonzero internal-time reading remains a separate condition.
-/

namespace LeanPlayground
namespace ConeGauge

/--
An explicit model package saying that the internal component of `v` contributes
to non-Hermitian transition behavior for `τ`.

It intentionally does not include `HasNonzeroInternalTimeReading τ`.
-/
structure NonHermitianContribution {𝓘 : InternalSpace}
    (v : GaugeVelocity 𝓘) (τ : TransitionState) where
  hasInternal : v.hasInternalComponent
  contributes : MayContributeToNonHermiticity v τ

theorem NonHermitianContribution.nonHermitian {𝓘 : InternalSpace}
    {v : GaugeVelocity 𝓘} {τ : TransitionState}
    (h : NonHermitianContribution v τ) : τ.nonHermitian :=
  h.contributes h.hasInternal

/--
An explicit model package for the stronger case where a transition also has a
nonzero internal-time reading.
-/
structure NonzeroInternalTimeReadingContribution {𝓘 : InternalSpace}
    (v : GaugeVelocity 𝓘) (τ : TransitionState) where
  nonHermitianContribution : NonHermitianContribution v τ
  hasNonzeroInternalTimeReading : HasNonzeroInternalTimeReading τ

theorem NonzeroInternalTimeReadingContribution.nonHermitian {𝓘 : InternalSpace}
    {v : GaugeVelocity 𝓘} {τ : TransitionState}
    (h : NonzeroInternalTimeReadingContribution v τ) : τ.nonHermitian :=
  h.nonHermitianContribution.nonHermitian

theorem NonzeroInternalTimeReadingContribution.to_assumption {𝓘 : InternalSpace}
    {v : GaugeVelocity 𝓘} {τ : TransitionState}
    (h : NonzeroInternalTimeReadingContribution v τ) :
    NonzeroInternalTimeReadingAssumption v τ := by
  exact ⟨h.nonHermitianContribution.hasInternal,
    h.nonHermitian, h.hasNonzeroInternalTimeReading⟩

@[deprecated NonzeroInternalTimeReadingContribution (since := "2026-07-22")]
abbrev InternalTimeContribution {𝓘 : InternalSpace}
    (v : GaugeVelocity 𝓘) (τ : TransitionState) :=
  NonzeroInternalTimeReadingContribution v τ

@[deprecated NonzeroInternalTimeReadingContribution.nonHermitian
    (since := "2026-07-22")]
theorem InternalTimeContribution.nonHermitian {𝓘 : InternalSpace}
    {v : GaugeVelocity 𝓘} {τ : TransitionState}
    (h : NonzeroInternalTimeReadingContribution v τ) : τ.nonHermitian :=
  h.nonHermitianContribution.nonHermitian

@[deprecated NonzeroInternalTimeReadingContribution.hasNonzeroInternalTimeReading
    (since := "2026-07-22")]
theorem InternalTimeContribution.hasInternalTime {𝓘 : InternalSpace}
    {v : GaugeVelocity 𝓘} {τ : TransitionState}
    (h : NonzeroInternalTimeReadingContribution v τ) :
    HasNonzeroInternalTimeReading τ :=
  h.hasNonzeroInternalTimeReading

@[deprecated NonzeroInternalTimeReadingContribution.to_assumption
    (since := "2026-07-22")]
theorem InternalTimeContribution.to_assumption {𝓘 : InternalSpace}
    {v : GaugeVelocity 𝓘} {τ : TransitionState}
    (h : NonzeroInternalTimeReadingContribution v τ) :
    NonzeroInternalTimeReadingAssumption v τ :=
  NonzeroInternalTimeReadingContribution.to_assumption h

end ConeGauge
end LeanPlayground

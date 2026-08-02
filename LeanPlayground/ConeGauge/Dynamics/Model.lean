/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Dynamics.Contribution

/-!
# Cone-gauge toy models

This file bundles a real speed scale, an internal-component velocity, and a
transition state.  The bundle itself is intentionally weak: non-Hermiticity and
nonzero internal-time readings appear only through explicit assumptions.
-/

namespace LeanPlayground
namespace ConeGauge

/-- A Level 0 cone-gauge toy model over an internal space. -/
structure ConeGaugeModel (𝓘 : InternalSpace) where
  speeds : Speeds
  velocity : GaugeVelocity 𝓘
  transition : TransitionState

namespace ConeGaugeModel

/-- The model velocity lies in the gauge intermediate region. -/
def IsIntermediate {𝓘 : InternalSpace} (M : ConeGaugeModel 𝓘) : Prop :=
  GaugeIntermediateRegion M.speeds M.velocity

/-- The model velocity lies in the strict relativistic cone. -/
def IsTimelike {𝓘 : InternalSpace} (M : ConeGaugeModel 𝓘) : Prop :=
  GaugeTimelikeCone M.speeds M.velocity

/-- The model includes an explicit contribution-to-non-Hermiticity assumption. -/
def HasNonHermitianContribution {𝓘 : InternalSpace}
    (M : ConeGaugeModel 𝓘) : Prop :=
  NonHermitianContribution M.velocity M.transition

/-- The model includes an explicit nonzero internal-time-reading contribution. -/
def HasNonzeroInternalTimeReadingContribution {𝓘 : InternalSpace}
    (M : ConeGaugeModel 𝓘) : Prop :=
  NonzeroInternalTimeReadingContribution M.velocity M.transition

theorem intermediate_inside_timelike {𝓘 : InternalSpace}
    {M : ConeGaugeModel 𝓘} (h : M.IsIntermediate) : M.IsTimelike :=
  gauge_intermediate_inside_timelike h

theorem intermediate_has_internal_component {𝓘 : InternalSpace}
    {M : ConeGaugeModel 𝓘} (h : M.IsIntermediate) :
    M.velocity.hasInternalComponent :=
  gauge_intermediate_has_internal_component h

theorem nonHermitian_of_contribution {𝓘 : InternalSpace}
    {M : ConeGaugeModel 𝓘} (h : M.HasNonHermitianContribution) :
    M.transition.nonHermitian :=
  h.nonHermitian

theorem hasNonzeroInternalTimeReading_of_contribution {𝓘 : InternalSpace}
    {M : ConeGaugeModel 𝓘} (h : M.HasNonzeroInternalTimeReadingContribution) :
    HasNonzeroInternalTimeReading M.transition :=
  h.hasNonzeroInternalTimeReading

theorem nonHermitian_of_nonzeroInternalTimeReadingContribution {𝓘 : InternalSpace}
    {M : ConeGaugeModel 𝓘} (h : M.HasNonzeroInternalTimeReadingContribution) :
    M.transition.nonHermitian :=
  h.nonHermitian

theorem nonzeroInternalTimeReadingAssumption_of_contribution
    {𝓘 : InternalSpace}
    {M : ConeGaugeModel 𝓘} (h : M.HasNonzeroInternalTimeReadingContribution) :
    NonzeroInternalTimeReadingAssumption M.velocity M.transition :=
  h.to_assumption

@[deprecated HasNonzeroInternalTimeReadingContribution (since := "2026-07-22")]
abbrev HasInternalTimeContribution {𝓘 : InternalSpace}
    (M : ConeGaugeModel 𝓘) : Prop :=
  M.HasNonzeroInternalTimeReadingContribution

@[deprecated hasNonzeroInternalTimeReading_of_contribution (since := "2026-07-22")]
theorem hasInternalTime_of_internalTimeContribution {𝓘 : InternalSpace}
    {M : ConeGaugeModel 𝓘} (h : M.HasNonzeroInternalTimeReadingContribution) :
    HasNonzeroInternalTimeReading M.transition :=
  M.hasNonzeroInternalTimeReading_of_contribution h

@[deprecated nonHermitian_of_nonzeroInternalTimeReadingContribution
    (since := "2026-07-22")]
theorem nonHermitian_of_internalTimeContribution {𝓘 : InternalSpace}
    {M : ConeGaugeModel 𝓘} (h : M.HasNonzeroInternalTimeReadingContribution) :
    M.transition.nonHermitian :=
  M.nonHermitian_of_nonzeroInternalTimeReadingContribution h

@[deprecated nonzeroInternalTimeReadingAssumption_of_contribution
    (since := "2026-07-22")]
theorem internalTimeAssumption_of_internalTimeContribution {𝓘 : InternalSpace}
    {M : ConeGaugeModel 𝓘} (h : M.HasNonzeroInternalTimeReadingContribution) :
    NonzeroInternalTimeReadingAssumption M.velocity M.transition :=
  M.nonzeroInternalTimeReadingAssumption_of_contribution h

end ConeGaugeModel

end ConeGauge
end LeanPlayground

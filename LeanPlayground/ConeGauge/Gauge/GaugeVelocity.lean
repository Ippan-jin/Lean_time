/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Cone.RealCone
import LeanPlayground.ConeGauge.Gauge.InternalSpace

/-!
# Effective velocities with internal components

The real part `re` is the only component used for spatial cone membership.
The internal component is recorded separately, so it does not by itself mean
superluminal propagation.
-/

namespace LeanPlayground
namespace ConeGauge

/--
A Level 0 effective velocity of the schematic form `v_R + internal part`.

The internal part is represented only by the proposition
`hasInternalComponent`; no Lie algebra or representation data is required yet.
-/
structure GaugeVelocity (𝓘 : InternalSpace) where
  re : ℝ
  hasInternalComponent : Prop

/-- Strict relativistic cone membership for a velocity with internal data. -/
def GaugeTimelikeCone (s : Speeds) {𝓘 : InternalSpace}
    (v : GaugeVelocity 𝓘) : Prop :=
  TimelikeCone s v.re

/-- Causal cone membership for a velocity with internal data. -/
def GaugeCausalCone (s : Speeds) {𝓘 : InternalSpace}
    (v : GaugeVelocity 𝓘) : Prop :=
  CausalCone s v.re

/-- Effective Dirac/Fermi cone membership for a velocity with internal data. -/
def GaugeDiracCone (s : Speeds) {𝓘 : InternalSpace}
    (v : GaugeVelocity 𝓘) : Prop :=
  DiracCone s v.re

/--
Intermediate real propagation together with a nonzero/nontrivial internal
component.
-/
def GaugeIntermediateRegion (s : Speeds) {𝓘 : InternalSpace}
    (v : GaugeVelocity 𝓘) : Prop :=
  IntermediateRegion s v.re ∧ v.hasInternalComponent

theorem gauge_dirac_inside_timelike {s : Speeds} {𝓘 : InternalSpace}
    {v : GaugeVelocity 𝓘} (h : GaugeDiracCone s v) :
    GaugeTimelikeCone s v :=
  dirac_inside_timelike h

theorem gauge_intermediate_inside_timelike {s : Speeds} {𝓘 : InternalSpace}
    {v : GaugeVelocity 𝓘} (h : GaugeIntermediateRegion s v) :
    GaugeTimelikeCone s v :=
  intermediate_inside_timelike h.1

theorem gauge_intermediate_inside_causal {s : Speeds} {𝓘 : InternalSpace}
    {v : GaugeVelocity 𝓘} (h : GaugeIntermediateRegion s v) :
    GaugeCausalCone s v :=
  intermediate_inside_causal h.1

theorem gauge_intermediate_has_internal_component {s : Speeds} {𝓘 : InternalSpace}
    {v : GaugeVelocity 𝓘} (h : GaugeIntermediateRegion s v) :
    v.hasInternalComponent :=
  h.2

end ConeGauge
end LeanPlayground

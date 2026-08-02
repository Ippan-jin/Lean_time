/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Gauge.InternalGroup
import LeanPlayground.ConeGauge.Gauge.GaugeVelocity

/-!
# Velocities built from internal group elements

This file provides the direct bridge from an `InternalGroup` element `U ≠ 1` to
the Level 0 effective-velocity layer.  As elsewhere, this supplies only an
internal-component flag; it does not imply non-Hermiticity or nonzero candidate
internal time.
-/

namespace LeanPlayground
namespace ConeGauge

namespace InternalGroup

/--
The effective velocity associated with a real speed and a non-identity internal
group element.
-/
def toGaugeVelocity (𝓖 : InternalGroup) (U : 𝓖.G) (_hU : U ≠ 1) (re : ℝ) :
    GaugeVelocity 𝓖.toInternalSpace where
  re := re
  hasInternalComponent := U ≠ 1

theorem toGaugeVelocity_has_internal_component (𝓖 : InternalGroup)
    (U : 𝓖.G) (hU : U ≠ 1) (re : ℝ) :
    (𝓖.toGaugeVelocity U hU re).hasInternalComponent :=
  hU

theorem toGaugeVelocity_re (𝓖 : InternalGroup)
    (U : 𝓖.G) (hU : U ≠ 1) (re : ℝ) :
    (𝓖.toGaugeVelocity U hU re).re = re :=
  rfl

theorem toGaugeVelocity_timelike_iff (𝓖 : InternalGroup)
    (U : 𝓖.G) (hU : U ≠ 1) (s : Speeds) (re : ℝ) :
    GaugeTimelikeCone s (𝓖.toGaugeVelocity U hU re) ↔ TimelikeCone s re :=
  Iff.rfl

theorem toGaugeVelocity_intermediate (𝓖 : InternalGroup)
    {U : 𝓖.G} {hU : U ≠ 1} {s : Speeds} {re : ℝ}
    (hv : IntermediateRegion s re) :
    GaugeIntermediateRegion s (𝓖.toGaugeVelocity U hU re) :=
  ⟨hv, hU⟩

end InternalGroup

end ConeGauge
end LeanPlayground

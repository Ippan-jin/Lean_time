/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Gauge.GaugeVelocity
import LeanPlayground.ConeGauge.Gauge.Holonomy

/-!
# Velocities built from nontrivial holonomy

This file connects the group-level holonomy layer to the Level 0 effective
velocity layer.  A nontrivial holonomy supplies an internal component flag, but
it does not imply non-Hermiticity or a nonzero internal-time reading.
-/

namespace LeanPlayground
namespace ConeGauge

namespace GaugeHolonomy

/--
The effective velocity associated with a real speed and a nontrivial holonomy.

The target internal space is `GaugeHolonomy.toInternalSpace G`; the internal
component is witnessed by the holonomy's nontriviality.
-/
def toGaugeVelocity {G : Type u} [Group G]
    (h : GaugeHolonomy G) (re : ℝ) :
    GaugeVelocity (GaugeHolonomy.toInternalSpace G) where
  re := re
  hasInternalComponent := h.U ≠ 1

theorem toGaugeVelocity_has_internal_component {G : Type u} [Group G]
    (h : GaugeHolonomy G) (re : ℝ) :
    (h.toGaugeVelocity re).hasInternalComponent :=
  h.nontrivial

theorem toGaugeVelocity_re {G : Type u} [Group G]
    (h : GaugeHolonomy G) (re : ℝ) :
    (h.toGaugeVelocity re).re = re :=
  rfl

theorem toGaugeVelocity_timelike_iff {G : Type u} [Group G]
    (s : Speeds) (h : GaugeHolonomy G) (re : ℝ) :
    GaugeTimelikeCone s (h.toGaugeVelocity re) ↔ TimelikeCone s re :=
  Iff.rfl

theorem toGaugeVelocity_intermediate {G : Type u} [Group G]
    {s : Speeds} {h : GaugeHolonomy G} {re : ℝ}
    (hv : IntermediateRegion s re) :
    GaugeIntermediateRegion s (h.toGaugeVelocity re) :=
  ⟨hv, h.nontrivial⟩

end GaugeHolonomy

end ConeGauge
end LeanPlayground

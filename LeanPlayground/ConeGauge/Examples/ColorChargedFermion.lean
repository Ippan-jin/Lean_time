/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Gauge.GaugeVelocity

/-!
# Color-charged fermion-like internal degrees of freedom

This example is the place where a color-like descriptor can appear at Level 0.
It is still only descriptive data; no `SU(3)`, Lie algebra, representation, or
Wilson line is formalized here.
-/

namespace LeanPlayground
namespace ConeGauge
namespace Examples

inductive ColorCarrier where
  | quarkLike
  deriving DecidableEq, Repr

inductive ColorDescriptor where
  | red
  | green
  | blue
  deriving DecidableEq, Repr

/-- Color-charged fermion-like internal degrees of freedom. -/
def colorChargedFermionInternalSpace : InternalSpace where
  Carrier := ColorCarrier
  Descriptor := ColorDescriptor
  nontrivial := True

/-- A toy color-charged fermion-like effective velocity with an internal component. -/
def colorChargedGaugeVelocity (re : ℝ) :
    GaugeVelocity colorChargedFermionInternalSpace where
  re := re
  hasInternalComponent := True

theorem colorChargedGaugeVelocity_has_internal_component (re : ℝ) :
    (colorChargedGaugeVelocity re).hasInternalComponent :=
  trivial

end Examples
end ConeGauge
end LeanPlayground

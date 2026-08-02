/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Gauge.GaugeVelocity

/-!
# Electron-like internal degrees of freedom

This example records effective internal degrees of freedom for electron-like
systems.  These are not QCD color charges.
-/

namespace LeanPlayground
namespace ConeGauge
namespace Examples

inductive ElectronCarrier where
  | electron
  deriving DecidableEq, Repr

inductive ElectronDescriptor where
  | electromagnetic
  | spin
  | valley
  | sublatticePseudospin
  deriving DecidableEq, Repr

/-- Electron-like effective internal degrees of freedom, not QCD color. -/
def electronLikeInternalSpace : InternalSpace where
  Carrier := ElectronCarrier
  Descriptor := ElectronDescriptor
  nontrivial := True

/-- A toy electron-like effective velocity with an internal component. -/
def electronLikeGaugeVelocity (re : ℝ) : GaugeVelocity electronLikeInternalSpace where
  re := re
  hasInternalComponent := True

theorem electronLikeGaugeVelocity_has_internal_component (re : ℝ) :
    (electronLikeGaugeVelocity re).hasInternalComponent :=
  trivial

end Examples
end ConeGauge
end LeanPlayground

/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Variational.BoundaryCost
import LeanPlayground.ConeGauge.Variational.EffectiveAction
import LeanPlayground.ConeGauge.Variational.Equilibrium
import LeanPlayground.ConeGauge.Variational.RelativeDEQ
import LeanPlayground.ConeGauge.Variational.RelativeDEQBanach
import LeanPlayground.ConeGauge.Variational.RelativeDEQIFT
import LeanPlayground.ConeGauge.Variational.DrivenCocycle
import LeanPlayground.ConeGauge.Variational.BoundedHistory
import LeanPlayground.ConeGauge.Variational.RelativeDEQCocycle
import LeanPlayground.ConeGauge.Variational.RelativeDEQCoherence
import LeanPlayground.ConeGauge.Variational.RelativeDEQStateFlow

/-!
# ConeGauge variational proxies

Aggregate module for boundary-cost, effective-action, dominant-saddle, DEQ
fixed-point, relative-DEQ, Banach skew-product, externally driven cocycles,
bounded history, invariant safe products, pointwise complex-coherence null
separation, state-dependent reversible branch flows, and local IFT branch
layers.
-/

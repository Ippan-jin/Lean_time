/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Quantum.GraphMode

/-!
# Geometry proxies for finite mode graphs

This file records lightweight proxies for two kinds of geometry that can be
approximated by finite mode graphs: hyperbolic tessellation patches and rolling
body meshes.  These proxies do not imply quantization or uncertainty bounds.
-/

namespace LeanPlayground
namespace DecoratedTessellation

/--
A Schläfli-symbol-style proxy for a hyperbolic plane tessellation `{p, q}`.

The inequality is only the combinatorial hyperbolicity witness for this proxy;
no analytic hyperbolic metric is introduced here.
-/
structure HyperbolicTessellationProxy where
  p : ℕ
  q : ℕ
  p_ge_three : 3 ≤ p
  q_ge_three : 3 ≤ q
  hyperbolicWitness : 4 < (p - 2) * (q - 2)

/-- A finite graph patch assigned to a hyperbolic tessellation proxy. -/
structure HyperbolicTessellationFinitePatch
    (H : HyperbolicTessellationProxy) where
  graph : ConeGauge.FiniteModeGraph
  patchWitness : Prop
  patchWitness_holds : patchWitness

/-- Rolling body geometry kinds treated as finite-mesh proxies. -/
inductive RollingBodyKind where
  | oloid
  | sphericon
  | antiOloid
  deriving DecidableEq, Repr

/--
A proxy for rolling body geometry.

The contact trace and holonomy candidate fields are explicit witnesses, not
derived analytic facts about a concrete surface.
-/
structure RollingBodyGeometryProxy where
  kind : RollingBodyKind
  contactTraceNontrivial : Prop
  contactTraceNontrivial_holds : contactTraceNontrivial
  holonomyCandidate : Prop
  holonomyCandidate_holds : holonomyCandidate

/-- A finite graph mesh assigned to a rolling body geometry proxy. -/
structure RollingBodyFiniteMesh (R : RollingBodyGeometryProxy) where
  graph : ConeGauge.FiniteModeGraph
  meshWitness : Prop
  meshWitness_holds : meshWitness

end DecoratedTessellation
end LeanPlayground

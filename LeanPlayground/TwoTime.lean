/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.Basic
import LeanPlayground.TwoTime.Sp2
import LeanPlayground.TwoTime.Hamiltonian
import LeanPlayground.TwoTime.CurvedBackground
import LeanPlayground.TwoTime.Concrete
import LeanPlayground.TwoTime.Clifford.Core
import LeanPlayground.TwoTime.Clifford.Orbital
import LeanPlayground.TwoTime.OrbitalBivector
import LeanPlayground.TwoTime.Orientation
import LeanPlayground.TwoTime.LeviCivitaInvariant
import LeanPlayground.TwoTime.Clifford.Volume
import LeanPlayground.TwoTime.ConcreteGamma.Signature24
import LeanPlayground.TwoTime.GaugeOrbit
import LeanPlayground.TwoTime.SymplecticHolonomy
import LeanPlayground.TwoTime.TransitionSpectrumBridge
import LeanPlayground.TwoTime.CPSpinBridge
import LeanPlayground.TwoTime.SpinHolonomy
import LeanPlayground.TwoTime.SpinTransitionSpectrum
import LeanPlayground.TwoTime.CPPseudoEntropy
import LeanPlayground.TwoTime.ConeGaugeBridge
import LeanPlayground.TwoTime.Examples.Basic
import LeanPlayground.TwoTime.Examples.Clifford
import LeanPlayground.TwoTime.Specification

/-!
# Two-time physics

Aggregate import for the algebraic `Sp(2, ℝ)` core of two-time phase space, its
concrete `(2, d)` metric, curved-background local constraint algebra,
universal Clifford realization, exterior orbital
bivector, ambient orientation and six-dimensional Levi-Civita invariant,
abstract and concrete `(2,4)` chirality, Pin-plus-charge CP realization,
gauge-orbit quotient, finite symplectic and Spin holonomy, their literal
tensor-product transition, branch-explicit reduced spectra and CP
pseudo-entropy laws, quadratic Hamiltonian relations, examples, and the
conditional ConeGauge clock bridge.

The curved cotangent model exposes Hamiltonian generators and their local
Poisson algebra only.  It deliberately does not extend the flat doublet's
finite linear `Sp2R` action to a position-dependent metric.
-/

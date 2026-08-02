/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Basic.Speeds
import LeanPlayground.ConeGauge.Cone.RealCone
import LeanPlayground.ConeGauge.Cone.Boundary
import LeanPlayground.ConeGauge.Cone.ErgoHorizon
import LeanPlayground.ConeGauge.Cone.ComplexVelocity
import LeanPlayground.ConeGauge.Gauge.InternalSpace
import LeanPlayground.ConeGauge.Gauge.InternalGroup
import LeanPlayground.ConeGauge.Gauge.InternalGroupVelocity
import LeanPlayground.ConeGauge.Gauge.NonCommutative
import LeanPlayground.ConeGauge.Gauge.Holonomy
import LeanPlayground.ConeGauge.Gauge.GaugeVelocity
import LeanPlayground.ConeGauge.Gauge.HolonomyVelocity
import LeanPlayground.ConeGauge.Entropy.TransitionState
import LeanPlayground.ConeGauge.Entropy.Constructors
import LeanPlayground.ConeGauge.Entropy.Reality
import LeanPlayground.ConeGauge.Entropy.InternalTimeCoordinate
import LeanPlayground.ConeGauge.Entropy.InternalPhaseClock
import LeanPlayground.ConeGauge.Entropy.PhaseCover
import LeanPlayground.ConeGauge.Entropy.OrientedPhaseCover
import LeanPlayground.ConeGauge.Entropy.LocalPhaseAtlas
import LeanPlayground.ConeGauge.Entropy.WindingExamples
import LeanPlayground.ConeGauge.Entropy.WindingSpecification
import LeanPlayground.ConeGauge.Entropy.TwoVariableAutomorphismBridge
import LeanPlayground.ConeGauge.Entropy.CentralCharge
import LeanPlayground.ConeGauge.Geometry.SquarePolynomialMap
import LeanPlayground.ConeGauge.Interference.TwoPath
import LeanPlayground.ConeGauge.Interference.SU2Interference
import LeanPlayground.ConeGauge.Interference.SwapQuotient
import LeanPlayground.ConeGauge.Interference.QuotientTower
import LeanPlayground.ConeGauge.Interference.InternalTimeBridge
import LeanPlayground.ConeGauge.Dynamics.Contribution
import LeanPlayground.ConeGauge.Dynamics.Model
import LeanPlayground.ConeGauge.Dynamics.DiracDispersion
import LeanPlayground.ConeGauge.Dynamics.MassProfile
import LeanPlayground.ConeGauge.Dynamics.ProperTime
import LeanPlayground.ConeGauge.CK.Kappa
import LeanPlayground.ConeGauge.CK.ComplexKappa
import LeanPlayground.ConeGauge.Hardware.SignalCone
import LeanPlayground.ConeGauge.Hardware.PhaseMemoryContainer
import LeanPlayground.ConeGauge.Hyperbolic.Normalized
import LeanPlayground.ConeGauge.Hyperbolic.Rapidity
import LeanPlayground.ConeGauge.Photonic
import LeanPlayground.ConeGauge.Quantum.Oscillator
import LeanPlayground.ConeGauge.Quantum.HilbertProxy
import LeanPlayground.ConeGauge.Quantum.GraphMode
import LeanPlayground.ConeGauge.Variational
import LeanPlayground.ConeGauge.Learning
import LeanPlayground.ConeGauge.Examples.ElectronLike
import LeanPlayground.ConeGauge.Examples.ColorChargedFermion
import LeanPlayground.ConeGauge.Examples.ConeAndKappa
import LeanPlayground.ConeGauge.Examples.HardwareSignalCone
import LeanPlayground.ConeGauge.Examples.HyperbolicCone
import LeanPlayground.ConeGauge.Examples.PhotonicImaginaryGauge
import LeanPlayground.ConeGauge.Examples.QuantumOscillator
import LeanPlayground.ConeGauge.Examples.RelativisticPseudoEntropy
import LeanPlayground.ConeGauge.Examples.Counterexamples
import LeanPlayground.ConeGauge.Examples.Basic
import LeanPlayground.ConeGauge.Examples.Variational
import LeanPlayground.ConeGauge.Examples.Learning
import LeanPlayground.ConeGauge.Examples.TemporalAttention
import LeanPlayground.ConeGauge.Specification

/-!
# ConeGauge

Aggregate import for the cone-gauge Level 0/early Level 1 formalization.

The current development keeps the following layers separate:

* real cone predicates, Dirac-relative ergo/horizon boundary lemmas, and scalar
  complex effective velocities,
* abstract internal spaces, internal groups, noncommutativity witnesses, and
  group-valued holonomy,
* transition states, pseudo-entropy reality conditions, central-charge relation
  assumptions, phase pullback covers, local integer phase atlases, and
  conditional model assumptions,
* effective Dirac dispersion, signed spatial mass profiles, proper-time clock
  witnesses, tachyonic gap candidates, and explicit contribution assumptions,
* lightweight real and complex CK speed-parameter candidates,
* virtual hardware signal-cone proxies,
* normalized `α = vF / c`, `β = v / c` cone coordinates and rapidity cutoffs,
* time-reversal-invariant nonreciprocal optical tensors, circular-basis
  diagonalization, and local imaginary-gauge hopping,
* electromagnetic mode, abstract Hilbert/observable proxies, finite graph mode,
  and quantum-oscillator witness packages,
* variational boundary-cost, dominant-saddle, ordinary and relative DEQ
  fixed points, Banach skew products, and local IFT equilibrium branches,
* learning-objective, Hebbian-update, diagnostic-readout, and
  observable/temporal-attention/saddle-stability witnesses,
* examples for electron-like, color-charged fermion-like, relativistic
  pseudo-entropy, and over-strong-reading counterexample models,
* collected specification invariants guarding against over-interpretation.
-/

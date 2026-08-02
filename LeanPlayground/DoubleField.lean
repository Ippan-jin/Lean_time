/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DoubleField.Geometry
import LeanPlayground.DoubleField.ODD
import LeanPlayground.DoubleField.Isometry
import LeanPlayground.DoubleField.GeneralizedMetric
import LeanPlayground.DoubleField.GaugeFlow
import LeanPlayground.DoubleField.GaugeOrbit
import LeanPlayground.DoubleField.Examples.Translation
import LeanPlayground.DoubleField.Examples.SplitSection
import LeanPlayground.DoubleField.Examples.CircleGeneralizedMetric
import LeanPlayground.DoubleField.Examples.BarsFlow
import LeanPlayground.DoubleField.Specification

/-!
# Double field theory

Aggregate import for the proof-carrying doubled metric, strong section
constraint, algebraic `O(D,D)` groups, continuous doubled isometries,
generalized-metric covariance, generated coordinate-gauge flows,
self-parallel affine shifts, gauge-orbit quotient, standard split section,
and Bars-flow regression examples.

Global flow existence is explicit data.  The finite-invariance theorems use
Fréchet differentiation and the mean value theorem, never a Taylor expansion
or analyticity assumption.
-/

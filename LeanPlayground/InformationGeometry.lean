/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.InformationGeometry.Domain
import LeanPlayground.InformationGeometry.Divergence
import LeanPlayground.InformationGeometry.AffineHessian
import LeanPlayground.InformationGeometry.ClassicalFinite
import LeanPlayground.InformationGeometry.Equivariance
import LeanPlayground.InformationGeometry.ClosedSimplex
import LeanPlayground.InformationGeometry.Countable
import LeanPlayground.InformationGeometry.ClassicalDomain
import LeanPlayground.InformationGeometry.HermitianCone
import LeanPlayground.InformationGeometry.BuresWasserstein
import LeanPlayground.InformationGeometry.ClassicalQuantumBridge
import LeanPlayground.InformationGeometry.Purification
import LeanPlayground.InformationGeometry.QuantumMetrics
import LeanPlayground.InformationGeometry.QuantumDomain
import LeanPlayground.InformationGeometry.ClosedHomothetyBridge
import LeanPlayground.InformationGeometry.Specification

/-!
# Finite information geometry

Aggregate import for finite classical and faithful quantum information
geometry.  The development separates three levels deliberately:

* elementary formulas proved directly for positive finite measures and
  positive-definite Hermitian matrices;
* proof-carrying differential, spectral, quotient, and monotonicity contracts;
* conditional bridges from a domain closed homothety to the existing curved
  local `sp(2, R)` Hamiltonian algebra.

The positive information cones themselves have strictly positive mass
potential.  They therefore do not meet the first two-time null constraint;
an indefinite lift is required before identifying an information geometry
with a physical two-time constraint surface.
-/

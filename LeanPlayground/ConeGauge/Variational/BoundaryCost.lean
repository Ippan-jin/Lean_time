/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Data.Real.Basic

/-!
# Boundary costs for variational saddle proxies

This module records the boundary term used by island-like variational
analogies.  It is only a bookkeeping layer: no area theorem, entropy theorem,
or physical island formula is derived here.
-/

namespace LeanPlayground
namespace ConeGauge

universe u v

/--
A boundary-cost model for a candidate internal region.

The components are deliberately explicit: the total boundary cost is not just a
geometric cut size, but can also carry phase, holonomy, parity/readout, and
information mismatch terms.
-/
structure BoundaryCostModel (Region : Type u) (Boundary : Type v) where
  boundaryOf : Region → Boundary
  geometricCutCost : Boundary → ℝ
  phaseJumpCost : Boundary → ℝ
  holonomyMismatchCost : Boundary → ℝ
  parityLabelMismatchCost : Boundary → ℝ
  informationReadoutCost : Boundary → ℝ

/-- The total boundary cost obtained by summing the explicit components. -/
def totalBoundaryCost {Region : Type u} {Boundary : Type v}
    (M : BoundaryCostModel Region Boundary) (R : Region) : ℝ :=
  let B := M.boundaryOf R
  M.geometricCutCost B +
    M.phaseJumpCost B +
    M.holonomyMismatchCost B +
    M.parityLabelMismatchCost B +
    M.informationReadoutCost B

theorem totalBoundaryCost_eq_zero_of_components_zero
    {Region : Type u} {Boundary : Type v}
    (M : BoundaryCostModel Region Boundary) (R : Region)
    (hgeom : M.geometricCutCost (M.boundaryOf R) = 0)
    (hphase : M.phaseJumpCost (M.boundaryOf R) = 0)
    (hhol : M.holonomyMismatchCost (M.boundaryOf R) = 0)
    (hparity : M.parityLabelMismatchCost (M.boundaryOf R) = 0)
    (hinfo : M.informationReadoutCost (M.boundaryOf R) = 0) :
    totalBoundaryCost M R = 0 := by
  simp [totalBoundaryCost, hgeom, hphase, hhol, hparity, hinfo]

end ConeGauge
end LeanPlayground

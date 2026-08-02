/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ClosedString.StatisticalDuality
import LeanPlayground.DoubleField.Isometry
import LeanPlayground.TwoTime.Sp2

/-!
# A conditional statistical bridge between DFT and Bars' two-time system

This file deliberately packages an intertwiner as *data*.  It does not identify
the DFT strong section constraint with the three pointwise null constraints of
two-time physics.  Instead, an explicit admissible subset of the doubled space
is required to map into the Bars constraint surface.

The supplied `O(D,D)` isometry and `Sp(2, ℝ)` element need only agree after
the injective linear embedding.  A second commuting square, now for finite
closed probability distributions, then gives Fisher--Rao isometry by outcome
relabeling.
-/

namespace LeanPlayground
namespace ClosedString

open InformationGeometry

noncomputable section

universe u v w x

/--
A proof-carrying, conditional bridge between one doubled-field transformation
and one Bars `Sp(2, ℝ)` transformation.

`admissible` is intentionally explicit.  The field `mapsToBarsConstraint`
states only that this chosen subset maps to the Bars constraint surface; it
does not assert that admissibility is a DFT section constraint.
-/
structure BarsDFTStatisticalIntertwiner
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type v} [AddCommGroup V] [Module ℝ V]
    (etaDFT : DoubleField.DoubledMetric E)
    (etaBars : TwoTime.TwoTimeMetric V)
    (OutcomeDFT : Type w) (OutcomeBars : Type x)
    [Fintype OutcomeDFT] [Fintype OutcomeBars] where
  /-- The selected doubled-space isometry. -/
  odd : DoubleField.DoubledIsometry etaDFT
  /-- The selected, independently defined Bars gauge transformation. -/
  sp2 : TwoTime.Sp2R
  /-- A real-linear realization of doubled data as a Bars phase point. -/
  embedding : E →ₗ[ℝ] TwoTime.PhasePoint V
  embedding_injective : Function.Injective embedding
  /-- The two independently defined actions agree after embedding. -/
  intertwines : ∀ z, embedding (odd • z) = sp2 • embedding z
  /-- The part of doubled space on which the bridge is asserted. -/
  admissible : Set E
  /-- The selected `O(D,D)` transformation preserves admissibility. -/
  admissible_invariant : ∀ z, z ∈ admissible ↔ odd • z ∈ admissible
  /-- Admissible doubled data maps into the Bars constraint surface. -/
  mapsToBarsConstraint : ∀ {z}, z ∈ admissible →
    TwoTime.SatisfiesSp2Constraints etaBars (embedding z)
  /-- Relabeling that compares DFT outcomes with Bars outcomes. -/
  outcomeEquiv : OutcomeDFT ≃ OutcomeBars
  observeDFT : E → ClosedProbabilitySimplex OutcomeDFT
  observeBars : TwoTime.PhasePoint V → ClosedProbabilitySimplex OutcomeBars
  /-- The statistical observation square commutes on the admissible subset. -/
  observation_commutes : ∀ {z}, z ∈ admissible →
    observeBars (embedding z) = (observeDFT z).relabel outcomeEquiv

namespace BarsDFTStatisticalIntertwiner

variable
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type v} [AddCommGroup V] [Module ℝ V]
    {etaDFT : DoubleField.DoubledMetric E}
    {etaBars : TwoTime.TwoTimeMetric V}
    {OutcomeDFT : Type w} {OutcomeBars : Type x}
    [Fintype OutcomeDFT] [Fintype OutcomeBars]

/-- The selected `O(D,D)` action maps the admissible subset into itself. -/
theorem odd_mem_admissible
    (W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars)
    {z : E} (hz : z ∈ W.admissible) : W.odd • z ∈ W.admissible :=
  (W.admissible_invariant z).mp hz

/-- The Bars transformation preserves the constraint of every embedded
admissible point. -/
theorem sp2_smul_satisfiesBarsConstraints
    (W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars)
    {z : E} (hz : z ∈ W.admissible) :
    TwoTime.SatisfiesSp2Constraints etaBars (W.sp2 • W.embedding z) :=
  (TwoTime.satisfiesSp2Constraints_sp2_smul
    etaBars W.sp2 (W.embedding z)).2 (W.mapsToBarsConstraint hz)

/-- Constraint preservation rewritten through the action intertwiner. -/
theorem odd_smul_mapsToBarsConstraint
    (W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars)
    {z : E} (hz : z ∈ W.admissible) :
    TwoTime.SatisfiesSp2Constraints etaBars (W.embedding (W.odd • z)) := by
  rw [W.intertwines z]
  exact W.sp2_smul_satisfiesBarsConstraints hz

/-- The statistical commuting square after both intertwined transformations. -/
theorem transformed_observation_commutes
    (W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars)
    {z : E} (hz : z ∈ W.admissible) :
    W.observeBars (W.sp2 • W.embedding z) =
      (W.observeDFT (W.odd • z)).relabel W.outcomeEquiv := by
  rw [← W.intertwines z]
  exact W.observation_commutes (W.odd_mem_admissible hz)

/-- DFT and Bars observations have the same closed Fisher distance on the
admissible subset. -/
theorem fisherDistance_eq
    (W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars)
    {z z' : E} (hz : z ∈ W.admissible) (hz' : z' ∈ W.admissible) :
    (W.observeBars (W.embedding z)).fisherDistance
        (W.observeBars (W.embedding z')) =
      (W.observeDFT z).fisherDistance (W.observeDFT z') := by
  rw [W.observation_commutes hz, W.observation_commutes hz']
  exact ClosedProbabilitySimplex.fisherDistance_relabel W.outcomeEquiv
    (W.observeDFT z) (W.observeDFT z')

/-- Fisher isometry for the observations after the intertwined `O(D,D)` and
`Sp(2, ℝ)` transformations. -/
theorem transformed_fisherDistance_eq
    (W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars)
    {z z' : E} (hz : z ∈ W.admissible) (hz' : z' ∈ W.admissible) :
    (W.observeBars (W.sp2 • W.embedding z)).fisherDistance
        (W.observeBars (W.sp2 • W.embedding z')) =
      (W.observeDFT (W.odd • z)).fisherDistance
        (W.observeDFT (W.odd • z')) := by
  rw [W.transformed_observation_commutes hz,
    W.transformed_observation_commutes hz']
  exact ClosedProbabilitySimplex.fisherDistance_relabel W.outcomeEquiv
    (W.observeDFT (W.odd • z)) (W.observeDFT (W.odd • z'))

/-- The universal closed-simplex `pi` bound also applies across the bridge. -/
theorem fisherDistance_le_pi
    (W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars)
    (z z' : E) :
    (W.observeDFT z).fisherDistance (W.observeDFT z') ≤ Real.pi :=
  ClosedProbabilitySimplex.fisherDistance_le_pi _ _

end BarsDFTStatisticalIntertwiner

end

end ClosedString
end LeanPlayground

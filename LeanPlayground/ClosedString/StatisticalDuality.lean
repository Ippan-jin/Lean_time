/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ClosedString.ModeCutoff
import LeanPlayground.InformationGeometry.ClosedSimplex

/-!
# Statistical witnesses for closed-string dualities

A physical duality and a relabelling of measurement outcomes are distinct
pieces of data.  The commuting observation square below is the only bridge
needed to derive Fisher isometry.  In particular, the universal `pi` bound is
independent of a compactification radius, while equality of distances is
asserted only for states related by the supplied duality.
-/

namespace LeanPlayground
namespace ClosedString

open InformationGeometry

noncomputable section

universe u v w x

/--
A proof-carrying duality square for strictly positive finite observations.
-/
structure StrictStatisticalDualityWitness
    (StateLeft : Type u) (StateRight : Type v)
    (OutcomeLeft : Type w) (OutcomeRight : Type x)
    [Fintype OutcomeLeft] [Fintype OutcomeRight] where
  stateEquiv : StateLeft ≃ StateRight
  outcomeEquiv : OutcomeLeft ≃ OutcomeRight
  observeLeft : StateLeft → ProbabilitySimplex OutcomeLeft
  observeRight : StateRight → ProbabilitySimplex OutcomeRight
  naturality : ∀ state,
    observeRight (stateEquiv state) =
      (observeLeft state).relabel outcomeEquiv

namespace StrictStatisticalDualityWitness

variable {StateLeft : Type u} {StateRight : Type v}
  {OutcomeLeft : Type w} {OutcomeRight : Type x}
  [Fintype OutcomeLeft] [Fintype OutcomeRight]

/-- A commuting duality square preserves the Fisher--Rao distance. -/
theorem fisherDistance_eq
    (W : StrictStatisticalDualityWitness
      StateLeft StateRight OutcomeLeft OutcomeRight)
    (s t : StateLeft) :
    fisherDistance
        (W.observeRight (W.stateEquiv s))
        (W.observeRight (W.stateEquiv t)) =
      fisherDistance (W.observeLeft s) (W.observeLeft t) := by
  rw [W.naturality s, W.naturality t]
  exact ProbabilitySimplex.fisherDistance_relabel W.outcomeEquiv
    (W.observeLeft s) (W.observeLeft t)

/-- Every strictly positive finite observation stays below the universal `pi` bound. -/
theorem fisherDistance_lt_pi [Nonempty OutcomeLeft]
    (W : StrictStatisticalDualityWitness
      StateLeft StateRight OutcomeLeft OutcomeRight)
    (s t : StateLeft) :
    fisherDistance (W.observeLeft s) (W.observeLeft t) < Real.pi :=
  InformationGeometry.fisherDistance_lt_pi
    (W.observeLeft s) (W.observeLeft t)

/-- The dual observation obeys the same radius-independent `pi` bound. -/
theorem dual_fisherDistance_lt_pi [Nonempty OutcomeLeft]
    (W : StrictStatisticalDualityWitness
      StateLeft StateRight OutcomeLeft OutcomeRight)
    (s t : StateLeft) :
    fisherDistance
        (W.observeRight (W.stateEquiv s))
        (W.observeRight (W.stateEquiv t)) < Real.pi := by
  rw [W.fisherDistance_eq s t]
  exact W.fisherDistance_lt_pi s t

end StrictStatisticalDualityWitness

/--
A duality square for finite observations that may lie on the boundary of the
probability simplex.
-/
structure StatisticalDualityWitness
    (StateLeft : Type u) (StateRight : Type v)
    (OutcomeLeft : Type w) (OutcomeRight : Type x)
    [Fintype OutcomeLeft] [Fintype OutcomeRight] where
  stateEquiv : StateLeft ≃ StateRight
  outcomeEquiv : OutcomeLeft ≃ OutcomeRight
  observeLeft : StateLeft → ClosedProbabilitySimplex OutcomeLeft
  observeRight : StateRight → ClosedProbabilitySimplex OutcomeRight
  naturality : ∀ state,
    observeRight (stateEquiv state) =
      (observeLeft state).relabel outcomeEquiv

namespace StatisticalDualityWitness

variable {StateLeft : Type u} {StateRight : Type v}
  {OutcomeLeft : Type w} {OutcomeRight : Type x}
  [Fintype OutcomeLeft] [Fintype OutcomeRight]

/-- The commuting observation square is an isometry of closed Fisher distance. -/
theorem fisherDistance_eq
    (W : StatisticalDualityWitness
      StateLeft StateRight OutcomeLeft OutcomeRight)
    (s t : StateLeft) :
    (W.observeRight (W.stateEquiv s)).fisherDistance
        (W.observeRight (W.stateEquiv t)) =
      (W.observeLeft s).fisherDistance (W.observeLeft t) := by
  rw [W.naturality s, W.naturality t]
  exact ClosedProbabilitySimplex.fisherDistance_relabel W.outcomeEquiv
    (W.observeLeft s) (W.observeLeft t)

/-- The universal closed-simplex bound does not mention a compactification radius. -/
theorem fisherDistance_le_pi
    (W : StatisticalDualityWitness
      StateLeft StateRight OutcomeLeft OutcomeRight)
    (s t : StateLeft) :
    (W.observeLeft s).fisherDistance (W.observeLeft t) ≤ Real.pi :=
  ClosedProbabilitySimplex.fisherDistance_le_pi _ _

/-- The T-dual observations obey the same universal bound. -/
theorem dual_fisherDistance_le_pi
    (W : StatisticalDualityWitness
      StateLeft StateRight OutcomeLeft OutcomeRight)
    (s t : StateLeft) :
    (W.observeRight (W.stateEquiv s)).fisherDistance
        (W.observeRight (W.stateEquiv t)) ≤ Real.pi := by
  rw [W.fisherDistance_eq s t]
  exact W.fisherDistance_le_pi s t

/-- Two closed distributions have a positive common outcome. -/
def PositiveOverlap (p q : ClosedProbabilitySimplex OutcomeLeft) : Prop :=
  ∃ i, 0 < p i ∧ 0 < q i

/-- Positive overlap makes the closed `pi` bound strict. -/
theorem fisherDistance_lt_pi_of_positiveOverlap
    (W : StatisticalDualityWitness
      StateLeft StateRight OutcomeLeft OutcomeRight)
    (s t : StateLeft)
    (hoverlap : PositiveOverlap (W.observeLeft s) (W.observeLeft t)) :
    (W.observeLeft s).fisherDistance (W.observeLeft t) < Real.pi := by
  have hle := W.fisherDistance_le_pi s t
  apply lt_of_le_of_ne hle
  intro heq
  have hdisjoint : ClosedProbabilitySimplex.DisjointSupport
      (W.observeLeft s) (W.observeLeft t) :=
    (ClosedProbabilitySimplex.fisherDistance_eq_pi_iff _ _).mp heq
  obtain ⟨i, hsi, hti⟩ := hoverlap
  have hpos : 0 < W.observeLeft s i * W.observeLeft t i :=
    mul_pos hsi hti
  rw [hdisjoint i] at hpos
  exact (lt_irrefl 0) hpos

/-- Every outcome of every left-hand observation has strictly positive probability. -/
def FaithfulObservation
    (W : StatisticalDualityWitness
      StateLeft StateRight OutcomeLeft OutcomeRight) : Prop :=
  ∀ state i, 0 < W.observeLeft state i

/-- Faithful observations recover the strict interior `pi` bound. -/
theorem fisherDistance_lt_pi_of_faithful [Nonempty OutcomeLeft]
    (W : StatisticalDualityWitness
      StateLeft StateRight OutcomeLeft OutcomeRight)
    (hfaithful : W.FaithfulObservation) (s t : StateLeft) :
    (W.observeLeft s).fisherDistance (W.observeLeft t) < Real.pi := by
  let i : OutcomeLeft := Classical.choice inferInstance
  apply W.fisherDistance_lt_pi_of_positiveOverlap s t
  exact ⟨i, hfaithful s i, hfaithful t i⟩

end StatisticalDualityWitness

/-- The factorized momentum--winding exchange on a finite cutoff alphabet. -/
def cutoffOutcomeDuality (D : Type w) (N : ℕ) :
    ModeCutoff D N ≃ ModeCutoff D N :=
  cutoffTDuality D N

/-- Observe a finite cutoff mode as the corresponding deterministic outcome. -/
def cutoffPointObservation (D : Type w) [Fintype D] [DecidableEq D] (N : ℕ)
    (z : ModeCutoff D N) : ClosedProbabilitySimplex (ModeCutoff D N) := by
  classical
  exact ClosedProbabilitySimplex.dirac z

/--
The canonical finite cutoff example: both states and outcomes are exchanged by
factorized T-duality, and each mode is observed as its point mass.

This witness is deliberately specific to the symmetric swap cutoff; it does
not claim that a general integral `O(D,D)` element preserves the finite box.
-/
def cutoffStatisticalDualityWitness
    (D : Type w) [Fintype D] [DecidableEq D] (N : ℕ) :
    StatisticalDualityWitness
      (ModeCutoff D N) (ModeCutoff D N)
      (ModeCutoff D N) (ModeCutoff D N) := by
  classical
  refine
    { stateEquiv := cutoffOutcomeDuality D N
      outcomeEquiv := cutoffOutcomeDuality D N
      observeLeft := cutoffPointObservation D N
      observeRight := cutoffPointObservation D N
      naturality := ?_ }
  intro z
  exact (ClosedProbabilitySimplex.relabel_dirac
    (cutoffOutcomeDuality D N) z).symm

end

end ClosedString
end LeanPlayground

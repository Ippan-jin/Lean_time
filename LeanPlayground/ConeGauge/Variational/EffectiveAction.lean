/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Variational.BoundaryCost

/-!
# Effective actions and dominant saddle witnesses

This file packages the variational structure suggested by geodesic and
island-formula analogies.  The functional is operational: minimizing it marks a
candidate as dominant, but this does not prove a physical geodesic theorem.
-/

namespace LeanPlayground
namespace ConeGauge

universe u v

/--
Theta-style generalized entropy/effective action.

`Parameter` carries the external condition, readout, temperature, or saddle
chart.  `Candidate` carries a path, region, state, or other saddle candidate.
-/
structure ThetaGeneralizedEntropy (Parameter : Type u) (Candidate : Type v) where
  boundaryCost : Parameter → Candidate → ℝ
  pseudoEntropyCost : Parameter → Candidate → ℝ
  phaseHolonomyCost : Parameter → Candidate → ℝ
  parityInfoAsymmetryCost : Parameter → Candidate → ℝ

namespace ThetaGeneralizedEntropy

/-- The total effective action value. -/
def total {Parameter : Type u} {Candidate : Type v}
    (F : ThetaGeneralizedEntropy Parameter Candidate)
    (ω : Parameter) (γ : Candidate) : ℝ :=
  F.boundaryCost ω γ +
    F.pseudoEntropyCost ω γ +
    F.phaseHolonomyCost ω γ +
    F.parityInfoAsymmetryCost ω γ

end ThetaGeneralizedEntropy

/-- A candidate minimizes a real-valued functional over all candidates. -/
def Minimizes {Candidate : Type u} (value : Candidate → ℝ)
    (γ : Candidate) : Prop :=
  ∀ δ : Candidate, value γ ≤ value δ

/-- A candidate minimizes the theta generalized entropy at a parameter. -/
def MinimizesAt {Parameter : Type u} {Candidate : Type v}
    (F : ThetaGeneralizedEntropy Parameter Candidate)
    (ω : Parameter) (γ : Candidate) : Prop :=
  Minimizes (fun δ => F.total ω δ) γ

/--
An operational geodesic candidate: a path or region which minimizes the
effective functional.  The name is intentionally weaker than `Geodesic`.
-/
def EffectiveGeodesicCandidate {Parameter : Type u} {Candidate : Type v}
    (F : ThetaGeneralizedEntropy Parameter Candidate)
    (ω : Parameter) (γ : Candidate) : Prop :=
  MinimizesAt F ω γ

/-- A dominant saddle is the same minimizer, read as a saddle-selection witness. -/
def DominantSaddle {Parameter : Type u} {Candidate : Type v}
    (F : ThetaGeneralizedEntropy Parameter Candidate)
    (ω : Parameter) (γ : Candidate) : Prop :=
  MinimizesAt F ω γ

theorem DominantSaddle.effectiveGeodesicCandidate
    {Parameter : Type u} {Candidate : Type v}
    {F : ThetaGeneralizedEntropy Parameter Candidate}
    {ω : Parameter} {γ : Candidate}
    (h : DominantSaddle F ω γ) :
    EffectiveGeodesicCandidate F ω γ :=
  h

/--
A saddle switch records that the dominant candidate changes when the external
parameter changes.
-/
structure SaddleSwitch {Parameter : Type u} {Candidate : Type v}
    (F : ThetaGeneralizedEntropy Parameter Candidate)
    (oldParameter newParameter : Parameter) where
  oldCandidate : Candidate
  newCandidate : Candidate
  oldDominant : DominantSaddle F oldParameter oldCandidate
  newDominant : DominantSaddle F newParameter newCandidate
  switched : oldCandidate ≠ newCandidate

end ConeGauge
end LeanPlayground

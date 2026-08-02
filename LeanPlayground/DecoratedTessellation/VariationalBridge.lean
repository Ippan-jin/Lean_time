/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DecoratedTessellation.Leakage
import LeanPlayground.ConeGauge.Variational.EffectiveAction
import Mathlib.Tactic

/-!
# Variational bridge for path-history switches

This module connects SU(2)/SU(3)-style path-history switches to the
ConeGauge variational vocabulary.  It does not infer a physical geodesic; it
packages an observed path split as a possible saddle switch when an explicit
effective functional is supplied.
-/

namespace LeanPlayground
namespace DecoratedTessellation

universe u v w x y

theorem SUObservedPathSwitchWitness.pathA_ne_pathB
    {Point : Type u} {Label : Type v} {Seen2 : Type w} {Seen3 : Type x}
    {neighbors : Point → Finset Point} {label : Point → Label}
    {pi2 : Label → Seen2} {pi3 : Label → Seen3}
    (W : SUObservedPathSwitchWitness neighbors label pi2 pi3) :
    W.pathA ≠ W.pathB := by
  intro h
  apply W.su3DifferentHistory
  rw [h]

/--
A simple two-branch path functional.  At parameter `false`, `pathA` has cost
`0`; at parameter `true`, `pathB` has cost `0`.  All other candidates get cost
`1`.  This is a toy saddle selector, not a geometric distance theorem.
-/
noncomputable def twoCandidatePathFunctional {Point : Type u}
    (pathA pathB : EndpointPath Point) :
    ConeGauge.ThetaGeneralizedEntropy Bool (EndpointPath Point) where
  boundaryCost := by
    classical
    exact fun select γ =>
      if select then
        if γ = pathB then 0 else 1
      else
        if γ = pathA then 0 else 1
  pseudoEntropyCost := fun _ _ => 0
  phaseHolonomyCost := fun _ _ => 0
  parityInfoAsymmetryCost := fun _ _ => 0

theorem twoCandidatePathFunctional_pathA_dominant {Point : Type u}
    (pathA pathB : EndpointPath Point) :
    ConeGauge.DominantSaddle
      (twoCandidatePathFunctional pathA pathB) false pathA := by
  intro δ
  classical
  by_cases hδ : δ = pathA
  · subst δ
    norm_num [twoCandidatePathFunctional,
      ConeGauge.ThetaGeneralizedEntropy.total]
  · norm_num [twoCandidatePathFunctional,
      ConeGauge.ThetaGeneralizedEntropy.total, hδ]

theorem twoCandidatePathFunctional_pathB_dominant {Point : Type u}
    (pathA pathB : EndpointPath Point) :
    ConeGauge.DominantSaddle
      (twoCandidatePathFunctional pathA pathB) true pathB := by
  intro δ
  classical
  by_cases hδ : δ = pathB
  · subst δ
    norm_num [twoCandidatePathFunctional,
      ConeGauge.ThetaGeneralizedEntropy.total]
  · norm_num [twoCandidatePathFunctional,
      ConeGauge.ThetaGeneralizedEntropy.total, hδ]

/--
A weighted path switch interpreted as a saddle switch for an explicit effective
functional.
-/
structure WeightedPathSwitchSaddleBridge
    {Point : Type u} {Label : Type v} {Seen2 : Type w} {Seen3 : Type x}
    {Weight : Type y}
    {neighbors : Point → Finset Point} {label : Point → Label}
    {pi2 : Label → Seen2} {pi3 : Label → Seen3}
    (W : WeightedSUObservedPathSwitchWitness (Weight := Weight)
      neighbors label pi2 pi3)
    (F : ConeGauge.ThetaGeneralizedEntropy Bool (EndpointPath Point)) where
  pathA_dominant_before : ConeGauge.DominantSaddle F false W.switch.pathA
  pathB_dominant_after : ConeGauge.DominantSaddle F true W.switch.pathB

namespace WeightedPathSwitchSaddleBridge

def toSaddleSwitch
    {Point : Type u} {Label : Type v} {Seen2 : Type w} {Seen3 : Type x}
    {Weight : Type y}
    {neighbors : Point → Finset Point} {label : Point → Label}
    {pi2 : Label → Seen2} {pi3 : Label → Seen3}
    {W : WeightedSUObservedPathSwitchWitness (Weight := Weight)
      neighbors label pi2 pi3}
    {F : ConeGauge.ThetaGeneralizedEntropy Bool (EndpointPath Point)}
    (B : WeightedPathSwitchSaddleBridge W F) :
    ConeGauge.SaddleSwitch F false true where
  oldCandidate := W.switch.pathA
  newCandidate := W.switch.pathB
  oldDominant := B.pathA_dominant_before
  newDominant := B.pathB_dominant_after
  switched := W.switch.pathA_ne_pathB

noncomputable def ofTwoCandidateFunctional
    {Point : Type u} {Label : Type v} {Seen2 : Type w} {Seen3 : Type x}
    {Weight : Type y}
    {neighbors : Point → Finset Point} {label : Point → Label}
    {pi2 : Label → Seen2} {pi3 : Label → Seen3}
    (W : WeightedSUObservedPathSwitchWitness (Weight := Weight)
      neighbors label pi2 pi3) :
    WeightedPathSwitchSaddleBridge W
      (twoCandidatePathFunctional W.switch.pathA W.switch.pathB) where
  pathA_dominant_before :=
    twoCandidatePathFunctional_pathA_dominant W.switch.pathA W.switch.pathB
  pathB_dominant_after :=
    twoCandidatePathFunctional_pathB_dominant W.switch.pathA W.switch.pathB

end WeightedPathSwitchSaddleBridge

/--
A shortest-path switch interpreted as a saddle switch for an explicit effective
functional.
-/
structure ShortestPathSwitchSaddleBridge
    {Point : Type u} {Label : Type v} {Seen2 : Type w} {Seen3 : Type x}
    {neighbors : Point → Finset Point} {label : Point → Label}
    {pi2 : Label → Seen2} {pi3 : Label → Seen3}
    (W : ShortestSUObservedPathSwitchWitness neighbors label pi2 pi3)
    (F : ConeGauge.ThetaGeneralizedEntropy Bool (EndpointPath Point)) where
  pathA_dominant_before : ConeGauge.DominantSaddle F false W.switch.pathA
  pathB_dominant_after : ConeGauge.DominantSaddle F true W.switch.pathB

namespace ShortestPathSwitchSaddleBridge

def toSaddleSwitch
    {Point : Type u} {Label : Type v} {Seen2 : Type w} {Seen3 : Type x}
    {neighbors : Point → Finset Point} {label : Point → Label}
    {pi2 : Label → Seen2} {pi3 : Label → Seen3}
    {W : ShortestSUObservedPathSwitchWitness neighbors label pi2 pi3}
    {F : ConeGauge.ThetaGeneralizedEntropy Bool (EndpointPath Point)}
    (B : ShortestPathSwitchSaddleBridge W F) :
    ConeGauge.SaddleSwitch F false true where
  oldCandidate := W.switch.pathA
  newCandidate := W.switch.pathB
  oldDominant := B.pathA_dominant_before
  newDominant := B.pathB_dominant_after
  switched := W.switch.pathA_ne_pathB

noncomputable def ofTwoCandidateFunctional
    {Point : Type u} {Label : Type v} {Seen2 : Type w} {Seen3 : Type x}
    {neighbors : Point → Finset Point} {label : Point → Label}
    {pi2 : Label → Seen2} {pi3 : Label → Seen3}
    (W : ShortestSUObservedPathSwitchWitness neighbors label pi2 pi3) :
    ShortestPathSwitchSaddleBridge W
      (twoCandidatePathFunctional W.switch.pathA W.switch.pathB) where
  pathA_dominant_before :=
    twoCandidatePathFunctional_pathA_dominant W.switch.pathA W.switch.pathB
  pathB_dominant_after :=
    twoCandidatePathFunctional_pathB_dominant W.switch.pathA W.switch.pathB

end ShortestPathSwitchSaddleBridge

end DecoratedTessellation
end LeanPlayground

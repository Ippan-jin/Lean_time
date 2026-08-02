/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DecoratedTessellation.Regular2D

/-!
# Path-history switches under SU-like observations

This module keeps path switching combinatorial.  It records finite paths,
their observed histories, and witnesses that two equal-endpoint paths collapse
to the same SU(2)-like history while remaining distinct under an SU(3)-like
history.
-/

namespace LeanPlayground
namespace DecoratedTessellation

universe u v w x y

/-- A finite path with explicit endpoints and a list of interior vertices. -/
structure EndpointPath (Point : Type u) where
  source : Point
  target : Point
  interior : List Point

/-- The directed adjacency relation induced by a finite-neighbor function. -/
def Adjacent {Point : Type u} (neighbors : Point → Finset Point)
    (p q : Point) : Prop :=
  q ∈ neighbors p

/-- Every consecutive pair in the list is adjacent. -/
def ConsecutiveAdjacent {Point : Type u} (neighbors : Point → Finset Point) :
    List Point → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => Adjacent neighbors p q ∧ ConsecutiveAdjacent neighbors (q :: rest)

namespace EndpointPath

/-- All vertices of an endpoint path, including endpoints. -/
def vertices {Point : Type u} (γ : EndpointPath Point) : List Point :=
  γ.source :: γ.interior ++ [γ.target]

/-- The edge count of an endpoint path. -/
def length {Point : Type u} (γ : EndpointPath Point) : ℕ :=
  γ.interior.length + 1

/-- Validity of an endpoint path with respect to a finite-neighbor relation. -/
def Valid {Point : Type u} (neighbors : Point → Finset Point)
    (γ : EndpointPath Point) : Prop :=
  ConsecutiveAdjacent neighbors γ.vertices

end EndpointPath

/-- The observed history of labels along a path. -/
def ObservedPathHistory {Point : Type u} {Label : Type v} {Seen : Type w}
    (label : Point → Label) (pi : Label → Seen) (γ : EndpointPath Point) :
    List Seen :=
  γ.vertices.map (fun p => pi (label p))

/-- Two endpoint paths have the same endpoints. -/
def SameEndpoints {Point : Type u} (γ₁ γ₂ : EndpointPath Point) : Prop :=
  γ₁.source = γ₂.source ∧ γ₁.target = γ₂.target

/--
A shortest path is a valid path whose length is minimal among valid paths with
the same endpoints.
-/
def IsShortestPath {Point : Type u} (neighbors : Point → Finset Point)
    (γ : EndpointPath Point) : Prop :=
  γ.Valid neighbors ∧
    ∀ δ : EndpointPath Point,
      SameEndpoints γ δ → δ.Valid neighbors → γ.length ≤ δ.length

/--
Two same-endpoint, same-length paths which collapse to the same SU(2)-like
observed history but remain distinct under an SU(3)-like observation.
-/
structure SUObservedPathSwitchWitness {Point : Type u} {Label : Type v}
    {Seen2 : Type w} {Seen3 : Type x}
    (neighbors : Point → Finset Point) (label : Point → Label)
    (pi2 : Label → Seen2) (pi3 : Label → Seen3) where
  pathA : EndpointPath Point
  pathB : EndpointPath Point
  pathA_valid : pathA.Valid neighbors
  pathB_valid : pathB.Valid neighbors
  sameEndpoints : SameEndpoints pathA pathB
  sameLength : pathA.length = pathB.length
  su2SameHistory :
    ObservedPathHistory label pi2 pathA =
      ObservedPathHistory label pi2 pathB
  su3DifferentHistory :
    ObservedPathHistory label pi3 pathA ≠
      ObservedPathHistory label pi3 pathB

/--
A path-switch witness whose two branches are also shortest paths between their
common endpoints.
-/
structure ShortestSUObservedPathSwitchWitness {Point : Type u} {Label : Type v}
    {Seen2 : Type w} {Seen3 : Type x}
    (neighbors : Point → Finset Point) (label : Point → Label)
    (pi2 : Label → Seen2) (pi3 : Label → Seen3) where
  switch : SUObservedPathSwitchWitness neighbors label pi2 pi3
  pathA_shortest : IsShortestPath neighbors switch.pathA
  pathB_shortest : IsShortestPath neighbors switch.pathB

/--
A weighted path-switch witness.  Weight separation is an explicit field, not a
consequence inferred from SU(3)-visible history separation.
-/
structure WeightedSUObservedPathSwitchWitness {Point : Type u} {Label : Type v}
    {Seen2 : Type w} {Seen3 : Type x} {Weight : Type y}
    (neighbors : Point → Finset Point) (label : Point → Label)
    (pi2 : Label → Seen2) (pi3 : Label → Seen3) where
  switch : SUObservedPathSwitchWitness neighbors label pi2 pi3
  weight : List Seen3 → Weight
  su3WeightDifferent :
    weight (ObservedPathHistory label pi3 switch.pathA) ≠
      weight (ObservedPathHistory label pi3 switch.pathB)

end DecoratedTessellation
end LeanPlayground

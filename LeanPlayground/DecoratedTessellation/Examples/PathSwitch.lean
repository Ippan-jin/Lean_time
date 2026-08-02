/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DecoratedTessellation.ConeGaugeBridge
import LeanPlayground.DecoratedTessellation.Examples.Basic
import LeanPlayground.ConeGauge.Entropy.Constructors

/-!
# Concrete path-history switch examples

This module gives a minimal triangular-lattice example: two valid equal-length
paths with the same endpoints collapse to the same SU(2)-like history, but are
distinguished by an SU(3)-like identity observation.
-/

namespace LeanPlayground
namespace DecoratedTessellation
namespace Examples

/-- Path A: `(0,0) → (1,0) → (1,1)` on the triangular lattice. -/
def triangularPathSwitchA : EndpointPath TriangularPoint where
  source := (0, 0)
  target := (1, 1)
  interior := [(1, 0)]

/-- Path B: `(0,0) → (0,1) → (1,1)` on the triangular lattice. -/
def triangularPathSwitchB : EndpointPath TriangularPoint where
  source := (0, 0)
  target := (1, 1)
  interior := [(0, 1)]

/--
A local representation-label decoration separating the two middle vertices.
All points except `(0,1)` are assigned the fundamental label.
-/
def triangularPathSwitchLabel (p : TriangularPoint) : RepLabel :=
  if p = ((0, 1) : TriangularPoint) then
    RepLabel.antiFundamental
  else
    RepLabel.fundamental

/-- SU(2)-like collapsed path observation for the toy representation labels. -/
def repLabelPathSU2Collapse : RepLabel → Unit :=
  fun _ => ()

/-- SU(3)-like identity path observation for the toy representation labels. -/
def repLabelPathSU3Identity : RepLabel → RepLabel :=
  id

theorem triangularPathSwitchA_valid :
    triangularPathSwitchA.Valid triangularNeighbors := by
  simp [EndpointPath.Valid, EndpointPath.vertices, triangularPathSwitchA,
    ConsecutiveAdjacent, Adjacent, triangularNeighbors, triangularDirections]

theorem triangularPathSwitchB_valid :
    triangularPathSwitchB.Valid triangularNeighbors := by
  simp [EndpointPath.Valid, EndpointPath.vertices, triangularPathSwitchB,
    ConsecutiveAdjacent, Adjacent, triangularNeighbors, triangularDirections]

theorem triangularPathSwitch_sameEndpoints :
    SameEndpoints triangularPathSwitchA triangularPathSwitchB := by
  simp [SameEndpoints, triangularPathSwitchA, triangularPathSwitchB]

theorem triangularPathSwitch_sameLength :
    triangularPathSwitchA.length = triangularPathSwitchB.length := by
  rfl

theorem triangularPathSwitch_noDirectEdge :
    ((1, 1) : TriangularPoint) ∉ triangularNeighbors ((0, 0) : TriangularPoint) := by
  simp [triangularNeighbors, triangularDirections]

theorem triangularPathSwitch_length_ge_two_of_valid
    {δ : EndpointPath TriangularPoint}
    (hend : SameEndpoints triangularPathSwitchA δ)
    (hvalid : δ.Valid triangularNeighbors) :
    2 ≤ δ.length := by
  rcases δ with ⟨source, target, interior⟩
  rcases hend with ⟨hsource, htarget⟩
  cases interior with
  | nil =>
      exfalso
      have hdirect0 : target ∈ triangularNeighbors source := by
        simpa [EndpointPath.Valid, EndpointPath.vertices, ConsecutiveAdjacent,
          Adjacent] using hvalid
      have hsource_eq : triangularPathSwitchA.source = source := by
        simpa using hsource
      have htarget_eq : triangularPathSwitchA.target = target := by
        simpa using htarget
      have hdirect1 := hdirect0
      rw [← htarget_eq, ← hsource_eq] at hdirect1
      have hdirect :
          ((1, 1) : TriangularPoint) ∈ triangularNeighbors ((0, 0) : TriangularPoint) := by
        simpa [triangularPathSwitchA] using hdirect1
      exact triangularPathSwitch_noDirectEdge hdirect
  | cons middle rest =>
      simp [EndpointPath.length]

theorem triangularPathSwitchA_shortest :
    IsShortestPath triangularNeighbors triangularPathSwitchA := by
  constructor
  · exact triangularPathSwitchA_valid
  · intro δ hend hvalid
    simpa [EndpointPath.length, triangularPathSwitchA]
      using triangularPathSwitch_length_ge_two_of_valid hend hvalid

theorem triangularPathSwitchB_shortest :
    IsShortestPath triangularNeighbors triangularPathSwitchB := by
  constructor
  · exact triangularPathSwitchB_valid
  · intro δ hend hvalid
    have hendA : SameEndpoints triangularPathSwitchA δ := by
      rcases hend with ⟨hsource, htarget⟩
      exact ⟨hsource, htarget⟩
    simpa [EndpointPath.length, triangularPathSwitchB]
      using triangularPathSwitch_length_ge_two_of_valid hendA hvalid

theorem triangularPathSwitch_su2SameHistory :
    ObservedPathHistory triangularPathSwitchLabel repLabelPathSU2Collapse
        triangularPathSwitchA =
      ObservedPathHistory triangularPathSwitchLabel repLabelPathSU2Collapse
        triangularPathSwitchB := by
  rfl

theorem triangularPathSwitch_su3DifferentHistory :
    ObservedPathHistory triangularPathSwitchLabel repLabelPathSU3Identity
        triangularPathSwitchA ≠
      ObservedPathHistory triangularPathSwitchLabel repLabelPathSU3Identity
        triangularPathSwitchB := by
  simp [ObservedPathHistory, EndpointPath.vertices, triangularPathSwitchA,
    triangularPathSwitchB, triangularPathSwitchLabel, repLabelPathSU3Identity]

/--
Concrete switch witness: the paths are equal-endpoint and equal-length; SU(2)
collapses their observed histories, while SU(3) keeps the middle-label
difference visible.
-/
def triangularRepLabelPathSwitchWitness :
    SUObservedPathSwitchWitness triangularNeighbors triangularPathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity where
  pathA := triangularPathSwitchA
  pathB := triangularPathSwitchB
  pathA_valid := triangularPathSwitchA_valid
  pathB_valid := triangularPathSwitchB_valid
  sameEndpoints := triangularPathSwitch_sameEndpoints
  sameLength := triangularPathSwitch_sameLength
  su2SameHistory := triangularPathSwitch_su2SameHistory
  su3DifferentHistory := triangularPathSwitch_su3DifferentHistory

/--
The same path switch, now recorded as a switch between shortest path
candidates.
-/
def triangularRepLabelShortestPathSwitchWitness :
    ShortestSUObservedPathSwitchWitness triangularNeighbors triangularPathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity where
  switch := triangularRepLabelPathSwitchWitness
  pathA_shortest := triangularPathSwitchA_shortest
  pathB_shortest := triangularPathSwitchB_shortest

/-- A toy readout that assigns a distinct value to the SU(3)-visible B-history. -/
def repLabelHistoryToyWeight : List RepLabel → ℕ
  | [RepLabel.fundamental, RepLabel.antiFundamental, RepLabel.fundamental] => 1
  | _ => 0

theorem triangularRepLabelToyWeightDifferent :
    repLabelHistoryToyWeight
        (ObservedPathHistory triangularPathSwitchLabel repLabelPathSU3Identity
          triangularPathSwitchA) ≠
      repLabelHistoryToyWeight
        (ObservedPathHistory triangularPathSwitchLabel repLabelPathSU3Identity
          triangularPathSwitchB) := by
  simp [repLabelHistoryToyWeight, ObservedPathHistory, EndpointPath.vertices,
    triangularPathSwitchA, triangularPathSwitchB, triangularPathSwitchLabel,
    repLabelPathSU3Identity]

/--
A concrete weighted switch witness.  The weight separation is supplied
explicitly for this toy readout.
-/
def triangularRepLabelWeightedPathSwitchWitness :
    WeightedSUObservedPathSwitchWitness (Weight := ℕ) triangularNeighbors triangularPathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity where
  switch := triangularRepLabelPathSwitchWitness
  weight := repLabelHistoryToyWeight
  su3WeightDifferent := triangularRepLabelToyWeightDifferent

/-- The path switch packaged as a hidden SU2/SU3 history difference. -/
def triangularRepLabelHiddenHistoryDifference :
    HiddenHistoryDifference triangularNeighbors triangularPathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity where
  switch := triangularRepLabelPathSwitchWitness

/-- The shortest path switch packaged as a hidden history difference. -/
def triangularRepLabelShortestHiddenHistoryDifference :
    ShortestHiddenHistoryDifference triangularNeighbors triangularPathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity where
  switch := triangularRepLabelShortestPathSwitchWitness

/--
A concrete leakage proxy: the SU3-visible path history difference is separated
by the toy readout.
-/
def triangularRepLabelLeakageProxy :
    LeakageProxy (Observable := ℕ) triangularNeighbors triangularPathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity where
  hidden := triangularRepLabelHiddenHistoryDifference
  readout := repLabelHistoryToyWeight
  readoutDifferent := triangularRepLabelToyWeightDifferent

/--
A concrete shortest-candidate leakage proxy using the same toy readout.
-/
def triangularRepLabelShortestLeakageProxy :
    ShortestLeakageProxy (Observable := ℕ) triangularNeighbors triangularPathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity where
  hidden := triangularRepLabelShortestHiddenHistoryDifference
  readout := repLabelHistoryToyWeight
  readoutDifferent := triangularRepLabelToyWeightDifferent

/--
The same toy readout interpreted as a syndrome-like external diagnostic.
-/
def triangularRepLabelSyndromeReadoutProxy :
    SyndromeReadoutProxy (Syndrome := ℕ) triangularNeighbors triangularPathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity :=
  SyndromeReadoutProxy.ofLeakageProxy triangularRepLabelLeakageProxy

/--
The shortest-candidate leakage proxy interpreted as a syndrome-like readout.
-/
def triangularRepLabelShortestSyndromeReadoutProxy :
    ShortestSyndromeReadoutProxy (Syndrome := ℕ) triangularNeighbors triangularPathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity :=
  ShortestSyndromeReadoutProxy.ofLeakageProxy triangularRepLabelShortestLeakageProxy

/--
A toy transition whose pseudo-entropy imaginary part is explicitly nonzero.
This is the additional assumption needed to cross from syndrome-like readout to
a nonzero internal-time reading.
-/
def triangularRepLabelSyndromeTransition : ConeGauge.TransitionState :=
  ConeGauge.TransitionState.ofParts True 0 1

/--
The minimal safe bridge: the syndrome-like readout is carried as context, while
the nonzero pseudo-entropy imaginary part is supplied explicitly.
-/
def triangularRepLabelSyndromePseudoEntropyContribution :
    SyndromePseudoEntropyContribution triangularRepLabelSyndromeReadoutProxy
      triangularRepLabelSyndromeTransition where
  syndromeSurvives := True
  syndromeSurvives_holds := trivial
  pseudoEntropyImaginaryNonzero := by
    norm_num [triangularRepLabelSyndromeTransition]

/--
The toy syndrome bridge reaches a nonzero internal-time reading only through the
explicit pseudo-entropy contribution package.
-/
theorem triangularRepLabelSyndrome_hasNonzeroInternalTimeReading :
    ConeGauge.HasNonzeroInternalTimeReading
      triangularRepLabelSyndromeTransition :=
  hasNonzeroInternalTimeReading_of_syndromePseudoEntropyContribution
    triangularRepLabelSyndromePseudoEntropyContribution

/--
A real-pseudo-entropy transition used as a contrast case for the same
syndrome-like readout.
-/
def triangularRepLabelRealSyndromeTransition : ConeGauge.TransitionState :=
  ConeGauge.TransitionState.realPseudoEntropy True 1

/--
The same syndrome-like readout does not override the real-pseudo-entropy
guardrail.
-/
theorem triangularRepLabelSyndrome_atInternalTimeOrigin_of_realPseudoEntropy :
    ConeGauge.AtInternalTimeOrigin triangularRepLabelRealSyndromeTransition :=
  syndromeReadoutProxy_atInternalTimeOrigin_of_realPseudoEntropy
    triangularRepLabelSyndromeReadoutProxy
    (ConeGauge.TransitionState.realPseudoEntropy_isReal True 1)

@[deprecated triangularRepLabelSyndrome_hasNonzeroInternalTimeReading
    (since := "2026-07-22")]
theorem triangularRepLabelSyndrome_hasInternalTime :
    ConeGauge.HasNonzeroInternalTimeReading triangularRepLabelSyndromeTransition :=
  triangularRepLabelSyndrome_hasNonzeroInternalTimeReading

@[deprecated
    triangularRepLabelSyndrome_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem triangularRepLabelSyndrome_noInternalTime_of_realPseudoEntropy :
    ConeGauge.AtInternalTimeOrigin triangularRepLabelRealSyndromeTransition :=
  triangularRepLabelSyndrome_atInternalTimeOrigin_of_realPseudoEntropy

/-!
## Square-lattice path switch
-/

/-- Square path A: `(0,0) → (1,0) → (1,1)`. -/
def squarePathSwitchA : EndpointPath SquarePoint where
  source := (0, 0)
  target := (1, 1)
  interior := [(1, 0)]

/-- Square path B: `(0,0) → (0,1) → (1,1)`. -/
def squarePathSwitchB : EndpointPath SquarePoint where
  source := (0, 0)
  target := (1, 1)
  interior := [(0, 1)]

/-- A local square-lattice label separating the two middle vertices. -/
def squarePathSwitchLabel (p : SquarePoint) : RepLabel :=
  if p = ((0, 1) : SquarePoint) then
    RepLabel.antiFundamental
  else
    RepLabel.fundamental

theorem squarePathSwitchA_valid :
    squarePathSwitchA.Valid squareNeighbors := by
  simp [EndpointPath.Valid, EndpointPath.vertices, squarePathSwitchA,
    ConsecutiveAdjacent, Adjacent, squareNeighbors, squareDirections]

theorem squarePathSwitchB_valid :
    squarePathSwitchB.Valid squareNeighbors := by
  simp [EndpointPath.Valid, EndpointPath.vertices, squarePathSwitchB,
    ConsecutiveAdjacent, Adjacent, squareNeighbors, squareDirections]

theorem squarePathSwitch_sameEndpoints :
    SameEndpoints squarePathSwitchA squarePathSwitchB := by
  simp [SameEndpoints, squarePathSwitchA, squarePathSwitchB]

theorem squarePathSwitch_sameLength :
    squarePathSwitchA.length = squarePathSwitchB.length := by
  rfl

theorem squarePathSwitch_noDirectEdge :
    ((1, 1) : SquarePoint) ∉ squareNeighbors ((0, 0) : SquarePoint) := by
  simp [squareNeighbors, squareDirections]

theorem squarePathSwitch_length_ge_two_of_valid
    {δ : EndpointPath SquarePoint}
    (hend : SameEndpoints squarePathSwitchA δ)
    (hvalid : δ.Valid squareNeighbors) :
    2 ≤ δ.length := by
  rcases δ with ⟨source, target, interior⟩
  rcases hend with ⟨hsource, htarget⟩
  cases interior with
  | nil =>
      exfalso
      have hdirect0 : target ∈ squareNeighbors source := by
        simpa [EndpointPath.Valid, EndpointPath.vertices, ConsecutiveAdjacent,
          Adjacent] using hvalid
      have hsource_eq : squarePathSwitchA.source = source := by
        simpa using hsource
      have htarget_eq : squarePathSwitchA.target = target := by
        simpa using htarget
      have hdirect1 := hdirect0
      rw [← htarget_eq, ← hsource_eq] at hdirect1
      have hdirect :
          ((1, 1) : SquarePoint) ∈ squareNeighbors ((0, 0) : SquarePoint) := by
        simpa [squarePathSwitchA] using hdirect1
      exact squarePathSwitch_noDirectEdge hdirect
  | cons middle rest =>
      simp [EndpointPath.length]

theorem squarePathSwitchA_shortest :
    IsShortestPath squareNeighbors squarePathSwitchA := by
  constructor
  · exact squarePathSwitchA_valid
  · intro δ hend hvalid
    simpa [EndpointPath.length, squarePathSwitchA]
      using squarePathSwitch_length_ge_two_of_valid hend hvalid

theorem squarePathSwitchB_shortest :
    IsShortestPath squareNeighbors squarePathSwitchB := by
  constructor
  · exact squarePathSwitchB_valid
  · intro δ hend hvalid
    have hendA : SameEndpoints squarePathSwitchA δ := by
      rcases hend with ⟨hsource, htarget⟩
      exact ⟨hsource, htarget⟩
    simpa [EndpointPath.length, squarePathSwitchB]
      using squarePathSwitch_length_ge_two_of_valid hendA hvalid

theorem squarePathSwitch_su2SameHistory :
    ObservedPathHistory squarePathSwitchLabel repLabelPathSU2Collapse
        squarePathSwitchA =
      ObservedPathHistory squarePathSwitchLabel repLabelPathSU2Collapse
        squarePathSwitchB := by
  rfl

theorem squarePathSwitch_su3DifferentHistory :
    ObservedPathHistory squarePathSwitchLabel repLabelPathSU3Identity
        squarePathSwitchA ≠
      ObservedPathHistory squarePathSwitchLabel repLabelPathSU3Identity
        squarePathSwitchB := by
  simp [ObservedPathHistory, EndpointPath.vertices, squarePathSwitchA,
    squarePathSwitchB, squarePathSwitchLabel, repLabelPathSU3Identity]

theorem squareRepLabelToyWeightDifferent :
    repLabelHistoryToyWeight
        (ObservedPathHistory squarePathSwitchLabel repLabelPathSU3Identity
          squarePathSwitchA) ≠
      repLabelHistoryToyWeight
        (ObservedPathHistory squarePathSwitchLabel repLabelPathSU3Identity
          squarePathSwitchB) := by
  simp [repLabelHistoryToyWeight, ObservedPathHistory, EndpointPath.vertices,
    squarePathSwitchA, squarePathSwitchB, squarePathSwitchLabel,
    repLabelPathSU3Identity]

def squareRepLabelPathSwitchWitness :
    SUObservedPathSwitchWitness squareNeighbors squarePathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity where
  pathA := squarePathSwitchA
  pathB := squarePathSwitchB
  pathA_valid := squarePathSwitchA_valid
  pathB_valid := squarePathSwitchB_valid
  sameEndpoints := squarePathSwitch_sameEndpoints
  sameLength := squarePathSwitch_sameLength
  su2SameHistory := squarePathSwitch_su2SameHistory
  su3DifferentHistory := squarePathSwitch_su3DifferentHistory

def squareRepLabelShortestPathSwitchWitness :
    ShortestSUObservedPathSwitchWitness squareNeighbors squarePathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity where
  switch := squareRepLabelPathSwitchWitness
  pathA_shortest := squarePathSwitchA_shortest
  pathB_shortest := squarePathSwitchB_shortest

def squareRepLabelHiddenHistoryDifference :
    HiddenHistoryDifference squareNeighbors squarePathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity where
  switch := squareRepLabelPathSwitchWitness

def squareRepLabelShortestHiddenHistoryDifference :
    ShortestHiddenHistoryDifference squareNeighbors squarePathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity where
  switch := squareRepLabelShortestPathSwitchWitness

def squareRepLabelLeakageProxy :
    LeakageProxy (Observable := ℕ) squareNeighbors squarePathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity where
  hidden := squareRepLabelHiddenHistoryDifference
  readout := repLabelHistoryToyWeight
  readoutDifferent := squareRepLabelToyWeightDifferent

def squareRepLabelShortestLeakageProxy :
    ShortestLeakageProxy (Observable := ℕ) squareNeighbors squarePathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity where
  hidden := squareRepLabelShortestHiddenHistoryDifference
  readout := repLabelHistoryToyWeight
  readoutDifferent := squareRepLabelLeakageProxy.readoutDifferent

def squareRepLabelSyndromeReadoutProxy :
    SyndromeReadoutProxy (Syndrome := ℕ) squareNeighbors squarePathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity :=
  SyndromeReadoutProxy.ofLeakageProxy squareRepLabelLeakageProxy

def squareRepLabelShortestSyndromeReadoutProxy :
    ShortestSyndromeReadoutProxy (Syndrome := ℕ) squareNeighbors squarePathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity :=
  ShortestSyndromeReadoutProxy.ofLeakageProxy squareRepLabelShortestLeakageProxy

def squareRepLabelSyndromeTransition : ConeGauge.TransitionState :=
  ConeGauge.TransitionState.ofParts True 0 1

def squareRepLabelSyndromePseudoEntropyContribution :
    SyndromePseudoEntropyContribution squareRepLabelSyndromeReadoutProxy
      squareRepLabelSyndromeTransition where
  syndromeSurvives := True
  syndromeSurvives_holds := trivial
  pseudoEntropyImaginaryNonzero := by
    norm_num [squareRepLabelSyndromeTransition]

theorem squareRepLabelSyndrome_hasNonzeroInternalTimeReading :
    ConeGauge.HasNonzeroInternalTimeReading squareRepLabelSyndromeTransition :=
  hasNonzeroInternalTimeReading_of_syndromePseudoEntropyContribution
    squareRepLabelSyndromePseudoEntropyContribution

def squareRepLabelRealSyndromeTransition : ConeGauge.TransitionState :=
  ConeGauge.TransitionState.realPseudoEntropy True 1

theorem squareRepLabelSyndrome_atInternalTimeOrigin_of_realPseudoEntropy :
    ConeGauge.AtInternalTimeOrigin squareRepLabelRealSyndromeTransition :=
  syndromeReadoutProxy_atInternalTimeOrigin_of_realPseudoEntropy
    squareRepLabelSyndromeReadoutProxy
    (ConeGauge.TransitionState.realPseudoEntropy_isReal True 1)

@[deprecated squareRepLabelSyndrome_hasNonzeroInternalTimeReading
    (since := "2026-07-22")]
theorem squareRepLabelSyndrome_hasInternalTime :
    ConeGauge.HasNonzeroInternalTimeReading squareRepLabelSyndromeTransition :=
  squareRepLabelSyndrome_hasNonzeroInternalTimeReading

@[deprecated squareRepLabelSyndrome_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem squareRepLabelSyndrome_noInternalTime_of_realPseudoEntropy :
    ConeGauge.AtInternalTimeOrigin squareRepLabelRealSyndromeTransition :=
  squareRepLabelSyndrome_atInternalTimeOrigin_of_realPseudoEntropy

/-!
## Hexagonal-lattice path switch
-/

/-- Hex path A around one side of a hexagonal 6-cycle. -/
def hexPathSwitchA : EndpointPath HexPoint where
  source := ((0, 0), false)
  target := ((1, -1), true)
  interior := [((0, 0), true), ((1, 0), false)]

/-- Hex path B around the other side of the same hexagonal 6-cycle. -/
def hexPathSwitchB : EndpointPath HexPoint where
  source := ((0, 0), false)
  target := ((1, -1), true)
  interior := [((0, -1), true), ((1, -1), false)]

/-- A local hexagonal-lattice label separating one middle vertex of path B. -/
def hexPathSwitchLabel (p : HexPoint) : RepLabel :=
  if p = (((0, -1) : SquarePoint), true) then
    RepLabel.antiFundamental
  else
    RepLabel.fundamental

theorem hexPathSwitchA_valid :
    hexPathSwitchA.Valid hexNeighbors := by
  norm_num [EndpointPath.Valid, EndpointPath.vertices, hexPathSwitchA,
    ConsecutiveAdjacent, Adjacent, hexNeighbors, hexFalseNeighborOffsets,
    hexTrueNeighborOffsets]
  left
  rfl

theorem hexPathSwitchB_valid :
    hexPathSwitchB.Valid hexNeighbors := by
  norm_num [EndpointPath.Valid, EndpointPath.vertices, hexPathSwitchB,
    ConsecutiveAdjacent, Adjacent, hexNeighbors, hexFalseNeighborOffsets,
    hexTrueNeighborOffsets]
  left
  rfl

theorem hexPathSwitch_sameEndpoints :
    SameEndpoints hexPathSwitchA hexPathSwitchB := by
  simp [SameEndpoints, hexPathSwitchA, hexPathSwitchB]

theorem hexPathSwitch_sameLength :
    hexPathSwitchA.length = hexPathSwitchB.length := by
  rfl

theorem hexNeighbors_color_flip {p q : HexPoint}
    (h : q ∈ hexNeighbors p) : q.2 = !p.2 := by
  rcases p with ⟨pCoord, pColor⟩
  rcases q with ⟨qCoord, qColor⟩
  cases pColor <;> cases qColor <;>
    simp [hexNeighbors, hexFalseNeighborOffsets, hexTrueNeighborOffsets] at h ⊢

theorem hexPathSwitch_noDirectEdge :
    hexPathSwitchA.target ∉ hexNeighbors hexPathSwitchA.source := by
  simp [hexPathSwitchA, hexNeighbors, hexFalseNeighborOffsets]

theorem hexPathSwitch_length_ge_three_of_valid
    {δ : EndpointPath HexPoint}
    (hend : SameEndpoints hexPathSwitchA δ)
    (hvalid : δ.Valid hexNeighbors) :
    3 ≤ δ.length := by
  rcases δ with ⟨source, target, interior⟩
  rcases hend with ⟨hsource, htarget⟩
  cases interior with
  | nil =>
      exfalso
      have hdirect0 : target ∈ hexNeighbors source := by
        simpa [EndpointPath.Valid, EndpointPath.vertices, ConsecutiveAdjacent,
          Adjacent] using hvalid
      have hsource_eq : hexPathSwitchA.source = source := by
        simpa using hsource
      have htarget_eq : hexPathSwitchA.target = target := by
        simpa using htarget
      have hdirect1 := hdirect0
      rw [← htarget_eq, ← hsource_eq] at hdirect1
      exact hexPathSwitch_noDirectEdge hdirect1
  | cons middle rest =>
      cases rest with
      | nil =>
          exfalso
          have hedges :
              middle ∈ hexNeighbors source ∧ target ∈ hexNeighbors middle := by
            simpa [EndpointPath.Valid, EndpointPath.vertices, ConsecutiveAdjacent,
              Adjacent] using hvalid
          have hsource_eq : hexPathSwitchA.source = source := by
            simpa using hsource
          have htarget_eq : hexPathSwitchA.target = target := by
            simpa using htarget
          have hsm := hedges.1
          have hmt := hedges.2
          rw [← hsource_eq] at hsm
          rw [← htarget_eq] at hmt
          have hmiddle : middle.2 = true := by
            have hflip := hexNeighbors_color_flip hsm
            change middle.2 = true at hflip
            exact hflip
          have hflip := hexNeighbors_color_flip hmt
          rw [hmiddle] at hflip
          change true = false at hflip
          cases hflip
      | cons second restTail =>
          simp [EndpointPath.length]

theorem hexPathSwitchA_shortest :
    IsShortestPath hexNeighbors hexPathSwitchA := by
  constructor
  · exact hexPathSwitchA_valid
  · intro δ hend hvalid
    simpa [EndpointPath.length, hexPathSwitchA]
      using hexPathSwitch_length_ge_three_of_valid hend hvalid

theorem hexPathSwitchB_shortest :
    IsShortestPath hexNeighbors hexPathSwitchB := by
  constructor
  · exact hexPathSwitchB_valid
  · intro δ hend hvalid
    have hendA : SameEndpoints hexPathSwitchA δ := by
      rcases hend with ⟨hsource, htarget⟩
      exact ⟨hsource, htarget⟩
    simpa [EndpointPath.length, hexPathSwitchB]
      using hexPathSwitch_length_ge_three_of_valid hendA hvalid

theorem hexPathSwitch_su2SameHistory :
    ObservedPathHistory hexPathSwitchLabel repLabelPathSU2Collapse
        hexPathSwitchA =
      ObservedPathHistory hexPathSwitchLabel repLabelPathSU2Collapse
        hexPathSwitchB := by
  rfl

theorem hexPathSwitch_su3DifferentHistory :
    ObservedPathHistory hexPathSwitchLabel repLabelPathSU3Identity
        hexPathSwitchA ≠
      ObservedPathHistory hexPathSwitchLabel repLabelPathSU3Identity
        hexPathSwitchB := by
  simp [ObservedPathHistory, EndpointPath.vertices, hexPathSwitchA,
    hexPathSwitchB, hexPathSwitchLabel, repLabelPathSU3Identity]

/-- A toy readout for four-vertex SU(3)-visible hexagonal path histories. -/
def repLabelHistoryToyWeight4 : List RepLabel → ℕ
  | [RepLabel.fundamental, RepLabel.antiFundamental,
      RepLabel.fundamental, RepLabel.fundamental] => 1
  | _ => 0

theorem hexRepLabelToyWeightDifferent :
    repLabelHistoryToyWeight4
        (ObservedPathHistory hexPathSwitchLabel repLabelPathSU3Identity
          hexPathSwitchA) ≠
      repLabelHistoryToyWeight4
        (ObservedPathHistory hexPathSwitchLabel repLabelPathSU3Identity
          hexPathSwitchB) := by
  simp [repLabelHistoryToyWeight4, ObservedPathHistory, EndpointPath.vertices,
    hexPathSwitchA, hexPathSwitchB, hexPathSwitchLabel, repLabelPathSU3Identity]

def hexRepLabelPathSwitchWitness :
    SUObservedPathSwitchWitness hexNeighbors hexPathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity where
  pathA := hexPathSwitchA
  pathB := hexPathSwitchB
  pathA_valid := hexPathSwitchA_valid
  pathB_valid := hexPathSwitchB_valid
  sameEndpoints := hexPathSwitch_sameEndpoints
  sameLength := hexPathSwitch_sameLength
  su2SameHistory := hexPathSwitch_su2SameHistory
  su3DifferentHistory := hexPathSwitch_su3DifferentHistory

def hexRepLabelShortestPathSwitchWitness :
    ShortestSUObservedPathSwitchWitness hexNeighbors hexPathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity where
  switch := hexRepLabelPathSwitchWitness
  pathA_shortest := hexPathSwitchA_shortest
  pathB_shortest := hexPathSwitchB_shortest

def hexRepLabelWeightedPathSwitchWitness :
    WeightedSUObservedPathSwitchWitness (Weight := ℕ) hexNeighbors hexPathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity where
  switch := hexRepLabelPathSwitchWitness
  weight := repLabelHistoryToyWeight4
  su3WeightDifferent := hexRepLabelToyWeightDifferent

def hexRepLabelHiddenHistoryDifference :
    HiddenHistoryDifference hexNeighbors hexPathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity where
  switch := hexRepLabelPathSwitchWitness

def hexRepLabelShortestHiddenHistoryDifference :
    ShortestHiddenHistoryDifference hexNeighbors hexPathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity where
  switch := hexRepLabelShortestPathSwitchWitness

def hexRepLabelLeakageProxy :
    LeakageProxy (Observable := ℕ) hexNeighbors hexPathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity where
  hidden := hexRepLabelHiddenHistoryDifference
  readout := repLabelHistoryToyWeight4
  readoutDifferent := hexRepLabelToyWeightDifferent

def hexRepLabelShortestLeakageProxy :
    ShortestLeakageProxy (Observable := ℕ) hexNeighbors hexPathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity where
  hidden := hexRepLabelShortestHiddenHistoryDifference
  readout := repLabelHistoryToyWeight4
  readoutDifferent := hexRepLabelToyWeightDifferent

def hexRepLabelSyndromeReadoutProxy :
    SyndromeReadoutProxy (Syndrome := ℕ) hexNeighbors hexPathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity :=
  SyndromeReadoutProxy.ofLeakageProxy hexRepLabelLeakageProxy

def hexRepLabelShortestSyndromeReadoutProxy :
    ShortestSyndromeReadoutProxy (Syndrome := ℕ) hexNeighbors hexPathSwitchLabel
      repLabelPathSU2Collapse repLabelPathSU3Identity :=
  ShortestSyndromeReadoutProxy.ofLeakageProxy hexRepLabelShortestLeakageProxy

def hexRepLabelSyndromeTransition : ConeGauge.TransitionState :=
  ConeGauge.TransitionState.ofParts True 0 1

def hexRepLabelSyndromePseudoEntropyContribution :
    SyndromePseudoEntropyContribution hexRepLabelSyndromeReadoutProxy
      hexRepLabelSyndromeTransition where
  syndromeSurvives := True
  syndromeSurvives_holds := trivial
  pseudoEntropyImaginaryNonzero := by
    norm_num [hexRepLabelSyndromeTransition]

theorem hexRepLabelSyndrome_hasNonzeroInternalTimeReading :
    ConeGauge.HasNonzeroInternalTimeReading hexRepLabelSyndromeTransition :=
  hasNonzeroInternalTimeReading_of_syndromePseudoEntropyContribution
    hexRepLabelSyndromePseudoEntropyContribution

def hexRepLabelRealSyndromeTransition : ConeGauge.TransitionState :=
  ConeGauge.TransitionState.realPseudoEntropy True 1

theorem hexRepLabelSyndrome_atInternalTimeOrigin_of_realPseudoEntropy :
    ConeGauge.AtInternalTimeOrigin hexRepLabelRealSyndromeTransition :=
  syndromeReadoutProxy_atInternalTimeOrigin_of_realPseudoEntropy
    hexRepLabelSyndromeReadoutProxy
    (ConeGauge.TransitionState.realPseudoEntropy_isReal True 1)

@[deprecated hexRepLabelSyndrome_hasNonzeroInternalTimeReading
    (since := "2026-07-22")]
theorem hexRepLabelSyndrome_hasInternalTime :
    ConeGauge.HasNonzeroInternalTimeReading hexRepLabelSyndromeTransition :=
  hexRepLabelSyndrome_hasNonzeroInternalTimeReading

@[deprecated hexRepLabelSyndrome_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem hexRepLabelSyndrome_noInternalTime_of_realPseudoEntropy :
    ConeGauge.AtInternalTimeOrigin hexRepLabelRealSyndromeTransition :=
  hexRepLabelSyndrome_atInternalTimeOrigin_of_realPseudoEntropy

end Examples
end DecoratedTessellation
end LeanPlayground

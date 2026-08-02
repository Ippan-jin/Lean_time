/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DecoratedTessellation.GeometryProxy
import LeanPlayground.ConeGauge.Examples.QuantumOscillator

/-!
# Geometry proxy examples

Toy examples showing how hyperbolic tessellation patches and rolling body
meshes can be represented by the same finite mode graph proxy.
-/

namespace LeanPlayground
namespace DecoratedTessellation
namespace Examples

/-- A tiny complete graph on three vertices, used only as a finite mode proxy. -/
def toyFiniteModeGraph : ConeGauge.FiniteModeGraph where
  Vertex := Fin 3
  Adj := fun u v => u ≠ v
  boundary := fun _ => False
  vertexFinite := inferInstance
  vertexDecidableEq := inferInstance
  adjDecidable := inferInstance
  boundaryDecidable := inferInstance
  nonempty := ⟨(0 : Fin 3)⟩
  adj_symm := by
    intro u v h
    exact Ne.symm h
  adj_irrefl := by
    constructor
    intro u h
    exact h rfl

example : 0 < toyFiniteModeGraph.vertexCount :=
  toyFiniteModeGraph.vertexCount_pos

/-- The `{7,3}` Schläfli-style proxy is hyperbolic in the combinatorial sense. -/
def toyHyperbolicTessellationProxy : HyperbolicTessellationProxy where
  p := 7
  q := 3
  p_ge_three := by norm_num
  q_ge_three := by norm_num
  hyperbolicWitness := by norm_num

def toyHyperbolicFinitePatch :
    HyperbolicTessellationFinitePatch toyHyperbolicTessellationProxy where
  graph := toyFiniteModeGraph
  patchWitness := True
  patchWitness_holds := trivial

def toyOloidProxy : RollingBodyGeometryProxy where
  kind := RollingBodyKind.oloid
  contactTraceNontrivial := True
  contactTraceNontrivial_holds := trivial
  holonomyCandidate := True
  holonomyCandidate_holds := trivial

def toySphericonProxy : RollingBodyGeometryProxy where
  kind := RollingBodyKind.sphericon
  contactTraceNontrivial := True
  contactTraceNontrivial_holds := trivial
  holonomyCandidate := True
  holonomyCandidate_holds := trivial

def toyAntiOloidProxy : RollingBodyGeometryProxy where
  kind := RollingBodyKind.antiOloid
  contactTraceNontrivial := True
  contactTraceNontrivial_holds := trivial
  holonomyCandidate := True
  holonomyCandidate_holds := trivial

def toyOloidFiniteMesh : RollingBodyFiniteMesh toyOloidProxy where
  graph := toyFiniteModeGraph
  meshWitness := True
  meshWitness_holds := trivial

def toySphericonFiniteMesh : RollingBodyFiniteMesh toySphericonProxy where
  graph := toyFiniteModeGraph
  meshWitness := True
  meshWitness_holds := trivial

def toyAntiOloidFiniteMesh : RollingBodyFiniteMesh toyAntiOloidProxy where
  graph := toyFiniteModeGraph
  meshWitness := True
  meshWitness_holds := trivial

def toyFieldModeOnGraph : ConeGauge.FieldModeOnGraph toyFiniteModeGraph where
  mode := ConeGauge.Examples.sampleEMMode
  support := fun _ => True
  support_nonempty := ⟨(0 : Fin 3), trivial⟩
  modeAssigned := True
  modeAssigned_holds := trivial

def toyQuantizedGraphMode : ConeGauge.QuantizedGraphMode toyFiniteModeGraph where
  fieldMode := toyFieldModeOnGraph
  quantized := ConeGauge.Examples.sampleQuantizedOscillatorMode

def toyRobertsonGraphMode : ConeGauge.RobertsonGraphMode toyFiniteModeGraph where
  fieldMode := toyFieldModeOnGraph
  asOscillator := ConeGauge.Examples.sampleEMModeAsOscillator
  quadrature := ConeGauge.Examples.sampleQuadratureUncertainty
  robertson := ConeGauge.Examples.sampleRobertsonAssumption

def toyQuantizedGraphModeFromRobertson :
    ConeGauge.QuantizedGraphMode toyFiniteModeGraph :=
  ConeGauge.RobertsonGraphMode.toQuantizedGraphMode toyRobertsonGraphMode

def toyGraphModeHilbertAssignment :
    ConeGauge.GraphModeHilbertAssignment toyFiniteModeGraph where
  fieldMode := toyFieldModeOnGraph
  hilbert := ConeGauge.Examples.sampleHilbertProxy
  state := ()
  asOscillator := ConeGauge.Examples.sampleEMModeAsOscillator
  quadrature := ConeGauge.Examples.sampleQuadratureUncertainty
  qObservable := ConeGauge.Examples.sampleQObservable
  pObservable := ConeGauge.Examples.samplePObservable
  derivation := ConeGauge.Examples.sampleRobertsonDerivationProxy

def toyRobertsonGraphModeFromHilbertAssignment :
    ConeGauge.RobertsonGraphMode toyFiniteModeGraph :=
  ConeGauge.GraphModeHilbertAssignment.toRobertsonGraphMode
    toyGraphModeHilbertAssignment

def toyQuantizedGraphModeFromHilbertAssignment :
    ConeGauge.QuantizedGraphMode toyFiniteModeGraph :=
  ConeGauge.GraphModeHilbertAssignment.toQuantizedGraphMode
    toyGraphModeHilbertAssignment

example :
    toyQuantizedGraphMode.quantized.asOscillator.constants.hbar / 2 ≤
      toyQuantizedGraphMode.quantized.quadrature.deltaQ *
        toyQuantizedGraphMode.quantized.quadrature.deltaP :=
  ConeGauge.QuantizedGraphMode.heisenbergUncertainty toyQuantizedGraphMode

example :
    toyRobertsonGraphMode.asOscillator.constants.hbar / 2 ≤
      toyRobertsonGraphMode.quadrature.deltaQ *
        toyRobertsonGraphMode.quadrature.deltaP :=
  ConeGauge.RobertsonGraphMode.heisenbergUncertainty
    toyRobertsonGraphMode

example :
    toyRobertsonGraphModeFromHilbertAssignment.asOscillator.constants.hbar / 2 ≤
      toyRobertsonGraphModeFromHilbertAssignment.quadrature.deltaQ *
        toyRobertsonGraphModeFromHilbertAssignment.quadrature.deltaP :=
  ConeGauge.RobertsonGraphMode.heisenbergUncertainty
    toyRobertsonGraphModeFromHilbertAssignment

example :
    toyGraphModeHilbertAssignment.asOscillator.constants.hbar / 2 ≤
      toyGraphModeHilbertAssignment.quadrature.deltaQ *
        toyGraphModeHilbertAssignment.quadrature.deltaP :=
  ConeGauge.GraphModeHilbertAssignment.heisenbergUncertainty
    toyGraphModeHilbertAssignment

example :
    toyQuantizedGraphModeFromRobertson.quantized.asOscillator.constants.hbar / 2 ≤
      toyQuantizedGraphModeFromRobertson.quantized.quadrature.deltaQ *
        toyQuantizedGraphModeFromRobertson.quantized.quadrature.deltaP :=
  ConeGauge.QuantizedGraphMode.heisenbergUncertainty
    toyQuantizedGraphModeFromRobertson

example :
    toyQuantizedGraphModeFromHilbertAssignment.quantized.asOscillator.constants.hbar / 2 ≤
      toyQuantizedGraphModeFromHilbertAssignment.quantized.quadrature.deltaQ *
        toyQuantizedGraphModeFromHilbertAssignment.quantized.quadrature.deltaP :=
  ConeGauge.QuantizedGraphMode.heisenbergUncertainty
    toyQuantizedGraphModeFromHilbertAssignment

example : ∃ v, toyFieldModeOnGraph.support v :=
  ConeGauge.QuantizedGraphMode.support_nonempty toyQuantizedGraphMode

example : ∃ v, toyFieldModeOnGraph.support v :=
  ConeGauge.RobertsonGraphMode.support_nonempty toyRobertsonGraphMode

example : ∃ v, toyFieldModeOnGraph.support v :=
  ConeGauge.GraphModeHilbertAssignment.support_nonempty
    toyGraphModeHilbertAssignment

end Examples
end DecoratedTessellation
end LeanPlayground

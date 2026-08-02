/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Quantum.HilbertProxy
import Mathlib.Data.Fintype.Card

/-!
# Finite graph proxies for quantum field modes

This file introduces a finite graph proxy for assigning electromagnetic field
modes to finite patches or finite meshes.  A finite graph does not produce a
quantized oscillator or an uncertainty bound by itself; those remain explicit
model data.
-/

namespace LeanPlayground
namespace ConeGauge

/--
A lightweight finite graph proxy for mode substrates.

The adjacency relation is undirected and loop-free, while `boundary` marks
vertices that should be read as part of a finite patch or finite mesh boundary.
-/
structure FiniteModeGraph where
  Vertex : Type
  Adj : Vertex → Vertex → Prop
  boundary : Vertex → Prop
  vertexFinite : Fintype Vertex
  vertexDecidableEq : DecidableEq Vertex
  adjDecidable : DecidableRel Adj
  boundaryDecidable : DecidablePred boundary
  nonempty : Nonempty Vertex
  adj_symm : Symmetric Adj
  adj_irrefl : Std.Irrefl Adj

namespace FiniteModeGraph

/-- Number of vertices in a finite mode graph. -/
noncomputable def vertexCount (G : FiniteModeGraph) : ℕ :=
  @Fintype.card G.Vertex G.vertexFinite

theorem vertexCount_pos (G : FiniteModeGraph) : 0 < G.vertexCount := by
  letI := G.vertexFinite
  letI := G.nonempty
  simpa [vertexCount] using (Fintype.card_pos (α := G.Vertex))

end FiniteModeGraph

/-- Assignment of an electromagnetic mode to a finite graph substrate. -/
structure FieldModeOnGraph (G : FiniteModeGraph) where
  mode : EMFieldMode
  support : G.Vertex → Prop
  support_nonempty : ∃ v, support v
  modeAssigned : Prop
  modeAssigned_holds : modeAssigned

/--
A finite graph mode equipped with explicit quantized oscillator data.

The graph assignment does not imply quantization; the quantized oscillator is a
separate field.
-/
structure QuantizedGraphMode (G : FiniteModeGraph) where
  fieldMode : FieldModeOnGraph G
  quantized : QuantizedOscillatorMode fieldMode.mode

namespace QuantizedGraphMode

theorem heisenbergUncertainty {G : FiniteModeGraph}
    (Q : QuantizedGraphMode G) :
    Q.quantized.asOscillator.constants.hbar / 2 ≤
      Q.quantized.quadrature.deltaQ * Q.quantized.quadrature.deltaP :=
  Q.quantized.heisenbergUncertainty

theorem support_nonempty {G : FiniteModeGraph}
    (Q : QuantizedGraphMode G) :
    ∃ v, Q.fieldMode.support v :=
  Q.fieldMode.support_nonempty

end QuantizedGraphMode

/--
A finite graph mode equipped with a Robertson-style assumption package.

The graph assignment still does not produce uncertainty by itself; the
Robertson package is the explicit bridge to a quantized oscillator witness.
-/
structure RobertsonGraphMode (G : FiniteModeGraph) where
  fieldMode : FieldModeOnGraph G
  asOscillator : EMModeAsOscillator fieldMode.mode
  quadrature : QuadratureUncertainty
  robertson : RobertsonUncertaintyAssumption asOscillator.constants quadrature

namespace RobertsonGraphMode

def toQuantizedGraphMode {G : FiniteModeGraph}
    (R : RobertsonGraphMode G) :
    QuantizedGraphMode G where
  fieldMode := R.fieldMode
  quantized :=
    QuantizedOscillatorMode.ofRobertson
      R.asOscillator R.quadrature R.robertson

theorem heisenbergUncertainty {G : FiniteModeGraph}
    (R : RobertsonGraphMode G) :
    R.asOscillator.constants.hbar / 2 ≤
      R.quadrature.deltaQ * R.quadrature.deltaP :=
  (QuantizedOscillatorMode.ofRobertson
    R.asOscillator R.quadrature R.robertson).heisenbergUncertainty

theorem support_nonempty {G : FiniteModeGraph}
    (R : RobertsonGraphMode G) :
    ∃ v, R.fieldMode.support v :=
  R.fieldMode.support_nonempty

end RobertsonGraphMode

/--
Explicit assignment of a finite graph mode to an abstract Hilbert proxy.

This is the safe graph-level bridge: a graph mode can be read through Robertson
only when it carries an explicit Hilbert proxy, state, observables, and
derivation witness.
-/
structure GraphModeHilbertAssignment (G : FiniteModeGraph) where
  fieldMode : FieldModeOnGraph G
  hilbert : AbstractHilbertSpaceProxy
  state : hilbert.State
  asOscillator : EMModeAsOscillator fieldMode.mode
  quadrature : QuadratureUncertainty
  qObservable : SelfAdjointObservableProxy hilbert
  pObservable : SelfAdjointObservableProxy hilbert
  derivation :
    RobertsonDerivationProxy hilbert asOscillator.constants quadrature
      state qObservable pObservable

namespace GraphModeHilbertAssignment

def toRobertsonGraphMode {G : FiniteModeGraph}
    (A : GraphModeHilbertAssignment G) :
    RobertsonGraphMode G where
  fieldMode := A.fieldMode
  asOscillator := A.asOscillator
  quadrature := A.quadrature
  robertson := A.derivation.toRobertsonUncertaintyAssumption

def toQuantizedGraphMode {G : FiniteModeGraph}
    (A : GraphModeHilbertAssignment G) :
    QuantizedGraphMode G :=
  A.toRobertsonGraphMode.toQuantizedGraphMode

theorem heisenbergUncertainty {G : FiniteModeGraph}
    (A : GraphModeHilbertAssignment G) :
    A.asOscillator.constants.hbar / 2 ≤
      A.quadrature.deltaQ * A.quadrature.deltaP :=
  A.toRobertsonGraphMode.heisenbergUncertainty

theorem support_nonempty {G : FiniteModeGraph}
    (A : GraphModeHilbertAssignment G) :
    ∃ v, A.fieldMode.support v :=
  A.fieldMode.support_nonempty

end GraphModeHilbertAssignment

end ConeGauge
end LeanPlayground

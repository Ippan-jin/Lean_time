/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DecoratedTessellation.VariationalBridge
import LeanPlayground.DecoratedTessellation.Examples.PathSwitch

/-!
# Variational bridge examples for path switches

These examples connect existing triangular and hexagonal path-history switches
to the ConeGauge dominant-saddle vocabulary through a toy two-candidate
functional.
-/

namespace LeanPlayground
namespace DecoratedTessellation
namespace Examples

/-- The triangular weighted path switch packaged as a variational saddle bridge. -/
noncomputable def triangularWeightedVariationalBridge :
    WeightedPathSwitchSaddleBridge triangularRepLabelWeightedPathSwitchWitness
      (twoCandidatePathFunctional triangularPathSwitchA triangularPathSwitchB) :=
  WeightedPathSwitchSaddleBridge.ofTwoCandidateFunctional
    triangularRepLabelWeightedPathSwitchWitness

/-- The triangular bridge as an explicit saddle switch. -/
noncomputable def triangularWeightedSaddleSwitch :
    ConeGauge.SaddleSwitch
      (twoCandidatePathFunctional triangularPathSwitchA triangularPathSwitchB)
      false true :=
  WeightedPathSwitchSaddleBridge.toSaddleSwitch
    triangularWeightedVariationalBridge

/-- The hexagonal weighted path switch packaged as a variational saddle bridge. -/
noncomputable def hexWeightedVariationalBridge :
    WeightedPathSwitchSaddleBridge hexRepLabelWeightedPathSwitchWitness
      (twoCandidatePathFunctional hexPathSwitchA hexPathSwitchB) :=
  WeightedPathSwitchSaddleBridge.ofTwoCandidateFunctional
    hexRepLabelWeightedPathSwitchWitness

/-- The hexagonal weighted bridge as an explicit saddle switch. -/
noncomputable def hexWeightedSaddleSwitch :
    ConeGauge.SaddleSwitch
      (twoCandidatePathFunctional hexPathSwitchA hexPathSwitchB)
      false true :=
  WeightedPathSwitchSaddleBridge.toSaddleSwitch hexWeightedVariationalBridge

/--
The shortest-candidate hexagonal path switch can also be read through the same
variational saddle bridge.
-/
noncomputable def hexShortestVariationalBridge :
    ShortestPathSwitchSaddleBridge hexRepLabelShortestPathSwitchWitness
      (twoCandidatePathFunctional hexPathSwitchA hexPathSwitchB) :=
  ShortestPathSwitchSaddleBridge.ofTwoCandidateFunctional
    hexRepLabelShortestPathSwitchWitness

/-- The shortest hexagonal bridge as an explicit saddle switch. -/
noncomputable def hexShortestSaddleSwitch :
    ConeGauge.SaddleSwitch
      (twoCandidatePathFunctional hexPathSwitchA hexPathSwitchB)
      false true :=
  ShortestPathSwitchSaddleBridge.toSaddleSwitch hexShortestVariationalBridge

end Examples
end DecoratedTessellation
end LeanPlayground

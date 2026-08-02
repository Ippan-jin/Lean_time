/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Cone.Boundary

/-!
# Dirac-relative ergo and horizon predicates

This file gives conservative names to the three causal layers used by the
cone-gauge development:

* a Dirac-relative ergo region, where propagation is still strictly inside the
  physical light cone but outside the effective Dirac cone,
* a Dirac horizon, the effective Dirac-cone boundary,
* the physical light horizon, the physical light-cone boundary.

The predicates are kinematic.  Directional escape conditions, background-flow
geometry, and global horizon structure are intentionally left to later model
layers.
-/

namespace LeanPlayground
namespace ConeGauge

/--
Dirac-relative ergo region: speeds that are physically timelike but no longer
inside the effective Dirac/Fermi cone.
-/
def DiracErgoRegion (s : Speeds) (v : ℝ) : Prop :=
  TimelikeCone s v ∧ ¬ DiracCone s v

/--
Effective Dirac/Fermi horizon: the boundary of the effective Dirac cone.

This is a local boundary predicate.  A one-way horizon needs additional
orientation or flow data and is not asserted at this level.
-/
def DiracHorizon (s : Speeds) (v : ℝ) : Prop :=
  |v| = s.vF

/--
Physical light horizon: the boundary of the physical relativistic cone.
-/
def PhysicalLightHorizon (s : Speeds) (v : ℝ) : Prop :=
  Lightlike s v

theorem diracErgoRegion_iff_intermediate {s : Speeds} {v : ℝ} :
    DiracErgoRegion s v ↔ IntermediateRegion s v := by
  constructor
  · intro h
    rw [DiracErgoRegion, TimelikeCone, DiracCone] at h
    exact ⟨le_of_not_gt h.2, h.1⟩
  · intro h
    exact ⟨intermediate_inside_timelike h, intermediate_not_dirac h⟩

theorem intermediate_iff_diracErgoRegion {s : Speeds} {v : ℝ} :
    IntermediateRegion s v ↔ DiracErgoRegion s v :=
  diracErgoRegion_iff_intermediate.symm

theorem diracErgo_inside_timelike {s : Speeds} {v : ℝ}
    (h : DiracErgoRegion s v) : TimelikeCone s v :=
  h.1

theorem diracErgo_inside_causal {s : Speeds} {v : ℝ}
    (h : DiracErgoRegion s v) : CausalCone s v :=
  timelike_inside_causal h.1

theorem diracErgo_not_dirac {s : Speeds} {v : ℝ}
    (h : DiracErgoRegion s v) : ¬ DiracCone s v :=
  h.2

theorem diracHorizon_inside_timelike {s : Speeds} {v : ℝ}
    (h : DiracHorizon s v) : TimelikeCone s v := by
  rw [DiracHorizon] at h
  rw [TimelikeCone, h]
  exact s.hvF_lt_c

theorem diracHorizon_inside_causal {s : Speeds} {v : ℝ}
    (h : DiracHorizon s v) : CausalCone s v :=
  timelike_inside_causal (diracHorizon_inside_timelike h)

theorem diracHorizon_not_dirac {s : Speeds} {v : ℝ}
    (h : DiracHorizon s v) : ¬ DiracCone s v := by
  intro hdirac
  rw [DiracHorizon] at h
  rw [DiracCone, h] at hdirac
  exact (lt_irrefl s.vF) hdirac

theorem diracHorizon_is_diracErgo {s : Speeds} {v : ℝ}
    (h : DiracHorizon s v) : DiracErgoRegion s v :=
  ⟨diracHorizon_inside_timelike h, diracHorizon_not_dirac h⟩

theorem physicalLightHorizon_inside_causal {s : Speeds} {v : ℝ}
    (h : PhysicalLightHorizon s v) : CausalCone s v :=
  lightlike_inside_causal h

theorem physicalLightHorizon_not_timelike {s : Speeds} {v : ℝ}
    (h : PhysicalLightHorizon s v) : ¬ TimelikeCone s v :=
  lightlike_not_timelike h

theorem physicalLightHorizon_not_dirac {s : Speeds} {v : ℝ}
    (h : PhysicalLightHorizon s v) : ¬ DiracCone s v := by
  intro hdirac
  exact physicalLightHorizon_not_timelike h (dirac_inside_timelike hdirac)

theorem diracHorizon_not_physicalLightHorizon {s : Speeds} {v : ℝ}
    (h : DiracHorizon s v) : ¬ PhysicalLightHorizon s v := by
  intro hphys
  have htimelike : TimelikeCone s v := diracHorizon_inside_timelike h
  exact physicalLightHorizon_not_timelike hphys htimelike

theorem physicalLightHorizon_not_diracHorizon {s : Speeds} {v : ℝ}
    (h : PhysicalLightHorizon s v) : ¬ DiracHorizon s v := by
  intro hdirac
  exact diracHorizon_not_physicalLightHorizon hdirac h

end ConeGauge
end LeanPlayground

/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Hardware.PhaseMemoryContainer
import Mathlib.Tactic

/-!
# Hardware signal-cone examples

Toy calculations showing that virtual hardware parameters can be used as a
Lean-level meta-simulation for signal reachability.
-/

namespace LeanPlayground
namespace ConeGauge
namespace Examples

/--
A toy substrate in consistent arbitrary units:

* physical light speed = 3
* effective hardware signal speed = 2
* clock period = 5
-/
def virtualHardwareSubstrate : HardwareSubstrateProxy where
  physicalLightSpeed := 3
  signalSpeed := 2
  clockPeriod := 5
  physicalLightSpeed_pos := by norm_num
  signalSpeed_pos := by norm_num
  signalSpeed_lt_lightSpeed := by norm_num
  clockPeriod_pos := by norm_num

example :
    SignalDistancePerCycle virtualHardwareSubstrate = (10 : ℝ) := by
  norm_num [SignalDistancePerCycle, virtualHardwareSubstrate]

example :
    0 < SignalDistancePerCycle virtualHardwareSubstrate :=
  SignalDistancePerCycle.pos virtualHardwareSubstrate

example :
    HardwareSignalCone virtualHardwareSubstrate 8 5 := by
  norm_num [HardwareSignalCone, virtualHardwareSubstrate]

example :
    HardwareSignalCone virtualHardwareSubstrate 8
      virtualHardwareSubstrate.clockPeriod :=
  hardwareSignalCone_oneCycle_of_le_distancePerCycle
    (by norm_num)
    (by norm_num [SignalDistancePerCycle, virtualHardwareSubstrate])

/-- A distance can be physical-light reachable but not signal-speed reachable. -/
example :
    HardwarePhysicalCone virtualHardwareSubstrate 11 5 := by
  norm_num [HardwarePhysicalCone, virtualHardwareSubstrate]

example :
    ¬ HardwareSignalCone virtualHardwareSubstrate 11 5 := by
  norm_num [HardwareSignalCone, virtualHardwareSubstrate]

example :
    HardwarePhysicalCone virtualHardwareSubstrate 8 5 :=
  hardwareSignalCone_inside_physicalCone (by
    norm_num [HardwareSignalCone, virtualHardwareSubstrate])

example :
    ¬ HardwarePhysicalCone virtualHardwareSubstrate 16 5 := by
  norm_num [HardwarePhysicalCone, virtualHardwareSubstrate]

example :
    EffectiveIndex virtualHardwareSubstrate.toSpeeds = (3 / 2 : ℝ) := by
  norm_num [EffectiveIndex, HardwareSubstrateProxy.toSpeeds,
    virtualHardwareSubstrate]

/--
A toy real-cost model in consistent arbitrary units:

* compute throughput = 10 ops/time
* DRAM bandwidth = 5 bytes/time
* signal speed = 2 tokens/time
* parameter size = 4 bytes
* compute energy = 1 energy/op
* memory energy = 3 energy/byte
-/
def toyHardwareCostModel : HardwareCostModel where
  computeThroughputOpsPerSec := 10
  dramBandwidthBytesPerSec := 5
  effectiveSignalSpeedTokensPerSec := 2
  bytesPerParameter := 4
  computeEnergyPerOp := 1
  memoryEnergyPerByte := 3
  computeThroughput_pos := by norm_num
  dramBandwidth_pos := by norm_num
  effectiveSignalSpeed_pos := by norm_num
  bytesPerParameter_pos := by norm_num
  computeEnergyPerOp_pos := by norm_num
  memoryEnergyPerByte_pos := by norm_num

example :
    toyHardwareCostModel.HardwareComputeTime 20 = (2 : ℝ) := by
  norm_num [HardwareCostModel.HardwareComputeTime, toyHardwareCostModel]

example :
    toyHardwareCostModel.HardwareParameterStreamTime 10 = (8 : ℝ) := by
  norm_num [HardwareCostModel.HardwareParameterStreamTime,
    HardwareCostModel.HardwareParameterBytes, toyHardwareCostModel]

example :
    toyHardwareCostModel.HardwareSignalTime 6 = (3 : ℝ) := by
  norm_num [HardwareCostModel.HardwareSignalTime, toyHardwareCostModel]

example :
    toyHardwareCostModel.HardwareSerialLatency 20 10 6 = (13 : ℝ) := by
  norm_num [HardwareCostModel.HardwareSerialLatency,
    HardwareCostModel.HardwareComputeTime,
    HardwareCostModel.HardwareParameterStreamTime,
    HardwareCostModel.HardwareParameterBytes,
    HardwareCostModel.HardwareSignalTime,
    toyHardwareCostModel]

example :
    toyHardwareCostModel.HardwareEnergyCost 20 10 = (140 : ℝ) := by
  norm_num [HardwareCostModel.HardwareEnergyCost,
    HardwareCostModel.HardwareParameterBytes, toyHardwareCostModel]

/-- A toy phase-memory proxy whose three abstract witness slots hold. -/
def toyPhaseMemoryProxy : PhaseMemoryProxy where
  survivesCoarseGraining := True
  orderedAsTransitionHistory := True
  hasPhaseCorrelation := True

/--
A toy external container that stores phase memory when all three abstract proxy
slots hold.
-/
def toyExternalPhysicalContainer : ExternalPhysicalContainer where
  hasRealCostScale := True
  preservesTransitionOrder := True
  storesPhaseMemory := fun mu =>
    mu.survivesCoarseGraining ∧
      mu.orderedAsTransitionHistory ∧
      mu.hasPhaseCorrelation

/-- The toy hardware cost model read as a phase-memory container. -/
def toyHardwarePhaseMemoryContainer :
    HardwarePhaseMemoryContainer toyHardwareCostModel where
  container := toyExternalPhysicalContainer
  costScaleAvailable := by
    simp [toyExternalPhysicalContainer]

/-- A real pseudo-entropy transition for the hardware-container guardrail. -/
def toyHardwareRealPseudoEntropyTransition : TransitionState where
  nonHermitian := True
  pseudoEntropy := ⟨2, 0⟩

example :
    AtInternalTimeOrigin toyHardwareRealPseudoEntropyTransition :=
  hardwarePhaseMemoryContainer_atInternalTimeOrigin_of_realPseudoEntropy
    toyHardwarePhaseMemoryContainer toyPhaseMemoryProxy (by
      norm_num [IsRealPseudoEntropy, toyHardwareRealPseudoEntropyTransition])

/-- A transition with explicitly nonzero imaginary pseudo entropy. -/
def toyHardwareImaginaryPseudoEntropyTransition : TransitionState where
  nonHermitian := True
  pseudoEntropy := ⟨2, 1⟩

/--
The explicit contribution package is the only bridge from the stored phase
memory proxy to a nonzero internal-time reading in this example.
-/
def toyHardwarePhaseMemoryContribution :
    PhaseMemoryPseudoEntropyContribution toyExternalPhysicalContainer
      toyPhaseMemoryProxy toyHardwareImaginaryPseudoEntropyTransition where
  memoryStored := by
    simp [toyExternalPhysicalContainer, toyPhaseMemoryProxy]
  memorySurvives := by
    simp [toyPhaseMemoryProxy]
  transitionOrdered := by
    simp [toyPhaseMemoryProxy]
  pseudoEntropyImaginaryNonzero := by
    norm_num [toyHardwareImaginaryPseudoEntropyTransition]

example :
    HasNonzeroInternalTimeReading toyHardwareImaginaryPseudoEntropyTransition :=
  hasNonzeroInternalTimeReading_of_phaseMemoryContribution
    toyHardwarePhaseMemoryContribution

end Examples
end ConeGauge
end LeanPlayground

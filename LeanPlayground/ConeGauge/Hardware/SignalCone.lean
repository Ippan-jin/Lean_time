/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Basic.Speeds

/-!
# Hardware signal-cone proxies

This file introduces a small proxy for virtual hardware parameters.  It is a
meta-simulation layer: it models signal reachability from user-supplied
hardware constants, but it does not identify a computational effective cone or
internal time with physical spacetime.
-/

namespace LeanPlayground
namespace ConeGauge

/--
Virtual hardware substrate parameters.

All values are assumed to be in a consistent unit system.  `signalSpeed` is an
effective electrical/information propagation speed on the substrate, bounded by
the physical light speed used for this proxy.
-/
structure HardwareSubstrateProxy where
  physicalLightSpeed : ℝ
  signalSpeed : ℝ
  clockPeriod : ℝ
  physicalLightSpeed_pos : 0 < physicalLightSpeed
  signalSpeed_pos : 0 < signalSpeed
  signalSpeed_lt_lightSpeed : signalSpeed < physicalLightSpeed
  clockPeriod_pos : 0 < clockPeriod

namespace HardwareSubstrateProxy

/-- Reuse the existing two-speed cone API by reading `signalSpeed` as `vF`. -/
def toSpeeds (H : HardwareSubstrateProxy) : Speeds where
  c := H.physicalLightSpeed
  vF := H.signalSpeed
  hc := H.physicalLightSpeed_pos
  hvF := H.signalSpeed_pos
  hvF_lt_c := H.signalSpeed_lt_lightSpeed

theorem signalSpeed_le_lightSpeed (H : HardwareSubstrateProxy) :
    H.signalSpeed ≤ H.physicalLightSpeed :=
  le_of_lt H.signalSpeed_lt_lightSpeed

end HardwareSubstrateProxy

/-- Maximum signal distance covered in one hardware clock period. -/
def SignalDistancePerCycle (H : HardwareSubstrateProxy) : ℝ :=
  H.signalSpeed * H.clockPeriod

namespace SignalDistancePerCycle

theorem pos (H : HardwareSubstrateProxy) :
    0 < SignalDistancePerCycle H := by
  rw [SignalDistancePerCycle]
  exact mul_pos H.signalSpeed_pos H.clockPeriod_pos

end SignalDistancePerCycle

/--
Reachability inside the hardware signal cone.

`distance ≤ signalSpeed * elapsedTime` is the core inequality; the first two
fields keep the intended physical orientation explicit.
-/
def HardwareSignalCone
    (H : HardwareSubstrateProxy) (distance elapsedTime : ℝ) : Prop :=
  0 ≤ distance ∧ 0 ≤ elapsedTime ∧
    distance ≤ H.signalSpeed * elapsedTime

/-- Physical light-speed cone for the same substrate units. -/
def HardwarePhysicalCone
    (H : HardwareSubstrateProxy) (distance elapsedTime : ℝ) : Prop :=
  0 ≤ distance ∧ 0 ≤ elapsedTime ∧
    distance ≤ H.physicalLightSpeed * elapsedTime

theorem hardwareSignalCone_inside_physicalCone
    {H : HardwareSubstrateProxy} {distance elapsedTime : ℝ}
    (h : HardwareSignalCone H distance elapsedTime) :
    HardwarePhysicalCone H distance elapsedTime := by
  rcases h with ⟨hd, ht, hreach⟩
  exact ⟨hd, ht,
    le_trans hreach
      (mul_le_mul_of_nonneg_right H.signalSpeed_le_lightSpeed ht)⟩

theorem hardwareSignalCone_oneCycle_of_le_distancePerCycle
    {H : HardwareSubstrateProxy} {distance : ℝ}
    (hd : 0 ≤ distance)
    (hreach : distance ≤ SignalDistancePerCycle H) :
    HardwareSignalCone H distance H.clockPeriod := by
  exact ⟨hd, le_of_lt H.clockPeriod_pos, by
    simpa [SignalDistancePerCycle] using hreach⟩

/--
Virtual real-cost parameters for computational hardware.

This is a parameterized simulation layer.  It gives real-valued compute,
memory, signal, and energy-like costs from user-supplied constants, but it does
not imply an internal-time coordinate or a pseudo-entropy imaginary part.
-/
structure HardwareCostModel where
  computeThroughputOpsPerSec : ℝ
  dramBandwidthBytesPerSec : ℝ
  effectiveSignalSpeedTokensPerSec : ℝ
  bytesPerParameter : ℝ
  computeEnergyPerOp : ℝ
  memoryEnergyPerByte : ℝ
  computeThroughput_pos : 0 < computeThroughputOpsPerSec
  dramBandwidth_pos : 0 < dramBandwidthBytesPerSec
  effectiveSignalSpeed_pos : 0 < effectiveSignalSpeedTokensPerSec
  bytesPerParameter_pos : 0 < bytesPerParameter
  computeEnergyPerOp_pos : 0 < computeEnergyPerOp
  memoryEnergyPerByte_pos : 0 < memoryEnergyPerByte

namespace HardwareCostModel

/-- Effective compute time from a forward-operation estimate. -/
noncomputable def HardwareComputeTime (K : HardwareCostModel) (ops : ℝ) : ℝ :=
  ops / K.computeThroughputOpsPerSec

/-- Parameter bytes streamed from memory in the simplest one-pass proxy. -/
def HardwareParameterBytes (K : HardwareCostModel) (parameters : ℝ) : ℝ :=
  parameters * K.bytesPerParameter

/-- Parameter stream time from memory bandwidth. -/
noncomputable def HardwareParameterStreamTime
    (K : HardwareCostModel) (parameters : ℝ) : ℝ :=
  K.HardwareParameterBytes parameters / K.dramBandwidthBytesPerSec

/-- Signal time across a token-distance proxy. -/
noncomputable def HardwareSignalTime (K : HardwareCostModel) (tokenDistance : ℝ) : ℝ :=
  tokenDistance / K.effectiveSignalSpeedTokensPerSec

/-- Serial latency proxy, summing compute, memory stream, and signal time. -/
noncomputable def HardwareSerialLatency
    (K : HardwareCostModel) (ops parameters tokenDistance : ℝ) : ℝ :=
  K.HardwareComputeTime ops +
    K.HardwareParameterStreamTime parameters +
    K.HardwareSignalTime tokenDistance

/-- Energy-like proxy from compute operations and streamed parameter bytes. -/
def HardwareEnergyCost
    (K : HardwareCostModel) (ops parameters : ℝ) : ℝ :=
  ops * K.computeEnergyPerOp +
    K.HardwareParameterBytes parameters * K.memoryEnergyPerByte

theorem computeTime_pos
    (K : HardwareCostModel) {ops : ℝ} (hops : 0 < ops) :
    0 < K.HardwareComputeTime ops := by
  exact div_pos hops K.computeThroughput_pos

theorem parameterBytes_pos
    (K : HardwareCostModel) {parameters : ℝ} (hparams : 0 < parameters) :
    0 < K.HardwareParameterBytes parameters := by
  exact mul_pos hparams K.bytesPerParameter_pos

theorem parameterStreamTime_pos
    (K : HardwareCostModel) {parameters : ℝ} (hparams : 0 < parameters) :
    0 < K.HardwareParameterStreamTime parameters := by
  exact div_pos (K.parameterBytes_pos hparams) K.dramBandwidth_pos

theorem signalTime_pos
    (K : HardwareCostModel) {tokenDistance : ℝ} (hdist : 0 < tokenDistance) :
    0 < K.HardwareSignalTime tokenDistance := by
  exact div_pos hdist K.effectiveSignalSpeed_pos

end HardwareCostModel

end ConeGauge
end LeanPlayground

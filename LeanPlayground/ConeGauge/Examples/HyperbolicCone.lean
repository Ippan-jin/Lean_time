/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Hyperbolic.Rapidity

/-!
# Hyperbolic cone examples

Numerical examples for normalized cone coordinates and rapidity cutoffs.
-/

namespace LeanPlayground
namespace ConeGauge
namespace Examples

def hyperbolicSampleSpeeds : Speeds where
  c := 3
  vF := 1
  hc := by norm_num
  hvF := by norm_num
  hvF_lt_c := by norm_num

example : Alpha hyperbolicSampleSpeeds = (1 / 3 : ℝ) := by
  norm_num [Alpha, hyperbolicSampleSpeeds]

example : EffectiveIndex hyperbolicSampleSpeeds = (3 : ℝ) := by
  norm_num [EffectiveIndex, hyperbolicSampleSpeeds]

example : 1 < EffectiveIndex hyperbolicSampleSpeeds :=
  hyperbolicSampleSpeeds.one_lt_effectiveIndex

example : 0 < ConeSpeedGap hyperbolicSampleSpeeds :=
  hyperbolicSampleSpeeds.coneSpeedGap_pos

example :
    Alpha hyperbolicSampleSpeeds * EffectiveIndex hyperbolicSampleSpeeds = 1 :=
  alpha_mul_effectiveIndex hyperbolicSampleSpeeds

example : 0 < Alpha hyperbolicSampleSpeeds ∧ Alpha hyperbolicSampleSpeeds < 1 :=
  alpha_mem_unit_interval hyperbolicSampleSpeeds

example : NormalizedDiracCone hyperbolicSampleSpeeds (1 / 4 : ℝ) := by
  norm_num [NormalizedDiracCone, Alpha, hyperbolicSampleSpeeds]

example : NormalizedIntermediateRegion hyperbolicSampleSpeeds (1 / 2 : ℝ) := by
  norm_num [NormalizedIntermediateRegion, Alpha, hyperbolicSampleSpeeds]

example :
    Real.tanh (DiracRapidityCutoff hyperbolicSampleSpeeds) = (1 / 3 : ℝ) := by
  rw [tanh_diracRapidityCutoff]
  norm_num [Alpha, hyperbolicSampleSpeeds]

end Examples
end ConeGauge
end LeanPlayground

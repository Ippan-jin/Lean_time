/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Cone.Boundary
import LeanPlayground.ConeGauge.Cone.ComplexVelocity
import LeanPlayground.ConeGauge.CK.Kappa
import LeanPlayground.ConeGauge.CK.ComplexKappa

/-!
# Cone and kappa examples

Numerical examples for the real cone predicates, scalar complex velocities, and
real/complex kappa candidates.
-/

namespace LeanPlayground
namespace ConeGauge
namespace Examples

def sampleSpeeds : Speeds where
  c := 3
  vF := 1
  hc := by norm_num
  hvF := by norm_num
  hvF_lt_c := by norm_num

example : sampleSpeeds.vF / sampleSpeeds.c = (1 / 3 : ℝ) := by
  norm_num [sampleSpeeds]

example : 0 < sampleSpeeds.vF / sampleSpeeds.c :=
  sampleSpeeds.vF_div_c_pos

example : sampleSpeeds.vF / sampleSpeeds.c < 1 :=
  sampleSpeeds.vF_div_c_lt_one

example : EffectiveIndex sampleSpeeds = (3 : ℝ) := by
  norm_num [EffectiveIndex, sampleSpeeds]

example : 1 < EffectiveIndex sampleSpeeds :=
  sampleSpeeds.one_lt_effectiveIndex

example : ConeSpeedGap sampleSpeeds = (2 : ℝ) := by
  norm_num [ConeSpeedGap, sampleSpeeds]

example : 0 < ConeSpeedGap sampleSpeeds :=
  sampleSpeeds.coneSpeedGap_pos

example : IntermediateRegion sampleSpeeds 2 := by
  norm_num [IntermediateRegion, sampleSpeeds]

example : Lightlike sampleSpeeds 3 := by
  norm_num [Lightlike, sampleSpeeds]

example : CausalCone sampleSpeeds 3 :=
  lightlike_inside_causal (by
    norm_num [Lightlike, sampleSpeeds])

example : ¬ TimelikeCone sampleSpeeds 3 :=
  lightlike_not_timelike (by
    norm_num [Lightlike, sampleSpeeds])

def sampleComplexVelocity : ComplexVelocity where
  value := ⟨2, 5⟩

example : sampleComplexVelocity.hasImaginaryComponent := by
  norm_num [ComplexVelocity.hasImaginaryComponent, ComplexVelocity.im,
    sampleComplexVelocity]

example : sampleComplexVelocity.IntermediateRegion sampleSpeeds := by
  constructor
  · constructor
    · norm_num [ConeGauge.IntermediateRegion, ComplexVelocity.re, sampleComplexVelocity,
        sampleSpeeds]
    · norm_num [ConeGauge.IntermediateRegion, ComplexVelocity.re, sampleComplexVelocity,
        sampleSpeeds]
  · norm_num [ComplexVelocity.hasImaginaryComponent, ComplexVelocity.im,
      sampleComplexVelocity]

example : sampleComplexVelocity.TimelikeCone sampleSpeeds :=
  sampleComplexVelocity.intermediate_inside_timelike (by
    constructor
    · constructor
      · norm_num [ConeGauge.IntermediateRegion, ComplexVelocity.re, sampleComplexVelocity,
          sampleSpeeds]
      · norm_num [ConeGauge.IntermediateRegion, ComplexVelocity.re, sampleComplexVelocity,
          sampleSpeeds]
    · norm_num [ComplexVelocity.hasImaginaryComponent, ComplexVelocity.im,
        sampleComplexVelocity])

example :
    CK.metricKind (CKBridge.relativisticParams CK.CKSign.zero) =
      CK.MetricKind.lorentzian :=
  rfl

example :
    CK.paramsToName (CKBridge.relativisticParams CK.CKSign.zero) =
      CK.CKSpaceName.minkowski :=
  CKBridge.minkowski_relativisticParams

example : kappaTwoRelativistic sampleSpeeds < 0 :=
  kappaTwoRelativistic_neg sampleSpeeds

example : kappaTwoEffectiveDirac sampleSpeeds < 0 :=
  kappaTwoEffectiveDirac_neg sampleSpeeds

example : kappaTwoEffectiveDirac sampleSpeeds < kappaTwoRelativistic sampleSpeeds :=
  kappaTwoEffectiveDirac_lt_relativistic sampleSpeeds

example :
    complexKappaTwoScalar (ComplexVelocity.mkParts 2 0) = ((-1 / 4 : ℝ) : ℂ) := by
  norm_num [complexKappaTwoScalar_mkParts_real]

example :
    CK.metricKind (CKBridge.relativisticParams CK.CKSign.zero) =
      CK.MetricKind.lorentzian :=
  complexKappa_does_not_change_relativistic_row CK.CKSign.zero

end Examples
end ConeGauge
end LeanPlayground

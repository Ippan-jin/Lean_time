/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Entropy.Constructors

/-!
# Central-charge relations for pseudo entropy

This file keeps the CFT-like central charge as an external complex parameter.
Relations to pseudo entropy are explicit proportionality assumptions; real-part
relations only produce a real pseudo-entropy scale, while candidate internal
time still requires a nonzero imaginary pseudo-entropy component.
-/

namespace LeanPlayground
namespace ConeGauge

/-- An external complex central charge parameter. -/
structure CentralCharge where
  value : ℂ

/-- The central charge has a nonzero real scale. -/
def HasRealCentralChargeScale (C : CentralCharge) : Prop :=
  C.value.re ≠ 0

/-- The central charge has a nonzero imaginary part. -/
def HasImaginaryCentralCharge (C : CentralCharge) : Prop :=
  C.value.im ≠ 0

/--
Explicit relation saying the real part of pseudo entropy is proportional to the
real part of an external central charge.
-/
structure RealCentralChargePseudoEntropyRelation
    (C : CentralCharge) (τ : TransitionState) where
  proportionality : ℝ
  proportionality_nonzero : proportionality ≠ 0
  pseudoEntropy_re_eq :
    τ.pseudoEntropy.re = proportionality * C.value.re

theorem hasRealPseudoEntropyScale_of_realCentralChargeRelation
    {C : CentralCharge} {τ : TransitionState}
    (R : RealCentralChargePseudoEntropyRelation C τ)
    (hC : HasRealCentralChargeScale C) :
    HasRealPseudoEntropyScale τ := by
  rw [HasRealPseudoEntropyScale, R.pseudoEntropy_re_eq]
  exact mul_ne_zero R.proportionality_nonzero hC

/--
Explicit relation saying the imaginary part of pseudo entropy is proportional
to the imaginary part of an external central charge.
-/
structure ImaginaryCentralChargePseudoEntropyRelation
    (C : CentralCharge) (τ : TransitionState) where
  proportionality : ℝ
  proportionality_nonzero : proportionality ≠ 0
  pseudoEntropy_im_eq :
    τ.pseudoEntropy.im = proportionality * C.value.im

theorem pseudoEntropy_im_ne_zero_of_imaginaryCentralChargeRelation
    {C : CentralCharge} {τ : TransitionState}
    (R : ImaginaryCentralChargePseudoEntropyRelation C τ)
    (hC : HasImaginaryCentralCharge C) :
    τ.pseudoEntropy.im ≠ 0 := by
  rw [R.pseudoEntropy_im_eq]
  exact mul_ne_zero R.proportionality_nonzero hC

theorem hasNonzeroInternalTimeReading_of_imaginaryCentralChargeRelation
    {C : CentralCharge} {τ : TransitionState}
    (R : ImaginaryCentralChargePseudoEntropyRelation C τ)
    (hC : HasImaginaryCentralCharge C) :
    HasNonzeroInternalTimeReading τ :=
  (hasNonzeroInternalTimeReading_iff_pseudoEntropy_im_ne_zero τ).mpr
    (pseudoEntropy_im_ne_zero_of_imaginaryCentralChargeRelation R hC)

@[deprecated hasNonzeroInternalTimeReading_of_imaginaryCentralChargeRelation
    (since := "2026-07-22")]
theorem hasInternalTime_of_imaginaryCentralChargeRelation
    {C : CentralCharge} {τ : TransitionState}
    (R : ImaginaryCentralChargePseudoEntropyRelation C τ)
    (hC : HasImaginaryCentralCharge C) :
    HasNonzeroInternalTimeReading τ :=
  hasNonzeroInternalTimeReading_of_imaginaryCentralChargeRelation R hC

end ConeGauge
end LeanPlayground

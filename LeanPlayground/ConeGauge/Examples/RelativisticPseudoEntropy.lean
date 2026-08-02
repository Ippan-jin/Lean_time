/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.CK.Kappa
import LeanPlayground.ConeGauge.Entropy.Reality

/-!
# Relativistic pseudo-entropy examples

These examples model the relativistic/cosmological reading discussed in the
project notes: the CK background is Lorentzian, while the internal-time reading
is still controlled by the imaginary part of pseudo entropy, not by the
Lorentzian row alone.
-/

namespace LeanPlayground
namespace ConeGauge
namespace Examples

/--
A Level 0 relativistic pseudo-entropy toy model.

`k1` chooses the normalized curvature column.  The signature row is fixed by
`CKBridge.relativisticParams k1`, so the model is Lorentzian/relativistic in
the existing finite CK classification.
-/
structure RelativisticPseudoEntropyModel where
  speeds : Speeds
  k1 : CK.CKSign
  transition : TransitionState

namespace RelativisticPseudoEntropyModel

/-- The normalized CK parameters associated with the model. -/
def params (M : RelativisticPseudoEntropyModel) : CK.CKParams :=
  CKBridge.relativisticParams M.k1

@[simp]
theorem metricKind_lorentzian (M : RelativisticPseudoEntropyModel) :
    CK.metricKind M.params = CK.MetricKind.lorentzian :=
  rfl

@[simp]
theorem kinematicKind_relativistic (M : RelativisticPseudoEntropyModel) :
    CK.kinematicKind M.params = CK.KinematicKind.relativisticSpacetime :=
  rfl

theorem kappaTwoRelativistic_negative (M : RelativisticPseudoEntropyModel) :
    kappaTwoRelativistic M.speeds < 0 :=
  kappaTwoRelativistic_neg M.speeds

theorem hasNonzeroInternalTimeReading_iff_not_realPseudoEntropy
    (M : RelativisticPseudoEntropyModel) :
    HasNonzeroInternalTimeReading M.transition ↔
      ¬ IsRealPseudoEntropy M.transition := by
  constructor
  · exact hasNonzeroInternalTimeReading_not_isRealPseudoEntropy
  · exact hasNonzeroInternalTimeReading_of_not_isRealPseudoEntropy

theorem atInternalTimeOrigin_of_realPseudoEntropy
    (M : RelativisticPseudoEntropyModel)
    (h : IsRealPseudoEntropy M.transition) :
    AtInternalTimeOrigin M.transition :=
  isRealPseudoEntropy_atInternalTimeOrigin h

@[deprecated hasNonzeroInternalTimeReading_iff_not_realPseudoEntropy
    (since := "2026-07-22")]
theorem hasInternalTime_iff_not_realPseudoEntropy
    (M : RelativisticPseudoEntropyModel) :
    HasNonzeroInternalTimeReading M.transition ↔
      ¬ IsRealPseudoEntropy M.transition :=
  M.hasNonzeroInternalTimeReading_iff_not_realPseudoEntropy

@[deprecated atInternalTimeOrigin_of_realPseudoEntropy (since := "2026-07-22")]
theorem noInternalTime_of_realPseudoEntropy
    (M : RelativisticPseudoEntropyModel)
    (h : IsRealPseudoEntropy M.transition) :
    AtInternalTimeOrigin M.transition :=
  M.atInternalTimeOrigin_of_realPseudoEntropy h

end RelativisticPseudoEntropyModel

/-- A relativistic model with real pseudo entropy at the internal-time origin. -/
def realRelativisticPseudoEntropyModel : RelativisticPseudoEntropyModel where
  speeds := {
    c := 3
    vF := 1
    hc := by norm_num
    hvF := by norm_num
    hvF_lt_c := by norm_num
  }
  k1 := CK.CKSign.zero
  transition := {
    nonHermitian := True
    pseudoEntropy := ⟨2, 0⟩
  }

/-- A relativistic model whose pseudo entropy has nonzero imaginary part. -/
def nonzeroReadingRelativisticPseudoEntropyModel :
    RelativisticPseudoEntropyModel where
  speeds := {
    c := 3
    vF := 1
    hc := by norm_num
    hvF := by norm_num
    hvF_lt_c := by norm_num
  }
  k1 := CK.CKSign.zero
  transition := {
    nonHermitian := True
    pseudoEntropy := ⟨2, 5⟩
  }

example :
    CK.paramsToName realRelativisticPseudoEntropyModel.params =
      CK.CKSpaceName.minkowski :=
  rfl

@[deprecated nonzeroReadingRelativisticPseudoEntropyModel
    (since := "2026-07-22")]
abbrev timeLikeRelativisticPseudoEntropyModel :=
  nonzeroReadingRelativisticPseudoEntropyModel

example :
    AtInternalTimeOrigin realRelativisticPseudoEntropyModel.transition :=
  realRelativisticPseudoEntropyModel.atInternalTimeOrigin_of_realPseudoEntropy (by
    norm_num [IsRealPseudoEntropy, realRelativisticPseudoEntropyModel])

example :
    HasNonzeroInternalTimeReading
      nonzeroReadingRelativisticPseudoEntropyModel.transition := by
  norm_num [HasNonzeroInternalTimeReading, InternalTimeReading,
    nonzeroReadingRelativisticPseudoEntropyModel]

example :
    ¬ IsRealPseudoEntropy
      nonzeroReadingRelativisticPseudoEntropyModel.transition :=
  (RelativisticPseudoEntropyModel.hasNonzeroInternalTimeReading_iff_not_realPseudoEntropy
    nonzeroReadingRelativisticPseudoEntropyModel).mp (by
      norm_num [HasNonzeroInternalTimeReading, InternalTimeReading,
        nonzeroReadingRelativisticPseudoEntropyModel])

end Examples
end ConeGauge
end LeanPlayground

/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.CK.Classification
import LeanPlayground.ConeGauge.Basic.Speeds

/-!
# Cayley-Klein speed parameters

This file records simple real parameter candidates relating speed scales to the
Cayley-Klein signature parameter.  It does not alter the existing finite
classification of normalized `κ₁, κ₂` signs.
-/

namespace LeanPlayground
namespace ConeGauge

namespace CKBridge

/--
Normalize a negative real Cayley-Klein signature parameter to the finite
classification sign used in `LeanPlayground.CK`.
-/
def negativeSignatureSign : CK.CKSign :=
  CK.CKSign.neg

/--
Normalized relativistic CK parameters with curvature sign left as an explicit
argument and signature fixed to the Lorentzian row.
-/
def relativisticParams (k1 : CK.CKSign) : CK.CKParams :=
  ⟨k1, negativeSignatureSign⟩

/--
Normalized effective Dirac-cone CK parameters.

This uses the Lorentzian signature row for the effective cone, but it remains
separate from the physical spacetime parameter based on `c`.
-/
def effectiveDiracParams (k1 : CK.CKSign) : CK.CKParams :=
  ⟨k1, negativeSignatureSign⟩

@[simp]
theorem relativisticParams_metricKind (k1 : CK.CKSign) :
    CK.metricKind (relativisticParams k1) = CK.MetricKind.lorentzian :=
  rfl

@[simp]
theorem relativisticParams_kinematicKind (k1 : CK.CKSign) :
    CK.kinematicKind (relativisticParams k1) = CK.KinematicKind.relativisticSpacetime :=
  rfl

@[simp]
theorem effectiveDiracParams_metricKind (k1 : CK.CKSign) :
    CK.metricKind (effectiveDiracParams k1) = CK.MetricKind.lorentzian :=
  rfl

@[simp]
theorem effectiveDiracParams_kinematicKind (k1 : CK.CKSign) :
    CK.kinematicKind (effectiveDiracParams k1) = CK.KinematicKind.relativisticSpacetime :=
  rfl

theorem minkowski_relativisticParams :
    CK.paramsToName (relativisticParams CK.CKSign.zero) = CK.CKSpaceName.minkowski :=
  rfl

theorem antiDeSitter_relativisticParams :
    CK.paramsToName (relativisticParams CK.CKSign.pos) = CK.CKSpaceName.antiDeSitter :=
  rfl

theorem deSitter_relativisticParams :
    CK.paramsToName (relativisticParams CK.CKSign.neg) = CK.CKSpaceName.deSitter :=
  rfl

end CKBridge

/--
Relativistic Cayley-Klein signature parameter candidate `κ₂ = -1 / c^2`.
-/
noncomputable def kappaTwoRelativistic (s : Speeds) : ℝ :=
  -1 / s.c ^ 2

/--
Effective Dirac/Fermi cone parameter candidate `κ₂_eff = -1 / vF^2`.

This is for the effective Dirac cone only.  It should not be read as replacing
the physical spacetime light speed `c`.
-/
noncomputable def kappaTwoEffectiveDirac (s : Speeds) : ℝ :=
  -1 / s.vF ^ 2

theorem kappaTwoRelativistic_neg (s : Speeds) : kappaTwoRelativistic s < 0 := by
  rw [kappaTwoRelativistic]
  have hsq : 0 < s.c ^ 2 := sq_pos_of_ne_zero s.c_ne_zero
  exact div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hsq

theorem kappaTwoEffectiveDirac_neg (s : Speeds) : kappaTwoEffectiveDirac s < 0 := by
  rw [kappaTwoEffectiveDirac]
  have hsq : 0 < s.vF ^ 2 := sq_pos_of_ne_zero s.vF_ne_zero
  exact div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hsq

/--
Since `0 < vF < c`, the effective Dirac-cone parameter is more negative than
the physical relativistic parameter.
-/
theorem kappaTwoEffectiveDirac_lt_relativistic (s : Speeds) :
    kappaTwoEffectiveDirac s < kappaTwoRelativistic s := by
  rw [kappaTwoEffectiveDirac, kappaTwoRelativistic]
  have hsquares : s.vF ^ 2 < s.c ^ 2 := by
    nlinarith [s.hvF, s.hc, s.hvF_lt_c]
  have hvFsq_pos : 0 < s.vF ^ 2 := sq_pos_of_ne_zero s.vF_ne_zero
  have hinv : 1 / s.c ^ 2 < 1 / s.vF ^ 2 :=
    one_div_lt_one_div_of_lt hvFsq_pos hsquares
  have hneg : -(1 / s.vF ^ 2) < -(1 / s.c ^ 2) :=
    neg_lt_neg hinv
  simpa [neg_div] using hneg

end ConeGauge
end LeanPlayground

/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Data.Real.Basic

/-!
# Speeds for cone-gauge toy models

This file collects the two real speed scales used by the Level 0 model:
the relativistic light speed `c` and the effective Dirac/Fermi speed `vF`.
-/

namespace LeanPlayground
namespace ConeGauge

/--
The physical light speed `c` and an effective Dirac/Fermi speed `vF`.

The strict inequality `vF < c` records that the effective cone is narrower
than the relativistic timelike cone.
-/
structure Speeds where
  c : ℝ
  vF : ℝ
  hc : 0 < c
  hvF : 0 < vF
  hvF_lt_c : vF < c

/-- Effective refractive-index-like ratio `c / vF`. -/
noncomputable def EffectiveIndex (s : Speeds) : ℝ :=
  s.c / s.vF

/-- Speed gap between the physical light cone and the effective Dirac/Fermi cone. -/
def ConeSpeedGap (s : Speeds) : ℝ :=
  s.c - s.vF

namespace Speeds

theorem vF_le_c (s : Speeds) : s.vF ≤ s.c :=
  le_of_lt s.hvF_lt_c

theorem c_ne_zero (s : Speeds) : s.c ≠ 0 :=
  ne_of_gt s.hc

theorem vF_ne_zero (s : Speeds) : s.vF ≠ 0 :=
  ne_of_gt s.hvF

theorem vF_div_c_pos (s : Speeds) : 0 < s.vF / s.c :=
  div_pos s.hvF s.hc

theorem vF_div_c_lt_one (s : Speeds) : s.vF / s.c < 1 := by
  rw [div_lt_one s.hc]
  exact s.hvF_lt_c

theorem vF_div_c_mem_unit_interval (s : Speeds) :
    0 < s.vF / s.c ∧ s.vF / s.c < 1 :=
  ⟨s.vF_div_c_pos, s.vF_div_c_lt_one⟩

theorem effectiveIndex_pos (s : Speeds) : 0 < EffectiveIndex s := by
  rw [EffectiveIndex]
  exact div_pos s.hc s.hvF

theorem one_lt_effectiveIndex (s : Speeds) : 1 < EffectiveIndex s := by
  rw [EffectiveIndex]
  have h : s.vF / s.vF < s.c / s.vF :=
    (div_lt_div_iff_of_pos_right s.hvF).mpr s.hvF_lt_c
  simpa [div_self s.vF_ne_zero] using h

theorem coneSpeedGap_pos (s : Speeds) : 0 < ConeSpeedGap s := by
  rw [ConeSpeedGap]
  exact sub_pos.mpr s.hvF_lt_c

end Speeds

end ConeGauge
end LeanPlayground

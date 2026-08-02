/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Cone.RealCone

/-!
# Normalized cone coordinates

This file records the low-dimensional, dimensionless cone model.  The physical
speed scale `c` is used to normalize real velocities to `β = v / c`, while the
Dirac/Fermi speed becomes the cutoff `α = vF / c`.
-/

namespace LeanPlayground
namespace ConeGauge

/-- Dimensionless Dirac/Fermi cutoff `α = vF / c`. -/
noncomputable def Alpha (s : Speeds) : ℝ :=
  s.vF / s.c

/-- Dimensionless velocity `β = v / c`. -/
noncomputable def Beta (s : Speeds) (v : ℝ) : ℝ :=
  v / s.c

/-- Normalized physical light cone interior, `|β| < 1`. -/
def NormalizedLightCone (_s : Speeds) (β : ℝ) : Prop :=
  |β| < 1

/-- Normalized physical light-cone boundary, `|β| = 1`. -/
def NormalizedLightBoundary (β : ℝ) : Prop :=
  |β| = 1

/-- Normalized effective Dirac/Fermi cone, `|β| < α`. -/
def NormalizedDiracCone (s : Speeds) (β : ℝ) : Prop :=
  |β| < Alpha s

/-- Region outside the normalized Dirac cone but still inside the light cone. -/
def NormalizedIntermediateRegion (s : Speeds) (β : ℝ) : Prop :=
  Alpha s ≤ |β| ∧ |β| < 1

theorem alpha_pos (s : Speeds) : 0 < Alpha s :=
  s.vF_div_c_pos

theorem alpha_lt_one (s : Speeds) : Alpha s < 1 :=
  s.vF_div_c_lt_one

theorem alpha_mem_unit_interval (s : Speeds) : 0 < Alpha s ∧ Alpha s < 1 :=
  s.vF_div_c_mem_unit_interval

theorem alpha_mul_effectiveIndex (s : Speeds) :
    Alpha s * EffectiveIndex s = 1 := by
  rw [Alpha, EffectiveIndex]
  rw [div_mul_div_comm, mul_comm s.vF s.c]
  exact div_self (mul_ne_zero s.c_ne_zero s.vF_ne_zero)

theorem effectiveIndex_eq_inv_alpha (s : Speeds) :
    EffectiveIndex s = (Alpha s)⁻¹ := by
  rw [Alpha, EffectiveIndex, inv_div]

theorem normalized_light_iff_mem_Ioo {s : Speeds} {β : ℝ} :
    NormalizedLightCone s β ↔ β ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [NormalizedLightCone]
  exact abs_lt

@[simp]
theorem abs_beta (s : Speeds) (v : ℝ) : |Beta s v| = |v| / s.c := by
  rw [Beta, abs_div, abs_of_pos s.hc]

theorem timelike_iff_normalized_light {s : Speeds} {v : ℝ} :
    TimelikeCone s v ↔ NormalizedLightCone s (Beta s v) := by
  rw [TimelikeCone, NormalizedLightCone, abs_beta]
  exact (div_lt_one s.hc).symm

theorem dirac_iff_normalized_dirac {s : Speeds} {v : ℝ} :
    DiracCone s v ↔ NormalizedDiracCone s (Beta s v) := by
  rw [DiracCone, NormalizedDiracCone, abs_beta, Alpha]
  exact (div_lt_div_iff_of_pos_right s.hc).symm

theorem intermediate_iff_normalized_intermediate {s : Speeds} {v : ℝ} :
    IntermediateRegion s v ↔ NormalizedIntermediateRegion s (Beta s v) := by
  rw [IntermediateRegion, NormalizedIntermediateRegion, abs_beta, Alpha]
  constructor
  · intro h
    exact ⟨(div_le_div_iff_of_pos_right s.hc).mpr h.1, (div_lt_one s.hc).mpr h.2⟩
  · intro h
    exact ⟨(div_le_div_iff_of_pos_right s.hc).mp h.1, (div_lt_one s.hc).mp h.2⟩

theorem normalized_dirac_inside_light {s : Speeds} {β : ℝ}
    (h : NormalizedDiracCone s β) : NormalizedLightCone s β :=
  lt_trans h (alpha_lt_one s)

theorem normalized_intermediate_inside_light {s : Speeds} {β : ℝ}
    (h : NormalizedIntermediateRegion s β) : NormalizedLightCone s β :=
  h.2

theorem normalized_intermediate_not_dirac {s : Speeds} {β : ℝ}
    (h : NormalizedIntermediateRegion s β) : ¬ NormalizedDiracCone s β :=
  not_lt_of_ge h.1

end ConeGauge
end LeanPlayground

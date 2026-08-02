/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Analysis.SpecialFunctions.Artanh
import LeanPlayground.ConeGauge.Hyperbolic.Normalized

/-!
# Rapidity coordinates for normalized cones

The normalized velocity coordinate `β` is related to rapidity by
`β = tanh ρ`.  Mathlib already bundles `Real.tanh` and `Real.artanh` as a
partial equivalence between all real rapidities and the open interval
`(-1, 1)`.
-/

namespace LeanPlayground
namespace ConeGauge

/-- Map rapidity to normalized velocity. -/
noncomputable def RapidityToBeta (ρ : ℝ) : ℝ :=
  Real.tanh ρ

/-- Map normalized velocity to rapidity. -/
noncomputable def BetaToRapidity (β : ℝ) : ℝ :=
  Real.artanh β

/-- The strong `tanh`/`artanh` partial equivalence supplied by mathlib. -/
noncomputable def rapidityBetaPartialEquiv : PartialEquiv ℝ ℝ :=
  Real.tanhPartialEquiv

theorem rapidityBetaPartialEquiv_source :
    rapidityBetaPartialEquiv.source = Set.univ :=
  rfl

theorem rapidityBetaPartialEquiv_target :
    rapidityBetaPartialEquiv.target = Set.Ioo (-1 : ℝ) 1 :=
  rfl

/-- The finite rapidity cutoff corresponding to the Dirac/Fermi cone boundary. -/
noncomputable def DiracRapidityCutoff (s : Speeds) : ℝ :=
  Real.artanh (Alpha s)

/-- Dirac/Fermi sector in rapidity coordinates. -/
def DiracRapiditySector (s : Speeds) (ρ : ℝ) : Prop :=
  |Real.tanh ρ| < Alpha s

/-- Intermediate sector in rapidity coordinates. -/
def IntermediateRapiditySector (s : Speeds) (ρ : ℝ) : Prop :=
  Alpha s ≤ |Real.tanh ρ| ∧ |Real.tanh ρ| < 1

theorem rapidity_to_beta_eq_tanh (ρ : ℝ) :
    RapidityToBeta ρ = Real.tanh ρ :=
  rfl

theorem beta_to_rapidity_eq_artanh (β : ℝ) :
    BetaToRapidity β = Real.artanh β :=
  rfl

theorem tanh_rapidity_inside_light (ρ : ℝ) :
    |Real.tanh ρ| < 1 :=
  Real.abs_tanh_lt_one ρ

theorem rapidityToBeta_inside_light (s : Speeds) (ρ : ℝ) :
    NormalizedLightCone s (RapidityToBeta ρ) := by
  rw [RapidityToBeta, NormalizedLightCone]
  exact tanh_rapidity_inside_light ρ

theorem betaToRapidity_left_inv (ρ : ℝ) :
    BetaToRapidity (RapidityToBeta ρ) = ρ := by
  rw [BetaToRapidity, RapidityToBeta]
  exact Real.artanh_tanh ρ

theorem rapidityToBeta_right_inv {s : Speeds} {β : ℝ}
    (h : NormalizedLightCone s β) :
    RapidityToBeta (BetaToRapidity β) = β := by
  rw [RapidityToBeta, BetaToRapidity]
  exact Real.tanh_artanh ((normalized_light_iff_mem_Ioo (s := s) (β := β)).mp h)

theorem diracRapidityCutoff_pos (s : Speeds) :
    0 < DiracRapidityCutoff s := by
  rw [DiracRapidityCutoff]
  exact Real.artanh_pos ⟨alpha_pos s, alpha_lt_one s⟩

theorem tanh_diracRapidityCutoff (s : Speeds) :
    Real.tanh (DiracRapidityCutoff s) = Alpha s := by
  rw [DiracRapidityCutoff]
  exact Real.tanh_artanh ⟨by linarith [alpha_pos s], alpha_lt_one s⟩

theorem diracRapiditySector_inside_light {s : Speeds} {ρ : ℝ}
    (_h : DiracRapiditySector s ρ) :
    |Real.tanh ρ| < 1 :=
  tanh_rapidity_inside_light ρ

theorem intermediateRapiditySector_inside_light {s : Speeds} {ρ : ℝ}
    (h : IntermediateRapiditySector s ρ) :
    |Real.tanh ρ| < 1 :=
  h.2

theorem intermediateRapiditySector_not_dirac {s : Speeds} {ρ : ℝ}
    (h : IntermediateRapiditySector s ρ) :
    ¬ DiracRapiditySector s ρ :=
  not_lt_of_ge h.1

end ConeGauge
end LeanPlayground

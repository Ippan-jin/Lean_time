/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Cone.RealCone

/-!
# Cone boundary lemmas

This file records the separation between strict timelike propagation, causal
propagation, and the lightlike boundary.
-/

namespace LeanPlayground
namespace ConeGauge

theorem lightlike_not_timelike {s : Speeds} {v : ℝ}
    (h : Lightlike s v) : ¬ TimelikeCone s v := by
  intro htimelike
  rw [TimelikeCone, h] at htimelike
  exact (lt_irrefl s.c) htimelike

theorem causal_iff_timelike_or_lightlike {s : Speeds} {v : ℝ} :
    CausalCone s v ↔ TimelikeCone s v ∨ Lightlike s v := by
  constructor
  · intro h
    rw [CausalCone] at h
    rcases lt_or_eq_of_le h with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr heq
  · intro h
    rcases h with htimelike | hlightlike
    · exact timelike_inside_causal htimelike
    · exact lightlike_inside_causal hlightlike

theorem timelike_not_lightlike {s : Speeds} {v : ℝ}
    (h : TimelikeCone s v) : ¬ Lightlike s v := by
  intro hlight
  exact lightlike_not_timelike hlight h

end ConeGauge
end LeanPlayground

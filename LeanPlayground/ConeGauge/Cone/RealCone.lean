/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Basic.Speeds

/-!
# Real cone predicates

The spatial propagation speed is a real number.  Strict timelike, causal, and
lightlike predicates are kept separate so the light-speed boundary is not lost.
-/

namespace LeanPlayground
namespace ConeGauge

/-- Strict relativistic cone: speeds strictly below `c`. -/
def TimelikeCone (s : Speeds) (v : ℝ) : Prop :=
  |v| < s.c

/-- Causal cone: speeds at or below `c`, including the lightlike boundary. -/
def CausalCone (s : Speeds) (v : ℝ) : Prop :=
  |v| ≤ s.c

/-- Lightlike boundary of the relativistic cone. -/
def Lightlike (s : Speeds) (v : ℝ) : Prop :=
  |v| = s.c

/-- Effective Dirac/Fermi cone. -/
def DiracCone (s : Speeds) (v : ℝ) : Prop :=
  |v| < s.vF

/-- Region outside the Dirac cone but still inside the strict relativistic cone. -/
def IntermediateRegion (s : Speeds) (v : ℝ) : Prop :=
  s.vF ≤ |v| ∧ |v| < s.c

theorem timelike_inside_causal {s : Speeds} {v : ℝ}
    (h : TimelikeCone s v) : CausalCone s v :=
  le_of_lt h

theorem lightlike_inside_causal {s : Speeds} {v : ℝ}
    (h : Lightlike s v) : CausalCone s v := by
  rw [CausalCone, h]

theorem dirac_inside_timelike {s : Speeds} {v : ℝ}
    (h : DiracCone s v) : TimelikeCone s v :=
  lt_trans h s.hvF_lt_c

theorem dirac_inside_causal {s : Speeds} {v : ℝ}
    (h : DiracCone s v) : CausalCone s v :=
  timelike_inside_causal (dirac_inside_timelike h)

theorem intermediate_inside_timelike {s : Speeds} {v : ℝ}
    (h : IntermediateRegion s v) : TimelikeCone s v :=
  h.2

theorem intermediate_inside_causal {s : Speeds} {v : ℝ}
    (h : IntermediateRegion s v) : CausalCone s v :=
  timelike_inside_causal (intermediate_inside_timelike h)

theorem intermediate_not_dirac {s : Speeds} {v : ℝ}
    (h : IntermediateRegion s v) : ¬ DiracCone s v :=
  not_lt_of_ge h.1

end ConeGauge
end LeanPlayground

/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.Sp2

/-!
# Gauge orbits on the two-time constraint surface

This module separates three notions:

* the `Sp2R` orbit relation on the ambient phase space;
* the induced action and orbit relation on constrained phase points;
* an oriented pair of constrained representatives on one gauge orbit.

No choice of a preferred representative or global gauge fixing is made.
-/

namespace LeanPlayground
namespace TwoTime

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- A phase point carrying a proof of the three `Sp(2, ℝ)` constraints. -/
abbrev ConstrainedPhasePoint (η : TwoTimeMetric V) :=
  {z : PhasePoint V // SatisfiesSp2Constraints η z}

namespace ConstrainedPhasePoint

variable {η : TwoTimeMetric V}

/-- The `Sp2R` action restricts to the constraint surface. -/
instance : SMul Sp2R (ConstrainedPhasePoint η) where
  smul g z :=
    ⟨g • z.1, (satisfiesSp2Constraints_sp2_smul η g z.1).2 z.2⟩

@[simp]
theorem coe_smul (g : Sp2R) (z : ConstrainedPhasePoint η) :
    ((g • z : ConstrainedPhasePoint η) : PhasePoint V) = g • (z : PhasePoint V) :=
  rfl

/-- The restricted action obeys the usual group-action laws. -/
instance : MulAction Sp2R (ConstrainedPhasePoint η) where
  one_smul z := by
    apply Subtype.ext
    simp
  mul_smul g h z := by
    apply Subtype.ext
    simp [mul_smul]

end ConstrainedPhasePoint

/-- Two ambient phase points are gauge equivalent when one is an `Sp2R` translate of the other. -/
def GaugeEquivalent (z w : PhasePoint V) : Prop :=
  ∃ g : Sp2R, g • z = w

namespace GaugeEquivalent

theorem refl (z : PhasePoint V) : GaugeEquivalent z z :=
  ⟨1, one_smul _ _⟩

theorem symm {z w : PhasePoint V} (h : GaugeEquivalent z w) :
    GaugeEquivalent w z := by
  rcases h with ⟨g, rfl⟩
  exact ⟨g⁻¹, by simp⟩

theorem trans {z w u : PhasePoint V}
    (hzw : GaugeEquivalent z w) (hwu : GaugeEquivalent w u) :
    GaugeEquivalent z u := by
  rcases hzw with ⟨g, rfl⟩
  rcases hwu with ⟨h, rfl⟩
  exact ⟨h * g, by simp [mul_smul]⟩

/-- Simultaneous `Sp2R` translation preserves gauge equivalence. -/
theorem smul (g : Sp2R) {z w : PhasePoint V}
    (hzw : GaugeEquivalent z w) :
    GaugeEquivalent (g • z) (g • w) := by
  rcases hzw with ⟨h, hh⟩
  refine ⟨g * h * g⁻¹, ?_⟩
  simp [mul_smul, hh]

end GaugeEquivalent

/-- The ambient phase-space gauge-orbit equivalence relation. -/
def phasePointGaugeSetoid : Setoid (PhasePoint V) where
  r := GaugeEquivalent
  iseqv := ⟨GaugeEquivalent.refl, GaugeEquivalent.symm, GaugeEquivalent.trans⟩

/-- Ambient phase points modulo the local `Sp2R` action. -/
abbrev GaugeOrbit (V : Type u) [AddCommGroup V] [Module ℝ V] :=
  Quotient (phasePointGaugeSetoid (V := V))

/-- Gauge equivalence restricted to proof-carrying constrained phase points. -/
def ConstrainedGaugeEquivalent {η : TwoTimeMetric V}
    (z w : ConstrainedPhasePoint η) : Prop :=
  GaugeEquivalent (z : PhasePoint V) (w : PhasePoint V)

/-- The gauge-orbit equivalence relation on the constraint surface. -/
def constrainedGaugeSetoid (η : TwoTimeMetric V) :
    Setoid (ConstrainedPhasePoint η) where
  r := ConstrainedGaugeEquivalent
  iseqv :=
    ⟨fun z ↦ GaugeEquivalent.refl z.1,
      fun {_ _} h ↦ GaugeEquivalent.symm h,
      fun {_ _ _} h₁ h₂ ↦ GaugeEquivalent.trans h₁ h₂⟩

/-- The constrained phase space modulo `Sp2R`. -/
abbrev ConstrainedGaugeOrbit (η : TwoTimeMetric V) :=
  Quotient (constrainedGaugeSetoid η)

/-- An ordered pair of constrained representatives belonging to one gauge orbit. -/
structure OrientedGaugePair (η : TwoTimeMetric V) where
  source : ConstrainedPhasePoint η
  target : ConstrainedPhasePoint η
  sameOrbit : GaugeEquivalent source.1 target.1

namespace OrientedGaugePair

variable {η : TwoTimeMetric V}

/-- Oriented pairs are determined by their two constrained endpoints. -/
@[ext]
theorem ext {left right : OrientedGaugePair η}
    (hsource : left.source = right.source)
    (htarget : left.target = right.target) :
    left = right := by
  cases left
  cases right
  cases hsource
  cases htarget
  rfl

/-- Apply the same `Sp2R` transformation to both oriented endpoints. -/
def mapSp2 (g : Sp2R) (pair : OrientedGaugePair η) :
    OrientedGaugePair η where
  source := g • pair.source
  target := g • pair.target
  sameOrbit := by
    simpa only [ConstrainedPhasePoint.coe_smul] using
      GaugeEquivalent.smul g pair.sameOrbit

/-- Componentwise `Sp2R` action on oriented gauge pairs. -/
instance : SMul Sp2R (OrientedGaugePair η) where
  smul := mapSp2

@[simp]
theorem smul_source (g : Sp2R) (pair : OrientedGaugePair η) :
    (g • pair).source = g • pair.source :=
  rfl

@[simp]
theorem smul_target (g : Sp2R) (pair : OrientedGaugePair η) :
    (g • pair).target = g • pair.target :=
  rfl

/-- The componentwise action obeys the `Sp2R` group laws. -/
instance : MulAction Sp2R (OrientedGaugePair η) where
  one_smul pair := by
    apply ext <;> simp
  mul_smul g h pair := by
    apply ext <;> simp [mul_smul]

/-- Reverse the orientation of a pair of gauge-equivalent representatives. -/
def reverse (pair : OrientedGaugePair η) : OrientedGaugePair η where
  source := pair.target
  target := pair.source
  sameOrbit := GaugeEquivalent.symm pair.sameOrbit

@[simp]
theorem reverse_source (pair : OrientedGaugePair η) :
    pair.reverse.source = pair.target :=
  rfl

@[simp]
theorem reverse_target (pair : OrientedGaugePair η) :
    pair.reverse.target = pair.source :=
  rfl

@[simp]
theorem reverse_reverse (pair : OrientedGaugePair η) :
    pair.reverse.reverse = pair := by
  cases pair
  rfl

/-- Endpoint reversal commutes with simultaneous `Sp2R` translation. -/
@[simp]
theorem reverse_smul (g : Sp2R) (pair : OrientedGaugePair η) :
    (g • pair).reverse = g • pair.reverse := by
  apply ext <;> rfl

/-- The identity-oriented pair at one constrained representative. -/
def refl (z : ConstrainedPhasePoint η) : OrientedGaugePair η where
  source := z
  target := z
  sameOrbit := GaugeEquivalent.refl z.1

@[simp]
theorem refl_reverse (z : ConstrainedPhasePoint η) :
    (refl z).reverse = refl z := by
  rfl

end OrientedGaugePair

/-- Every component of `z` is orthogonal to every component of `w`. -/
def MutuallyNull (η : TwoTimeMetric V) (z w : PhasePoint V) : Prop :=
  ∀ i j : Fin 2, η.form (z i) (w j) = 0

/--
Two gauge-equivalent representatives of one constrained point span the same
totally null two-plane.
-/
theorem mutuallyNull_of_gaugeEquivalent
    {η : TwoTimeMetric V} {z w : PhasePoint V}
    (hz : SatisfiesSp2Constraints η z)
    (hzw : GaugeEquivalent z w) :
    MutuallyNull η z w := by
  rcases hz with ⟨hXX, hPP, hXP⟩
  have hPX : η.form z.momentum z.position = 0 := by
    rw [η.symmetric.eq z.momentum z.position, hXP]
  rcases hzw with ⟨g, rfl⟩
  intro i j
  fin_cases i <;> fin_cases j
  · change η.form z.position (g • z).position = 0
    simp [sp2_smul_position, hXX, hXP]
  · change η.form z.position (g • z).momentum = 0
    simp [sp2_smul_momentum, hXX, hXP]
  · change η.form z.momentum (g • z).position = 0
    simp [sp2_smul_position, hPX, hPP]
  · change η.form z.momentum (g • z).momentum = 0
    simp [sp2_smul_momentum, hPX, hPP]

/-- Any two points in one constrained gauge orbit are mutually null. -/
theorem mutuallyNull_of_common_constrained_orbit
    {η : TwoTimeMetric V} {base z w : PhasePoint V}
    (hbase : SatisfiesSp2Constraints η base)
    (hz : GaugeEquivalent base z)
    (hw : GaugeEquivalent base w) :
    MutuallyNull η z w := by
  rcases hz with ⟨g, rfl⟩
  apply mutuallyNull_of_gaugeEquivalent
  · exact (satisfiesSp2Constraints_sp2_smul η g base).2 hbase
  · exact GaugeEquivalent.trans
      (GaugeEquivalent.symm ⟨g, rfl⟩) hw

end TwoTime
end LeanPlayground

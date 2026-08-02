/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.GaugeOrbit
import LeanPlayground.ConeGauge.Entropy.InternalPhaseClock
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic

/-!
# Finite symplectic paths and holonomy

The line integral of `P dX` is discretized by the midpoint rule.  This choice
has exact path-reversal and `Sp2R` covariance laws.  A relative phase is the
difference of the actions on two paths with common endpoints.

A pure gauge path on one constrained `Sp2R` orbit has zero action.  Nontrivial
holonomy therefore requires ambient or physical directions beyond a single
classical gauge orbit.
-/

namespace LeanPlayground
namespace TwoTime

noncomputable section

open ConeGauge
open scoped ComplexConjugate

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- A finite path with `n` edges and `n + 1` vertices. -/
structure DiscretePhasePath (V : Type u) (n : ℕ) where
  vertex : Fin (n + 1) → PhasePoint V

namespace DiscretePhasePath

variable {n : ℕ}

/-- The zero-edge path at one phase point. -/
def constant (z : PhasePoint V) : DiscretePhasePath V 0 where
  vertex _ := z

/-- Initial vertex. -/
def start (path : DiscretePhasePath V n) : PhasePoint V :=
  path.vertex 0

/-- Final vertex. -/
def finish (path : DiscretePhasePath V n) : PhasePoint V :=
  path.vertex (Fin.last n)

/-- Reverse the vertex order. -/
def reverse (path : DiscretePhasePath V n) : DiscretePhasePath V n where
  vertex i := path.vertex i.rev

/-- Apply one `Sp2R` transformation to every vertex. -/
def mapSp2 (g : Sp2R) (path : DiscretePhasePath V n) :
    DiscretePhasePath V n where
  vertex i := g • path.vertex i

omit [AddCommGroup V] [Module ℝ V] in
@[simp]
theorem reverse_vertex (path : DiscretePhasePath V n) (i : Fin (n + 1)) :
    path.reverse.vertex i = path.vertex i.rev :=
  rfl

omit [AddCommGroup V] [Module ℝ V] in
@[simp]
theorem reverse_reverse (path : DiscretePhasePath V n) :
    path.reverse.reverse = path := by
  cases path
  simp [reverse]

omit [AddCommGroup V] [Module ℝ V] in
@[simp]
theorem reverse_start (path : DiscretePhasePath V n) :
    path.reverse.start = path.finish := by
  simp [start, finish, reverse]

omit [AddCommGroup V] [Module ℝ V] in
@[simp]
theorem reverse_finish (path : DiscretePhasePath V n) :
    path.reverse.finish = path.start := by
  simp [start, finish, reverse]

@[simp]
theorem mapSp2_start (g : Sp2R) (path : DiscretePhasePath V n) :
    (path.mapSp2 g).start = g • path.start :=
  rfl

@[simp]
theorem mapSp2_finish (g : Sp2R) (path : DiscretePhasePath V n) :
    (path.mapSp2 g).finish = g • path.finish :=
  rfl

@[simp]
theorem mapSp2_reverse (g : Sp2R) (path : DiscretePhasePath V n) :
    path.reverse.mapSp2 g = (path.mapSp2 g).reverse := by
  rfl

end DiscretePhasePath

/-- Midpoint discretization of the canonical one-form `P dX` on one edge. -/
def edgeAction (η : TwoTimeMetric V) (z w : PhasePoint V) : ℝ :=
  (1 / 2 : ℝ) *
    η.form (z.momentum + w.momentum) (w.position - z.position)

/-- The diagonal position-momentum pairing used in the endpoint correction. -/
def diagonalPairing (η : TwoTimeMetric V) (z : PhasePoint V) : ℝ :=
  η.form z.position z.momentum

theorem edgeAction_eq_diagonal_sub_symplectic
    (η : TwoTimeMetric V) (z w : PhasePoint V) :
    edgeAction η z w =
      (1 / 2 : ℝ) *
        (diagonalPairing η w - diagonalPairing η z -
          symplecticForm η z w) := by
  simp only [edgeAction, diagonalPairing, symplecticForm, map_add, map_sub,
    LinearMap.add_apply]
  rw [η.symmetric.eq z.momentum z.position,
    η.symmetric.eq w.momentum w.position,
    η.symmetric.eq w.momentum z.position]
  ring

theorem edgeAction_reverse (η : TwoTimeMetric V) (z w : PhasePoint V) :
    edgeAction η w z = -edgeAction η z w := by
  rw [edgeAction_eq_diagonal_sub_symplectic,
    edgeAction_eq_diagonal_sub_symplectic, symplecticForm_skew]
  ring

/-- Generating boundary term for a linear `Sp2R` canonical transformation. -/
def sp2BoundaryPotential
    (η : TwoTimeMetric V) (g : Sp2R) (z : PhasePoint V) : ℝ :=
  g 0 0 * g 1 0 * q11 η z +
    2 * g 0 1 * g 1 0 * q12 η z +
    g 0 1 * g 1 1 * q22 η z

theorem sp2BoundaryPotential_eq_diagonal_difference
    (η : TwoTimeMetric V) (g : Sp2R) (z : PhasePoint V) :
    sp2BoundaryPotential η g z =
      (1 / 2 : ℝ) *
        (diagonalPairing η (g • z) - diagonalPairing η z) := by
  induction g using Matrix.SpecialLinearGroup.fin_two_induction with
  | h a b c d hdet =>
      simp only [sp2BoundaryPotential, q11, q12, q22, diagonalPairing,
        sp2_smul_position, sp2_smul_momentum, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul]
      rw [η.symmetric.eq z.momentum z.position]
      linear_combination
        (-1 / 2 * η.form z.position z.momentum) * hdet

theorem edgeAction_sp2_smul
    (η : TwoTimeMetric V) (g : Sp2R) (z w : PhasePoint V) :
    edgeAction η (g • z) (g • w) =
      edgeAction η z w +
        sp2BoundaryPotential η g w -
        sp2BoundaryPotential η g z := by
  rw [edgeAction_eq_diagonal_sub_symplectic,
    edgeAction_eq_diagonal_sub_symplectic,
    symplecticForm_sp2_smul,
    sp2BoundaryPotential_eq_diagonal_difference,
    sp2BoundaryPotential_eq_diagonal_difference]
  ring

/-- Midpoint action summed over all edges. -/
def discreteAction {n : ℕ}
    (η : TwoTimeMetric V) (path : DiscretePhasePath V n) : ℝ :=
  ∑ i : Fin n,
    edgeAction η (path.vertex i.castSucc) (path.vertex i.succ)

@[simp]
theorem discreteAction_constant
    (η : TwoTimeMetric V) (z : PhasePoint V) :
    discreteAction η (DiscretePhasePath.constant z) = 0 := by
  simp [discreteAction]

private theorem sum_succ_sub_castSucc
    {n : ℕ} (f : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (f i.succ - f i.castSucc)) =
      f (Fin.last n) - f 0 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Fin.sum_univ_succ]
      have htail :
          (∑ i : Fin n,
              (f i.succ.succ - f i.succ.castSucc)) =
            f (Fin.last (n + 1)) - f 1 := by
        simpa using ih (f := fun j : Fin (n + 1) ↦ f j.succ)
      rw [htail]
      change f 1 - f 0 + (f (Fin.last (n + 1)) - f 1) =
        f (Fin.last (n + 1)) - f 0
      ring

theorem discreteAction_sp2
    {n : ℕ} (η : TwoTimeMetric V) (g : Sp2R)
    (path : DiscretePhasePath V n) :
    discreteAction η (path.mapSp2 g) =
      discreteAction η path +
        sp2BoundaryPotential η g path.finish -
        sp2BoundaryPotential η g path.start := by
  simp only [discreteAction, DiscretePhasePath.mapSp2,
    edgeAction_sp2_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have htel :
      (∑ i : Fin n,
          sp2BoundaryPotential η g (path.vertex i.succ)) -
        ∑ i : Fin n,
          sp2BoundaryPotential η g (path.vertex i.castSucc) =
        sp2BoundaryPotential η g path.finish -
          sp2BoundaryPotential η g path.start := by
    rw [← Finset.sum_sub_distrib,
      sum_succ_sub_castSucc
        (f := fun i ↦ sp2BoundaryPotential η g (path.vertex i))]
    rfl
  linear_combination htel

theorem discreteAction_reverse
    {n : ℕ} (η : TwoTimeMetric V) (path : DiscretePhasePath V n) :
    discreteAction η path.reverse = -discreteAction η path := by
  unfold discreteAction
  rw [← Equiv.sum_comp Fin.revPerm]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.revPerm_apply, DiscretePhasePath.reverse_vertex,
    Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev]
  exact edgeAction_reverse η _ _

/-- A finite path is closed when its two endpoint vertices agree. -/
def DiscretePhasePath.IsClosed {n : ℕ}
    (path : DiscretePhasePath V n) : Prop :=
  path.finish = path.start

theorem discreteAction_sp2_of_closed
    {n : ℕ} (η : TwoTimeMetric V) (g : Sp2R)
    (path : DiscretePhasePath V n) (hclosed : path.IsClosed) :
    discreteAction η (path.mapSp2 g) = discreteAction η path := by
  rw [discreteAction_sp2, hclosed]
  ring

theorem sp2BoundaryPotential_eq_zero_of_constraints
    {η : TwoTimeMetric V} (g : Sp2R) {z : PhasePoint V}
    (hz : SatisfiesSp2Constraints η z) :
    sp2BoundaryPotential η g z = 0 := by
  rcases hz with ⟨hXX, hPP, hXP⟩
  simp [sp2BoundaryPotential, q11, q12, q22, hXX, hPP, hXP]

theorem discreteAction_sp2_of_constrained_endpoints
    {n : ℕ} (η : TwoTimeMetric V) (g : Sp2R)
    (path : DiscretePhasePath V n)
    (hstart : SatisfiesSp2Constraints η path.start)
    (hfinish : SatisfiesSp2Constraints η path.finish) :
    discreteAction η (path.mapSp2 g) = discreteAction η path := by
  rw [discreteAction_sp2,
    sp2BoundaryPotential_eq_zero_of_constraints g hfinish,
    sp2BoundaryPotential_eq_zero_of_constraints g hstart]
  ring

/-- Two finite paths with the same initial and final vertices. -/
structure DiscreteInterference (V : Type u) (n₀ n₁ : ℕ) where
  arm₀ : DiscretePhasePath V n₀
  arm₁ : DiscretePhasePath V n₁
  sameStart : arm₀.start = arm₁.start
  sameFinish : arm₀.finish = arm₁.finish

namespace DiscreteInterference

variable {n₀ n₁ : ℕ}

/-- Relative action, oriented as arm one minus arm zero. -/
def relativePhase
    (η : TwoTimeMetric V) (interference : DiscreteInterference V n₀ n₁) : ℝ :=
  discreteAction η interference.arm₁ - discreteAction η interference.arm₀

/-- Exchange the two arms. -/
def swap (interference : DiscreteInterference V n₀ n₁) :
    DiscreteInterference V n₁ n₀ where
  arm₀ := interference.arm₁
  arm₁ := interference.arm₀
  sameStart := interference.sameStart.symm
  sameFinish := interference.sameFinish.symm

/-- Reverse both paths and exchange their common endpoints. -/
def reverse (interference : DiscreteInterference V n₀ n₁) :
    DiscreteInterference V n₀ n₁ where
  arm₀ := interference.arm₀.reverse
  arm₁ := interference.arm₁.reverse
  sameStart := by simpa using interference.sameFinish
  sameFinish := by simpa using interference.sameStart

/-- Apply one `Sp2R` transformation to both arms. -/
def mapSp2 (g : Sp2R) (interference : DiscreteInterference V n₀ n₁) :
    DiscreteInterference V n₀ n₁ where
  arm₀ := interference.arm₀.mapSp2 g
  arm₁ := interference.arm₁.mapSp2 g
  sameStart := congrArg (g • ·) interference.sameStart
  sameFinish := congrArg (g • ·) interference.sameFinish

omit [AddCommGroup V] [Module ℝ V] in
@[simp]
theorem swap_swap (interference : DiscreteInterference V n₀ n₁) :
    interference.swap.swap = interference := by
  cases interference
  rfl

omit [AddCommGroup V] [Module ℝ V] in
@[simp]
theorem reverse_reverse (interference : DiscreteInterference V n₀ n₁) :
    interference.reverse.reverse = interference := by
  cases interference
  simp [reverse]

@[simp]
theorem relativePhase_swap
    (η : TwoTimeMetric V) (interference : DiscreteInterference V n₀ n₁) :
    relativePhase η interference.swap = -relativePhase η interference := by
  simp [relativePhase, swap]

@[simp]
theorem relativePhase_reverse
    (η : TwoTimeMetric V) (interference : DiscreteInterference V n₀ n₁) :
    relativePhase η interference.reverse = -relativePhase η interference := by
  simp [relativePhase, reverse, discreteAction_reverse]
  ring

theorem relativePhase_sp2
    (η : TwoTimeMetric V) (g : Sp2R)
    (interference : DiscreteInterference V n₀ n₁) :
    relativePhase η (interference.mapSp2 g) =
      relativePhase η interference := by
  rw [relativePhase, relativePhase, mapSp2,
    discreteAction_sp2, discreteAction_sp2]
  rw [← interference.sameStart, ← interference.sameFinish]
  ring

/-- The exponentiated interference phase. -/
def quantumHolonomy
    (η : TwoTimeMetric V) (hbar : ℝ)
    (interference : DiscreteInterference V n₀ n₁) : ℂ :=
  Complex.exp
    (Complex.I * ((relativePhase η interference / hbar : ℝ) : ℂ))

@[simp]
theorem quantumHolonomy_swap
    (η : TwoTimeMetric V) (hbar : ℝ)
    (interference : DiscreteInterference V n₀ n₁) :
    quantumHolonomy η hbar interference.swap =
      star (quantumHolonomy η hbar interference) := by
  rw [quantumHolonomy, quantumHolonomy, relativePhase_swap]
  change Complex.exp (Complex.I * ((-relativePhase η interference / hbar : ℝ) : ℂ)) =
    conj
      (Complex.exp
        (Complex.I * ((relativePhase η interference / hbar : ℝ) : ℂ)))
  rw [← Complex.exp_conj]
  congr 1
  simp
  ring

@[simp]
theorem quantumHolonomy_reverse
    (η : TwoTimeMetric V) (hbar : ℝ)
    (interference : DiscreteInterference V n₀ n₁) :
    quantumHolonomy η hbar interference.reverse =
      star (quantumHolonomy η hbar interference) := by
  rw [quantumHolonomy, quantumHolonomy, relativePhase_reverse]
  change Complex.exp (Complex.I * ((-relativePhase η interference / hbar : ℝ) : ℂ)) =
    conj
      (Complex.exp
        (Complex.I * ((relativePhase η interference / hbar : ℝ) : ℂ)))
  rw [← Complex.exp_conj]
  congr 1
  simp
  ring

theorem quantumHolonomy_sp2
    (η : TwoTimeMetric V) (hbar : ℝ) (g : Sp2R)
    (interference : DiscreteInterference V n₀ n₁) :
    quantumHolonomy η hbar (interference.mapSp2 g) =
      quantumHolonomy η hbar interference := by
  simp [quantumHolonomy, relativePhase_sp2]

end DiscreteInterference

/-- Two ambient paths whose endpoints realize one oriented constrained gauge pair. -/
structure OrientedGaugeInterference
    (η : TwoTimeMetric V) (n₀ n₁ : ℕ) where
  pair : OrientedGaugePair η
  arm₀ : DiscretePhasePath V n₀
  arm₁ : DiscretePhasePath V n₁
  arm₀_start : arm₀.start = pair.source.1
  arm₁_start : arm₁.start = pair.source.1
  arm₀_finish : arm₀.finish = pair.target.1
  arm₁_finish : arm₁.finish = pair.target.1

namespace OrientedGaugeInterference

variable {η : TwoTimeMetric V} {n₀ n₁ : ℕ}

/-- Forget the constrained endpoint witnesses. -/
def toDiscreteInterference
    (interference : OrientedGaugeInterference η n₀ n₁) :
    DiscreteInterference V n₀ n₁ where
  arm₀ := interference.arm₀
  arm₁ := interference.arm₁
  sameStart := interference.arm₀_start.trans interference.arm₁_start.symm
  sameFinish := interference.arm₀_finish.trans interference.arm₁_finish.symm

/-- Relative phase of the two endpoint-compatible paths. -/
def relativePhase
    (interference : OrientedGaugeInterference η n₀ n₁) : ℝ :=
  interference.toDiscreteInterference.relativePhase η

/-- Reverse the endpoint order and both path orientations. -/
def reverse (interference : OrientedGaugeInterference η n₀ n₁) :
    OrientedGaugeInterference η n₀ n₁ where
  pair := interference.pair.reverse
  arm₀ := interference.arm₀.reverse
  arm₁ := interference.arm₁.reverse
  arm₀_start := by simpa using interference.arm₀_finish
  arm₁_start := by simpa using interference.arm₁_finish
  arm₀_finish := by simpa using interference.arm₀_start
  arm₁_finish := by simpa using interference.arm₁_start

/-- Exchange the two alternative paths while retaining the endpoint orientation. -/
def swap (interference : OrientedGaugeInterference η n₀ n₁) :
    OrientedGaugeInterference η n₁ n₀ where
  pair := interference.pair
  arm₀ := interference.arm₁
  arm₁ := interference.arm₀
  arm₀_start := interference.arm₁_start
  arm₁_start := interference.arm₀_start
  arm₀_finish := interference.arm₁_finish
  arm₁_finish := interference.arm₀_finish

@[simp]
theorem relativePhase_reverse
    (interference : OrientedGaugeInterference η n₀ n₁) :
    interference.reverse.relativePhase = -interference.relativePhase :=
  DiscreteInterference.relativePhase_reverse η
    interference.toDiscreteInterference

@[simp]
theorem relativePhase_swap
    (interference : OrientedGaugeInterference η n₀ n₁) :
    interference.swap.relativePhase = -interference.relativePhase :=
  DiscreteInterference.relativePhase_swap η
    interference.toDiscreteInterference

end OrientedGaugeInterference

/-- Every vertex on both arms belongs to one constrained classical gauge orbit. -/
def DiscreteInterference.IsPureGauge
    {n₀ n₁ : ℕ} (η : TwoTimeMetric V)
    (interference : DiscreteInterference V n₀ n₁) : Prop :=
  ∃ base : PhasePoint V,
    SatisfiesSp2Constraints η base ∧
      (∀ i, GaugeEquivalent base (interference.arm₀.vertex i)) ∧
      (∀ i, GaugeEquivalent base (interference.arm₁.vertex i))

private theorem edgeAction_eq_zero_of_common_constrained_orbit
    {η : TwoTimeMetric V} {base z w : PhasePoint V}
    (hbase : SatisfiesSp2Constraints η base)
    (hz : GaugeEquivalent base z)
    (hw : GaugeEquivalent base w) :
    edgeAction η z w = 0 := by
  have hzz := mutuallyNull_of_common_constrained_orbit hbase hz hz
  have hzw := mutuallyNull_of_common_constrained_orbit hbase hz hw
  have hwz := mutuallyNull_of_common_constrained_orbit hbase hw hz
  have hww := mutuallyNull_of_common_constrained_orbit hbase hw hw
  have hzw10 : η.form z.momentum w.position = 0 := by
    simpa [PhasePoint.momentum, PhasePoint.position] using hzw 1 0
  have hzz10 : η.form z.momentum z.position = 0 := by
    simpa [PhasePoint.momentum, PhasePoint.position] using hzz 1 0
  have hww10 : η.form w.momentum w.position = 0 := by
    simpa [PhasePoint.momentum, PhasePoint.position] using hww 1 0
  have hwz10 : η.form w.momentum z.position = 0 := by
    simpa [PhasePoint.momentum, PhasePoint.position] using hwz 1 0
  simp only [edgeAction, map_add, map_sub, LinearMap.add_apply]
  rw [hzw10, hzz10, hww10, hwz10]
  ring

theorem discreteAction_eq_zero_of_pureGaugePath
    {n : ℕ} {η : TwoTimeMetric V} {path : DiscretePhasePath V n}
    {base : PhasePoint V}
    (hbase : SatisfiesSp2Constraints η base)
    (hpath : ∀ i, GaugeEquivalent base (path.vertex i)) :
    discreteAction η path = 0 := by
  unfold discreteAction
  apply Finset.sum_eq_zero
  intro i _
  exact edgeAction_eq_zero_of_common_constrained_orbit
    hbase (hpath i.castSucc) (hpath i.succ)

theorem relativePhase_eq_zero_of_pureGauge
    {n₀ n₁ : ℕ} {η : TwoTimeMetric V}
    {interference : DiscreteInterference V n₀ n₁}
    (hpure : interference.IsPureGauge η) :
    interference.relativePhase η = 0 := by
  rcases hpure with ⟨base, hbase, harm₀, harm₁⟩
  rw [DiscreteInterference.relativePhase,
    discreteAction_eq_zero_of_pureGaugePath hbase harm₁,
    discreteAction_eq_zero_of_pureGaugePath hbase harm₀]
  ring

theorem quantumHolonomy_eq_one_of_pureGauge
    {n₀ n₁ : ℕ} {η : TwoTimeMetric V} (hbar : ℝ)
    {interference : DiscreteInterference V n₀ n₁}
    (hpure : interference.IsPureGauge η) :
    interference.quantumHolonomy η hbar = 1 := by
  rw [DiscreteInterference.quantumHolonomy,
    relativePhase_eq_zero_of_pureGauge hpure]
  simp

/--
A supplied unwrapped phase clock realized by a family of symplectic
interferometers.  Strict progress and winding remain explicit clock data.
-/
structure SymplecticHolonomyClockRealization
    (η : TwoTimeMetric V) (Tick : Type v) [Preorder Tick]
    (n₀ n₁ : ℕ) where
  interference : Tick → DiscreteInterference V n₀ n₁
  hbar : ℝ
  hbar_pos : 0 < hbar
  clock : InternalPhaseClock Tick
  unwrapped_eq : ∀ tick,
    clock.unwrappedTime tick =
      (interference tick).relativePhase η / hbar

namespace SymplecticHolonomyClockRealization

variable {η : TwoTimeMetric V} {Tick : Type v} [Preorder Tick]
variable {n₀ n₁ : ℕ}

theorem quantumHolonomy_eq_exp_unwrapped
    (realization :
      SymplecticHolonomyClockRealization η Tick n₀ n₁)
    (tick : Tick) :
    (realization.interference tick).quantumHolonomy η realization.hbar =
      Complex.exp
        (Complex.I * ((realization.clock.unwrappedTime tick : ℝ) : ℂ)) := by
  rw [DiscreteInterference.quantumHolonomy, realization.unwrapped_eq]

end SymplecticHolonomyClockRealization

end

end TwoTime
end LeanPlayground

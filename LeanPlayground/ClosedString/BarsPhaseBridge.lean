/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ClosedString.BarsBridge
import LeanPlayground.TwoTime.SymplecticHolonomy

/-!
# Doubled paths and the Bars symplectic phase

This file lifts the conditional DFT--Bars intertwiner from points to finite
paths and two-arm interferometers.  The phase is computed only after applying
the supplied embedding into Bars phase space.  Consequently its covariance is
a theorem about the supplied intertwiner, not an identification of the DFT
section constraint with Bars' pointwise null constraints.

An oriented-gauge interpretation requires additional data: every doubled
vertex must be admissible and the two embedded endpoints must be in the same
Bars gauge orbit.  The latter is retained as an explicit witness.
-/

namespace LeanPlayground
namespace ClosedString

noncomputable section

open scoped ComplexConjugate

universe u v w x

/-- A finite path in doubled space, with `n` edges and `n + 1` vertices. -/
structure DoubledPath (E : Type u) (n : ℕ) where
  vertex : Fin (n + 1) → E

namespace DoubledPath

variable {E : Type u} {n : ℕ}

/-- Initial doubled vertex. -/
def start (path : DoubledPath E n) : E :=
  path.vertex 0

/-- Final doubled vertex. -/
def finish (path : DoubledPath E n) : E :=
  path.vertex (Fin.last n)

/-- Reverse the order of all doubled vertices. -/
def reverse (path : DoubledPath E n) : DoubledPath E n where
  vertex i := path.vertex i.rev

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {etaDFT : DoubleField.DoubledMetric E}

/-- Apply one doubled isometry to every vertex. -/
def mapOdd (g : DoubleField.DoubledIsometry etaDFT)
    (path : DoubledPath E n) : DoubledPath E n where
  vertex i := g • path.vertex i

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp]
theorem reverse_vertex (path : DoubledPath E n) (i : Fin (n + 1)) :
    path.reverse.vertex i = path.vertex i.rev :=
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp]
theorem reverse_reverse (path : DoubledPath E n) :
    path.reverse.reverse = path := by
  cases path
  simp [reverse]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp]
theorem reverse_start (path : DoubledPath E n) :
    path.reverse.start = path.finish := by
  simp [start, finish, reverse]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp]
theorem reverse_finish (path : DoubledPath E n) :
    path.reverse.finish = path.start := by
  simp [start, finish, reverse]

@[simp]
theorem mapOdd_vertex (g : DoubleField.DoubledIsometry etaDFT)
    (path : DoubledPath E n) (i : Fin (n + 1)) :
    (path.mapOdd g).vertex i = g • path.vertex i :=
  rfl

@[simp]
theorem mapOdd_start (g : DoubleField.DoubledIsometry etaDFT)
    (path : DoubledPath E n) :
    (path.mapOdd g).start = g • path.start :=
  rfl

@[simp]
theorem mapOdd_finish (g : DoubleField.DoubledIsometry etaDFT)
    (path : DoubledPath E n) :
    (path.mapOdd g).finish = g • path.finish :=
  rfl

@[simp]
theorem mapOdd_reverse (g : DoubleField.DoubledIsometry etaDFT)
    (path : DoubledPath E n) :
    path.reverse.mapOdd g = (path.mapOdd g).reverse :=
  rfl

/-- Every vertex lies in the selected admissible subset. -/
def AllVerticesIn (path : DoubledPath E n) (admissible : Set E) : Prop :=
  ∀ i, path.vertex i ∈ admissible

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem allVerticesIn_reverse {admissible : Set E}
    {path : DoubledPath E n} (h : path.AllVerticesIn admissible) :
    path.reverse.AllVerticesIn admissible := by
  intro i
  exact h i.rev

end DoubledPath

/-- Two doubled paths with common initial and final vertices. -/
structure DoubledInterference (E : Type u) (n₀ n₁ : ℕ) where
  arm₀ : DoubledPath E n₀
  arm₁ : DoubledPath E n₁
  sameStart : arm₀.start = arm₁.start
  sameFinish : arm₀.finish = arm₁.finish

namespace DoubledInterference

variable {E : Type u} {n₀ n₁ : ℕ}

/-- Exchange the two doubled arms. -/
def swap (interference : DoubledInterference E n₀ n₁) :
    DoubledInterference E n₁ n₀ where
  arm₀ := interference.arm₁
  arm₁ := interference.arm₀
  sameStart := interference.sameStart.symm
  sameFinish := interference.sameFinish.symm

/-- Reverse both doubled arms. -/
def reverse (interference : DoubledInterference E n₀ n₁) :
    DoubledInterference E n₀ n₁ where
  arm₀ := interference.arm₀.reverse
  arm₁ := interference.arm₁.reverse
  sameStart := by
    simpa [DoubledPath.start, DoubledPath.finish, DoubledPath.reverse] using
      interference.sameFinish
  sameFinish := by
    simpa [DoubledPath.start, DoubledPath.finish, DoubledPath.reverse] using
      interference.sameStart

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {etaDFT : DoubleField.DoubledMetric E}

/-- Apply one doubled isometry to both arms. -/
def mapOdd (g : DoubleField.DoubledIsometry etaDFT)
    (interference : DoubledInterference E n₀ n₁) :
    DoubledInterference E n₀ n₁ where
  arm₀ := interference.arm₀.mapOdd g
  arm₁ := interference.arm₁.mapOdd g
  sameStart := congrArg (g • ·) interference.sameStart
  sameFinish := congrArg (g • ·) interference.sameFinish

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp]
theorem swap_swap (interference : DoubledInterference E n₀ n₁) :
    interference.swap.swap = interference := by
  cases interference
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp]
theorem reverse_reverse (interference : DoubledInterference E n₀ n₁) :
    interference.reverse.reverse = interference := by
  cases interference
  simp [reverse]

@[simp]
theorem mapOdd_reverse (g : DoubleField.DoubledIsometry etaDFT)
    (interference : DoubledInterference E n₀ n₁) :
    interference.reverse.mapOdd g = (interference.mapOdd g).reverse := by
  cases interference
  rfl

@[simp]
theorem mapOdd_swap (g : DoubleField.DoubledIsometry etaDFT)
    (interference : DoubledInterference E n₀ n₁) :
    interference.swap.mapOdd g = (interference.mapOdd g).swap := by
  cases interference
  rfl

end DoubledInterference

/-- A positive, proof-carrying Planck scale for the Bars phase. -/
structure PositiveHbar where
  value : ℝ
  positive : 0 < value

namespace PositiveHbar

instance : Coe PositiveHbar ℝ := ⟨PositiveHbar.value⟩

@[simp]
theorem ne_zero (hbar : PositiveHbar) : hbar.value ≠ 0 :=
  ne_of_gt hbar.positive

end PositiveHbar

namespace BarsDFTStatisticalIntertwiner

variable
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type v} [AddCommGroup V] [Module ℝ V]
    {etaDFT : DoubleField.DoubledMetric E}
    {etaBars : TwoTime.TwoTimeMetric V}
    {OutcomeDFT : Type w} {OutcomeBars : Type x}
    [Fintype OutcomeDFT] [Fintype OutcomeBars]
    (W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars)

/-- Apply the DFT--Bars embedding to every doubled vertex. -/
def embedPath {n : ℕ} (path : DoubledPath E n) :
    TwoTime.DiscretePhasePath V n where
  vertex i := W.embedding (path.vertex i)

@[simp]
theorem embedPath_vertex {n : ℕ} (path : DoubledPath E n)
    (i : Fin (n + 1)) :
    (W.embedPath path).vertex i = W.embedding (path.vertex i) :=
  rfl

@[simp]
theorem embedPath_start {n : ℕ} (path : DoubledPath E n) :
    (W.embedPath path).start = W.embedding path.start :=
  rfl

@[simp]
theorem embedPath_finish {n : ℕ} (path : DoubledPath E n) :
    (W.embedPath path).finish = W.embedding path.finish :=
  rfl

@[simp]
theorem embedPath_reverse {n : ℕ} (path : DoubledPath E n) :
    W.embedPath path.reverse = (W.embedPath path).reverse :=
  rfl

/-- Pointwise action intertwining along a doubled path. -/
theorem embedPath_mapOdd_vertex {n : ℕ} (path : DoubledPath E n)
    (i : Fin (n + 1)) :
    (W.embedPath (path.mapOdd W.odd)).vertex i =
      ((W.embedPath path).mapSp2 W.sp2).vertex i :=
  W.intertwines (path.vertex i)

/-- Path-level action intertwining. -/
theorem embedPath_mapOdd {n : ℕ} (path : DoubledPath E n) :
    W.embedPath (path.mapOdd W.odd) =
      (W.embedPath path).mapSp2 W.sp2 := by
  apply congrArg TwoTime.DiscretePhasePath.mk
  funext i
  exact W.intertwines (path.vertex i)

/-- Apply the embedding to both arms of a doubled interferometer. -/
def embedInterference {n₀ n₁ : ℕ}
    (interference : DoubledInterference E n₀ n₁) :
    TwoTime.DiscreteInterference V n₀ n₁ where
  arm₀ := W.embedPath interference.arm₀
  arm₁ := W.embedPath interference.arm₁
  sameStart := congrArg W.embedding interference.sameStart
  sameFinish := congrArg W.embedding interference.sameFinish

omit [AddCommGroup V] [Module ℝ V] in
private theorem discreteInterference_ext {n₀ n₁ : ℕ}
    (left right : TwoTime.DiscreteInterference V n₀ n₁)
    (harm₀ : left.arm₀ = right.arm₀)
    (harm₁ : left.arm₁ = right.arm₁) : left = right := by
  cases left with
  | mk left₀ left₁ leftStart leftFinish =>
      cases right with
      | mk right₀ right₁ rightStart rightFinish =>
          dsimp only at harm₀ harm₁
          subst right₀
          subst right₁
          rfl

@[simp]
theorem embedInterference_reverse {n₀ n₁ : ℕ}
    (interference : DoubledInterference E n₀ n₁) :
    W.embedInterference interference.reverse =
      (W.embedInterference interference).reverse := by
  cases interference
  rfl

@[simp]
theorem embedInterference_swap {n₀ n₁ : ℕ}
    (interference : DoubledInterference E n₀ n₁) :
    W.embedInterference interference.swap =
      (W.embedInterference interference).swap := by
  cases interference
  rfl

/-- Interference-level action intertwining. -/
theorem embedInterference_mapOdd {n₀ n₁ : ℕ}
    (interference : DoubledInterference E n₀ n₁) :
    W.embedInterference (interference.mapOdd W.odd) =
      (W.embedInterference interference).mapSp2 W.sp2 := by
  apply discreteInterference_ext
  · exact W.embedPath_mapOdd interference.arm₀
  · exact W.embedPath_mapOdd interference.arm₁

/-- Bars relative action induced by a doubled interferometer. -/
def barsRelativePhase {n₀ n₁ : ℕ}
    (interference : DoubledInterference E n₀ n₁) : ℝ :=
  (W.embedInterference interference).relativePhase etaBars

/-- Dimensionless Bars phase `theta = relative action / hbar`. -/
def barsTheta {n₀ n₁ : ℕ} (hbar : PositiveHbar)
    (interference : DoubledInterference E n₀ n₁) : ℝ :=
  W.barsRelativePhase interference / hbar.value

/-- Exponentiated Bars phase induced by the doubled interferometer. -/
def barsHolonomy {n₀ n₁ : ℕ} (hbar : PositiveHbar)
    (interference : DoubledInterference E n₀ n₁) : ℂ :=
  (W.embedInterference interference).quantumHolonomy etaBars hbar.value

theorem barsRelativePhase_mapOdd {n₀ n₁ : ℕ}
    (interference : DoubledInterference E n₀ n₁) :
    W.barsRelativePhase (interference.mapOdd W.odd) =
      W.barsRelativePhase interference := by
  rw [barsRelativePhase, W.embedInterference_mapOdd]
  exact TwoTime.DiscreteInterference.relativePhase_sp2
    etaBars W.sp2 (W.embedInterference interference)

@[simp]
theorem barsRelativePhase_reverse {n₀ n₁ : ℕ}
    (interference : DoubledInterference E n₀ n₁) :
    W.barsRelativePhase interference.reverse =
      -W.barsRelativePhase interference := by
  rw [barsRelativePhase, W.embedInterference_reverse]
  exact TwoTime.DiscreteInterference.relativePhase_reverse
    etaBars (W.embedInterference interference)

@[simp]
theorem barsRelativePhase_swap {n₀ n₁ : ℕ}
    (interference : DoubledInterference E n₀ n₁) :
    W.barsRelativePhase interference.swap =
      -W.barsRelativePhase interference := by
  rw [barsRelativePhase, W.embedInterference_swap]
  exact TwoTime.DiscreteInterference.relativePhase_swap
    etaBars (W.embedInterference interference)

/-- `O(D,D)` is even on the induced Bars phase. -/
theorem barsTheta_mapOdd {n₀ n₁ : ℕ} (hbar : PositiveHbar)
    (interference : DoubledInterference E n₀ n₁) :
    W.barsTheta hbar (interference.mapOdd W.odd) =
      W.barsTheta hbar interference := by
  simp [barsTheta, W.barsRelativePhase_mapOdd]

/-- Reversal is odd on the induced Bars phase. -/
@[simp]
theorem barsTheta_reverse {n₀ n₁ : ℕ} (hbar : PositiveHbar)
    (interference : DoubledInterference E n₀ n₁) :
    W.barsTheta hbar interference.reverse =
      -W.barsTheta hbar interference := by
  rw [barsTheta, W.barsRelativePhase_reverse, barsTheta]
  ring

/-- Arm exchange is odd on the induced Bars phase. -/
@[simp]
theorem barsTheta_swap {n₀ n₁ : ℕ} (hbar : PositiveHbar)
    (interference : DoubledInterference E n₀ n₁) :
    W.barsTheta hbar interference.swap =
      -W.barsTheta hbar interference := by
  rw [barsTheta, W.barsRelativePhase_swap, barsTheta]
  ring

/-- An `O(D,D)` transformation followed by reversal remains phase-odd. -/
theorem barsTheta_mapOdd_reverse {n₀ n₁ : ℕ}
    (hbar : PositiveHbar)
    (interference : DoubledInterference E n₀ n₁) :
    W.barsTheta hbar (interference.mapOdd W.odd).reverse =
      -W.barsTheta hbar interference := by
  rw [W.barsTheta_reverse, W.barsTheta_mapOdd]

/-- An `O(D,D)` transformation followed by arm exchange remains phase-odd. -/
theorem barsTheta_mapOdd_swap {n₀ n₁ : ℕ}
    (hbar : PositiveHbar)
    (interference : DoubledInterference E n₀ n₁) :
    W.barsTheta hbar (interference.mapOdd W.odd).swap =
      -W.barsTheta hbar interference := by
  rw [W.barsTheta_swap, W.barsTheta_mapOdd]

theorem barsHolonomy_eq_exp_theta {n₀ n₁ : ℕ}
    (hbar : PositiveHbar)
    (interference : DoubledInterference E n₀ n₁) :
    W.barsHolonomy hbar interference =
      Complex.exp (Complex.I * ((W.barsTheta hbar interference : ℝ) : ℂ)) :=
  rfl

/-- The induced holonomy is `O(D,D)` invariant. -/
theorem barsHolonomy_mapOdd {n₀ n₁ : ℕ} (hbar : PositiveHbar)
    (interference : DoubledInterference E n₀ n₁) :
    W.barsHolonomy hbar (interference.mapOdd W.odd) =
      W.barsHolonomy hbar interference := by
  rw [barsHolonomy, W.embedInterference_mapOdd]
  exact TwoTime.DiscreteInterference.quantumHolonomy_sp2
    etaBars hbar.value W.sp2 (W.embedInterference interference)

@[simp]
theorem barsHolonomy_reverse {n₀ n₁ : ℕ} (hbar : PositiveHbar)
    (interference : DoubledInterference E n₀ n₁) :
    W.barsHolonomy hbar interference.reverse =
      star (W.barsHolonomy hbar interference) := by
  rw [barsHolonomy, W.embedInterference_reverse]
  exact TwoTime.DiscreteInterference.quantumHolonomy_reverse
    etaBars hbar.value (W.embedInterference interference)

@[simp]
theorem barsHolonomy_swap {n₀ n₁ : ℕ} (hbar : PositiveHbar)
    (interference : DoubledInterference E n₀ n₁) :
    W.barsHolonomy hbar interference.swap =
      star (W.barsHolonomy hbar interference) := by
  rw [barsHolonomy, W.embedInterference_swap]
  exact TwoTime.DiscreteInterference.quantumHolonomy_swap
    etaBars hbar.value (W.embedInterference interference)

theorem barsHolonomy_mapOdd_reverse {n₀ n₁ : ℕ}
    (hbar : PositiveHbar)
    (interference : DoubledInterference E n₀ n₁) :
    W.barsHolonomy hbar (interference.mapOdd W.odd).reverse =
      star (W.barsHolonomy hbar interference) := by
  rw [W.barsHolonomy_reverse, W.barsHolonomy_mapOdd]

theorem barsHolonomy_mapOdd_swap {n₀ n₁ : ℕ}
    (hbar : PositiveHbar)
    (interference : DoubledInterference E n₀ n₁) :
    W.barsHolonomy hbar (interference.mapOdd W.odd).swap =
      star (W.barsHolonomy hbar interference) := by
  rw [W.barsHolonomy_swap, W.barsHolonomy_mapOdd]

end BarsDFTStatisticalIntertwiner

/--
A doubled interferometer whose every vertex is admissible and whose embedded
endpoints are explicitly certified to lie on one Bars gauge orbit.
-/
structure AdmissibleDoubledInterference
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type v} [AddCommGroup V] [Module ℝ V]
    {etaDFT : DoubleField.DoubledMetric E}
    {etaBars : TwoTime.TwoTimeMetric V}
    {OutcomeDFT : Type w} {OutcomeBars : Type x}
    [Fintype OutcomeDFT] [Fintype OutcomeBars]
    (W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars)
    (n₀ n₁ : ℕ) where
  interference : DoubledInterference E n₀ n₁
  arm₀_admissible : interference.arm₀.AllVerticesIn W.admissible
  arm₁_admissible : interference.arm₁.AllVerticesIn W.admissible
  endpointsGaugeEquivalent : TwoTime.GaugeEquivalent
    (W.embedding interference.arm₀.start)
    (W.embedding interference.arm₀.finish)

namespace AdmissibleDoubledInterference

variable
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type v} [AddCommGroup V] [Module ℝ V]
    {etaDFT : DoubleField.DoubledMetric E}
    {etaBars : TwoTime.TwoTimeMetric V}
    {OutcomeDFT : Type w} {OutcomeBars : Type x}
    [Fintype OutcomeDFT] [Fintype OutcomeBars]
    {W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars}
    {n₀ n₁ : ℕ}

/-- The constrained, oriented pair selected by the certified endpoints. -/
def orientedGaugePair
    (interference : AdmissibleDoubledInterference W n₀ n₁) :
    TwoTime.OrientedGaugePair etaBars where
  source :=
    ⟨W.embedding interference.interference.arm₀.start,
      W.mapsToBarsConstraint (interference.arm₀_admissible 0)⟩
  target :=
    ⟨W.embedding interference.interference.arm₀.finish,
      W.mapsToBarsConstraint
        (interference.arm₀_admissible (Fin.last n₀))⟩
  sameOrbit := interference.endpointsGaugeEquivalent

/-- Convert the certified doubled interferometer into a Bars oriented-gauge
interferometer. -/
def toOrientedGaugeInterference
    (interference : AdmissibleDoubledInterference W n₀ n₁) :
    TwoTime.OrientedGaugeInterference etaBars n₀ n₁ where
  pair := interference.orientedGaugePair
  arm₀ := W.embedPath interference.interference.arm₀
  arm₁ := W.embedPath interference.interference.arm₁
  arm₀_start := rfl
  arm₁_start :=
    congrArg W.embedding interference.interference.sameStart.symm
  arm₀_finish := rfl
  arm₁_finish :=
    congrArg W.embedding interference.interference.sameFinish.symm

/-- The oriented Bars phase agrees definitionally with the unoriented phase
used by `barsRelativePhase`. -/
theorem oriented_relativePhase_eq
    (interference : AdmissibleDoubledInterference W n₀ n₁) :
    interference.toOrientedGaugeInterference.relativePhase =
      W.barsRelativePhase interference.interference :=
  rfl

end AdmissibleDoubledInterference

end

end ClosedString
end LeanPlayground

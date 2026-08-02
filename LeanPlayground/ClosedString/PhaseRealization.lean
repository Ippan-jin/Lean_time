/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ClosedString.OrientedPhase
import LeanPlayground.ClosedString.BarsPhaseBridge
import LeanPlayground.TwoTime.TransitionSpectrumBridge

/-!
# Realizing the T-odd circle phase in the Bars path sector

The circle right-moving phase is odd under T-duality.  In contrast, the
existing DFT--Bars intertwiner realizes its selected doubled isometry by a
symplectic `Sp2R` action, and the Bars relative phase is invariant under that
action.  This file records the resulting conditional no-go theorem: an exact
identification through the symplectic action alone forces the common phase to
vanish.

Adding path reversal or exchanging the two interference arms supplies the
missing sign.  A separate, branch-explicit contract connects this combined
action to pseudo entropy.  No unconditional identification of these model
data is made.
-/

namespace LeanPlayground
namespace ClosedString

noncomputable section

open scoped ComplexConjugate

universe u v w x

variable
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type v} [AddCommGroup V] [Module ℝ V]
    {etaDFT : DoubleField.DoubledMetric E}
    {etaBars : TwoTime.TwoTimeMetric V}
    {OutcomeDFT : Type w} {OutcomeBars : Type x}
    [Fintype OutcomeDFT] [Fintype OutcomeBars]

/-- Reversal of an embedded doubled interferometer is a signed phase
involution. -/
def barsReversalSignedPhase
    (W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars)
    (hbar : PositiveHbar) (n₀ n₁ : ℕ) :
    SignedPhaseInvolution (DoubledInterference E n₀ n₁) where
  transform := DoubledInterference.reverse
  involutive := DoubledInterference.reverse_reverse
  phase := W.barsTheta hbar
  phase_odd := W.barsTheta_reverse hbar

/--
An attempted realization of circle T-duality by the symplectic part of the
DFT--Bars intertwiner alone.

The two phase readings are required to agree literally as unwrapped real
numbers.  The theorem below shows that this contract has only the zero-phase
sector.
-/
structure SymplecticOnlyPhaseRealization
    (scale : RightMovingPhaseScale)
    (W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars)
    (hbar : PositiveHbar) (n₀ n₁ : ℕ) where
  interference : CircleModeState → DoubledInterference E n₀ n₁
  interference_tDual : ∀ state,
    interference state.tDual = (interference state).mapOdd W.odd
  phase_agrees : ∀ state,
    rightMovingTheta scale state = W.barsTheta hbar (interference state)

namespace SymplecticOnlyPhaseRealization

variable {scale : RightMovingPhaseScale}
    {W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars}
    {hbar : PositiveHbar} {n₀ n₁ : ℕ}

/-- The symplectic-only Bars realization is T-even. -/
theorem barsTheta_tDual
    (R : SymplecticOnlyPhaseRealization scale W hbar n₀ n₁)
    (state : CircleModeState) :
    W.barsTheta hbar (R.interference state.tDual) =
      W.barsTheta hbar (R.interference state) := by
  rw [R.interference_tDual, W.barsTheta_mapOdd]

/--
Conditional no-go: identifying the T-odd circle phase with a phase carried
only by the symplectic intertwiner forces that phase to vanish.
-/
theorem rightMovingTheta_eq_zero
    (R : SymplecticOnlyPhaseRealization scale W hbar n₀ n₁)
    (state : CircleModeState) :
    rightMovingTheta scale state = 0 := by
  have hodd := rightMovingTheta_tDual scale state
  have heven :
      rightMovingTheta scale state.tDual =
        rightMovingTheta scale state := by
    rw [R.phase_agrees state.tDual, R.phase_agrees state]
    exact R.barsTheta_tDual state
  linarith

/-- The common Bars reading in a symplectic-only realization also vanishes. -/
theorem barsTheta_eq_zero
    (R : SymplecticOnlyPhaseRealization scale W hbar n₀ n₁)
    (state : CircleModeState) :
    W.barsTheta hbar (R.interference state) = 0 := by
  rw [← R.phase_agrees state]
  exact R.rightMovingTheta_eq_zero state

end SymplecticOnlyPhaseRealization

/--
A nontrivial-compatible realization in which circle T-duality is represented
by the selected doubled isometry followed by reversal of both Bars paths.
-/
structure ReversingPhaseRealization
    (scale : RightMovingPhaseScale)
    (W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars)
    (hbar : PositiveHbar) (n₀ n₁ : ℕ) where
  interference : CircleModeState → DoubledInterference E n₀ n₁
  interference_tDual : ∀ state,
    interference state.tDual = ((interference state).mapOdd W.odd).reverse
  phase_agrees : ∀ state,
    rightMovingTheta scale state = W.barsTheta hbar (interference state)

namespace ReversingPhaseRealization

variable {scale : RightMovingPhaseScale}
    {W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars}
    {hbar : PositiveHbar} {n₀ n₁ : ℕ}

/-- The combined doubled action and path reversal is T-odd on the Bars phase. -/
theorem barsTheta_tDual
    (R : ReversingPhaseRealization scale W hbar n₀ n₁)
    (state : CircleModeState) :
    W.barsTheta hbar (R.interference state.tDual) =
      -W.barsTheta hbar (R.interference state) := by
  rw [R.interference_tDual, W.barsTheta_mapOdd_reverse]

/-- The corresponding Bars holonomy is complex-conjugated. -/
theorem barsHolonomy_tDual
    (R : ReversingPhaseRealization scale W hbar n₀ n₁)
    (state : CircleModeState) :
    W.barsHolonomy hbar (R.interference state.tDual) =
      star (W.barsHolonomy hbar (R.interference state)) := by
  rw [R.interference_tDual, W.barsHolonomy_mapOdd_reverse]

/-- Both descriptions give the same T-odd covariance square. -/
theorem phase_covariance_agrees
    (R : ReversingPhaseRealization scale W hbar n₀ n₁)
    (state : CircleModeState) :
    rightMovingTheta scale state.tDual =
      W.barsTheta hbar (R.interference state.tDual) ∧
    rightMovingTheta scale state.tDual =
      -rightMovingTheta scale state :=
  ⟨R.phase_agrees state.tDual, rightMovingTheta_tDual scale state⟩

end ReversingPhaseRealization

/--
Alternative nontrivial-compatible realization using exchange of two equal
length interference arms instead of reversal of their parameter direction.
-/
structure SwappingPhaseRealization
    (scale : RightMovingPhaseScale)
    (W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars)
    (hbar : PositiveHbar) (n : ℕ) where
  interference : CircleModeState → DoubledInterference E n n
  interference_tDual : ∀ state,
    interference state.tDual = ((interference state).mapOdd W.odd).swap
  phase_agrees : ∀ state,
    rightMovingTheta scale state = W.barsTheta hbar (interference state)

namespace SwappingPhaseRealization

variable {scale : RightMovingPhaseScale}
    {W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars}
    {hbar : PositiveHbar} {n : ℕ}

/-- The selected doubled action followed by arm exchange is phase-odd. -/
theorem barsTheta_tDual
    (R : SwappingPhaseRealization scale W hbar n)
    (state : CircleModeState) :
    W.barsTheta hbar (R.interference state.tDual) =
      -W.barsTheta hbar (R.interference state) := by
  rw [R.interference_tDual, W.barsTheta_mapOdd_swap]

/-- Arm exchange also complex-conjugates the corresponding holonomy. -/
theorem barsHolonomy_tDual
    (R : SwappingPhaseRealization scale W hbar n)
    (state : CircleModeState) :
    W.barsHolonomy hbar (R.interference state.tDual) =
      star (W.barsHolonomy hbar (R.interference state)) := by
  rw [R.interference_tDual, W.barsHolonomy_mapOdd_swap]

end SwappingPhaseRealization

/--
Model-dependent identification of the circle phase with the imaginary part
of a branch-explicit Bars pseudo entropy.

The selected `Sp2R` invariance and the T-duality/reversal correspondence are
data, not consequences of the statistical DFT--Bars bridge.
-/
structure TDualPseudoEntropyPhaseRealization
    (scale : RightMovingPhaseScale)
    (W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars)
    (bridge : TwoTime.TransitionSpectrumBridge etaBars) where
  pair : CircleModeState → TwoTime.OrientedGaugePair etaBars
  pair_tDual : ∀ state, pair state.tDual = W.sp2 • (pair state).reverse
  branch : QuantumValidation.LogBranch
  branchCompatible : bridge.BranchCompatible branch
  sp2Invariant : bridge.Sp2Invariant W.sp2
  theta_eq_im : ∀ state,
    rightMovingTheta scale state =
      (bridge.pseudoEntropy branch (pair state)).im

namespace TDualPseudoEntropyPhaseRealization

variable {scale : RightMovingPhaseScale}
    {W : BarsDFTStatisticalIntertwiner
      etaDFT etaBars OutcomeDFT OutcomeBars}
    {bridge : TwoTime.TransitionSpectrumBridge etaBars}

/-- T-duality complex-conjugates pseudo entropy under the explicit contract. -/
theorem pseudoEntropy_tDual
    (R : TDualPseudoEntropyPhaseRealization scale W bridge)
    (state : CircleModeState) :
    bridge.pseudoEntropy R.branch (R.pair state.tDual) =
      star (bridge.pseudoEntropy R.branch (R.pair state)) := by
  rw [R.pair_tDual]
  exact bridge.pseudoEntropy_sp2_reverse R.branch W.sp2
    R.sp2Invariant R.branchCompatible (R.pair state)

/-- The pseudo-entropy real part is T-even. -/
theorem pseudoEntropy_re_tDual
    (R : TDualPseudoEntropyPhaseRealization scale W bridge)
    (state : CircleModeState) :
    (bridge.pseudoEntropy R.branch (R.pair state.tDual)).re =
      (bridge.pseudoEntropy R.branch (R.pair state)).re := by
  rw [R.pair_tDual]
  exact bridge.pseudoEntropy_re_sp2_reverse R.branch W.sp2
    R.sp2Invariant R.branchCompatible (R.pair state)

/-- The pseudo-entropy imaginary part is T-odd. -/
theorem pseudoEntropy_im_tDual
    (R : TDualPseudoEntropyPhaseRealization scale W bridge)
    (state : CircleModeState) :
    (bridge.pseudoEntropy R.branch (R.pair state.tDual)).im =
      -(bridge.pseudoEntropy R.branch (R.pair state)).im := by
  rw [R.pair_tDual]
  exact bridge.pseudoEntropy_im_sp2_reverse R.branch W.sp2
    R.sp2Invariant R.branchCompatible (R.pair state)

/-- The model's phase identification is compatible with both oddness laws. -/
theorem theta_im_covariance
    (R : TDualPseudoEntropyPhaseRealization scale W bridge)
    (state : CircleModeState) :
    rightMovingTheta scale state.tDual =
      -(bridge.pseudoEntropy R.branch (R.pair state)).im := by
  rw [rightMovingTheta_tDual, R.theta_eq_im]

/-- A T-fixed circle state has zero pseudo-entropy imaginary part. -/
theorem pseudoEntropy_im_eq_zero_of_tDual_fixed
    (R : TDualPseudoEntropyPhaseRealization scale W bridge)
    {state : CircleModeState} (hfixed : state.tDual = state) :
    (bridge.pseudoEntropy R.branch (R.pair state)).im = 0 := by
  rw [← R.theta_eq_im state]
  exact rightMovingTheta_eq_zero_of_tDual_fixed scale hfixed

end TDualPseudoEntropyPhaseRealization

end

end ClosedString
end LeanPlayground

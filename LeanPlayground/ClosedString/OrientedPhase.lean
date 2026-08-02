/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ClosedString.Circle
import LeanPlayground.ConeGauge.Entropy.OrientedPhaseCover

/-!
# Oriented right-moving phase on a compactification circle

The positive mass/generalized-metric sector forgets the sign of the
right-moving momentum.  This file keeps that sign as an oriented real phase.
Circle T-duality fixes the left mover and negates the right mover, so the
associated phase is odd and its unit-complex holonomy is conjugated.

No phase is identified modulo `2π` at the real-valued layer.  In particular,
the two oriented representatives `π` and `-π` remain distinct even though
their complex holonomies both equal `-1`.
-/

namespace LeanPlayground
namespace ClosedString

noncomputable section

/-- A circle background together with one momentum--winding mode. -/
structure CircleModeState where
  background : CircleBackground
  mode : ClosedStringMode

namespace CircleModeState

@[ext]
theorem ext {s t : CircleModeState}
    (hBackground : s.background = t.background)
    (hMode : s.mode = t.mode) : s = t := by
  cases s
  cases t
  simp_all

/-- Apply circle T-duality to both the background and its mode. -/
def tDual (s : CircleModeState) : CircleModeState where
  background := s.background.dual
  mode := s.mode.tDual

@[simp]
theorem tDual_background (s : CircleModeState) :
    s.tDual.background = s.background.dual :=
  rfl

@[simp]
theorem tDual_mode (s : CircleModeState) :
    s.tDual.mode = s.mode.tDual :=
  rfl

@[simp]
theorem tDual_tDual (s : CircleModeState) : s.tDual.tDual = s := by
  ext <;> simp [tDual]

/-- T-duality as an involutive equivalence of circle-mode states. -/
def tDualEquiv : CircleModeState ≃ CircleModeState where
  toFun := tDual
  invFun := tDual
  left_inv := tDual_tDual
  right_inv := tDual_tDual

@[simp]
theorem tDualEquiv_apply (s : CircleModeState) : tDualEquiv s = s.tDual :=
  rfl

end CircleModeState

/-- A positive length converting right-moving momentum to an oriented angle. -/
structure RightMovingPhaseScale where
  length : ℝ
  length_pos : 0 < length

namespace RightMovingPhaseScale

@[ext]
theorem ext {a b : RightMovingPhaseScale} (h : a.length = b.length) : a = b := by
  cases a
  cases b
  simp_all

/-- Unit conversion from right-moving momentum to phase. -/
def unit : RightMovingPhaseScale := ⟨1, zero_lt_one⟩

end RightMovingPhaseScale

/-- A generic involution equipped with a real phase that changes sign. -/
structure SignedPhaseInvolution (State : Type*) where
  transform : State → State
  involutive : Function.Involutive transform
  phase : State → ℝ
  phase_odd : ∀ state, phase (transform state) = -phase state

namespace SignedPhaseInvolution

variable {State : Type*}

/-- An involution-fixed state has zero signed phase. -/
theorem phase_eq_zero_of_fixed (I : SignedPhaseInvolution State)
    {state : State} (hfixed : I.transform state = state) :
    I.phase state = 0 := by
  have hodd := I.phase_odd state
  rw [hfixed] at hodd
  linarith

/-- Cosine forgets the orientation reversal. -/
theorem cos_phase_transform (I : SignedPhaseInvolution State) (state : State) :
    Real.cos (I.phase (I.transform state)) = Real.cos (I.phase state) := by
  rw [I.phase_odd, Real.cos_neg]

/-- Sine retains the orientation reversal. -/
theorem sin_phase_transform (I : SignedPhaseInvolution State) (state : State) :
    Real.sin (I.phase (I.transform state)) = -Real.sin (I.phase state) := by
  rw [I.phase_odd, Real.sin_neg]

/-- An oriented `π` phase is sent to the distinct real representative `-π`. -/
theorem phase_transform_eq_neg_pi_of_eq_pi
    (I : SignedPhaseInvolution State) {state : State}
    (hpi : I.phase state = Real.pi) :
    I.phase (I.transform state) = -Real.pi := by
  rw [I.phase_odd, hpi]

end SignedPhaseInvolution

/-- The unwrapped oriented phase of the right-moving circle mode. -/
def rightMovingTheta (scale : RightMovingPhaseScale)
    (state : CircleModeState) : ℝ :=
  scale.length * rightMomentum state.background state.mode

/-- Right-moving phase is odd under circle T-duality. -/
@[simp]
theorem rightMovingTheta_tDual (scale : RightMovingPhaseScale)
    (state : CircleModeState) :
    rightMovingTheta scale state.tDual = -rightMovingTheta scale state := by
  simp [rightMovingTheta]

/-- Applying T-duality twice restores the original oriented phase. -/
@[simp]
theorem rightMovingTheta_tDual_tDual (scale : RightMovingPhaseScale)
    (state : CircleModeState) :
    rightMovingTheta scale state.tDual.tDual =
      rightMovingTheta scale state := by
  rw [CircleModeState.tDual_tDual]

/-- Circle T-duality together with its right-moving phase is a signed involution. -/
def rightMovingSignedPhase (scale : RightMovingPhaseScale) :
    SignedPhaseInvolution CircleModeState where
  transform := CircleModeState.tDual
  involutive := CircleModeState.tDual_tDual
  phase := rightMovingTheta scale
  phase_odd := rightMovingTheta_tDual scale

/-- A T-duality fixed point has vanishing right-moving phase. -/
theorem rightMovingTheta_eq_zero_of_tDual_fixed
    (scale : RightMovingPhaseScale) {state : CircleModeState}
    (hfixed : state.tDual = state) :
    rightMovingTheta scale state = 0 :=
  (rightMovingSignedPhase scale).phase_eq_zero_of_fixed hfixed

/-- Cosine of the right-moving phase is T-duality even. -/
@[simp]
theorem cos_rightMovingTheta_tDual (scale : RightMovingPhaseScale)
    (state : CircleModeState) :
    Real.cos (rightMovingTheta scale state.tDual) =
      Real.cos (rightMovingTheta scale state) :=
  (rightMovingSignedPhase scale).cos_phase_transform state

/-- Sine of the right-moving phase is T-duality odd. -/
@[simp]
theorem sin_rightMovingTheta_tDual (scale : RightMovingPhaseScale)
    (state : CircleModeState) :
    Real.sin (rightMovingTheta scale state.tDual) =
      -Real.sin (rightMovingTheta scale state) :=
  (rightMovingSignedPhase scale).sin_phase_transform state

/-- A circle state at oriented phase `pi` is sent to the `-pi` representative. -/
theorem rightMovingTheta_tDual_eq_neg_pi_of_eq_pi
    (scale : RightMovingPhaseScale) {state : CircleModeState}
    (hpi : rightMovingTheta scale state = Real.pi) :
    rightMovingTheta scale state.tDual = -Real.pi :=
  (rightMovingSignedPhase scale).phase_transform_eq_neg_pi_of_eq_pi hpi

/-! ## Wrapped phase and its history-resolving cover -/

/-- The right-moving phase after quotienting by a full turn. -/
def rightMovingWrappedPhase (scale : RightMovingPhaseScale) :
    CircleModeState → ConeGauge.PhaseCircle :=
  fun state => ConeGauge.canonicalLift (rightMovingTheta scale state)

/-- Circle T-duality is an odd involution of the wrapped right-moving phase. -/
def rightMovingWrappedPhaseInvolution (scale : RightMovingPhaseScale) :
    ConeGauge.OddWrappedPhaseInvolution CircleModeState where
  transform := CircleModeState.tDual
  involutive := CircleModeState.tDual_tDual
  wrappedPhase := rightMovingWrappedPhase scale
  phase_odd := by
    intro state
    rw [rightMovingWrappedPhase, rightMovingWrappedPhase,
      rightMovingTheta_tDual]
    exact ConeGauge.OddWrappedPhaseInvolution.canonicalLift_neg_real _

/-- The unwrapped right-moving phase determines a canonical point of its
pullback cover. -/
def rightMovingPhaseCoverState (scale : RightMovingPhaseScale)
    (state : CircleModeState) :
    ConeGauge.PhaseCoverState (rightMovingWrappedPhase scale) where
  base := state
  unwrappedTime := rightMovingTheta scale state
  projects := rfl

@[simp]
theorem rightMovingPhaseCoverState_base (scale : RightMovingPhaseScale)
    (state : CircleModeState) :
    (rightMovingPhaseCoverState scale state).base = state :=
  rfl

@[simp]
theorem rightMovingPhaseCoverState_unwrappedTime
    (scale : RightMovingPhaseScale) (state : CircleModeState) :
    (rightMovingPhaseCoverState scale state).unwrappedTime =
      rightMovingTheta scale state :=
  rfl

/-- The lifted T-duality sends the canonical right-moving lift to the
canonical lift of the dual mode. -/
@[simp]
theorem rightMovingPhaseCoverState_tDual
    (scale : RightMovingPhaseScale) (state : CircleModeState) :
    (rightMovingWrappedPhaseInvolution scale).liftTransform
        (rightMovingPhaseCoverState scale state) =
      rightMovingPhaseCoverState scale state.tDual := by
  apply ConeGauge.PhaseCoverState.ext
  · rfl
  · exact (rightMovingTheta_tDual scale state).symm

/-- At the history-resolving level, T-duality conjugates the deck shift
`k` to `-k`. -/
theorem rightMovingPhaseCover_tDual_deckShift
    (scale : RightMovingPhaseScale) (state : CircleModeState) (k : ℤ) :
    (rightMovingWrappedPhaseInvolution scale).liftTransform
        (ConeGauge.PhaseCoverState.deckShift k
          (rightMovingPhaseCoverState scale state)) =
      ConeGauge.PhaseCoverState.deckShift (-k)
        (rightMovingPhaseCoverState scale state.tDual) := by
  rw [ConeGauge.OddWrappedPhaseInvolution.liftTransform_deckShift,
    rightMovingPhaseCoverState_tDual]
  rfl

/-- Unit-complex holonomy of a real oriented angle. -/
def phaseHolonomy (theta : ℝ) : ℂ :=
  Complex.exp (Complex.I * (theta : ℂ))

/-- Negating an oriented angle conjugates its holonomy. -/
theorem phaseHolonomy_neg (theta : ℝ) :
    phaseHolonomy (-theta) = star (phaseHolonomy theta) := by
  rw [phaseHolonomy, phaseHolonomy]
  rw [Complex.star_def]
  rw [← Complex.exp_conj]
  congr 1
  simp

/-- Every real-angle holonomy lies on the unit circle. -/
@[simp]
theorem phaseHolonomy_norm (theta : ℝ) :
    ‖phaseHolonomy theta‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal theta

/-- The positive oriented endpoint `π` has holonomy `-1`. -/
@[simp]
theorem phaseHolonomy_pi : phaseHolonomy Real.pi = -1 := by
  simpa [phaseHolonomy, mul_comm] using Complex.exp_pi_mul_I

/-- The negative oriented endpoint `-π` has the same holonomy `-1`. -/
@[simp]
theorem phaseHolonomy_neg_pi : phaseHolonomy (-Real.pi) = -1 := by
  rw [phaseHolonomy_neg, phaseHolonomy_pi]
  simp

/-- The two endpoint representatives remain distinct before wrapping. -/
theorem pi_ne_neg_pi : Real.pi ≠ -Real.pi := by
  intro h
  have hpi := Real.pi_pos
  linarith

/-- Wrapping forgets the distinction between the two endpoint orientations. -/
theorem phaseHolonomy_pi_eq_neg_pi :
    phaseHolonomy Real.pi = phaseHolonomy (-Real.pi) := by
  rw [phaseHolonomy_pi, phaseHolonomy_neg_pi]

/-- Unit-complex phase holonomy of a circle-mode state. -/
def rightMovingHolonomy (scale : RightMovingPhaseScale)
    (state : CircleModeState) : ℂ :=
  phaseHolonomy (rightMovingTheta scale state)

/-- T-duality complex-conjugates the right-moving phase holonomy. -/
@[simp]
theorem rightMovingHolonomy_tDual (scale : RightMovingPhaseScale)
    (state : CircleModeState) :
    rightMovingHolonomy scale state.tDual =
      star (rightMovingHolonomy scale state) := by
  rw [rightMovingHolonomy, rightMovingHolonomy, rightMovingTheta_tDual,
    phaseHolonomy_neg]

/-- Right-moving phase holonomy has unit norm. -/
@[simp]
theorem norm_rightMovingHolonomy (scale : RightMovingPhaseScale)
    (state : CircleModeState) :
    ‖rightMovingHolonomy scale state‖ = 1 := by
  exact phaseHolonomy_norm _

/-- A state whose unwrapped phase is `π` has holonomy `-1`. -/
theorem rightMovingHolonomy_eq_neg_one_of_theta_eq_pi
    (scale : RightMovingPhaseScale) (state : CircleModeState)
    (hpi : rightMovingTheta scale state = Real.pi) :
    rightMovingHolonomy scale state = -1 := by
  rw [rightMovingHolonomy, hpi, phaseHolonomy_pi]

/-- A state whose unwrapped phase is `-π` also has holonomy `-1`. -/
theorem rightMovingHolonomy_eq_neg_one_of_theta_eq_neg_pi
    (scale : RightMovingPhaseScale) (state : CircleModeState)
    (hpi : rightMovingTheta scale state = -Real.pi) :
    rightMovingHolonomy scale state = -1 := by
  rw [rightMovingHolonomy, hpi, phaseHolonomy_neg_pi]

end


end ClosedString
end LeanPlayground

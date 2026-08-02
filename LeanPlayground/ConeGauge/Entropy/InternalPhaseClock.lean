/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import LeanPlayground.ConeGauge.Entropy.Constructors

/-!
# Internal phase clocks

A periodic phase is not by itself a global clock.  `InternalPhaseClock`
therefore stores a normalized phase, an integer winding number, and a strictly
increasing unwrapped time.  A realization additionally identifies that
unwrapped value with pseudo entropy's internal-time reading along a trajectory.
-/

namespace LeanPlayground
namespace ConeGauge

noncomputable section

/-- One full phase turn. -/
def phaseFullTurn : ℝ :=
  2 * Real.pi

theorem phaseFullTurn_pos : 0 < phaseFullTurn := by
  exact Real.two_pi_pos

/-- A phase clock with explicit winding and a monotone unwrapped reading. -/
structure InternalPhaseClock (Tick : Type*) [Preorder Tick] where
  normalizedPhase : Tick → ℝ
  normalizedPhase_nonneg : ∀ tick, 0 ≤ normalizedPhase tick
  normalizedPhase_lt_fullTurn : ∀ tick, normalizedPhase tick < phaseFullTurn
  winding : Tick → ℤ
  unwrappedTime : Tick → ℝ
  unwrap : ∀ tick,
    unwrappedTime tick =
      normalizedPhase tick + phaseFullTurn * (winding tick : ℝ)
  progresses : StrictMono unwrappedTime

namespace InternalPhaseClock

/-- The elementary clock that advances by one full turn at every natural tick. -/
def naturalWinding : InternalPhaseClock ℕ where
  normalizedPhase := fun _ ↦ 0
  normalizedPhase_nonneg := fun _ ↦ le_rfl
  normalizedPhase_lt_fullTurn := fun _ ↦ phaseFullTurn_pos
  winding := fun tick ↦ tick
  unwrappedTime := fun tick ↦ phaseFullTurn * (tick : ℝ)
  unwrap := by
    intro tick
    simp
  progresses := by
    exact (Nat.strictMono_cast : StrictMono (fun n : ℕ ↦ (n : ℝ))).const_mul
      phaseFullTurn_pos

@[simp]
theorem naturalWinding_phase (tick : ℕ) :
    naturalWinding.normalizedPhase tick = 0 :=
  rfl

@[simp]
theorem naturalWinding_unwrappedTime (tick : ℕ) :
    naturalWinding.unwrappedTime tick = phaseFullTurn * (tick : ℝ) :=
  rfl

end InternalPhaseClock

/--
A realization of a phase clock by transition states.  The equality is an
explicit model witness; it is not derived from phase data alone.
-/
structure PseudoEntropyClockRealization (Tick : Type*) [Preorder Tick] where
  clock : InternalPhaseClock Tick
  trajectory : Tick → TransitionState
  reading_eq_unwrappedTime : ∀ tick,
    InternalTimeReading (trajectory tick) = clock.unwrappedTime tick

namespace PseudoEntropyClockRealization

theorem reading_strictMono {Tick : Type*} [Preorder Tick]
    (R : PseudoEntropyClockRealization Tick) :
    StrictMono (fun tick ↦ InternalTimeReading (R.trajectory tick)) := by
  intro a b hab
  change InternalTimeReading (R.trajectory a) < InternalTimeReading (R.trajectory b)
  rw [R.reading_eq_unwrappedTime a, R.reading_eq_unwrappedTime b]
  exact R.clock.progresses hab

/-- A concrete realization of the natural winding clock. -/
def naturalWinding : PseudoEntropyClockRealization ℕ where
  clock := InternalPhaseClock.naturalWinding
  trajectory := fun tick ↦
    TransitionState.ofParts False 0 (phaseFullTurn * (tick : ℝ))
  reading_eq_unwrappedTime := by
    intro tick
    rfl

theorem naturalWinding_starts_at_origin :
    AtInternalTimeOrigin (naturalWinding.trajectory 0) :=
  by
    simp [AtInternalTimeOrigin, naturalWinding, InternalPhaseClock.naturalWinding]

theorem naturalWinding_reading_progresses :
    StrictMono (fun tick ↦ InternalTimeReading (naturalWinding.trajectory tick)) :=
  naturalWinding.reading_strictMono

end PseudoEntropyClockRealization

end

end ConeGauge
end LeanPlayground

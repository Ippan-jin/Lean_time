/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.QuantumValidation.SpectralPseudoEntropy
import LeanPlayground.ConeGauge.Entropy.LocalPhaseAtlas
import LeanPlayground.ConeGauge.Entropy.OrientedPhaseCover

/-!
# Winding-resolved pseudo entropy

This file relates integer changes of a local logarithm branch to the winding
needed to lift a circle-valued phase to a real-valued clock.  The atlas-facing
API is proof-carrying: logarithm-domain membership and the pointwise branch
transition law are supplied explicitly rather than inferred from a wrapped
phase alone.
-/

namespace LeanPlayground
namespace QuantumValidation

noncomputable section

open ConeGauge
open scoped ComplexConjugate

universe u v w

/-- Both spectral values stay in the domain after an integral shift of a
logarithm branch. -/
theorem ReducedSpectrum2.inDomain_shift_iff
    (branch : LogBranch) (k : ℤ) (spectrum : ReducedSpectrum2) :
    spectrum.InDomain (branch.shift k) ↔ spectrum.InDomain branch :=
  Iff.rfl

/-- If two local logarithm branches differ pointwise by `-2πi k` on a
trace-one spectrum, their pseudo entropies differ by `+2πi k`. -/
theorem spectralPseudoEntropy_branchTransition
    (branchI branchJ : LogBranch) (transition : ℤ)
    (spectrum : ReducedSpectrum2)
    (hfirst : branchJ.value spectrum.first =
      branchI.value spectrum.first -
        (transition : ℂ) * LogBranch.twoPiI)
    (hsecond : branchJ.value spectrum.second =
      branchI.value spectrum.second -
        (transition : ℂ) * LogBranch.twoPiI) :
    spectralPseudoEntropy branchJ spectrum =
      spectralPseudoEntropy branchI spectrum +
        (transition : ℂ) * LogBranch.twoPiI := by
  simp only [spectralPseudoEntropy]
  rw [hfirst, hsecond]
  calc
    -(spectrum.first *
          (branchI.value spectrum.first -
            (transition : ℂ) * LogBranch.twoPiI) +
        spectrum.second *
          (branchI.value spectrum.second -
            (transition : ℂ) * LogBranch.twoPiI)) =
        -(spectrum.first * branchI.value spectrum.first +
            spectrum.second * branchI.value spectrum.second) +
          (spectrum.first + spectrum.second) *
            ((transition : ℂ) * LogBranch.twoPiI) := by ring
    _ = -(spectrum.first * branchI.value spectrum.first +
            spectrum.second * branchI.value spectrum.second) +
          (transition : ℂ) * LogBranch.twoPiI := by
      rw [spectrum.trace_one]
      ring

/-- The patch transition of the local branch is exactly cancelled by changing
the sheet number from `w` to `w-k`. -/
theorem spectralPseudoEntropy_branchTransition_shift
    (branchI branchJ : LogBranch) (transition winding : ℤ)
    (spectrum : ReducedSpectrum2)
    (hfirst : branchJ.value spectrum.first =
      branchI.value spectrum.first -
        (transition : ℂ) * LogBranch.twoPiI)
    (hsecond : branchJ.value spectrum.second =
      branchI.value spectrum.second -
        (transition : ℂ) * LogBranch.twoPiI) :
    spectralPseudoEntropy (branchJ.shift (-(winding - transition))) spectrum =
      spectralPseudoEntropy (branchI.shift (-winding)) spectrum := by
  rw [spectralPseudoEntropy_shift, spectralPseudoEntropy_shift,
    spectralPseudoEntropy_branchTransition branchI branchJ transition spectrum
      hfirst hsecond]
  push_cast
  ring

/--
A spectral pseudo-entropy realization of a local real phase atlas.

The branch transition fields are required only on chart overlaps and only at
the two recorded spectral values.  This avoids claiming equality of two
logarithm branches outside their certified local domains.
-/
structure PseudoEntropyPhaseAtlasRealization
    {State : Type u} {Patch : Type v}
    (atlas : LocalPhaseAtlas State Patch) where
  /-- Trace-one reduced spectrum attached to the underlying state. -/
  spectrum : State → ReducedSpectrum2
  /-- Local logarithm branch selected by each phase chart. -/
  branch : Patch → LogBranch
  /-- The chart spectrum lies in the selected logarithm domain. -/
  inDomain : ∀ patch state (_hstate : state ∈ atlas.domain patch),
    (spectrum state).InDomain (branch patch)
  /-- The local phase lift is the imaginary part of local pseudo entropy. -/
  localLift_eq_entropy_im :
    ∀ patch state (hstate : state ∈ atlas.domain patch),
      atlas.localLift patch ⟨state, hstate⟩ =
        (spectralPseudoEntropy (branch patch) (spectrum state)).im
  /-- First spectral logarithm changes by the negative Cech transition. -/
  branch_change_first :
    ∀ i j state (_hi : state ∈ atlas.domain i)
      (_hj : state ∈ atlas.domain j),
      (branch j).value (spectrum state).first =
        (branch i).value (spectrum state).first -
          (atlas.transition i j state : ℂ) * LogBranch.twoPiI
  /-- Second spectral logarithm obeys the same overlap transition. -/
  branch_change_second :
    ∀ i j state (_hi : state ∈ atlas.domain i)
      (_hj : state ∈ atlas.domain j),
      (branch j).value (spectrum state).second =
        (branch i).value (spectrum state).second -
          (atlas.transition i j state : ℂ) * LogBranch.twoPiI

namespace PseudoEntropyPhaseAtlasRealization

variable {State : Type u} {Patch : Type v}
variable {atlas : LocalPhaseAtlas State Patch}

/-- The sheet-corrected logarithm branch of one lifted atlas state. -/
def selectedBranch
    (R : PseudoEntropyPhaseAtlasRealization atlas)
    (state : AtlasLiftedState atlas) : LogBranch :=
  (R.branch state.patch).shift (-state.winding)

/-- Pseudo entropy evaluated on the sheet-corrected local branch. -/
def pseudoEntropy
    (R : PseudoEntropyPhaseAtlasRealization atlas)
    (state : AtlasLiftedState atlas) : ℂ :=
  spectralPseudoEntropy (R.selectedBranch state) (R.spectrum state.base)

/-- The selected spectrum remains inside the sheet-shifted logarithm domain. -/
theorem selectedBranch_inDomain
    (R : PseudoEntropyPhaseAtlasRealization atlas)
    (state : AtlasLiftedState atlas) :
    (R.spectrum state.base).InDomain (R.selectedBranch state) := by
  exact (ReducedSpectrum2.inDomain_shift_iff
    (R.branch state.patch) (-state.winding) (R.spectrum state.base)).2
      (R.inDomain state.patch state.base state.mem_domain)

/-- The imaginary part of sheet-corrected pseudo entropy is the atlas's
unwrapped real time. -/
theorem pseudoEntropy_im_eq_unwrappedTime
    (R : PseudoEntropyPhaseAtlasRealization atlas)
    (state : AtlasLiftedState atlas) :
    (R.pseudoEntropy state).im = state.unwrappedTime := by
  rw [pseudoEntropy, selectedBranch, spectralPseudoEntropy_shift_im]
  rw [← R.localLift_eq_entropy_im state.patch state.base state.mem_domain]
  simp only [AtlasLiftedState.unwrappedTime, phaseFullTurn]
  push_cast
  ring

/-- Changing atlas patch changes both local branch and winding but leaves the
global pseudo entropy exactly unchanged. -/
@[simp]
theorem pseudoEntropy_changePatch
    (R : PseudoEntropyPhaseAtlasRealization atlas)
    (state : AtlasLiftedState atlas) (patch : Patch)
    (hpatch : state.base ∈ atlas.domain patch) :
    R.pseudoEntropy (state.changePatch patch hpatch) =
      R.pseudoEntropy state := by
  simpa [pseudoEntropy, selectedBranch] using
    spectralPseudoEntropy_branchTransition_shift
      (R.branch state.patch) (R.branch patch)
      (atlas.transition state.patch patch state.base) state.winding
      (R.spectrum state.base)
      (R.branch_change_first state.patch patch state.base
        state.mem_domain hpatch)
      (R.branch_change_second state.patch patch state.base
        state.mem_domain hpatch)

/-- Export one atlas-lifted evaluation to the conservative scalar transition
state API. -/
def transitionState
    (R : PseudoEntropyPhaseAtlasRealization atlas)
    (nonHermitian : Prop) (state : AtlasLiftedState atlas) :
    TransitionState where
  nonHermitian := nonHermitian
  pseudoEntropy := R.pseudoEntropy state

@[simp]
theorem transitionState_pseudoEntropy
    (R : PseudoEntropyPhaseAtlasRealization atlas)
    (nonHermitian : Prop) (state : AtlasLiftedState atlas) :
    (R.transitionState nonHermitian state).pseudoEntropy =
      R.pseudoEntropy state :=
  rfl

/-- The scalar transition reading is the atlas's global unwrapped time. -/
@[simp]
theorem transitionState_reading
    (R : PseudoEntropyPhaseAtlasRealization atlas)
    (nonHermitian : Prop) (state : AtlasLiftedState atlas) :
    InternalTimeReading (R.transitionState nonHermitian state) =
      state.unwrappedTime :=
  R.pseudoEntropy_im_eq_unwrappedTime state

/-- A lifted-state trajectory explicitly identified with a progressing phase
clock.  Monotonicity is clock data, not a consequence of local branches. -/
structure Trajectory
    (R : PseudoEntropyPhaseAtlasRealization atlas)
    (Tick : Type w) [Preorder Tick] where
  clock : InternalPhaseClock Tick
  liftedState : Tick → AtlasLiftedState atlas
  nonHermitian : Tick → Prop
  unwrappedTime_eq : ∀ tick,
    (liftedState tick).unwrappedTime = clock.unwrappedTime tick

namespace Trajectory

variable {Tick : Type w} [Preorder Tick]

/-- Forget atlas and spectral provenance while retaining the certified global
pseudo-entropy clock realization. -/
def toPseudoEntropyClockRealization
    {R : PseudoEntropyPhaseAtlasRealization atlas}
    (trajectory : R.Trajectory Tick) :
    PseudoEntropyClockRealization Tick where
  clock := trajectory.clock
  trajectory := fun tick ↦
    R.transitionState (trajectory.nonHermitian tick)
      (trajectory.liftedState tick)
  reading_eq_unwrappedTime := by
    intro tick
    rw [R.transitionState_reading]
    exact trajectory.unwrappedTime_eq tick

/-- Readings exported from an atlas trajectory are strictly increasing. -/
theorem reading_strictMono
    {R : PseudoEntropyPhaseAtlasRealization atlas}
    (trajectory : R.Trajectory Tick) :
    StrictMono (fun tick ↦
      InternalTimeReading
        (R.transitionState (trajectory.nonHermitian tick)
          (trajectory.liftedState tick))) :=
  trajectory.toPseudoEntropyClockRealization.reading_strictMono

end Trajectory

end PseudoEntropyPhaseAtlasRealization

/-- A branch-explicit reversal contract.  Equality of the selected branches
under reversal is required explicitly; it is not inferred from winding data. -/
structure BranchExplicitReversal (State : Type*) where
  reverse : State → State
  reverse_reverse : Function.Involutive reverse
  spectrum : State → ReducedSpectrum2
  branch : State → LogBranch
  spectrum_reverse : ∀ state,
    (spectrum (reverse state)).ConjugateUpToSwap (spectrum state)
  branch_reverse : ∀ state, branch (reverse state) = branch state
  branchCompatible : ∀ state,
    (branch state).ConjugationCompatible (spectrum state).first ∧
      (branch state).ConjugationCompatible (spectrum state).second

namespace BranchExplicitReversal

variable {State : Type*}

/-- Pseudo entropy evaluated using the branch selected at a state. -/
def pseudoEntropy (R : BranchExplicitReversal State) (state : State) : ℂ :=
  spectralPseudoEntropy (R.branch state) (R.spectrum state)

/-- Under the explicit spectrum and branch reversal contract, pseudo entropy
is complex conjugated. -/
theorem pseudoEntropy_reverse
    (R : BranchExplicitReversal State) (state : State) :
    R.pseudoEntropy (R.reverse state) = star (R.pseudoEntropy state) := by
  rw [pseudoEntropy, pseudoEntropy, R.branch_reverse]
  exact spectralPseudoEntropy_conj_up_to_swap
    (R.branch state) (R.spectrum (R.reverse state)) (R.spectrum state)
    (R.spectrum_reverse state) (R.branchCompatible state).1
    (R.branchCompatible state).2

/-- The real part is even under the explicitly certified reversal. -/
@[simp]
theorem pseudoEntropy_reverse_re
    (R : BranchExplicitReversal State) (state : State) :
    (R.pseudoEntropy (R.reverse state)).re = (R.pseudoEntropy state).re := by
  have h := congrArg Complex.re (R.pseudoEntropy_reverse state)
  simpa using h

/-- The imaginary part is odd under the explicitly certified reversal. -/
@[simp]
theorem pseudoEntropy_reverse_im
    (R : BranchExplicitReversal State) (state : State) :
    (R.pseudoEntropy (R.reverse state)).im = -(R.pseudoEntropy state).im := by
  have h := congrArg Complex.im (R.pseudoEntropy_reverse state)
  simpa using h

end BranchExplicitReversal

namespace PseudoEntropyPhaseAtlasRealization

variable {State : Type u} {Patch : Type v}
variable {atlas : LocalPhaseAtlas State Patch}

/--
An explicit orientation-reversal contract for one atlas realization.

In particular, equality of the sheet-corrected branches is a field.  The
atlas transition laws alone do not manufacture a reversal or prove branch
compatibility with complex conjugation.
-/
structure ReversalContract
    (R : PseudoEntropyPhaseAtlasRealization atlas) where
  reverse : AtlasLiftedState atlas → AtlasLiftedState atlas
  reverse_reverse : Function.Involutive reverse
  spectrum_reverse : ∀ state,
    (R.spectrum (reverse state).base).ConjugateUpToSwap
      (R.spectrum state.base)
  selectedBranch_reverse : ∀ state,
    R.selectedBranch (reverse state) = R.selectedBranch state
  branchCompatible : ∀ state,
    (R.selectedBranch state).ConjugationCompatible
        (R.spectrum state.base).first ∧
      (R.selectedBranch state).ConjugationCompatible
        (R.spectrum state.base).second

namespace ReversalContract

/-- Regard an atlas reversal contract as the generic branch-explicit one. -/
def toBranchExplicitReversal
    {R : PseudoEntropyPhaseAtlasRealization atlas}
    (contract : R.ReversalContract) :
    BranchExplicitReversal (AtlasLiftedState atlas) where
  reverse := contract.reverse
  reverse_reverse := contract.reverse_reverse
  spectrum := fun state ↦ R.spectrum state.base
  branch := R.selectedBranch
  spectrum_reverse := contract.spectrum_reverse
  branch_reverse := contract.selectedBranch_reverse
  branchCompatible := contract.branchCompatible

/-- A certified atlas orientation reversal conjugates global pseudo entropy. -/
theorem pseudoEntropy_reverse
    {R : PseudoEntropyPhaseAtlasRealization atlas}
    (contract : R.ReversalContract) (state : AtlasLiftedState atlas) :
    R.pseudoEntropy (contract.reverse state) =
      star (R.pseudoEntropy state) :=
  contract.toBranchExplicitReversal.pseudoEntropy_reverse state

/-- The real part of global pseudo entropy is reversal-even. -/
@[simp]
theorem pseudoEntropy_reverse_re
    {R : PseudoEntropyPhaseAtlasRealization atlas}
    (contract : R.ReversalContract) (state : AtlasLiftedState atlas) :
    (R.pseudoEntropy (contract.reverse state)).re =
      (R.pseudoEntropy state).re := by
  have h := congrArg Complex.re (contract.pseudoEntropy_reverse state)
  simpa using h

/-- The imaginary part, and hence certified unwrapped time, is reversal-odd. -/
@[simp]
theorem pseudoEntropy_reverse_im
    {R : PseudoEntropyPhaseAtlasRealization atlas}
    (contract : R.ReversalContract) (state : AtlasLiftedState atlas) :
    (R.pseudoEntropy (contract.reverse state)).im =
      -(R.pseudoEntropy state).im := by
  have h := congrArg Complex.im (contract.pseudoEntropy_reverse state)
  simpa using h

/-- The atlas unwrapped-time coordinate is odd under a certified reversal. -/
@[simp]
theorem unwrappedTime_reverse
    {R : PseudoEntropyPhaseAtlasRealization atlas}
    (contract : R.ReversalContract) (state : AtlasLiftedState atlas) :
    (contract.reverse state).unwrappedTime = -state.unwrappedTime := by
  rw [← R.pseudoEntropy_im_eq_unwrappedTime,
    ← R.pseudoEntropy_im_eq_unwrappedTime]
  exact contract.pseudoEntropy_reverse_im state

end ReversalContract

/--
Model-dependent compatibility between an atlas reversal and reversal of
explicitly lifted loops.

Neither `orientation` nor `loop` is constructed from atlas transitions.  The
wrapped-phase identification, action on base states, and commuting reversal
square are all supplied as data.
-/
structure ReversalLoopContract
    [TopologicalSpace State]
    (R : PseudoEntropyPhaseAtlasRealization atlas)
    (reversal : R.ReversalContract) where
  /-- Odd orientation carried by the underlying topological state space. -/
  orientation : OddWrappedPhaseInvolution State
  /-- The orientation and atlas refer to the same wrapped phase observable. -/
  wrappedPhase_eq : orientation.wrappedPhase = atlas.wrappedPhase
  /-- Reversal of an atlas state covers the selected odd base involution. -/
  reverse_base : ∀ state,
    (reversal.reverse state).base = orientation.transform state.base
  /-- An explicitly lifted oriented loop assigned to every atlas state. -/
  loop : AtlasLiftedState atlas → OrientedLiftedLoop orientation
  /-- The model's loop assignment commutes with the two explicit reversals. -/
  loop_reverse : ∀ state,
    loop (reversal.reverse state) = (loop state).reverse

namespace ReversalLoopContract

variable [TopologicalSpace State]

/--
One certified reversal simultaneously conjugates pseudo entropy, fixes its
real part, negates its imaginary part and atlas time, and reverses both loop
winding and the loop's real unwrapped increment.
-/
theorem covariance_bundle
    {R : PseudoEntropyPhaseAtlasRealization atlas}
    {reversal : R.ReversalContract}
    (contract : ReversalLoopContract R reversal)
    (state : AtlasLiftedState atlas) :
    R.pseudoEntropy (reversal.reverse state) =
        star (R.pseudoEntropy state) ∧
      (R.pseudoEntropy (reversal.reverse state)).re =
        (R.pseudoEntropy state).re ∧
      (R.pseudoEntropy (reversal.reverse state)).im =
        -(R.pseudoEntropy state).im ∧
      (reversal.reverse state).unwrappedTime = -state.unwrappedTime ∧
      (contract.loop (reversal.reverse state)).winding =
        -(contract.loop state).winding ∧
      (contract.loop (reversal.reverse state)).unwrappedIncrement =
        -(contract.loop state).unwrappedIncrement := by
  refine ⟨reversal.pseudoEntropy_reverse state,
    reversal.pseudoEntropy_reverse_re state,
    reversal.pseudoEntropy_reverse_im state,
    reversal.unwrappedTime_reverse state, ?_, ?_⟩
  · rw [contract.loop_reverse state]
    exact OrientedLiftedLoop.reverse_winding (contract.loop state)
  · rw [contract.loop_reverse state]
    exact OrientedLiftedLoop.reverse_unwrappedIncrement (contract.loop state)

end ReversalLoopContract

end PseudoEntropyPhaseAtlasRealization

end

end QuantumValidation
end LeanPlayground

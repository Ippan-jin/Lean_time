/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Entropy.PhaseCover

/-!
# Local phase atlases

A circle-valued phase need not admit one preferred real lift.  This file
packages local real lifts on an explicit cover and their integral transition
functions.  The sign convention is

`theta_j = theta_i + phaseFullTurn * k_ij`.

Consequently an atlas state with winding `w` changes patch by
`w' = w - k_ij`; its unwrapped real time is unchanged.  Integer changes of
local trivialization act by the same compensated rule and change transition
functions by the usual Cech coboundary.
-/

namespace LeanPlayground
namespace ConeGauge

noncomputable section

universe u v

variable {State : Type u} {Patch : Type v}

/-- A local trivialization atlas for a circle-valued phase. -/
structure LocalPhaseAtlas (State : Type u) (Patch : Type v) where
  /-- Domain of each local phase chart. -/
  domain : Patch → Set State
  /-- The chart domains cover the whole state space. -/
  covers : ∀ state, ∃ patch, state ∈ domain patch
  /-- The underlying wrapped phase. -/
  wrappedPhase : State → PhaseCircle
  /-- A real lift on each chart domain. -/
  localLift : (patch : Patch) → {state : State // state ∈ domain patch} → ℝ
  /-- Every local real lift projects to the underlying wrapped phase. -/
  localLift_projects : ∀ patch state,
    canonicalLift (localLift patch state) = wrappedPhase state.1
  /-- Integral transition function on a pair of charts. -/
  transition : Patch → Patch → State → ℤ
  /-- On an overlap, the second lift differs by the recorded integral turn. -/
  lift_change : ∀ i j state
      (hi : state ∈ domain i) (hj : state ∈ domain j),
    localLift j ⟨state, hj⟩ =
      localLift i ⟨state, hi⟩ +
        phaseFullTurn * (transition i j state : ℝ)

namespace LocalPhaseAtlas

variable (A : LocalPhaseAtlas State Patch)

/-- The subtype forming the domain of one atlas chart. -/
abbrev PatchDomain (patch : Patch) := {state : State // state ∈ A.domain patch}

/-- Equality of integral sheets can be checked after multiplication by one
nonzero full turn. -/
private theorem int_eq_of_fullTurn_mul_eq {m n : ℤ}
    (h : phaseFullTurn * (m : ℝ) = phaseFullTurn * (n : ℝ)) :
    m = n := by
  have hc : (m : ℝ) = (n : ℝ) :=
    mul_left_cancel₀ (ne_of_gt phaseFullTurn_pos) h
  exact_mod_cast hc

/-- A chart has zero transition to itself. -/
theorem transition_self (patch : Patch) (state : State)
    (hstate : state ∈ A.domain patch) :
    A.transition patch patch state = 0 := by
  apply int_eq_of_fullTurn_mul_eq
  have h := A.lift_change patch patch state hstate hstate
  rw [Int.cast_zero, mul_zero]
  have h' := congrArg
    (fun value : ℝ =>
      value - A.localLift patch ⟨state, hstate⟩) h
  simpa using h'.symm

/-- Reversing the order of two charts negates their transition function. -/
theorem transition_symm (i j : Patch) (state : State)
    (hi : state ∈ A.domain i) (hj : state ∈ A.domain j) :
    A.transition i j state = -A.transition j i state := by
  apply int_eq_of_fullTurn_mul_eq
  have hij := A.lift_change i j state hi hj
  have hji := A.lift_change j i state hj hi
  push_cast
  linarith

/-- The transition functions satisfy the additive Cech cocycle law. -/
theorem transition_cocycle (i j k : Patch) (state : State)
    (hi : state ∈ A.domain i) (hj : state ∈ A.domain j)
    (hk : state ∈ A.domain k) :
    A.transition i k state =
      A.transition i j state + A.transition j k state := by
  apply int_eq_of_fullTurn_mul_eq
  have hij := A.lift_change i j state hi hj
  have hjk := A.lift_change j k state hj hk
  have hik := A.lift_change i k state hi hk
  push_cast
  linarith

/-- Change the integral choice of local lift on every chart.

The transition function changes by the Cech coboundary
`shift j - shift i`, with signs fixed by `theta_j = theta_i + L * k_ij`.
-/
def gaugeTransform (shift : Patch → State → ℤ) :
    LocalPhaseAtlas State Patch where
  domain := A.domain
  covers := A.covers
  wrappedPhase := A.wrappedPhase
  localLift patch state :=
    A.localLift patch state +
      phaseFullTurn * (shift patch state.1 : ℝ)
  localLift_projects patch state := by
    rw [canonicalLift_add_fullTurn_mul_int]
    exact A.localLift_projects patch state
  transition i j state :=
    A.transition i j state + shift j state - shift i state
  lift_change i j state hi hj := by
    rw [A.lift_change i j state hi hj]
    push_cast
    ring

@[simp]
theorem gaugeTransform_domain (shift : Patch → State → ℤ) (patch : Patch) :
    (A.gaugeTransform shift).domain patch = A.domain patch :=
  rfl

@[simp]
theorem gaugeTransform_wrappedPhase (shift : Patch → State → ℤ)
    (state : State) :
    (A.gaugeTransform shift).wrappedPhase state = A.wrappedPhase state :=
  rfl

@[simp]
theorem gaugeTransform_localLift (shift : Patch → State → ℤ)
    (patch : Patch) (state : (A.gaugeTransform shift).PatchDomain patch) :
    (A.gaugeTransform shift).localLift patch state =
      A.localLift patch ⟨state.1, state.2⟩ +
        phaseFullTurn * (shift patch state.1 : ℝ) :=
  rfl

/-- Explicit coboundary formula for a change of local trivialization. -/
@[simp]
theorem gaugeTransform_transition (shift : Patch → State → ℤ)
    (i j : Patch) (state : State) :
    (A.gaugeTransform shift).transition i j state =
      A.transition i j state + shift j state - shift i state :=
  rfl

/-- Local chart coordinates: a point in the chart together with its integral
sheet coordinate. -/
abbrev PatchCoordinates (patch : Patch) := A.PatchDomain patch × ℤ

/-- The part of the phase pullback cover lying over one chart domain. -/
abbrev PatchPhaseCoverFiber (patch : Patch) :=
  {cover : PhaseCoverState A.wrappedPhase // cover.base ∈ A.domain patch}

/-- The zero-sheet phase-cover state selected by a chart's local lift. -/
def localReferenceCover (patch : Patch) (state : A.PatchDomain patch) :
    PhaseCoverState A.wrappedPhase where
  base := state.1
  unwrappedTime := A.localLift patch state
  projects := A.localLift_projects patch state

@[simp]
theorem localReferenceCover_base (patch : Patch)
    (state : A.PatchDomain patch) :
    (A.localReferenceCover patch state).base = state.1 :=
  rfl

@[simp]
theorem localReferenceCover_unwrappedTime (patch : Patch)
    (state : A.PatchDomain patch) :
    (A.localReferenceCover patch state).unwrappedTime =
      A.localLift patch state :=
  rfl

/-- Turn local coordinates into a point of the phase pullback cover. -/
def coordinatesToPhaseCover (patch : Patch)
    (coordinates : A.PatchCoordinates patch) :
    A.PatchPhaseCoverFiber patch :=
  ⟨PhaseCoverState.deckShift coordinates.2
      (A.localReferenceCover patch coordinates.1),
    coordinates.1.2⟩

@[simp]
theorem coordinatesToPhaseCover_base (patch : Patch)
    (coordinates : A.PatchCoordinates patch) :
    (A.coordinatesToPhaseCover patch coordinates).1.base =
      coordinates.1.1 :=
  rfl

@[simp]
theorem coordinatesToPhaseCover_unwrappedTime (patch : Patch)
    (coordinates : A.PatchCoordinates patch) :
    (A.coordinatesToPhaseCover patch coordinates).1.unwrappedTime =
      A.localLift patch coordinates.1 +
        phaseFullTurn * (coordinates.2 : ℝ) :=
  rfl

/-- The unique sheet displacement from the chart's selected local lift to a
point of the phase-cover fiber. -/
def relativeWinding (patch : Patch) (cover : A.PatchPhaseCoverFiber patch) :
    ℤ :=
  Classical.choose
    (PhaseCoverState.existsUnique_deckShift_of_sameBase
      (A.localReferenceCover patch ⟨cover.1.base, cover.2⟩)
      cover.1 rfl)

/-- The chosen relative winding reconstructs the cover point. -/
theorem deckShift_relativeWinding (patch : Patch)
    (cover : A.PatchPhaseCoverFiber patch) :
    PhaseCoverState.deckShift (A.relativeWinding patch cover)
        (A.localReferenceCover patch ⟨cover.1.base, cover.2⟩) =
      cover.1 :=
  (Classical.choose_spec
    (PhaseCoverState.existsUnique_deckShift_of_sameBase
      (A.localReferenceCover patch ⟨cover.1.base, cover.2⟩)
      cover.1 rfl)).1

/-- Any deck displacement reconstructing the cover point is the relative
winding selected above. -/
theorem relativeWinding_unique (patch : Patch)
    (cover : A.PatchPhaseCoverFiber patch) (winding : ℤ)
    (h : PhaseCoverState.deckShift winding
        (A.localReferenceCover patch ⟨cover.1.base, cover.2⟩) = cover.1) :
    winding = A.relativeWinding patch cover :=
  (Classical.choose_spec
    (PhaseCoverState.existsUnique_deckShift_of_sameBase
      (A.localReferenceCover patch ⟨cover.1.base, cover.2⟩)
      cover.1 rfl)).2 winding h

/-- Read local chart coordinates from a point of the phase-cover fiber. -/
def phaseCoverToCoordinates (patch : Patch)
    (cover : A.PatchPhaseCoverFiber patch) :
    A.PatchCoordinates patch :=
  (⟨cover.1.base, cover.2⟩, A.relativeWinding patch cover)

/-- On every patch, local lift plus winding is exactly the corresponding
phase-cover fiber. -/
def patchPhaseCoverEquiv (patch : Patch) :
    A.PatchCoordinates patch ≃ A.PatchPhaseCoverFiber patch where
  toFun := A.coordinatesToPhaseCover patch
  invFun := A.phaseCoverToCoordinates patch
  left_inv coordinates := by
    rcases coordinates with ⟨state, winding⟩
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · change
        A.relativeWinding patch
          (A.coordinatesToPhaseCover patch (state, winding)) = winding
      symm
      apply A.relativeWinding_unique patch
      apply PhaseCoverState.ext
      · rfl
      · rfl
  right_inv cover := by
    apply Subtype.ext
    change
      PhaseCoverState.deckShift (A.relativeWinding patch cover)
          (A.localReferenceCover patch ⟨cover.1.base, cover.2⟩) =
        cover.1
    exact A.deckShift_relativeWinding patch cover

end LocalPhaseAtlas

/-- One atlas presentation of a lifted phase state. -/
structure AtlasLiftedState (A : LocalPhaseAtlas State Patch) where
  base : State
  patch : Patch
  mem_domain : base ∈ A.domain patch
  winding : ℤ

namespace AtlasLiftedState

variable {A : LocalPhaseAtlas State Patch}

/-- Atlas states are determined by base point, patch, and integral winding. -/
@[ext]
theorem ext {left right : AtlasLiftedState A}
    (hbase : left.base = right.base)
    (hpatch : left.patch = right.patch)
    (hwinding : left.winding = right.winding) :
    left = right := by
  cases left
  cases right
  cases hbase
  cases hpatch
  cases hwinding
  rfl

/-- The real unwrapped phase represented by one atlas state. -/
def unwrappedTime (state : AtlasLiftedState A) : ℝ :=
  A.localLift state.patch ⟨state.base, state.mem_domain⟩ +
    phaseFullTurn * (state.winding : ℝ)

/-- Forget the atlas presentation and retain the corresponding point of the
phase pullback cover. -/
def toPhaseCover (state : AtlasLiftedState A) :
    PhaseCoverState A.wrappedPhase where
  base := state.base
  unwrappedTime := state.unwrappedTime
  projects := by
    change canonicalLift
        (A.localLift state.patch ⟨state.base, state.mem_domain⟩ +
          phaseFullTurn * (state.winding : ℝ)) =
      A.wrappedPhase state.base
    rw [canonicalLift_add_fullTurn_mul_int]
    exact A.localLift_projects state.patch
      ⟨state.base, state.mem_domain⟩

@[simp]
theorem toPhaseCover_base (state : AtlasLiftedState A) :
    state.toPhaseCover.base = state.base :=
  rfl

@[simp]
theorem toPhaseCover_unwrappedTime (state : AtlasLiftedState A) :
    state.toPhaseCover.unwrappedTime = state.unwrappedTime :=
  rfl

/-- Change local chart while compensating the winding by `w' = w - k_ij`. -/
def changePatch (state : AtlasLiftedState A) (patch : Patch)
    (hpatch : state.base ∈ A.domain patch) : AtlasLiftedState A where
  base := state.base
  patch := patch
  mem_domain := hpatch
  winding := state.winding - A.transition state.patch patch state.base

@[simp]
theorem changePatch_base (state : AtlasLiftedState A) (patch : Patch)
    (hpatch : state.base ∈ A.domain patch) :
    (state.changePatch patch hpatch).base = state.base :=
  rfl

@[simp]
theorem changePatch_patch (state : AtlasLiftedState A) (patch : Patch)
    (hpatch : state.base ∈ A.domain patch) :
    (state.changePatch patch hpatch).patch = patch :=
  rfl

@[simp]
theorem changePatch_winding (state : AtlasLiftedState A) (patch : Patch)
    (hpatch : state.base ∈ A.domain patch) :
    (state.changePatch patch hpatch).winding =
      state.winding - A.transition state.patch patch state.base :=
  rfl

/-- Changing atlas patch does not change the represented real time. -/
@[simp]
theorem unwrappedTime_changePatch (state : AtlasLiftedState A)
    (patch : Patch) (hpatch : state.base ∈ A.domain patch) :
    (state.changePatch patch hpatch).unwrappedTime = state.unwrappedTime := by
  rw [unwrappedTime, unwrappedTime]
  dsimp only [changePatch]
  rw [A.lift_change state.patch patch state.base state.mem_domain hpatch]
  push_cast
  ring

/-- Changing to the chart already in use is the identity. -/
@[simp]
theorem changePatch_self (state : AtlasLiftedState A) :
    state.changePatch state.patch state.mem_domain = state := by
  apply ext
  · rfl
  · rfl
  · change
      state.winding - A.transition state.patch state.patch state.base =
        state.winding
    rw [A.transition_self state.patch state.base state.mem_domain]
    omega

/-- Successive changes of chart compose according to the transition cocycle. -/
theorem changePatch_changePatch (state : AtlasLiftedState A)
    (middle final : Patch)
    (hmiddle : state.base ∈ A.domain middle)
    (hfinal : state.base ∈ A.domain final) :
    (state.changePatch middle hmiddle).changePatch final hfinal =
      state.changePatch final hfinal := by
  apply ext
  · rfl
  · rfl
  · simp only [changePatch_winding, changePatch_patch, changePatch_base]
    rw [A.transition_cocycle state.patch middle final state.base
      state.mem_domain hmiddle hfinal]
    omega

/-- Patch changes alter atlas coordinates but not the represented point of
the phase pullback cover. -/
@[simp]
theorem toPhaseCover_changePatch (state : AtlasLiftedState A)
    (patch : Patch) (hpatch : state.base ∈ A.domain patch) :
    (state.changePatch patch hpatch).toPhaseCover = state.toPhaseCover := by
  apply PhaseCoverState.ext
  · rfl
  · exact state.unwrappedTime_changePatch patch hpatch

/-- Compensate a change of local lift by changing the sheet coordinate. -/
def gaugeChange (shift : Patch → State → ℤ) (state : AtlasLiftedState A) :
    AtlasLiftedState (A.gaugeTransform shift) where
  base := state.base
  patch := state.patch
  mem_domain := state.mem_domain
  winding := state.winding - shift state.patch state.base

@[simp]
theorem gaugeChange_base (shift : Patch → State → ℤ)
    (state : AtlasLiftedState A) :
    (state.gaugeChange shift).base = state.base :=
  rfl

@[simp]
theorem gaugeChange_patch (shift : Patch → State → ℤ)
    (state : AtlasLiftedState A) :
    (state.gaugeChange shift).patch = state.patch :=
  rfl

@[simp]
theorem gaugeChange_winding (shift : Patch → State → ℤ)
    (state : AtlasLiftedState A) :
    (state.gaugeChange shift).winding =
      state.winding - shift state.patch state.base :=
  rfl

/-- Integer retrivialization does not change the represented unwrapped time. -/
@[simp]
theorem unwrappedTime_gaugeChange (shift : Patch → State → ℤ)
    (state : AtlasLiftedState A) :
    (state.gaugeChange shift).unwrappedTime = state.unwrappedTime := by
  simp only [unwrappedTime, gaugeChange, LocalPhaseAtlas.gaugeTransform_localLift]
  push_cast
  ring

/-- Gauge retrivialization also leaves the represented pullback-cover point
unchanged.  The wrapped phase functions are definitionally identical. -/
@[simp]
theorem toPhaseCover_gaugeChange (shift : Patch → State → ℤ)
    (state : AtlasLiftedState A) :
    (state.gaugeChange shift).toPhaseCover = state.toPhaseCover := by
  apply PhaseCoverState.ext
  · rfl
  · exact state.unwrappedTime_gaugeChange shift

end AtlasLiftedState

end

end ConeGauge
end LeanPlayground

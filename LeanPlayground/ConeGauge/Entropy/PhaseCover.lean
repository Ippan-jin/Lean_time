/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Entropy.InternalPhaseClock
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The phase pullback cover and winding transport

The additive circle with period `phaseFullTurn` is used as the wrapped phase.
For a phase map `phase : State → PhaseCircle`, `PhaseCoverState phase` is its
pullback along the standard covering map `ℝ → PhaseCircle`.

This is deliberately called a *phase pullback cover*.  No claim is made that
it is a universal covering space of the underlying state space.
-/

namespace LeanPlayground
namespace ConeGauge

noncomputable section

open Set
open unitInterval

universe u v

/-- The wrapped phase circle, with period one full turn. -/
abbrev PhaseCircle := AddCircle phaseFullTurn

private instance phaseFullTurnFact : Fact (0 < phaseFullTurn) :=
  ⟨phaseFullTurn_pos⟩

/-- Projection of an unwrapped real phase to the phase circle. -/
def canonicalLift (t : ℝ) : PhaseCircle :=
  (t : AddCircle phaseFullTurn)

@[continuity, fun_prop]
theorem continuous_canonicalLift : Continuous canonicalLift :=
  by simpa [canonicalLift] using
    (AddCircle.continuous_mk' phaseFullTurn)

/-- The standard real-to-phase-circle map is a covering map. -/
theorem canonicalLift_isCoveringMap : IsCoveringMap canonicalLift :=
  AddCircle.isCoveringMap_coe phaseFullTurn

/-- Integral full turns do not change the wrapped phase. -/
@[simp]
theorem canonicalLift_add_fullTurn_mul_int (t : ℝ) (k : ℤ) :
    canonicalLift (t + phaseFullTurn * (k : ℝ)) = canonicalLift t := by
  change
    ((t + phaseFullTurn * (k : ℝ) : ℝ) : PhaseCircle) =
      (t : PhaseCircle)
  rw [AddCircle.coe_add]
  have hturn : ((phaseFullTurn * (k : ℝ) : ℝ) : PhaseCircle) = 0 := by
    apply (AddCircle.coe_eq_zero_iff phaseFullTurn).2
    refine ⟨k, ?_⟩
    simp [zsmul_eq_mul, mul_comm]
  rw [hturn, add_zero]

/-- A point in the pullback of the phase cover along `phase`. -/
structure PhaseCoverState {State : Type u} (phase : State → PhaseCircle) where
  base : State
  unwrappedTime : ℝ
  projects : canonicalLift unwrappedTime = phase base

namespace PhaseCoverState

variable {State : Type u} {phase : State → PhaseCircle}

@[ext]
theorem ext {x y : PhaseCoverState phase}
    (hbase : x.base = y.base)
    (hunwrapped : x.unwrappedTime = y.unwrappedTime) : x = y := by
  cases x
  cases y
  simp_all

/-- The canonical representative of a wrapped phase in `[0, phaseFullTurn)`. -/
def normalizedRepresentative (z : PhaseCircle) : ℝ :=
  (AddCircle.equivIco phaseFullTurn 0 z : ℝ)

theorem normalizedRepresentative_nonneg (z : PhaseCircle) :
    0 ≤ normalizedRepresentative z :=
  (AddCircle.equivIco phaseFullTurn 0 z).property.1

theorem normalizedRepresentative_lt_fullTurn (z : PhaseCircle) :
    normalizedRepresentative z < phaseFullTurn := by
  simpa using (AddCircle.equivIco phaseFullTurn 0 z).property.2

@[simp]
theorem normalizedRepresentative_zero :
    normalizedRepresentative (0 : PhaseCircle) = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Ico 0 (0 + phaseFullTurn) :=
    ⟨le_rfl, by simpa using phaseFullTurn_pos⟩
  simpa [normalizedRepresentative] using
    (AddCircle.equivIco_coe_of_mem
      (p := phaseFullTurn) (a := (0 : ℝ)) hmem)

@[simp]
theorem canonicalLift_normalizedRepresentative (z : PhaseCircle) :
    canonicalLift (normalizedRepresentative z) = z := by
  exact AddCircle.coe_equivIco

/-- The canonical zero-sheet point over a base state, obtained from the
representative in `[0, phaseFullTurn)`. -/
def normalizedLift (phase : State → PhaseCircle) (base : State) :
    PhaseCoverState phase where
  base := base
  unwrappedTime := normalizedRepresentative (phase base)
  projects := canonicalLift_normalizedRepresentative _

@[simp]
theorem normalizedLift_base (phase : State → PhaseCircle) (base : State) :
    (normalizedLift phase base).base = base :=
  rfl

@[simp]
theorem normalizedLift_unwrappedTime
    (phase : State → PhaseCircle) (base : State) :
    (normalizedLift phase base).unwrappedTime =
      normalizedRepresentative (phase base) :=
  rfl

private theorem existsUnique_sheetDecomposition (x : PhaseCoverState phase) :
    ∃! k : ℤ,
      x.unwrappedTime =
        normalizedRepresentative (phase x.base) + phaseFullTurn * (k : ℝ) := by
  have hzero :
      canonicalLift
          (x.unwrappedTime - normalizedRepresentative (phase x.base)) = 0 := by
    change
      ((x.unwrappedTime - normalizedRepresentative (phase x.base) : ℝ) :
          PhaseCircle) = 0
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact x.projects.trans (canonicalLift_normalizedRepresentative _).symm
  obtain ⟨k, hk⟩ :=
    (AddCircle.coe_eq_zero_iff phaseFullTurn).mp hzero
  refine ⟨k, ?_, ?_⟩
  · have hk' : phaseFullTurn * (k : ℝ) =
        x.unwrappedTime - normalizedRepresentative (phase x.base) := by
      simpa [zsmul_eq_mul, mul_comm] using hk
    linarith
  · intro m hm
    have hperiod : phaseFullTurn ≠ 0 := ne_of_gt phaseFullTurn_pos
    have hk' : phaseFullTurn * (k : ℝ) =
        x.unwrappedTime - normalizedRepresentative (phase x.base) := by
      simpa [zsmul_eq_mul, mul_comm] using hk
    have hm' : phaseFullTurn * (m : ℝ) =
        x.unwrappedTime - normalizedRepresentative (phase x.base) := by
      linarith
    have hkm : phaseFullTurn * (k : ℝ) = phaseFullTurn * (m : ℝ) := by
      exact hk'.trans hm'.symm
    have hcast : (k : ℝ) = (m : ℝ) :=
      (mul_left_cancel₀ hperiod hkm)
    exact_mod_cast hcast.symm

/-- Integer sheet coordinate relative to the representative in
`[0, phaseFullTurn)`. -/
def sheetNumber (x : PhaseCoverState phase) : ℤ :=
  Classical.choose (existsUnique_sheetDecomposition x)

/-- Reconstruction of unwrapped time from normalized phase and sheet. -/
theorem unwrap (x : PhaseCoverState phase) :
    x.unwrappedTime =
      normalizedRepresentative (phase x.base) +
        phaseFullTurn * (x.sheetNumber : ℝ) :=
  (Classical.choose_spec (existsUnique_sheetDecomposition x)).1

/-- The reconstruction formula uniquely determines the sheet integer. -/
theorem sheetNumber_unique (x : PhaseCoverState phase) (k : ℤ)
    (hk : x.unwrappedTime =
      normalizedRepresentative (phase x.base) + phaseFullTurn * (k : ℝ)) :
    k = x.sheetNumber :=
  (Classical.choose_spec (existsUnique_sheetDecomposition x)).2 k hk

/-- The normalized lift lies on sheet zero by construction. -/
@[simp]
theorem sheetNumber_normalizedLift
    (phase : State → PhaseCircle) (base : State) :
    (normalizedLift phase base).sheetNumber = 0 := by
  symm
  apply sheetNumber_unique _ 0
  simp

/-- Shift an unwrapped phase by an integral number of turns. -/
def deckShift (k : ℤ) (x : PhaseCoverState phase) : PhaseCoverState phase where
  base := x.base
  unwrappedTime := x.unwrappedTime + phaseFullTurn * (k : ℝ)
  projects := by
    change
      ((x.unwrappedTime + phaseFullTurn * (k : ℝ) : ℝ) : PhaseCircle) =
        phase x.base
    rw [AddCircle.coe_add]
    have hturn : ((phaseFullTurn * (k : ℝ) : ℝ) : PhaseCircle) = 0 := by
      apply (AddCircle.coe_eq_zero_iff phaseFullTurn).2
      refine ⟨k, ?_⟩
      simp [zsmul_eq_mul, mul_comm]
    rw [hturn, add_zero]
    exact x.projects

@[simp]
theorem deckShift_base (k : ℤ) (x : PhaseCoverState phase) :
    (deckShift k x).base = x.base :=
  rfl

@[simp]
theorem deckShift_unwrappedTime (k : ℤ) (x : PhaseCoverState phase) :
    (deckShift k x).unwrappedTime =
      x.unwrappedTime + phaseFullTurn * (k : ℝ) :=
  rfl

@[simp]
theorem deckShift_zero (x : PhaseCoverState phase) :
    deckShift 0 x = x := by
  apply ext <;> simp [deckShift]

theorem deckShift_add (k l : ℤ) (x : PhaseCoverState phase) :
    deckShift (k + l) x = deckShift k (deckShift l x) := by
  apply ext
  · rfl
  · simp only [deckShift_unwrappedTime, Int.cast_add]
    ring

instance : VAdd ℤ (PhaseCoverState phase) :=
  ⟨deckShift⟩

instance : AddAction ℤ (PhaseCoverState phase) where
  zero_vadd := deckShift_zero
  add_vadd := deckShift_add

@[simp]
theorem vadd_eq_deckShift (k : ℤ) (x : PhaseCoverState phase) :
    k +ᵥ x = deckShift k x :=
  rfl

/-- The integer deck action is free. -/
theorem deckShift_eq_self_iff (k : ℤ) (x : PhaseCoverState phase) :
    deckShift k x = x ↔ k = 0 := by
  constructor
  · intro h
    have hu := congrArg PhaseCoverState.unwrappedTime h
    simp only [deckShift_unwrappedTime] at hu
    have hturn : phaseFullTurn * (k : ℝ) = 0 := by linarith
    have hkreal : (k : ℝ) = 0 :=
      (mul_eq_zero.mp hturn).resolve_left (ne_of_gt phaseFullTurn_pos)
    exact_mod_cast hkreal
  · rintro rfl
    exact deckShift_zero x

/-- Deck shifts add to the absolute sheet coordinate. -/
@[simp]
theorem sheetNumber_deckShift (k : ℤ) (x : PhaseCoverState phase) :
    (deckShift k x).sheetNumber = x.sheetNumber + k := by
  symm
  apply sheetNumber_unique
  rw [deckShift_unwrappedTime, x.unwrap]
  simp only [deckShift_base, Int.cast_add]
  ring

/-- Two lifts over the same base state differ by a unique integer deck shift. -/
theorem existsUnique_deckShift_of_sameBase
    (x y : PhaseCoverState phase) (hbase : x.base = y.base) :
    ∃! k : ℤ, deckShift k x = y := by
  let k := y.sheetNumber - x.sheetNumber
  refine ⟨k, ?_, ?_⟩
  · apply ext
    · exact hbase
    · rw [deckShift_unwrappedTime, x.unwrap, y.unwrap, hbase]
      dsimp only [k]
      push_cast
      ring
  · intro l hl
    have hs := congrArg sheetNumber hl
    simp only [sheetNumber_deckShift] at hs
    dsimp only [k]
    omega

end PhaseCoverState

/-- A continuous wrapped phase observable on a topological state space. -/
abbrev ContinuousWrappedPhase (State : Type u) [TopologicalSpace State] :=
  C(State, PhaseCircle)

namespace ContinuousWrappedPhase

variable {State : Type u} [TopologicalSpace State]

/-- Pull a wrapped phase observable back along a continuous unit-interval path. -/
def alongPath (phase : ContinuousWrappedPhase State) (path : C(I, State)) :
    C(I, PhaseCircle) :=
  phase.comp path

/-- The unique continuous real lift of a path after fixing its initial sheet. -/
def pathLift (phase : ContinuousWrappedPhase State) (path : C(I, State))
    (start : PhaseCoverState phase) (hstart : path 0 = start.base) : C(I, ℝ) :=
  canonicalLift_isCoveringMap.liftPath (phase.alongPath path)
    start.unwrappedTime (by
      change phase (path 0) = canonicalLift start.unwrappedTime
      rw [hstart]
      exact start.projects.symm)

@[simp]
theorem pathLift_zero (phase : ContinuousWrappedPhase State)
    (path : C(I, State)) (start : PhaseCoverState phase)
    (hstart : path 0 = start.base) :
    phase.pathLift path start hstart 0 = start.unwrappedTime :=
  canonicalLift_isCoveringMap.liftPath_zero _ _ _

/-- A lifted path projects pointwise to the supplied wrapped phase path. -/
theorem pathLift_projects (phase : ContinuousWrappedPhase State)
    (path : C(I, State)) (start : PhaseCoverState phase)
    (hstart : path 0 = start.base) (t : I) :
    canonicalLift (phase.pathLift path start hstart t) = phase (path t) := by
  exact congr_fun
    (canonicalLift_isCoveringMap.liftPath_lifts
      (phase.alongPath path) start.unwrappedTime _) t

private def shiftRealPath (path : C(I, ℝ)) (k : ℤ) : C(I, ℝ) where
  toFun t := path t + phaseFullTurn * (k : ℝ)
  continuous_toFun := path.continuous.add continuous_const

/-- Changing the initial sheet shifts the entire lifted path by the same deck
transformation. -/
theorem pathLift_deckShift (phase : ContinuousWrappedPhase State)
    (path : C(I, State)) (start : PhaseCoverState phase)
    (hstart : path 0 = start.base) (k : ℤ) :
    phase.pathLift path (PhaseCoverState.deckShift k start) hstart =
      shiftRealPath (phase.pathLift path start hstart) k := by
  symm
  unfold pathLift
  apply (canonicalLift_isCoveringMap.eq_liftPath_iff'
    (p := canonicalLift) _).2
  constructor
  · funext t
    simpa [Function.comp_apply, shiftRealPath] using
      congr_fun
        (canonicalLift_isCoveringMap.liftPath_lifts
          (phase.alongPath path) start.unwrappedTime _) t
  · change
      canonicalLift_isCoveringMap.liftPath
          (phase.alongPath path) start.unwrappedTime _ 0 +
            phaseFullTurn * (k : ℝ) =
        start.unwrappedTime + phaseFullTurn * (k : ℝ)
    rw [canonicalLift_isCoveringMap.liftPath_zero]

/-- Package any point of the lifted path as a state in the phase pullback cover. -/
def liftedState (phase : ContinuousWrappedPhase State)
    (path : C(I, State)) (start : PhaseCoverState phase)
    (hstart : path 0 = start.base) (t : I) : PhaseCoverState phase where
  base := path t
  unwrappedTime := phase.pathLift path start hstart t
  projects := phase.pathLift_projects path start hstart t

/-- Endpoint transport along a concrete continuous path. -/
def pathTransport (phase : ContinuousWrappedPhase State)
    (path : C(I, State)) (start : PhaseCoverState phase)
    (hstart : path 0 = start.base) : PhaseCoverState phase :=
  phase.liftedState path start hstart 1

@[simp]
theorem pathTransport_base (phase : ContinuousWrappedPhase State)
    (path : C(I, State)) (start : PhaseCoverState phase)
    (hstart : path 0 = start.base) :
    (phase.pathTransport path start hstart).base = path 1 :=
  rfl

@[simp]
theorem pathTransport_unwrappedTime (phase : ContinuousWrappedPhase State)
    (path : C(I, State)) (start : PhaseCoverState phase)
    (hstart : path 0 = start.base) :
    (phase.pathTransport path start hstart).unwrappedTime =
      phase.pathLift path start hstart 1 :=
  rfl

/-- Concrete path transport commutes with every deck shift. -/
theorem pathTransport_deckShift (phase : ContinuousWrappedPhase State)
    (path : C(I, State)) (start : PhaseCoverState phase)
    (hstart : path 0 = start.base) (k : ℤ) :
    phase.pathTransport path (PhaseCoverState.deckShift k start) hstart =
      PhaseCoverState.deckShift k (phase.pathTransport path start hstart) := by
  apply PhaseCoverState.ext
  · rfl
  · exact DFunLike.congr_fun (phase.pathLift_deckShift path start hstart k) 1

/-- A pullback-cover state regarded as a point of the fiber over its base phase. -/
def fiberPoint (phase : ContinuousWrappedPhase State) {a : State}
    (start : PhaseCoverState phase) (hbase : start.base = a) :
    canonicalLift ⁻¹' ({phase a} : Set PhaseCircle) :=
  ⟨start.unwrappedTime, by
    change canonicalLift start.unwrappedTime = phase a
    exact start.projects.trans (congrArg phase hbase)⟩

/--
Transport along a homotopy class of paths.  Using the fundamental groupoid
makes homotopy invariance part of the input type instead of an extra axiom.
-/
def transport (phase : ContinuousWrappedPhase State) {a b : State}
    (path : Path.Homotopic.Quotient a b)
    (start : PhaseCoverState phase) (hbase : start.base = a) :
    PhaseCoverState phase :=
  let endpoint := canonicalLift_isCoveringMap.monodromy
    (path.map phase) (phase.fiberPoint start hbase)
  { base := b
    unwrappedTime := endpoint.1
    projects := by
      exact endpoint.2 }

@[simp]
theorem transport_base (phase : ContinuousWrappedPhase State) {a b : State}
    (path : Path.Homotopic.Quotient a b)
    (start : PhaseCoverState phase) (hbase : start.base = a) :
    (phase.transport path start hbase).base = b :=
  rfl

/-- Quotient transport is represented by endpoint transport of any path in
the chosen homotopy class. -/
theorem transport_mk_eq_pathTransport (phase : ContinuousWrappedPhase State)
    {a b : State} (path : Path a b) (start : PhaseCoverState phase)
    (hbase : start.base = a) :
    phase.transport (.mk path) start hbase =
      phase.pathTransport path start (path.source.trans hbase.symm) := by
  apply PhaseCoverState.ext
  · exact path.target.symm
  · rfl

/-- Homotopy-class transport commutes with deck shifts; hence monodromy does
not depend on the chosen initial sheet. -/
theorem transport_deckShift (phase : ContinuousWrappedPhase State)
    {a b : State} (path : Path.Homotopic.Quotient a b)
    (start : PhaseCoverState phase) (hbase : start.base = a) (k : ℤ) :
    phase.transport path (PhaseCoverState.deckShift k start) hbase =
      PhaseCoverState.deckShift k (phase.transport path start hbase) := by
  induction path using Path.Homotopic.Quotient.ind with
  | mk path =>
      rw [phase.transport_mk_eq_pathTransport path,
        phase.transport_mk_eq_pathTransport path]
      exact phase.pathTransport_deckShift path start
        (path.source.trans hbase.symm) k

/-- Transport along the constant path is the identity. -/
@[simp]
theorem transport_refl (phase : ContinuousWrappedPhase State) {a : State}
    (start : PhaseCoverState phase) (hbase : start.base = a) :
    phase.transport (.refl a) start hbase = start := by
  subst a
  rw [← Path.Homotopic.Quotient.mk_refl]
  rw [phase.transport_mk_eq_pathTransport]
  apply PhaseCoverState.ext
  · rfl
  · change
      canonicalLift_isCoveringMap.liftPath
          (phase.alongPath (Path.refl start.base)) start.unwrappedTime _ 1 =
        start.unwrappedTime
    let hzero :
        (phase.alongPath (Path.refl start.base)) 0 =
          canonicalLift start.unwrappedTime := by
      change phase start.base = canonicalLift start.unwrappedTime
      exact start.projects.symm
    have hconst :
        (ContinuousMap.const I start.unwrappedTime) =
          canonicalLift_isCoveringMap.liftPath
            (phase.alongPath (Path.refl start.base)) start.unwrappedTime hzero := by
      apply (canonicalLift_isCoveringMap.eq_liftPath_iff'
        (p := canonicalLift) _).2
      constructor
      · funext t
        change canonicalLift start.unwrappedTime = phase start.base
        exact start.projects
      · rfl
    exact DFunLike.congr_fun hconst.symm 1

private theorem map_trans {a b c : State}
    (phase : ContinuousWrappedPhase State)
    (first : Path.Homotopic.Quotient a b)
    (second : Path.Homotopic.Quotient b c) :
    (first.trans second).map phase =
      (first.map phase).trans (second.map phase) := by
  induction first, second using Path.Homotopic.Quotient.ind₂ with
  | mk first second =>
      rw [← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_map,
        Path.map_trans]
      exact Path.Homotopic.Quotient.mk_trans _ _

/-- Transport respects concatenation of path homotopy classes. -/
theorem transport_trans (phase : ContinuousWrappedPhase State)
    {a b c : State} (first : Path.Homotopic.Quotient a b)
    (second : Path.Homotopic.Quotient b c)
    (start : PhaseCoverState phase) (hbase : start.base = a) :
    phase.transport (first.trans second) start hbase =
      phase.transport second (phase.transport first start hbase) rfl := by
  apply PhaseCoverState.ext
  · rfl
  · unfold transport
    dsimp only
    rw [map_trans]
    exact congrArg Subtype.val
      (canonicalLift_isCoveringMap.monodromy_trans_apply
        (first.map phase) (second.map phase) (phase.fiberPoint start hbase))

/-- Integer winding of a loop, measured by the sheet displacement of its
lifted endpoint. -/
def loopWinding (phase : ContinuousWrappedPhase State) {a : State}
    (loop : Path.Homotopic.Quotient a a)
    (start : PhaseCoverState phase) (hbase : start.base = a) : ℤ :=
  (phase.transport loop start hbase).sheetNumber - start.sheetNumber

/-- Loop transport is precisely the deck shift selected by `loopWinding`. -/
theorem transport_eq_deckShift_loopWinding
    (phase : ContinuousWrappedPhase State) {a : State}
    (loop : Path.Homotopic.Quotient a a)
    (start : PhaseCoverState phase) (hbase : start.base = a) :
    phase.transport loop start hbase =
      PhaseCoverState.deckShift (phase.loopWinding loop start hbase) start := by
  apply PhaseCoverState.ext
  · exact hbase.symm
  · rw [PhaseCoverState.deckShift_unwrappedTime,
      (phase.transport loop start hbase).unwrap, start.unwrap]
    simp only [transport_base]
    have hnorm :
        PhaseCoverState.normalizedRepresentative (phase a) =
          PhaseCoverState.normalizedRepresentative (phase start.base) :=
      congrArg PhaseCoverState.normalizedRepresentative
        (congrArg phase hbase.symm)
    unfold loopWinding
    push_cast
    rw [hnorm]
    ring

/-- Winding is independent of an integral change of the initial sheet. -/
theorem loopWinding_deckShift (phase : ContinuousWrappedPhase State)
    {a : State} (loop : Path.Homotopic.Quotient a a)
    (start : PhaseCoverState phase) (hbase : start.base = a) (k : ℤ) :
    phase.loopWinding loop (PhaseCoverState.deckShift k start) hbase =
      phase.loopWinding loop start hbase := by
  unfold loopWinding
  rw [phase.transport_deckShift]
  simp

/-- Winding is independent of every choice of lift over the same base state. -/
theorem loopWinding_start_independent
    (phase : ContinuousWrappedPhase State) {a : State}
    (loop : Path.Homotopic.Quotient a a)
    (first second : PhaseCoverState phase)
    (hfirst : first.base = a) (hsecond : second.base = a) :
    phase.loopWinding loop first hfirst =
      phase.loopWinding loop second hsecond := by
  obtain ⟨k, hk, _⟩ := PhaseCoverState.existsUnique_deckShift_of_sameBase
    first second (hfirst.trans hsecond.symm)
  subst second
  exact (phase.loopWinding_deckShift loop first hfirst k).symm

/-- The constant loop has zero winding. -/
@[simp]
theorem loopWinding_refl (phase : ContinuousWrappedPhase State)
    {a : State} (start : PhaseCoverState phase) (hbase : start.base = a) :
    phase.loopWinding (.refl a) start hbase = 0 := by
  unfold loopWinding
  rw [phase.transport_refl]
  omega

/-- Winding satisfies the concatenation cocycle law. -/
theorem loopWinding_trans (phase : ContinuousWrappedPhase State)
    {a : State} (first second : Path.Homotopic.Quotient a a)
    (start : PhaseCoverState phase) (hbase : start.base = a) :
    phase.loopWinding (first.trans second) start hbase =
      phase.loopWinding first start hbase +
        phase.loopWinding second (phase.transport first start hbase) rfl := by
  unfold loopWinding
  rw [phase.transport_trans]
  omega

/-- Winding is additive under loop concatenation when both summands are
expressed using the same chosen initial lift. -/
theorem loopWinding_trans_sameStart
    (phase : ContinuousWrappedPhase State)
    {a : State} (first second : Path.Homotopic.Quotient a a)
    (start : PhaseCoverState phase) (hbase : start.base = a) :
    phase.loopWinding (first.trans second) start hbase =
      phase.loopWinding first start hbase +
        phase.loopWinding second start hbase := by
  calc
    phase.loopWinding (first.trans second) start hbase =
        phase.loopWinding first start hbase +
          phase.loopWinding second
            (phase.transport first start hbase) rfl :=
      phase.loopWinding_trans first second start hbase
    _ = phase.loopWinding first start hbase +
          phase.loopWinding second start hbase := by
      rw [phase.loopWinding_start_independent second
        (phase.transport first start hbase) start rfl hbase]

private theorem trans_symm_eq_refl {State : Type u} [TopologicalSpace State]
    {a b : State} (path : Path.Homotopic.Quotient a b) :
    path.trans path.symm = .refl a := by
  induction path using Path.Homotopic.Quotient.ind with
  | mk path =>
      exact Quotient.sound ⟨(Path.Homotopy.reflTransSymm path).symm⟩

/-- Reversing a transport path gives the inverse transport. -/
theorem transport_symm (phase : ContinuousWrappedPhase State)
    {a b : State} (path : Path.Homotopic.Quotient a b)
    (start : PhaseCoverState phase) (hbase : start.base = a) :
    phase.transport path.symm (phase.transport path start hbase) rfl = start := by
  have htrans := phase.transport_trans path path.symm start hbase
  rw [trans_symm_eq_refl, phase.transport_refl] at htrans
  exact htrans.symm

/-- Reversing a loop negates its winding. -/
theorem loopWinding_symm (phase : ContinuousWrappedPhase State)
    {a : State} (loop : Path.Homotopic.Quotient a a)
    (start : PhaseCoverState phase) (hbase : start.base = a) :
    phase.loopWinding loop.symm start hbase =
      -phase.loopWinding loop start hbase := by
  have htrans := phase.loopWinding_trans loop loop.symm start hbase
  rw [trans_symm_eq_refl, phase.loopWinding_refl] at htrans
  have hind := phase.loopWinding_start_independent loop.symm
    (phase.transport loop start hbase) start rfl hbase
  rw [hind] at htrans
  omega

/-- Homotopic endpoint-fixed loops have the same winding. -/
theorem loopWinding_homotopyInvariant
    (phase : ContinuousWrappedPhase State) {a : State}
    {first second : Path a a} (h : first.Homotopic second)
    (start : PhaseCoverState phase) (hbase : start.base = a) :
    phase.loopWinding (.mk first) start hbase =
      phase.loopWinding (.mk second) start hbase := by
  rw [(Path.Homotopic.Quotient.eq).2 h]

/-- Monodromy is trivial at a chosen lift when every based loop returns that
lift to itself. -/
def TrivialMonodromyAt (phase : ContinuousWrappedPhase State)
    (start : PhaseCoverState phase) : Prop :=
  ∀ loop : Path.Homotopic.Quotient start.base start.base,
    phase.transport loop start rfl = start

/-- A proof-carrying path-independence criterion for constructing a global
lift from one chosen lifted basepoint. -/
structure PathIndependentLiftCriterion
    (phase : ContinuousWrappedPhase State)
    (start : PhaseCoverState phase) : Prop where
  endpoint_independent : ∀ {target : State}
    (first second : Path.Homotopic.Quotient start.base target),
    phase.transport first start rfl = phase.transport second start rfl

private theorem quotient_symm_symm {a b : State}
    (path : Path.Homotopic.Quotient a b) : path.symm.symm = path := by
  induction path using Path.Homotopic.Quotient.ind with
  | mk path =>
      exact congrArg Path.Homotopic.Quotient.mk (Path.symm_symm path)

/-- Trivial monodromy implies endpoint-independent transport from the chosen
lifted basepoint. -/
theorem pathIndependentLiftCriterion_of_trivialMonodromy
    (phase : ContinuousWrappedPhase State) (start : PhaseCoverState phase)
    (htrivial : TrivialMonodromyAt phase start) :
    PathIndependentLiftCriterion phase start where
  endpoint_independent := by
    intro target first second
    have hloop := htrivial (first.trans second.symm)
    rw [phase.transport_trans] at hloop
    have hback :
        phase.transport second.symm
          (phase.transport first start rfl) rfl = start :=
      hloop
    have hbackSubtype :
        (⟨phase.transport second.symm
            (phase.transport first start rfl) rfl, rfl⟩ :
          {lifted : PhaseCoverState phase // lifted.base = start.base}) =
        ⟨start, rfl⟩ :=
      Subtype.ext hback
    have hforward := congrArg
      (fun lifted :
          {lifted : PhaseCoverState phase // lifted.base = start.base} ↦
        phase.transport second lifted.1 lifted.2) hbackSubtype
    have hinverse := phase.transport_symm second.symm
      (phase.transport first start rfl) rfl
    rw [quotient_symm_symm] at hinverse
    exact hinverse.symm.trans hforward

/-- Endpoint-independent transport makes all based-loop monodromy trivial. -/
theorem trivialMonodromy_of_pathIndependentLiftCriterion
    (phase : ContinuousWrappedPhase State) (start : PhaseCoverState phase)
    (criterion : PathIndependentLiftCriterion phase start) :
    TrivialMonodromyAt phase start := by
  intro loop
  exact (criterion.endpoint_independent loop (.refl start.base)).trans
    (phase.transport_refl start rfl)

/-- At a chosen lifted basepoint, trivial monodromy and path-independent
transport are equivalent. -/
theorem trivialMonodromy_iff_pathIndependentLiftCriterion
    (phase : ContinuousWrappedPhase State) (start : PhaseCoverState phase) :
    TrivialMonodromyAt phase start ↔
      PathIndependentLiftCriterion phase start :=
  ⟨pathIndependentLiftCriterion_of_trivialMonodromy phase start,
    trivialMonodromy_of_pathIndependentLiftCriterion phase start⟩

/-- Vanishing of every based-loop winding forces trivial monodromy. -/
theorem trivialMonodromy_of_zeroWinding
    (phase : ContinuousWrappedPhase State) (start : PhaseCoverState phase)
    (hzero : ∀ loop : Path.Homotopic.Quotient start.base start.base,
      phase.loopWinding loop start rfl = 0) :
    TrivialMonodromyAt phase start := by
  intro loop
  rw [phase.transport_eq_deckShift_loopWinding, hzero,
    PhaseCoverState.deckShift_zero]

/-- Trivial monodromy forces every based-loop winding to vanish. -/
theorem zeroWinding_of_trivialMonodromy
    (phase : ContinuousWrappedPhase State) (start : PhaseCoverState phase)
    (htrivial : TrivialMonodromyAt phase start) :
    ∀ loop : Path.Homotopic.Quotient start.base start.base,
      phase.loopWinding loop start rfl = 0 := by
  intro loop
  have hloop := htrivial loop
  rw [phase.transport_eq_deckShift_loopWinding] at hloop
  exact (PhaseCoverState.deckShift_eq_self_iff _ _).mp hloop

/-- Trivial monodromy is exactly vanishing winding on every loop based at the
chosen lifted point. -/
theorem trivialMonodromy_iff_zeroWinding
    (phase : ContinuousWrappedPhase State) (start : PhaseCoverState phase) :
    TrivialMonodromyAt phase start ↔
      ∀ loop : Path.Homotopic.Quotient start.base start.base,
        phase.loopWinding loop start rfl = 0 :=
  ⟨zeroWinding_of_trivialMonodromy phase start,
    trivialMonodromy_of_zeroWinding phase start⟩

end ContinuousWrappedPhase

/-- The identity observable on the wrapped phase circle. -/
def identityWrappedPhase : ContinuousWrappedPhase PhaseCircle :=
  ContinuousMap.id PhaseCircle

/-- The positively oriented generator loop, traversing one full phase turn. -/
def phaseCircleGeneratorLoop : Path (0 : PhaseCircle) 0 where
  toFun t := canonicalLift (phaseFullTurn * (t : ℝ))
  continuous_toFun := continuous_canonicalLift.comp
    (continuous_const.mul continuous_subtype_val)
  source' := by
    simp [canonicalLift]
  target' := by
    change canonicalLift (phaseFullTurn * (1 : ℝ)) = 0
    simpa using canonicalLift_add_fullTurn_mul_int 0 1

/-- The zero-sheet lift over the generator loop's basepoint. -/
def phaseCircleGeneratorStart : PhaseCoverState identityWrappedPhase where
  base := 0
  unwrappedTime := 0
  projects := by rfl

private def phaseCircleGeneratorRealLift : C(I, ℝ) where
  toFun t := phaseFullTurn * (t : ℝ)
  continuous_toFun := continuous_const.mul continuous_subtype_val

private theorem phaseCircleGeneratorRealLift_eq_pathLift :
    phaseCircleGeneratorRealLift =
      identityWrappedPhase.pathLift phaseCircleGeneratorLoop
        phaseCircleGeneratorStart phaseCircleGeneratorLoop.source := by
  unfold ContinuousWrappedPhase.pathLift
  apply (canonicalLift_isCoveringMap.eq_liftPath_iff'
    (p := canonicalLift) _).2
  constructor
  · rfl
  · simp [phaseCircleGeneratorRealLift, phaseCircleGeneratorStart]

/-- The positively oriented phase-circle generator gains exactly one sheet. -/
@[simp]
theorem phaseCircleGeneratorLoop_winding :
    identityWrappedPhase.loopWinding
      (.mk phaseCircleGeneratorLoop) phaseCircleGeneratorStart rfl = 1 := by
  have htime :
      (identityWrappedPhase.transport (.mk phaseCircleGeneratorLoop)
        phaseCircleGeneratorStart rfl).unwrappedTime = phaseFullTurn := by
    rw [identityWrappedPhase.transport_mk_eq_pathTransport]
    change identityWrappedPhase.pathLift phaseCircleGeneratorLoop
      phaseCircleGeneratorStart _ 1 = phaseFullTurn
    rw [← phaseCircleGeneratorRealLift_eq_pathLift]
    simp [phaseCircleGeneratorRealLift]
  have hstartSheet : phaseCircleGeneratorStart.sheetNumber = 0 := by
    symm
    apply PhaseCoverState.sheetNumber_unique _ 0
    simp [phaseCircleGeneratorStart, identityWrappedPhase]
  have hendSheet :
      (identityWrappedPhase.transport (.mk phaseCircleGeneratorLoop)
        phaseCircleGeneratorStart rfl).sheetNumber = 1 := by
    symm
    apply PhaseCoverState.sheetNumber_unique _ 1
    rw [htime]
    simp [identityWrappedPhase]
  unfold ContinuousWrappedPhase.loopWinding
  rw [hendSheet, hstartSheet]
  omega

/-- A continuous, single-valued lift of a wrapped phase on the whole state
space. -/
structure ContinuousGlobalPhaseLift
    {State : Type u} [TopologicalSpace State]
    (phase : ContinuousWrappedPhase State) where
  lift : C(State, ℝ)
  projects : ∀ state, canonicalLift (lift state) = phase state

namespace ContinuousGlobalPhaseLift

variable {State : Type u} [TopologicalSpace State]
  {phase : ContinuousWrappedPhase State}

/-- The pullback-cover state selected by a global lift. -/
def coverState (lift : ContinuousGlobalPhaseLift phase) (state : State) :
    PhaseCoverState phase where
  base := state
  unwrappedTime := lift.lift state
  projects := lift.projects state

/-- Transport of a globally lifted phase is evaluation of that global lift at
the endpoint. -/
theorem transport_coverState (lift : ContinuousGlobalPhaseLift phase)
    {a b : State} (path : Path.Homotopic.Quotient a b) :
    phase.transport path (lift.coverState a) rfl = lift.coverState b := by
  induction path using Path.Homotopic.Quotient.ind with
  | mk path =>
      rw [phase.transport_mk_eq_pathTransport]
      apply PhaseCoverState.ext
      · exact path.target
      · let hstart : path 0 = (lift.coverState a).base := path.source
        change phase.pathLift path (lift.coverState a) hstart 1 = lift.lift b
        have hlift : lift.lift.comp path.toContinuousMap =
            phase.pathLift path (lift.coverState a) hstart := by
          unfold ContinuousWrappedPhase.pathLift
          apply (canonicalLift_isCoveringMap.eq_liftPath_iff'
            (p := canonicalLift) _).2
          constructor
          · funext t
            exact lift.projects (path t)
          · exact congrArg lift.lift path.source
        calc
          phase.pathLift path (lift.coverState a) hstart 1 =
              (lift.lift.comp path.toContinuousMap) 1 :=
            DFunLike.congr_fun hlift.symm 1
          _ = lift.lift b := by
            change lift.lift (path 1) = lift.lift b
            exact congrArg (fun state ↦ lift.lift state) path.target

/-- A continuous global lift forces every loop winding to vanish. -/
theorem loopWinding_eq_zero (lift : ContinuousGlobalPhaseLift phase)
    {a : State} (loop : Path.Homotopic.Quotient a a)
    (start : PhaseCoverState phase) (hbase : start.base = a) :
    phase.loopWinding loop start hbase = 0 := by
  rw [phase.loopWinding_start_independent loop start (lift.coverState a)
    hbase rfl]
  unfold ContinuousWrappedPhase.loopWinding
  rw [lift.transport_coverState]
  omega

/-- A certified nonzero winding obstructs every continuous global phase lift. -/
theorem not_nonempty_of_loopWinding_ne_zero
    {a : State} (phase : ContinuousWrappedPhase State)
    (loop : Path.Homotopic.Quotient a a)
    (start : PhaseCoverState phase) (hbase : start.base = a)
    (hwinding : phase.loopWinding loop start hbase ≠ 0) :
    ¬ Nonempty (ContinuousGlobalPhaseLift phase) := by
  rintro ⟨lift⟩
  exact hwinding (lift.loopWinding_eq_zero loop start hbase)

end ContinuousGlobalPhaseLift

/-- A global phase lift whose selected value at the designated basepoint is
exactly the supplied pullback-cover state. -/
structure BasedContinuousGlobalPhaseLift
    {State : Type u} [TopologicalSpace State]
    (phase : ContinuousWrappedPhase State)
    (start : PhaseCoverState phase) where
  globalLift : ContinuousGlobalPhaseLift phase
  at_start : globalLift.coverState start.base = start

namespace BasedContinuousGlobalPhaseLift

variable {State : Type u} [TopologicalSpace State]
  {phase : ContinuousWrappedPhase State}
  {start : PhaseCoverState phase}

/-- Forget the specified starting value while retaining the global lift. -/
def toContinuousGlobalPhaseLift
    (lift : BasedContinuousGlobalPhaseLift phase start) :
    ContinuousGlobalPhaseLift phase :=
  lift.globalLift

@[simp]
theorem toContinuousGlobalPhaseLift_coverState
    (lift : BasedContinuousGlobalPhaseLift phase start) :
    lift.toContinuousGlobalPhaseLift.coverState start.base = start :=
  lift.at_start

end BasedContinuousGlobalPhaseLift

/-- The identity map of the phase circle has no continuous real lift: the
generator loop has nonzero winding. -/
theorem identityWrappedPhase_no_globalLift :
    ¬ Nonempty (ContinuousGlobalPhaseLift identityWrappedPhase) := by
  apply ContinuousGlobalPhaseLift.not_nonempty_of_loopWinding_ne_zero
    identityWrappedPhase (.mk phaseCircleGeneratorLoop)
      phaseCircleGeneratorStart rfl
  simp

namespace ContinuousWrappedPhase

variable {State : Type u} [TopologicalSpace State]

/-- On a path-connected, locally path-connected state space, endpoint-
independent transport constructs a continuous global lift that takes the
prescribed value at the chosen basepoint. -/
theorem nonempty_basedGlobalLift_of_pathIndependentLiftCriterion
    [PathConnectedSpace State] [LocPathConnectedSpace State]
    (phase : ContinuousWrappedPhase State) (start : PhaseCoverState phase)
    (criterion : PathIndependentLiftCriterion phase start) :
    Nonempty (BasedContinuousGlobalPhaseLift phase start) := by
  have hexists :=
    canonicalLift_isCoveringMap.isLocalHomeomorph.existsUnique_continuousMap_lifts
        phase start.base start.unwrappedTime start.projects
        (fun path hstart ↦ ⟨phase.pathLift path start hstart,
          phase.pathLift_zero path start hstart,
          canonicalLift_isCoveringMap.liftPath_lifts
            (phase.alongPath path) start.unwrappedTime _⟩)
        (by
          intro first second liftFirst liftSecond
            firstStart secondStart liftFirstStart liftSecondStart
            liftFirstProjects liftSecondProjects sameTarget
          let firstPath : Path start.base (first 1) :=
            ⟨first, firstStart, rfl⟩
          let secondPath : Path start.base (first 1) :=
            ⟨second, secondStart, sameTarget.symm⟩
          have hLiftFirst :
              liftFirst = phase.pathLift first start firstStart := by
            unfold pathLift
            apply (canonicalLift_isCoveringMap.eq_liftPath_iff'
              (p := canonicalLift) _).2
            exact ⟨liftFirstProjects, liftFirstStart⟩
          have hLiftSecond :
              liftSecond = phase.pathLift second start secondStart := by
            unfold pathLift
            apply (canonicalLift_isCoveringMap.eq_liftPath_iff'
              (p := canonicalLift) _).2
            exact ⟨liftSecondProjects, liftSecondStart⟩
          have hend := congrArg PhaseCoverState.unwrappedTime
            (criterion.endpoint_independent
              (.mk firstPath) (.mk secondPath))
          rw [phase.transport_mk_eq_pathTransport,
            phase.transport_mk_eq_pathTransport] at hend
          change phase.pathLift first start firstStart 1 =
            phase.pathLift second start secondStart 1 at hend
          rw [← hLiftFirst, ← hLiftSecond] at hend
          exact hend)
  obtain ⟨lift, hlift, _⟩ := hexists
  let globalLift : ContinuousGlobalPhaseLift phase := {
    lift := lift
    projects := fun state ↦ congr_fun hlift.2 state
  }
  refine ⟨{
    globalLift := globalLift
    at_start := ?_
  }⟩
  apply PhaseCoverState.ext
  · rfl
  · exact hlift.1

/-- Forgetting the prescribed starting value recovers the earlier global-lift
existence result. -/
theorem nonempty_globalLift_of_pathIndependentLiftCriterion
    [PathConnectedSpace State] [LocPathConnectedSpace State]
    (phase : ContinuousWrappedPhase State) (start : PhaseCoverState phase)
    (criterion : PathIndependentLiftCriterion phase start) :
    Nonempty (ContinuousGlobalPhaseLift phase) := by
  obtain ⟨lift⟩ :=
    nonempty_basedGlobalLift_of_pathIndependentLiftCriterion
      phase start criterion
  exact ⟨lift.globalLift⟩

/-- Every continuous global lift makes transport path-independent from every
chosen point of the pullback cover. -/
theorem pathIndependentLiftCriterion_of_globalLift
    (phase : ContinuousWrappedPhase State)
    (lift : ContinuousGlobalPhaseLift phase)
    (start : PhaseCoverState phase) :
    PathIndependentLiftCriterion phase start :=
  pathIndependentLiftCriterion_of_trivialMonodromy phase start
    (trivialMonodromy_of_zeroWinding phase start fun loop ↦
      lift.loopWinding_eq_zero loop start rfl)

/-- With a prescribed lifted basepoint, a continuous global lift exists
exactly when every loop based there has zero winding. -/
theorem nonempty_basedGlobalLift_iff_zeroWinding
    [PathConnectedSpace State] [LocPathConnectedSpace State]
    (phase : ContinuousWrappedPhase State)
    (start : PhaseCoverState phase) :
    Nonempty (BasedContinuousGlobalPhaseLift phase start) ↔
      ∀ loop : Path.Homotopic.Quotient start.base start.base,
        phase.loopWinding loop start rfl = 0 := by
  constructor
  · rintro ⟨lift⟩ loop
    exact lift.globalLift.loopWinding_eq_zero loop start rfl
  · intro hzero
    exact nonempty_basedGlobalLift_of_pathIndependentLiftCriterion
      phase start
        (pathIndependentLiftCriterion_of_trivialMonodromy phase start
          (trivialMonodromy_of_zeroWinding phase start hzero))

/-- On a path-connected, locally path-connected state space, a global lift
exists exactly when path transport is independent of the chosen path from
some lifted basepoint. -/
theorem nonempty_globalLift_iff_exists_pathIndependentLiftCriterion
    [PathConnectedSpace State] [LocPathConnectedSpace State]
    (phase : ContinuousWrappedPhase State) :
    Nonempty (ContinuousGlobalPhaseLift phase) ↔
      ∃ start : PhaseCoverState phase,
        PathIndependentLiftCriterion phase start := by
  constructor
  · rintro ⟨lift⟩
    let base : State := Classical.choice inferInstance
    exact ⟨lift.coverState base,
      pathIndependentLiftCriterion_of_globalLift phase lift _⟩
  · rintro ⟨start, criterion⟩
    exact nonempty_globalLift_of_pathIndependentLiftCriterion
      phase start criterion

/-- On a path-connected, locally path-connected state space, a global phase
lift exists exactly when monodromy is trivial at one lifted basepoint. -/
theorem nonempty_globalLift_iff_exists_trivialMonodromy
    [PathConnectedSpace State] [LocPathConnectedSpace State]
    (phase : ContinuousWrappedPhase State) :
    Nonempty (ContinuousGlobalPhaseLift phase) ↔
      ∃ start : PhaseCoverState phase, TrivialMonodromyAt phase start := by
  constructor
  · rintro ⟨lift⟩
    let base : State := Classical.choice inferInstance
    refine ⟨lift.coverState base, ?_⟩
    exact trivialMonodromy_of_pathIndependentLiftCriterion phase _
      (pathIndependentLiftCriterion_of_globalLift phase lift _)
  · rintro ⟨start, htrivial⟩
    exact nonempty_globalLift_of_pathIndependentLiftCriterion phase start
      (pathIndependentLiftCriterion_of_trivialMonodromy
        phase start htrivial)

/-- Equivalent winding formulation of the global lifting criterion.  The
chosen start specifies a sheet, while the zero-winding property itself is
sheet-independent. -/
theorem nonempty_globalLift_iff_exists_zeroWinding
    [PathConnectedSpace State] [LocPathConnectedSpace State]
    (phase : ContinuousWrappedPhase State) :
    Nonempty (ContinuousGlobalPhaseLift phase) ↔
      ∃ start : PhaseCoverState phase,
        ∀ loop : Path.Homotopic.Quotient start.base start.base,
          phase.loopWinding loop start rfl = 0 := by
  rw [nonempty_globalLift_iff_exists_trivialMonodromy]
  constructor
  · rintro ⟨start, htrivial⟩
    exact ⟨start, zeroWinding_of_trivialMonodromy phase start htrivial⟩
  · rintro ⟨start, hzero⟩
    exact ⟨start, trivialMonodromy_of_zeroWinding phase start hzero⟩

end ContinuousWrappedPhase

/-- An observable on lifted phase states factors through the base projection
when it depends only on the underlying state and not on the chosen sheet. -/
def FactorsThroughBase
    {State : Type u} {Observable : Type v}
    {phase : State → PhaseCircle}
    (observable : PhaseCoverState phase → Observable) : Prop :=
  ∃ baseObservable : State → Observable,
    ∀ lifted, observable lifted = baseObservable lifted.base

/-- Every observable that factors through the base is invariant under deck
transformations. -/
theorem FactorsThroughBase.deckShift
    {State : Type u} {Observable : Type v}
    {phase : State → PhaseCircle}
    {observable : PhaseCoverState phase → Observable}
    (hfactor : FactorsThroughBase observable)
    (k : ℤ) (lifted : PhaseCoverState phase) :
    observable (PhaseCoverState.deckShift k lifted) = observable lifted := by
  obtain ⟨baseObservable, hbase⟩ := hfactor
  rw [hbase, hbase]
  rfl

/-- A base-factorized observable cannot distinguish different sheets and is
therefore not injective on the phase pullback cover. -/
theorem FactorsThroughBase.not_injective
    {State : Type u} {Observable : Type v}
    {phase : State → PhaseCircle}
    {observable : PhaseCoverState phase → Observable}
    (hfactor : FactorsThroughBase observable)
    (lifted : PhaseCoverState phase) {k : ℤ} (hk : k ≠ 0) :
    ¬ Function.Injective observable := by
  intro hinjective
  have heq := hinjective (hfactor.deckShift k lifted)
  exact hk ((PhaseCoverState.deckShift_eq_self_iff k lifted).mp heq)

/-- The unwrapped coordinate cannot be reconstructed from the base state:
different sheets lie over the same base but have different real times. -/
theorem unwrappedTime_not_factorsThroughBase
    {State : Type u} {phase : State → PhaseCircle}
    (lifted : PhaseCoverState phase) :
    ¬ FactorsThroughBase
      (fun state : PhaseCoverState phase ↦ state.unwrappedTime) := by
  intro hfactor
  have heq := hfactor.deckShift 1 lifted
  simp only [PhaseCoverState.deckShift_unwrappedTime, Int.cast_one] at heq
  linarith [phaseFullTurn_pos]

/-- An observable on lifted phase states factors algebraically through the
wrapped phase if it forgets the lift before evaluation. -/
def FactorsThroughWrappedPhase
    {State : Type u} {Observable : Type v}
    {phase : State → PhaseCircle}
    (observable : PhaseCoverState phase → Observable) : Prop :=
  ∃ wrappedObservable : PhaseCircle → Observable,
    ∀ state, observable state = wrappedObservable (phase state.base)

/-- Every algebraically factorized observable is deck invariant. -/
theorem FactorsThroughWrappedPhase.deckShift
    {State : Type u} {Observable : Type v}
    {phase : State → PhaseCircle}
    {observable : PhaseCoverState phase → Observable}
    (hfactor : FactorsThroughWrappedPhase observable)
    (k : ℤ) (state : PhaseCoverState phase) :
    observable (PhaseCoverState.deckShift k state) = observable state := by
  obtain ⟨wrapped, hwrapped⟩ := hfactor
  rw [hwrapped, hwrapped]
  rfl

/-- Algebraic factorization through wrapped phase cannot be injective on the
phase pullback cover. -/
theorem FactorsThroughWrappedPhase.not_injective
    {State : Type u} {Observable : Type v}
    {phase : State → PhaseCircle}
    {observable : PhaseCoverState phase → Observable}
    (hfactor : FactorsThroughWrappedPhase observable)
    (state : PhaseCoverState phase) {k : ℤ} (hk : k ≠ 0) :
    ¬ Function.Injective observable := by
  intro hinjective
  have heq := hinjective (hfactor.deckShift k state)
  exact hk ((PhaseCoverState.deckShift_eq_self_iff k state).mp heq)

/-- In particular, the unwrapped coordinate itself cannot be reconstructed
algebraically from wrapped phase alone. -/
theorem unwrappedTime_not_factorsThroughWrappedPhase
    {State : Type u} {phase : State → PhaseCircle}
    (state : PhaseCoverState phase) :
    ¬ FactorsThroughWrappedPhase
      (fun lifted : PhaseCoverState phase ↦ lifted.unwrappedTime) := by
  intro hfactor
  have heq := hfactor.deckShift 1 state
  simp only [PhaseCoverState.deckShift_unwrappedTime, Int.cast_one] at heq
  linarith [phaseFullTurn_pos]

/-- A trajectory in a state space whose lifted phase samples have strictly
increasing unwrapped time.  The lifted samples retain their actual base
states instead of identifying the base with the tick type. -/
structure ProgressingPhaseTrajectory
    {State : Type u} (phase : State → PhaseCircle)
    (Tick : Type v) [Preorder Tick] where
  liftedState : Tick → PhaseCoverState phase
  progresses : StrictMono (fun tick ↦ (liftedState tick).unwrappedTime)

namespace ProgressingPhaseTrajectory

variable {State : Type u} {phase : State → PhaseCircle}
  {Tick : Type v} [Preorder Tick]

/-- The underlying state-space trajectory. -/
def baseTrajectory (trajectory : ProgressingPhaseTrajectory phase Tick) :
    Tick → State :=
  fun tick ↦ (trajectory.liftedState tick).base

/-- Wrapped-phase samples along the underlying trajectory. -/
def wrappedPhase (trajectory : ProgressingPhaseTrajectory phase Tick) :
    Tick → PhaseCircle :=
  fun tick ↦ phase (trajectory.baseTrajectory tick)

/-- Real lifted phase samples along the trajectory. -/
def unwrappedTime (trajectory : ProgressingPhaseTrajectory phase Tick) :
    Tick → ℝ :=
  fun tick ↦ (trajectory.liftedState tick).unwrappedTime

/-- Compatibility name for the stored lifted sample. -/
def coverState (trajectory : ProgressingPhaseTrajectory phase Tick)
    (tick : Tick) : PhaseCoverState phase :=
  trajectory.liftedState tick

@[simp]
theorem coverState_base
    (trajectory : ProgressingPhaseTrajectory phase Tick) (tick : Tick) :
    (trajectory.coverState tick).base = trajectory.baseTrajectory tick :=
  rfl

@[simp]
theorem coverState_unwrappedTime
    (trajectory : ProgressingPhaseTrajectory phase Tick) (tick : Tick) :
    (trajectory.coverState tick).unwrappedTime =
      trajectory.unwrappedTime tick :=
  rfl

/-- Every stored lifted sample projects to the wrapped phase of its actual
base state. -/
theorem projects (trajectory : ProgressingPhaseTrajectory phase Tick)
    (tick : Tick) :
    canonicalLift (trajectory.unwrappedTime tick) =
      trajectory.wrappedPhase tick :=
  (trajectory.liftedState tick).projects

/-- Every progressing lifted trajectory determines an `InternalPhaseClock`. -/
def toInternalPhaseClock
    (trajectory : ProgressingPhaseTrajectory phase Tick) :
    InternalPhaseClock Tick where
  normalizedPhase := fun tick ↦
    PhaseCoverState.normalizedRepresentative (trajectory.wrappedPhase tick)
  normalizedPhase_nonneg := fun _ ↦
    PhaseCoverState.normalizedRepresentative_nonneg _
  normalizedPhase_lt_fullTurn := fun _ ↦
    PhaseCoverState.normalizedRepresentative_lt_fullTurn _
  winding := fun tick ↦ (trajectory.coverState tick).sheetNumber
  unwrappedTime := trajectory.unwrappedTime
  unwrap := fun tick ↦ (trajectory.coverState tick).unwrap
  progresses := trajectory.progresses

@[simp]
theorem toInternalPhaseClock_unwrappedTime
    (trajectory : ProgressingPhaseTrajectory phase Tick) (tick : Tick) :
    trajectory.toInternalPhaseClock.unwrappedTime tick =
      trajectory.unwrappedTime tick :=
  rfl

@[simp]
theorem toInternalPhaseClock_winding
    (trajectory : ProgressingPhaseTrajectory phase Tick) (tick : Tick) :
    trajectory.toInternalPhaseClock.winding tick =
      (trajectory.coverState tick).sheetNumber :=
  rfl

end ProgressingPhaseTrajectory

/-- A periodic trajectory in a state space, together with a real lift of its
wrapped phase samples.  Periodicity is imposed on the underlying base
trajectory, not merely on the wrapped phase values. -/
structure PeriodicPhaseLift (State : Type u) (Tick : Type v) where
  wrappedPhase : State → PhaseCircle
  baseTrajectory : Tick → State
  unwrappedTime : Tick → ℝ
  periodShift : Tick → Tick
  windingPerPeriod : ℤ
  projects : ∀ tick,
    canonicalLift (unwrappedTime tick) =
      wrappedPhase (baseTrajectory tick)
  base_periodic : ∀ tick,
    baseTrajectory (periodShift tick) = baseTrajectory tick
  unwrapped_periodic : ∀ tick,
    unwrappedTime (periodShift tick) =
      unwrappedTime tick + phaseFullTurn * (windingPerPeriod : ℝ)

namespace PeriodicPhaseLift

variable {State : Type u} {Tick : Type v}

/-- Wrapped-phase samples induced by the base trajectory. -/
def wrappedSample (lift : PeriodicPhaseLift State Tick) (tick : Tick) :
    PhaseCircle :=
  lift.wrappedPhase (lift.baseTrajectory tick)

/-- Lifted samples in the phase pullback cover. -/
def coverState (lift : PeriodicPhaseLift State Tick) (tick : Tick) :
    PhaseCoverState lift.wrappedPhase where
  base := lift.baseTrajectory tick
  unwrappedTime := lift.unwrappedTime tick
  projects := lift.projects tick

@[simp]
theorem coverState_base
    (lift : PeriodicPhaseLift State Tick) (tick : Tick) :
    (lift.coverState tick).base = lift.baseTrajectory tick :=
  rfl

@[simp]
theorem coverState_unwrappedTime
    (lift : PeriodicPhaseLift State Tick) (tick : Tick) :
    (lift.coverState tick).unwrappedTime = lift.unwrappedTime tick :=
  rfl

@[simp]
theorem wrappedSample_periodShift
    (lift : PeriodicPhaseLift State Tick) (tick : Tick) :
    lift.wrappedSample (lift.periodShift tick) =
      lift.wrappedSample tick := by
  simp only [wrappedSample, lift.base_periodic]

/-- The underlying base point is periodic. -/
@[simp]
theorem coverState_periodShift_base
    (lift : PeriodicPhaseLift State Tick) (tick : Tick) :
    (lift.coverState (lift.periodShift tick)).base =
      (lift.coverState tick).base :=
  lift.base_periodic tick

/-- Period advancement is exactly the deck transformation selected by the
period winding. -/
theorem coverState_periodShift
    (lift : PeriodicPhaseLift State Tick) (tick : Tick) :
    lift.coverState (lift.periodShift tick) =
      PhaseCoverState.deckShift lift.windingPerPeriod (lift.coverState tick) := by
  apply PhaseCoverState.ext
  · exact lift.base_periodic tick
  · exact lift.unwrapped_periodic tick

/-- A nonzero period winding gives distinct lifted samples over the same
underlying base state. -/
theorem coverState_periodShift_ne
    (lift : PeriodicPhaseLift State Tick) (tick : Tick)
    (hwinding : lift.windingPerPeriod ≠ 0) :
    lift.coverState (lift.periodShift tick) ≠ lift.coverState tick := by
  intro h
  have hdeck :
      PhaseCoverState.deckShift lift.windingPerPeriod
          (lift.coverState tick) = lift.coverState tick :=
    (lift.coverState_periodShift tick).symm.trans h
  exact hwinding
    ((PhaseCoverState.deckShift_eq_self_iff _ _).mp hdeck)

/-- A nonzero period winding changes the real lifted sample. -/
theorem unwrappedTime_periodShift_ne
    (lift : PeriodicPhaseLift State Tick) (tick : Tick)
    (hwinding : lift.windingPerPeriod ≠ 0) :
    lift.unwrappedTime (lift.periodShift tick) ≠ lift.unwrappedTime tick := by
  exact fun heq ↦
    lift.coverState_periodShift_ne tick hwinding
      (PhaseCoverState.ext (lift.base_periodic tick) heq)

/-- A positive winding per period strictly advances unwrapped time. -/
theorem unwrappedTime_lt_periodShift
    (lift : PeriodicPhaseLift State Tick) (tick : Tick)
    (hwinding : 0 < lift.windingPerPeriod) :
    lift.unwrappedTime tick < lift.unwrappedTime (lift.periodShift tick) := by
  rw [lift.unwrapped_periodic]
  have hcast : 0 < (lift.windingPerPeriod : ℝ) := by exact_mod_cast hwinding
  nlinarith [phaseFullTurn_pos]

end PeriodicPhaseLift

end

end ConeGauge
end LeanPlayground

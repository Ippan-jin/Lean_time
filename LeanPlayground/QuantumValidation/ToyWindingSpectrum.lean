/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.QuantumValidation.MatrixSpectrum2
import LeanPlayground.QuantumValidation.WindingPseudoEntropyBridge
import LeanPlayground.QuantumValidation.PhotonicImaginaryGaugeBridge
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# A winding-resolved complex two-value toy spectrum

This module packages the trace-one spectrum

`lambda₁ = a + i b`, `lambda₂ = 1 - a - i b`

as both abstract spectral data and a concrete diagonal two-by-two operator.
The open right-half-plane supplies one fixed logarithm branch when
`0 < a < 1`.  Integral history is represented by the common branch choice
`shift (-w)`, giving the exact formula

`S(a,b,w) = H_C(a,b) + w * 2πi`.

The second half of the file realizes the same convention as a two-chart
local phase atlas and as a periodic trajectory indexed by `ℤ`.
-/

namespace LeanPlayground
namespace QuantumValidation
namespace ToyWindingSpectrum

noncomputable section

open ConeGauge Matrix
open scoped ComplexConjugate Matrix

/-! ## Complex spectrum and its matrix realization -/

/-- The two real parameters of the trace-one complex toy spectrum. -/
structure ComplexToyPoint where
  a : ℝ
  b : ℝ
  deriving DecidableEq

namespace ComplexToyPoint

/-- First spectral value `a + ib`. -/
def first (point : ComplexToyPoint) : ℂ :=
  (point.a : ℂ) + Complex.I * (point.b : ℂ)

/-- Second spectral value `1 - a - ib`. -/
def second (point : ComplexToyPoint) : ℂ :=
  ((1 - point.a : ℝ) : ℂ) - Complex.I * (point.b : ℂ)

/-- The associated trace-one reduced spectrum. -/
def spectrum (point : ComplexToyPoint) : ReducedSpectrum2 where
  first := point.first
  second := point.second
  trace_one := by simp [first, second]

@[simp]
theorem spectrum_first (point : ComplexToyPoint) :
    point.spectrum.first = point.first :=
  rfl

@[simp]
theorem spectrum_second (point : ComplexToyPoint) :
    point.spectrum.second = point.second :=
  rfl

/-- Orientation reversal conjugates the imaginary parameter. -/
def reverse (point : ComplexToyPoint) : ComplexToyPoint where
  a := point.a
  b := -point.b

@[simp]
theorem reverse_a (point : ComplexToyPoint) : point.reverse.a = point.a :=
  rfl

@[simp]
theorem reverse_b (point : ComplexToyPoint) : point.reverse.b = -point.b :=
  rfl

@[simp]
theorem reverse_reverse (point : ComplexToyPoint) : point.reverse.reverse = point := by
  cases point
  simp [reverse]

@[simp]
theorem reverse_first (point : ComplexToyPoint) :
    point.reverse.first = star point.first := by
  simp [first, reverse]

@[simp]
theorem reverse_second (point : ComplexToyPoint) :
    point.reverse.second = star point.second := by
  simp [second, reverse]

@[simp]
theorem reverse_spectrum (point : ComplexToyPoint) :
    point.reverse.spectrum = point.spectrum.conjugate := by
  ext <;> simp

/- Compatibility with the pre-existing smooth non-EP family. -/

@[simp]
theorem first_eq_smoothFirst (point : ComplexToyPoint) :
    point.first =
      PhotonicImaginaryGaugeBridge.smoothFirst point.a point.b :=
  rfl

@[simp]
theorem second_eq_smoothSecond (point : ComplexToyPoint) :
    point.second =
      PhotonicImaginaryGaugeBridge.smoothSecond point.a point.b :=
  rfl

@[simp]
theorem spectrum_eq_smoothSpectrum (point : ComplexToyPoint) :
    point.spectrum =
      PhotonicImaginaryGaugeBridge.smoothSpectrum point.a point.b := by
  ext <;> rfl

end ComplexToyPoint

/-- A toy point whose two eigenvalues lie in the open right half-plane. -/
structure RightHalfPlaneToyPoint extends ComplexToyPoint where
  a_pos : 0 < a
  a_lt_one : a < 1

namespace RightHalfPlaneToyPoint

@[simp]
theorem first_re (point : RightHalfPlaneToyPoint) :
    point.toComplexToyPoint.first.re = point.a := by
  simp [ComplexToyPoint.first]

@[simp]
theorem second_re (point : RightHalfPlaneToyPoint) :
    point.toComplexToyPoint.second.re = 1 - point.a := by
  simp [ComplexToyPoint.second]

/-- Both values are valid on the right-half-plane logarithm branch. -/
theorem spectrum_inDomain (point : RightHalfPlaneToyPoint) :
    point.toComplexToyPoint.spectrum.InDomain LogBranch.rightHalfPlane := by
  constructor
  · change 0 < point.toComplexToyPoint.first.re
    rw [first_re]
    exact point.a_pos
  · change 0 < point.toComplexToyPoint.second.re
    rw [second_re]
    exact sub_pos.mpr point.a_lt_one

end RightHalfPlaneToyPoint

/-- The concrete diagonal reduced transition operator. -/
def complexToyOperator (point : ComplexToyPoint) : ReducedOperator2 :=
  !![point.first, 0;
     0, point.second]

@[simp]
theorem complexToyOperator_trace (point : ComplexToyPoint) :
    (complexToyOperator point).trace = 1 := by
  simp [complexToyOperator, ComplexToyPoint.first, ComplexToyPoint.second,
    Matrix.trace_fin_two]

@[simp]
theorem complexToyOperator_det (point : ComplexToyPoint) :
    (complexToyOperator point).det = point.first * point.second := by
  simp [complexToyOperator, Matrix.det_fin_two]

/-- Complete proof that the two displayed values are exactly the eigenvalues. -/
def complexToySpectrumWitness (point : ComplexToyPoint) :
    SpectrumWitness2 (complexToyOperator point) :=
  SpectrumWitness2.ofTraceDet
    (complexToyOperator point) point.first point.second
    point.spectrum.trace_one
    (complexToyOperator_trace point)
    (complexToyOperator_det point)

@[simp]
theorem complexToySpectrumWitness_values (point : ComplexToyPoint) :
    (complexToySpectrumWitness point).values = point.spectrum := by
  apply ReducedSpectrum2.ext <;> rfl

/-- Exact eigenvalue exhaustion, including the repeated-root case. -/
theorem complexToyOperator_hasEigenvalue_iff
    (point : ComplexToyPoint) (z : ℂ) :
    (SpectrumWitness2.matrixEnd (complexToyOperator point)).HasEigenvalue z ↔
      z = point.first ∨ z = point.second := by
  simpa [complexToySpectrumWitness] using
    (complexToySpectrumWitness point).hasEigenvalue_iff z

/-- Reversal of `b` is entrywise complex conjugation of the operator. -/
@[simp]
theorem complexToyOperator_reverse (point : ComplexToyPoint) :
    complexToyOperator point.reverse = (complexToyOperator point).map star := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexToyOperator, ComplexToyPoint.first, ComplexToyPoint.second]

/-- A nonzero imaginary parameter makes the diagonal toy operator non-Hermitian. -/
theorem complexToyOperator_not_isHermitian
    (point : ComplexToyPoint) (hb : point.b ≠ 0) :
    ¬ (complexToyOperator point).IsHermitian := by
  intro hHermitian
  have hdiag := hHermitian.apply (0 : Fin 2) (0 : Fin 2)
  have him := congrArg Complex.im hdiag
  simp [complexToyOperator, ComplexToyPoint.first] at him
  exact hb (by linarith)

/-! ## Fixed-branch and winding-resolved pseudo entropy -/

/-- Fixed-right-half-plane-branch complex binary entropy. -/
def complexBinaryEntropy (point : ComplexToyPoint) : ℂ :=
  spectralPseudoEntropy LogBranch.rightHalfPlane point.spectrum

theorem complexBinaryEntropy_eq (point : ComplexToyPoint) :
    complexBinaryEntropy point =
      -(point.first * Complex.log point.first +
        point.second * Complex.log point.second) :=
  rfl

/-- Reversal conjugates the fixed-branch complex entropy. -/
theorem complexBinaryEntropy_reverse (point : RightHalfPlaneToyPoint) :
    complexBinaryEntropy point.toComplexToyPoint.reverse =
      star (complexBinaryEntropy point.toComplexToyPoint) := by
  change
    spectralPseudoEntropy LogBranch.rightHalfPlane
        point.toComplexToyPoint.reverse.spectrum =
      star (spectralPseudoEntropy LogBranch.rightHalfPlane
        point.toComplexToyPoint.spectrum)
  rw [ComplexToyPoint.reverse_spectrum]
  apply spectralPseudoEntropy_conj
  · apply LogBranch.rightHalfPlane_conjugationCompatible
    change 0 < point.toComplexToyPoint.first.re
    rw [RightHalfPlaneToyPoint.first_re]
    exact point.a_pos
  · apply LogBranch.rightHalfPlane_conjugationCompatible
    change 0 < point.toComplexToyPoint.second.re
    rw [RightHalfPlaneToyPoint.second_re]
    exact sub_pos.mpr point.a_lt_one

/-- Ordinary real binary entropy. -/
def binaryEntropy (p : ℝ) : ℝ :=
  -p * Real.log p - (1 - p) * Real.log (1 - p)

/-- On the real interior of the simplex, complex binary entropy is real. -/
theorem complexBinaryEntropy_real
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    complexBinaryEntropy ⟨p, 0⟩ = (binaryEntropy p : ℂ) := by
  rw [complexBinaryEntropy_eq]
  simp only [ComplexToyPoint.first, ComplexToyPoint.second, Complex.ofReal_zero,
    mul_zero, add_zero, sub_zero]
  rw [← Complex.ofReal_log hp.le]
  rw [← Complex.ofReal_log (sub_nonneg.mpr hp1.le)]
  simp [binaryEntropy]
  ring

/-- Winding `w` selects the common logarithm branch `shift (-w)`. -/
def windingPseudoEntropy (point : ComplexToyPoint) (w : ℤ) : ℂ :=
  spectralPseudoEntropy (LogBranch.rightHalfPlane.shift (-w)) point.spectrum

/-- A common branch shift has the fixed sign `S[k] = S[0] - k * 2πi`. -/
theorem complexBinaryEntropy_commonBranchShift
    (point : ComplexToyPoint) (k : ℤ) :
    spectralPseudoEntropy (LogBranch.rightHalfPlane.shift k) point.spectrum =
      complexBinaryEntropy point - (k : ℂ) * LogBranch.twoPiI :=
  spectralPseudoEntropy_shift LogBranch.rightHalfPlane k point.spectrum

/-- Exact closed form for the winding-resolved pseudo entropy. -/
theorem windingPseudoEntropy_eq (point : ComplexToyPoint) (w : ℤ) :
    windingPseudoEntropy point w =
      complexBinaryEntropy point + (w : ℂ) * LogBranch.twoPiI := by
  rw [windingPseudoEntropy, spectralPseudoEntropy_shift]
  change complexBinaryEntropy point - ((-w : ℤ) : ℂ) * LogBranch.twoPiI = _
  push_cast
  ring

@[simp]
theorem windingPseudoEntropy_re (point : ComplexToyPoint) (w : ℤ) :
    (windingPseudoEntropy point w).re = (complexBinaryEntropy point).re := by
  rw [windingPseudoEntropy_eq]
  simp [LogBranch.twoPiI]

@[simp]
theorem windingPseudoEntropy_im (point : ComplexToyPoint) (w : ℤ) :
    (windingPseudoEntropy point w).im =
      (complexBinaryEntropy point).im + phaseFullTurn * (w : ℝ) := by
  rw [windingPseudoEntropy_eq]
  simp [LogBranch.twoPiI, phaseFullTurn]
  ring

/-- The real binary subfamily has the advertised `H(p) + 2πiw` form. -/
theorem windingPseudoEntropy_real_eq
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (w : ℤ) :
    windingPseudoEntropy ⟨p, 0⟩ w =
      (binaryEntropy p : ℂ) + (w : ℂ) * LogBranch.twoPiI := by
  rw [windingPseudoEntropy_eq, complexBinaryEntropy_real hp hp1]

@[simp]
theorem windingPseudoEntropy_real_re
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (w : ℤ) :
    (windingPseudoEntropy ⟨p, 0⟩ w).re = binaryEntropy p := by
  rw [windingPseudoEntropy_real_eq hp hp1]
  simp [LogBranch.twoPiI]

@[simp]
theorem windingPseudoEntropy_real_im
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (w : ℤ) :
    (windingPseudoEntropy ⟨p, 0⟩ w).im = phaseFullTurn * (w : ℝ) := by
  rw [windingPseudoEntropy_real_eq hp hp1]
  simp [LogBranch.twoPiI, phaseFullTurn]
  ring

/-- Simultaneous reversal of imaginary parameter and history conjugates entropy. -/
theorem windingPseudoEntropy_reverse
    (point : RightHalfPlaneToyPoint) (w : ℤ) :
    windingPseudoEntropy point.toComplexToyPoint.reverse (-w) =
      star (windingPseudoEntropy point.toComplexToyPoint w) := by
  rw [windingPseudoEntropy_eq, windingPseudoEntropy_eq,
    complexBinaryEntropy_reverse point]
  simp [LogBranch.twoPiI]

/-- The real part is even under `(b,w) -> (-b,-w)`. -/
theorem windingPseudoEntropy_reverse_re
    (point : RightHalfPlaneToyPoint) (w : ℤ) :
    (windingPseudoEntropy point.toComplexToyPoint.reverse (-w)).re =
      (windingPseudoEntropy point.toComplexToyPoint w).re := by
  rw [windingPseudoEntropy_reverse point w]
  simp

/-- The imaginary part is odd under `(b,w) -> (-b,-w)`. -/
theorem windingPseudoEntropy_reverse_im
    (point : RightHalfPlaneToyPoint) (w : ℤ) :
    (windingPseudoEntropy point.toComplexToyPoint.reverse (-w)).im =
      -(windingPseudoEntropy point.toComplexToyPoint w).im := by
  rw [windingPseudoEntropy_reverse point w]
  simp

/-- For a real spectrum with zero initial history, reversing the integer tick
conjugates the winding-resolved pseudo entropy. -/
theorem windingPseudoEntropy_real_neg_tick
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (step tick : ℤ) :
    windingPseudoEntropy ⟨p, 0⟩ (step * (-tick)) =
      star (windingPseudoEntropy ⟨p, 0⟩ (step * tick)) := by
  let point : RightHalfPlaneToyPoint :=
    { a := p
      b := 0
      a_pos := hp
      a_lt_one := hp1 }
  have h := windingPseudoEntropy_reverse point (step * tick)
  simpa [point, ComplexToyPoint.reverse] using h

/-! ## Two local phase charts -/

/-- Integral labels of the two local representatives. -/
def toyPatchOffset : Bool → ℤ
  | false => 0
  | true => -1

/-- Two representatives of the wrapped imaginary pseudo-entropy phase. -/
def toyPhaseAtlas : LocalPhaseAtlas RightHalfPlaneToyPoint Bool where
  domain := fun _ ↦ Set.univ
  covers := fun state ↦ ⟨false, Set.mem_univ state⟩
  wrappedPhase := fun point ↦
    canonicalLift (complexBinaryEntropy point.toComplexToyPoint).im
  localLift := fun patch point ↦
    (complexBinaryEntropy point.1.toComplexToyPoint).im +
      phaseFullTurn * (toyPatchOffset patch : ℝ)
  localLift_projects := by
    intro patch point
    exact canonicalLift_add_fullTurn_mul_int
      (complexBinaryEntropy point.1.toComplexToyPoint).im
      (toyPatchOffset patch)
  transition := fun i j _ ↦ toyPatchOffset j - toyPatchOffset i
  lift_change := by
    intro i j state hi hj
    push_cast
    ring

/-- Every toy point belongs to either chart. -/
def toyPhaseAtlasMem (point : RightHalfPlaneToyPoint) (patch : Bool) :
    point ∈ toyPhaseAtlas.domain patch := by
  simp [toyPhaseAtlas]

@[simp]
theorem toyPhaseAtlas_transition_false_true (point : RightHalfPlaneToyPoint) :
    toyPhaseAtlas.transition false true point = -1 := by
  norm_num [toyPhaseAtlas, toyPatchOffset]

/-- Chart `i` uses the logarithm branch shifted by `-c_i`. -/
def toyPatchBranch (patch : Bool) : LogBranch :=
  LogBranch.rightHalfPlane.shift (-toyPatchOffset patch)

/-- Spectral realization of the two-patch complex toy atlas. -/
def toyPhaseAtlasRealization :
    PseudoEntropyPhaseAtlasRealization toyPhaseAtlas where
  spectrum := fun point ↦ point.toComplexToyPoint.spectrum
  branch := toyPatchBranch
  inDomain := by
    intro patch point hpoint
    exact (ReducedSpectrum2.inDomain_shift_iff
      LogBranch.rightHalfPlane (-toyPatchOffset patch)
      point.toComplexToyPoint.spectrum).2 point.spectrum_inDomain
  localLift_eq_entropy_im := by
    intro patch point hpoint
    change
      (complexBinaryEntropy point.toComplexToyPoint).im +
          phaseFullTurn * (toyPatchOffset patch : ℝ) =
        (spectralPseudoEntropy
          (LogBranch.rightHalfPlane.shift (-toyPatchOffset patch))
          point.toComplexToyPoint.spectrum).im
    rw [spectralPseudoEntropy_shift_im]
    change _ = (complexBinaryEntropy point.toComplexToyPoint).im -
      ((-toyPatchOffset patch : ℤ) : ℝ) * (2 * Real.pi)
    simp [phaseFullTurn]
    ring
  branch_change_first := by
    intro i j point hi hj
    simp only [toyPatchBranch, LogBranch.shift_value, toyPhaseAtlas]
    push_cast
    ring
  branch_change_second := by
    intro i j point hi hj
    simp only [toyPatchBranch, LogBranch.shift_value, toyPhaseAtlas]
    push_cast
    ring

/-- Closed form of the atlas's unwrapped real coordinate. -/
theorem toyAtlas_unwrappedTime_eq (state : AtlasLiftedState toyPhaseAtlas) :
    state.unwrappedTime =
      (complexBinaryEntropy state.base.toComplexToyPoint).im +
        phaseFullTurn *
          ((toyPatchOffset state.patch + state.winding : ℤ) : ℝ) := by
  simp only [AtlasLiftedState.unwrappedTime, toyPhaseAtlas]
  push_cast
  ring

/-- Closed form of the fully sheet-corrected atlas pseudo entropy. -/
theorem toyAtlas_pseudoEntropy_eq (state : AtlasLiftedState toyPhaseAtlas) :
    toyPhaseAtlasRealization.pseudoEntropy state =
      complexBinaryEntropy state.base.toComplexToyPoint +
        ((toyPatchOffset state.patch + state.winding : ℤ) : ℂ) *
          LogBranch.twoPiI := by
  simp only [PseudoEntropyPhaseAtlasRealization.pseudoEntropy,
    PseudoEntropyPhaseAtlasRealization.selectedBranch,
    toyPhaseAtlasRealization, toyPatchBranch]
  rw [spectralPseudoEntropy_shift, spectralPseudoEntropy_shift]
  change
    complexBinaryEntropy state.base.toComplexToyPoint -
          ((-toyPatchOffset state.patch : ℤ) : ℂ) * LogBranch.twoPiI -
        ((-state.winding : ℤ) : ℂ) * LogBranch.twoPiI = _
  push_cast
  ring

/-- A zero-sheet presentation in the lower-offset (`false`) chart. -/
def falsePatchState (point : RightHalfPlaneToyPoint) :
    AtlasLiftedState toyPhaseAtlas where
  base := point
  patch := false
  mem_domain := toyPhaseAtlasMem point false
  winding := 0

/-- Reexpress the same lifted state in the chart one turn below. -/
def truePatchState (point : RightHalfPlaneToyPoint) :
    AtlasLiftedState toyPhaseAtlas :=
  (falsePatchState point).changePatch true (toyPhaseAtlasMem point true)

@[simp]
theorem truePatchState_winding (point : RightHalfPlaneToyPoint) :
    (truePatchState point).winding = 1 := by
  norm_num [truePatchState, falsePatchState, AtlasLiftedState.changePatch,
    toyPhaseAtlas, toyPatchOffset]

/-- The patch offset and winding correction select the same logarithm values. -/
theorem truePatchState_selectedBranch_value
    (point : RightHalfPlaneToyPoint) (z : ℂ) :
    (toyPhaseAtlasRealization.selectedBranch (truePatchState point)).value z =
      (toyPhaseAtlasRealization.selectedBranch (falsePatchState point)).value z := by
  simp [PseudoEntropyPhaseAtlasRealization.selectedBranch,
    truePatchState, falsePatchState, AtlasLiftedState.changePatch,
    toyPhaseAtlasRealization, toyPatchBranch, toyPhaseAtlas, toyPatchOffset]

/-- Local lift drops by one turn under `false -> true`. -/
theorem truePatchState_localLift (point : RightHalfPlaneToyPoint) :
    toyPhaseAtlas.localLift true
        ⟨point, toyPhaseAtlasMem point true⟩ =
      toyPhaseAtlas.localLift false
          ⟨point, toyPhaseAtlasMem point false⟩ - phaseFullTurn := by
  simp [toyPhaseAtlas, toyPatchOffset]
  ring_nf

/-- Patch change preserves the represented phase-cover state. -/
theorem truePatchState_phaseCover (point : RightHalfPlaneToyPoint) :
    (truePatchState point).toPhaseCover =
      (falsePatchState point).toPhaseCover :=
  (falsePatchState point).toPhaseCover_changePatch
    true (toyPhaseAtlasMem point true)

/-- Patch change preserves unwrapped time. -/
theorem truePatchState_unwrappedTime (point : RightHalfPlaneToyPoint) :
    (truePatchState point).unwrappedTime =
      (falsePatchState point).unwrappedTime :=
  (falsePatchState point).unwrappedTime_changePatch
    true (toyPhaseAtlasMem point true)

/-- Patch change preserves the full complex pseudo entropy. -/
theorem truePatchState_pseudoEntropy (point : RightHalfPlaneToyPoint) :
    toyPhaseAtlasRealization.pseudoEntropy (truePatchState point) =
      toyPhaseAtlasRealization.pseudoEntropy (falsePatchState point) :=
  toyPhaseAtlasRealization.pseudoEntropy_changePatch
    (falsePatchState point) true (toyPhaseAtlasMem point true)

/-! ## A positive physical time scale and discrete dynamics -/

/-- Physical duration assigned to one positive full turn. -/
structure ToyTimeScale where
  turnTime : ℝ
  turnTime_pos : 0 < turnTime

namespace ToyTimeScale

/-- Convert a dimensionless unwrapped phase into physical time. -/
def physicalTime (scale : ToyTimeScale) (unwrapped : ℝ) : ℝ :=
  scale.turnTime / phaseFullTurn * unwrapped

/-- A deck shift by `k` changes physical time by exactly `k` turn durations. -/
theorem physicalTime_add_fullTurn (scale : ToyTimeScale)
    (unwrapped : ℝ) (k : ℤ) :
    scale.physicalTime (unwrapped + phaseFullTurn * (k : ℝ)) =
      scale.physicalTime unwrapped + scale.turnTime * (k : ℝ) := by
  have hturn : phaseFullTurn ≠ 0 := ne_of_gt phaseFullTurn_pos
  calc
    scale.physicalTime (unwrapped + phaseFullTurn * (k : ℝ)) =
        scale.physicalTime unwrapped +
          (scale.turnTime / phaseFullTurn * phaseFullTurn) * (k : ℝ) := by
      simp only [physicalTime]
      ring
    _ = scale.physicalTime unwrapped + scale.turnTime * (k : ℝ) := by
      rw [div_mul_cancel₀ scale.turnTime hturn]

end ToyTimeScale

/-- Constant-base discrete history with integer winding increment `κ`. -/
structure DiscreteToyDynamics where
  base : RightHalfPlaneToyPoint
  initialWinding : ℤ
  windingStep : ℤ
  scale : ToyTimeScale

namespace DiscreteToyDynamics

/-- Sheet number at integer tick `n`. -/
def winding (dynamics : DiscreteToyDynamics) (n : ℤ) : ℤ :=
  dynamics.initialWinding + dynamics.windingStep * n

/-- Winding-resolved pseudo entropy at integer tick `n`. -/
def pseudoEntropy (dynamics : DiscreteToyDynamics) (n : ℤ) : ℂ :=
  windingPseudoEntropy dynamics.base.toComplexToyPoint (dynamics.winding n)

/-- Dimensionless unwrapped phase at tick `n`. -/
def unwrappedTime (dynamics : DiscreteToyDynamics) (n : ℤ) : ℝ :=
  (complexBinaryEntropy dynamics.base.toComplexToyPoint).im +
    phaseFullTurn * (dynamics.winding n : ℝ)

/-- Physical time at tick `n`. -/
def physicalTime (dynamics : DiscreteToyDynamics) (n : ℤ) : ℝ :=
  dynamics.scale.physicalTime (dynamics.unwrappedTime n)

@[simp]
theorem pseudoEntropy_eq (dynamics : DiscreteToyDynamics) (n : ℤ) :
    dynamics.pseudoEntropy n =
      complexBinaryEntropy dynamics.base.toComplexToyPoint +
        (dynamics.winding n : ℂ) * LogBranch.twoPiI :=
  windingPseudoEntropy_eq _ _

@[simp]
theorem pseudoEntropy_im (dynamics : DiscreteToyDynamics) (n : ℤ) :
    (dynamics.pseudoEntropy n).im = dynamics.unwrappedTime n := by
  simp [pseudoEntropy, unwrappedTime]

@[simp]
theorem winding_succ (dynamics : DiscreteToyDynamics) (n : ℤ) :
    dynamics.winding (n + 1) =
      dynamics.winding n + dynamics.windingStep := by
  simp [winding]
  ring

@[simp]
theorem unwrappedTime_succ (dynamics : DiscreteToyDynamics) (n : ℤ) :
    dynamics.unwrappedTime (n + 1) =
      dynamics.unwrappedTime n +
        phaseFullTurn * (dynamics.windingStep : ℝ) := by
  simp only [unwrappedTime, winding_succ]
  push_cast
  ring

@[simp]
theorem physicalTime_succ (dynamics : DiscreteToyDynamics) (n : ℤ) :
    dynamics.physicalTime (n + 1) =
      dynamics.physicalTime n +
        dynamics.scale.turnTime * (dynamics.windingStep : ℝ) := by
  rw [physicalTime, physicalTime, unwrappedTime_succ,
    dynamics.scale.physicalTime_add_fullTurn]

/-- The discrete base spectrum is periodic while its phase lift records history. -/
def periodicPhaseLift (dynamics : DiscreteToyDynamics) :
    PeriodicPhaseLift RightHalfPlaneToyPoint ℤ where
  wrappedPhase := fun point ↦
    canonicalLift (complexBinaryEntropy point.toComplexToyPoint).im
  baseTrajectory := fun _ ↦ dynamics.base
  unwrappedTime := dynamics.unwrappedTime
  periodShift := fun n ↦ n + 1
  windingPerPeriod := dynamics.windingStep
  projects := by
    intro n
    exact canonicalLift_add_fullTurn_mul_int
      (complexBinaryEntropy dynamics.base.toComplexToyPoint).im
      (dynamics.winding n)
  base_periodic := by intro n; rfl
  unwrapped_periodic := dynamics.unwrappedTime_succ

/-- Positive winding increment is precisely the extra dynamical input needed
for strict monotonicity. -/
theorem unwrappedTime_strictMono (dynamics : DiscreteToyDynamics)
    (hstep : 0 < dynamics.windingStep) :
    StrictMono dynamics.unwrappedTime := by
  apply strictMono_int_of_lt_succ
  intro n
  rw [dynamics.unwrappedTime_succ]
  have hcast : 0 < (dynamics.windingStep : ℝ) := by exact_mod_cast hstep
  nlinarith [phaseFullTurn_pos]

/-- Physical time is strictly increasing under the same positive-step input. -/
theorem physicalTime_strictMono (dynamics : DiscreteToyDynamics)
    (hstep : 0 < dynamics.windingStep) :
    StrictMono dynamics.physicalTime := by
  apply strictMono_int_of_lt_succ
  intro n
  rw [dynamics.physicalTime_succ]
  have hcast : 0 < (dynamics.windingStep : ℝ) := by exact_mod_cast hstep
  have hproduct :
      0 < dynamics.scale.turnTime * (dynamics.windingStep : ℝ) :=
    mul_pos dynamics.scale.turnTime_pos hcast
  linarith

/-- A nonzero winding step prevents closure in the lifted phase cover. -/
theorem periodicPhaseLift_not_closed (dynamics : DiscreteToyDynamics)
    (n : ℤ) (hstep : dynamics.windingStep ≠ 0) :
    (dynamics.periodicPhaseLift.coverState (n + 1)) ≠
      dynamics.periodicPhaseLift.coverState n := by
  exact dynamics.periodicPhaseLift.coverState_periodShift_ne n hstep

/-- A positive winding step advances the lifted time by one period. -/
theorem periodicPhaseLift_advances (dynamics : DiscreteToyDynamics)
    (n : ℤ) (hstep : 0 < dynamics.windingStep) :
    dynamics.periodicPhaseLift.unwrappedTime n <
      dynamics.periodicPhaseLift.unwrappedTime (n + 1) := by
  exact dynamics.periodicPhaseLift.unwrappedTime_lt_periodShift n hstep

end DiscreteToyDynamics

end

end ToyWindingSpectrum
end QuantumValidation
end LeanPlayground

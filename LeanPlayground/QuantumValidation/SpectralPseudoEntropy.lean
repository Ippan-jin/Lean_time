/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.QuantumValidation.PseudoEntropyBackend
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Branch-explicit pseudo entropy for a two-value reduced spectrum

This module deliberately avoids a general logarithm of an arbitrary
non-normal matrix.  A logarithm branch is supplied explicitly on a domain,
and pseudo entropy is evaluated from the two spectral values of a reduced
transition operator.
-/

namespace LeanPlayground
namespace QuantumValidation

noncomputable section

open ConeGauge
open scoped ComplexConjugate

/--
A continuous logarithm branch on a specified domain.

Only the right-inverse law `exp (value z) = z` is required.  No global branch
on all nonzero complex numbers is postulated.
-/
structure LogBranch where
  domain : Set ℂ
  value : ℂ → ℂ
  exp_value : ∀ {z : ℂ}, z ∈ domain → Complex.exp (value z) = z
  continuousOn : ContinuousOn value domain

namespace LogBranch

/-- The complex period `2πi` of the exponential map. -/
def twoPiI : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I

/-- The principal complex logarithm restricted to the open right half-plane. -/
def rightHalfPlane : LogBranch where
  domain := {z : ℂ | 0 < z.re}
  value := Complex.log
  exp_value := by
    intro z hz
    exact Complex.exp_log (by
      intro hzero
      subst z
      simp at hz)
  continuousOn :=
    continuousOn_id.clog fun z hz ↦
      Complex.mem_slitPlane_iff.mpr (Or.inl hz)

@[simp]
theorem exp_twoPiI :
    Complex.exp twoPiI = 1 := by
  simp [twoPiI]

/-- Shift a logarithm branch by an integer multiple of `2πi`. -/
def shift (branch : LogBranch) (k : ℤ) : LogBranch where
  domain := branch.domain
  value := fun z ↦ branch.value z + (k : ℂ) * twoPiI
  exp_value := by
    intro z hz
    rw [Complex.exp_add, branch.exp_value hz]
    have hperiod :
        Complex.exp ((k : ℂ) * twoPiI) = 1 := by
      simp [twoPiI]
    rw [hperiod, mul_one]
  continuousOn :=
    branch.continuousOn.add continuousOn_const

@[simp]
theorem shift_domain (branch : LogBranch) (k : ℤ) :
    (branch.shift k).domain = branch.domain :=
  rfl

@[simp]
theorem shift_value (branch : LogBranch) (k : ℤ) (z : ℂ) :
    (branch.shift k).value z =
      branch.value z + (k : ℂ) * twoPiI :=
  rfl

/--
Pointwise compatibility of a branch with complex conjugation.

Membership of both `z` and `conj z` is included so that branch validity is
never inferred outside the declared domain.
-/
def ConjugationCompatible (branch : LogBranch) (z : ℂ) : Prop :=
  z ∈ branch.domain ∧ star z ∈ branch.domain ∧
    branch.value (star z) = star (branch.value z)

/-- The right-half-plane branch is pointwise compatible with complex conjugation. -/
theorem rightHalfPlane_conjugationCompatible
    {z : ℂ} (hz : 0 < z.re) :
    rightHalfPlane.ConjugationCompatible z := by
  refine ⟨hz, ?_, ?_⟩
  · simpa [rightHalfPlane] using hz
  · change Complex.log (star z) = star (Complex.log z)
    apply Complex.log_conj
    intro harg
    have hneg := (Complex.arg_eq_pi_iff.mp harg).1
    linarith

end LogBranch

/-- A trace-one two-value spectrum of a reduced transition operator. -/
structure ReducedSpectrum2 where
  first : ℂ
  second : ℂ
  trace_one : first + second = 1

namespace ReducedSpectrum2

/-- Entrywise complex conjugation of a two-value spectrum. -/
def conjugate (spectrum : ReducedSpectrum2) : ReducedSpectrum2 where
  first := star spectrum.first
  second := star spectrum.second
  trace_one := by
    simpa using congrArg star spectrum.trace_one

@[simp]
theorem conj_first (spectrum : ReducedSpectrum2) :
    spectrum.conjugate.first = star spectrum.first :=
  rfl

@[simp]
theorem conj_second (spectrum : ReducedSpectrum2) :
    spectrum.conjugate.second = star spectrum.second :=
  rfl

@[simp]
theorem conj_conj (spectrum : ReducedSpectrum2) :
    spectrum.conjugate.conjugate = spectrum := by
  cases spectrum
  simp [conjugate]

/-- Exchange the two labels of a spectrum without changing its content. -/
def swap (spectrum : ReducedSpectrum2) : ReducedSpectrum2 where
  first := spectrum.second
  second := spectrum.first
  trace_one := by simpa [add_comm] using spectrum.trace_one

@[simp]
theorem swap_first (spectrum : ReducedSpectrum2) :
    spectrum.swap.first = spectrum.second :=
  rfl

@[simp]
theorem swap_second (spectrum : ReducedSpectrum2) :
    spectrum.swap.second = spectrum.first :=
  rfl

@[simp]
theorem swap_swap (spectrum : ReducedSpectrum2) :
    spectrum.swap.swap = spectrum := by
  cases spectrum
  rfl

/--
The order-free reversal relation used when eigenvalue labels exchange under
conjugation.
-/
def ConjugateUpToSwap
    (reversed original : ReducedSpectrum2) : Prop :=
  reversed = original.conjugate ∨
    reversed = original.conjugate.swap

@[ext]
theorem ext {s₁ s₂ : ReducedSpectrum2}
    (hfirst : s₁.first = s₂.first)
    (hsecond : s₁.second = s₂.second) :
    s₁ = s₂ := by
  cases s₁
  cases s₂
  simp_all

/-- Both spectral values lie in the domain of the selected branch. -/
def InDomain (branch : LogBranch) (spectrum : ReducedSpectrum2) : Prop :=
  spectrum.first ∈ branch.domain ∧ spectrum.second ∈ branch.domain

end ReducedSpectrum2

/-- Spectral pseudo entropy `-Σ λⱼ log λⱼ` for two values. -/
def spectralPseudoEntropy
    (branch : LogBranch) (spectrum : ReducedSpectrum2) : ℂ :=
  -(spectrum.first * branch.value spectrum.first +
    spectrum.second * branch.value spectrum.second)

/-- Spectral pseudo entropy is independent of the two eigenvalue labels. -/
@[simp]
theorem spectralPseudoEntropy_swap
    (branch : LogBranch) (spectrum : ReducedSpectrum2) :
    spectralPseudoEntropy branch spectrum.swap =
      spectralPseudoEntropy branch spectrum := by
  simp [spectralPseudoEntropy, add_comm]

/--
Pseudo entropy with independently selected integer branch labels for the two
spectral values.
-/
def spectralPseudoEntropyShifted
    (branch : LogBranch) (kFirst kSecond : ℤ)
    (spectrum : ReducedSpectrum2) : ℂ :=
  -(spectrum.first *
      (branch.value spectrum.first + (kFirst : ℂ) * LogBranch.twoPiI) +
    spectrum.second *
      (branch.value spectrum.second + (kSecond : ℂ) * LogBranch.twoPiI))

/-- Exact branch-label jump formula. -/
theorem spectralPseudoEntropyShifted_sub
    (branch : LogBranch) (kFirst kSecond : ℤ)
    (spectrum : ReducedSpectrum2) :
    spectralPseudoEntropyShifted branch kFirst kSecond spectrum -
        spectralPseudoEntropy branch spectrum =
      -LogBranch.twoPiI *
        ((kFirst : ℂ) * spectrum.first +
          (kSecond : ℂ) * spectrum.second) := by
  simp only [spectralPseudoEntropyShifted, spectralPseudoEntropy]
  ring

/-- A common branch shift changes every trace-one entropy by `-2πik`. -/
theorem spectralPseudoEntropy_commonShift_sub
    (branch : LogBranch) (k : ℤ) (spectrum : ReducedSpectrum2) :
    spectralPseudoEntropyShifted branch k k spectrum -
        spectralPseudoEntropy branch spectrum =
      -(k : ℂ) * LogBranch.twoPiI := by
  rw [spectralPseudoEntropyShifted_sub]
  rw [← mul_add, spectrum.trace_one]
  ring

/-- Shifting one logarithm branch uniformly changes a trace-one pseudo entropy
by the corresponding integral multiple of `-2πi`. -/
theorem spectralPseudoEntropy_shift
    (branch : LogBranch) (k : ℤ) (spectrum : ReducedSpectrum2) :
    spectralPseudoEntropy (branch.shift k) spectrum =
      spectralPseudoEntropy branch spectrum -
        (k : ℂ) * LogBranch.twoPiI := by
  have h := spectralPseudoEntropy_commonShift_sub branch k spectrum
  have hshifted :
      spectralPseudoEntropyShifted branch k k spectrum =
        spectralPseudoEntropy (branch.shift k) spectrum := by
    rfl
  rw [hshifted] at h
  linear_combination h

/-- A uniform logarithm-branch shift leaves the real part of pseudo entropy
unchanged. -/
@[simp]
theorem spectralPseudoEntropy_shift_re
    (branch : LogBranch) (k : ℤ) (spectrum : ReducedSpectrum2) :
    (spectralPseudoEntropy (branch.shift k) spectrum).re =
      (spectralPseudoEntropy branch spectrum).re := by
  rw [spectralPseudoEntropy_shift]
  simp [LogBranch.twoPiI]

/-- A uniform logarithm-branch shift lowers the imaginary part by `2πk`. -/
@[simp]
theorem spectralPseudoEntropy_shift_im
    (branch : LogBranch) (k : ℤ) (spectrum : ReducedSpectrum2) :
    (spectralPseudoEntropy (branch.shift k) spectrum).im =
      (spectralPseudoEntropy branch spectrum).im -
        (k : ℝ) * (2 * Real.pi) := by
  rw [spectralPseudoEntropy_shift]
  simp [LogBranch.twoPiI]

/-- Conjugating a compatible spectrum conjugates its pseudo entropy. -/
theorem spectralPseudoEntropy_conj
    (branch : LogBranch) (spectrum : ReducedSpectrum2)
    (hfirst : branch.ConjugationCompatible spectrum.first)
    (hsecond : branch.ConjugationCompatible spectrum.second) :
    spectralPseudoEntropy branch spectrum.conjugate =
      star (spectralPseudoEntropy branch spectrum) := by
  simp only [spectralPseudoEntropy, ReducedSpectrum2.conj_first,
    ReducedSpectrum2.conj_second]
  rw [hfirst.2.2, hsecond.2.2]
  simp

/--
Conjugation of pseudo entropy remains valid when the two conjugated
eigenvalues are relabelled.
-/
theorem spectralPseudoEntropy_conj_up_to_swap
    (branch : LogBranch) (reversed original : ReducedSpectrum2)
    (hreverse : reversed.ConjugateUpToSwap original)
    (hfirst : branch.ConjugationCompatible original.first)
    (hsecond : branch.ConjugationCompatible original.second) :
    spectralPseudoEntropy branch reversed =
      star (spectralPseudoEntropy branch original) := by
  rcases hreverse with h | h
  · rw [h]
    exact spectralPseudoEntropy_conj branch original hfirst hsecond
  · rw [h, spectralPseudoEntropy_swap]
    exact spectralPseudoEntropy_conj branch original hfirst hsecond

/--
A gauge-reversal family whose reduced spectrum at `-g` is the conjugate of
the spectrum at `g`.
-/
structure ReversalConjugateSpectrumFamily where
  spectrum : ℝ → ReducedSpectrum2
  reverse_eq : ∀ g, spectrum (-g) = (spectrum g).conjugate

namespace ReversalConjugateSpectrumFamily

/-- Branch compatibility along an entire reversal-conjugate family. -/
def BranchCompatible
    (family : ReversalConjugateSpectrumFamily)
    (branch : LogBranch) : Prop :=
  ∀ g,
    branch.ConjugationCompatible (family.spectrum g).first ∧
      branch.ConjugationCompatible (family.spectrum g).second

theorem pseudoEntropy_reverse
    (family : ReversalConjugateSpectrumFamily)
    (branch : LogBranch)
    (hbranch : family.BranchCompatible branch)
    (g : ℝ) :
    spectralPseudoEntropy branch (family.spectrum (-g)) =
      star (spectralPseudoEntropy branch (family.spectrum g)) := by
  rw [family.reverse_eq]
  exact spectralPseudoEntropy_conj branch (family.spectrum g)
    (hbranch g).1 (hbranch g).2

/-- The imaginary part of pseudo entropy is odd under gauge reversal. -/
theorem pseudoEntropy_im_odd
    (family : ReversalConjugateSpectrumFamily)
    (branch : LogBranch)
    (hbranch : family.BranchCompatible branch)
    (g : ℝ) :
    (spectralPseudoEntropy branch (family.spectrum (-g))).im =
      -(spectralPseudoEntropy branch (family.spectrum g)).im := by
  have h := congrArg Complex.im
    (family.pseudoEntropy_reverse branch hbranch g)
  simpa using h

/-- Oddness fixes the zero-gauge pseudo-entropy reading at the origin. -/
theorem pseudoEntropy_im_zero
    (family : ReversalConjugateSpectrumFamily)
    (branch : LogBranch)
    (hbranch : family.BranchCompatible branch) :
    (spectralPseudoEntropy branch (family.spectrum 0)).im = 0 := by
  have h := family.pseudoEntropy_im_odd branch hbranch 0
  simp only [neg_zero] at h
  linarith

end ReversalConjugateSpectrumFamily

/-- Export a spectral pseudo-entropy evaluation to the scalar transition API. -/
def spectralTransitionState
    (branch : LogBranch) (spectrum : ReducedSpectrum2)
    (nonHermitian : Prop) : TransitionState where
  nonHermitian := nonHermitian
  pseudoEntropy := spectralPseudoEntropy branch spectrum

@[simp]
theorem spectralTransitionState_pseudoEntropy
    (branch : LogBranch) (spectrum : ReducedSpectrum2)
    (nonHermitian : Prop) :
    (spectralTransitionState branch spectrum nonHermitian).pseudoEntropy =
      spectralPseudoEntropy branch spectrum :=
  rfl

theorem reversalFamily_atInternalTimeOrigin
    (family : ReversalConjugateSpectrumFamily)
    (branch : LogBranch)
    (hbranch : family.BranchCompatible branch)
    (nonHermitian : Prop) :
    AtInternalTimeOrigin
      (spectralTransitionState branch (family.spectrum 0) nonHermitian) := by
  exact family.pseudoEntropy_im_zero branch hbranch

/--
All data used in one branch-explicit two-level validation sample.

`transition` is the unreduced two-by-two operator, `reducedSpectrum` is the
chosen effective reduction, and `logBranch` records the logarithm convention.
Keeping these fields together prevents the entropy value from silently losing
its reduction or branch provenance.
-/
structure SpectralValidationSample where
  transition : Matrix (Fin 2) (Fin 2) ℂ
  reducedSpectrum : ReducedSpectrum2
  logBranch : LogBranch
  nonHermitian : Prop

namespace SpectralValidationSample

/-- Pseudo entropy evaluated with the branch stored in the sample. -/
def pseudoEntropy (sample : SpectralValidationSample) : ℂ :=
  spectralPseudoEntropy sample.logBranch sample.reducedSpectrum

/-- Conservative scalar state exported from a complete spectral sample. -/
def transitionState (sample : SpectralValidationSample) : TransitionState where
  nonHermitian := sample.nonHermitian
  pseudoEntropy := sample.pseudoEntropy

@[simp]
theorem transitionState_pseudoEntropy (sample : SpectralValidationSample) :
    sample.transitionState.pseudoEntropy = sample.pseudoEntropy :=
  rfl

end SpectralValidationSample

/--
Minimal local adapter whose operator is exactly a normalized two-value
spectrum.  It is useful when non-Hermiticity metadata is not part of the
backend contract.
-/
def reducedSpectrumBackend (branch : LogBranch) :
    PseudoEntropyBackend ReducedSpectrum2 ReducedSpectrum2 where
  overlap := fun _ _ ↦ 1
  normalizedTransition := fun _ final _ ↦ final
  reduced := id
  negTraceMulLog := spectralPseudoEntropy branch
  nonHermitian := fun _ ↦ False

@[simp]
theorem reducedSpectrumBackend_pseudoEntropy
    (branch : LogBranch) (initial final : ReducedSpectrum2)
    (hOverlap : (reducedSpectrumBackend branch).overlap initial final ≠ 0) :
    (reducedSpectrumBackend branch).pseudoEntropy initial final hOverlap =
      spectralPseudoEntropy branch final :=
  rfl

/-- Operator carried by the local branch-explicit backend adapter. -/
structure SpectralOperator where
  spectrum : ReducedSpectrum2
  nonHermitian : Prop

/--
Local validation adapter for a fixed branch.

The final boundary value carries the already-normalized reduced spectrum.
The adapter is intentionally algebraic and makes no claim that an arbitrary
external quantum library computes this spectrum in the same way.
-/
def spectralBackend (branch : LogBranch) :
    PseudoEntropyBackend SpectralOperator SpectralOperator where
  overlap := fun _ _ ↦ 1
  normalizedTransition := fun _ final _ ↦ final
  reduced := id
  negTraceMulLog := fun op ↦ spectralPseudoEntropy branch op.spectrum
  nonHermitian := SpectralOperator.nonHermitian

@[simp]
theorem spectralBackend_pseudoEntropy
    (branch : LogBranch) (initial final : SpectralOperator)
    (hOverlap : (spectralBackend branch).overlap initial final ≠ 0) :
    (spectralBackend branch).pseudoEntropy initial final hOverlap =
      spectralPseudoEntropy branch final.spectrum :=
  rfl

end

end QuantumValidation
end LeanPlayground

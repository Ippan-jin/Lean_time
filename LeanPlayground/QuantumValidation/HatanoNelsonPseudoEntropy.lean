/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.QuantumValidation.HatanoNelsonTransition
import LeanPlayground.QuantumValidation.MatrixSpectrum2
import Mathlib.Tactic

/-!
# Hatano--Nelson to spectral pseudo entropy

This module assembles the proof chain while keeping its assumptions visible.

The matrix-algebraic part consists of:

* a family of unnormalized right/left transition operators;
* an explicit nonzero-overlap proof at every parameter;
* the local partial trace and trace-one normalization;
* a complete characteristic-polynomial witness for both reduced eigenvalues.

Two additional conditions are deliberately separate:

* reversal of the raw boundary/postselection data by entrywise conjugation;
* compatibility of the chosen eigenvalue labels and logarithm branch with
  that reversal.

The imaginary-gauge similarity of the Hamiltonian does not prove either
condition by itself.  Once they are supplied by a concrete model, the existing
branch-explicit pseudo-entropy results give conjugation, odd imaginary part,
and the zero-gauge origin.
-/

namespace LeanPlayground
namespace QuantumValidation
namespace HatanoNelsonPseudoEntropy

noncomputable section

open ConeGauge
open ConeGauge.Photonic.HatanoNelson4
open HatanoNelsonTransition
open scoped ComplexConjugate

/--
A reduced transition family whose overlap is explicitly nonzero at every
declared parameter value.
-/
structure AdmissibleReducedFamily where
  raw : ℝ → RawTransitionData
  overlap_ne_zero : ∀ g, (raw g).χ ≠ 0

namespace AdmissibleReducedFamily

/-- Trace-one normalized reduced transition at gauge parameter `g`. -/
def normalized
    (family : AdmissibleReducedFamily) (g : ℝ) : ReducedOperator2 :=
  (family.raw g).normalizedReduced (family.overlap_ne_zero g)

/-- Every member of an admissible family is trace one. -/
theorem normalized_trace_one
    (family : AdmissibleReducedFamily) (g : ℝ) :
    (family.normalized g).trace = 1 :=
  (family.raw g).normalizedReduced_trace_one (family.overlap_ne_zero g)

/--
Boundary/postselection reversal condition.  It is a model condition, not a
consequence of Hatano--Nelson similarity.
-/
def RawReversalConjugate
    (family : AdmissibleReducedFamily) : Prop :=
  ∀ g, family.raw (-g) = (family.raw g).conjugate

/-- Raw reversal conjugates the normalized reduced matrices. -/
theorem normalized_neg_eq_conjugate
    (family : AdmissibleReducedFamily)
    (hreverse : family.RawReversalConjugate)
    (g : ℝ) :
    family.normalized (-g) = (family.normalized g).map star := by
  unfold normalized
  calc
    (family.raw (-g)).normalizedReduced (family.overlap_ne_zero (-g)) =
        (family.raw g).conjugate.normalizedReduced
          ((family.raw g).conjugate_overlap_ne_zero
            (family.overlap_ne_zero g)) :=
      RawTransitionData.normalizedReduced_congr
        (hreverse g)
        (family.overlap_ne_zero (-g))
        ((family.raw g).conjugate_overlap_ne_zero
          (family.overlap_ne_zero g))
    _ = ((family.raw g).normalizedReduced
          (family.overlap_ne_zero g)).map star :=
      (family.raw g).normalizedReduced_conjugate
        (family.overlap_ne_zero g)

end AdmissibleReducedFamily

/--
An admissible reduced family with a complete two-eigenvalue witness at every
parameter.
-/
structure SpectralReducedFamily extends AdmissibleReducedFamily where
  spectrumWitness :
    ∀ g, SpectrumWitness2 (toAdmissibleReducedFamily.normalized g)

namespace SpectralReducedFamily

/-- Trace-one two-value spectrum extracted from the complete witness. -/
def spectrum
    (family : SpectralReducedFamily) (g : ℝ) : ReducedSpectrum2 :=
  (family.spectrumWitness g).values

@[simp]
theorem spectrum_trace_one
    (family : SpectralReducedFamily) (g : ℝ) :
    (family.spectrum g).first + (family.spectrum g).second = 1 :=
  (family.spectrum g).trace_one

/-- Both recorded values are eigenvalues and exhaust every eigenvalue. -/
theorem hasEigenvalue_iff
    (family : SpectralReducedFamily) (g : ℝ) (μ : ℂ) :
    (SpectrumWitness2.matrixEnd
      (family.toAdmissibleReducedFamily.normalized g)).HasEigenvalue μ ↔
      μ = (family.spectrum g).first ∨
        μ = (family.spectrum g).second :=
  (family.spectrumWitness g).hasEigenvalue_iff μ

/--
Compatibility of the chosen eigenvalue labels with parameter reversal.
Because eigenvalue order is not intrinsic, a concrete model must prove this
for its selected formulas (or swap the labels before constructing the family).
-/
def SpectrumReversalConjugate
    (family : SpectralReducedFamily) : Prop :=
  ∀ g, family.spectrum (-g) = (family.spectrum g).conjugate

/--
Order-free spectral reversal.  This is the physically relevant relation when
the two eigenvalue formulas exchange labels under `g ↦ -g`.
-/
def SpectrumReversalConjugateUpToSwap
    (family : SpectralReducedFamily) : Prop :=
  ∀ g,
    (family.spectrum (-g)).ConjugateUpToSwap (family.spectrum g)

/-- Exact labelwise reversal is a special case of order-free reversal. -/
theorem spectrumReversalConjugateUpToSwap_of_exact
    (family : SpectralReducedFamily)
    (hreverse : family.SpectrumReversalConjugate) :
    family.SpectrumReversalConjugateUpToSwap := by
  intro g
  exact Or.inl (hreverse g)

/-- Export the witnessed spectra to the existing reversal-family API. -/
def reversalFamily
    (family : SpectralReducedFamily)
    (hreverse : family.SpectrumReversalConjugate) :
    ReversalConjugateSpectrumFamily where
  spectrum := family.spectrum
  reverse_eq := hreverse

/-- Spectral pseudo entropy of the witnessed reduced transition. -/
def pseudoEntropy
    (family : SpectralReducedFamily)
    (branch : LogBranch) (g : ℝ) : ℂ :=
  spectralPseudoEntropy branch (family.spectrum g)

/-- Branch validity and conjugation compatibility along the entire family. -/
def BranchCompatible
    (family : SpectralReducedFamily)
    (branch : LogBranch) : Prop :=
  ∀ g,
    branch.ConjugationCompatible (family.spectrum g).first ∧
      branch.ConjugationCompatible (family.spectrum g).second

/-- Reversal conjugates branch-valid spectral pseudo entropy. -/
theorem pseudoEntropy_neg_eq_conj
    (family : SpectralReducedFamily)
    (branch : LogBranch)
    (hspectrum : family.SpectrumReversalConjugate)
    (hbranch : family.BranchCompatible branch)
    (g : ℝ) :
    family.pseudoEntropy branch (-g) =
      star (family.pseudoEntropy branch g) := by
  exact (family.reversalFamily hspectrum).pseudoEntropy_reverse
    branch hbranch g

/-- The pseudo-entropy imaginary part is odd under the declared reversal. -/
theorem pseudoEntropy_im_odd
    (family : SpectralReducedFamily)
    (branch : LogBranch)
    (hspectrum : family.SpectrumReversalConjugate)
    (hbranch : family.BranchCompatible branch)
    (g : ℝ) :
    (family.pseudoEntropy branch (-g)).im =
      -(family.pseudoEntropy branch g).im := by
  exact (family.reversalFamily hspectrum).pseudoEntropy_im_odd
    branch hbranch g

/-- Oddness places the zero-parameter pseudo-entropy reading at the origin. -/
theorem pseudoEntropy_im_zero
    (family : SpectralReducedFamily)
    (branch : LogBranch)
    (hspectrum : family.SpectrumReversalConjugate)
    (hbranch : family.BranchCompatible branch) :
    (family.pseudoEntropy branch 0).im = 0 := by
  exact (family.reversalFamily hspectrum).pseudoEntropy_im_zero
    branch hbranch

/--
Reversal conjugates pseudo entropy even when the two eigenvalue labels swap.
-/
theorem pseudoEntropy_neg_eq_conj_up_to_swap
    (family : SpectralReducedFamily)
    (branch : LogBranch)
    (hspectrum : family.SpectrumReversalConjugateUpToSwap)
    (hbranch : family.BranchCompatible branch)
    (g : ℝ) :
    family.pseudoEntropy branch (-g) =
      star (family.pseudoEntropy branch g) := by
  exact spectralPseudoEntropy_conj_up_to_swap
    branch (family.spectrum (-g)) (family.spectrum g)
    (hspectrum g) (hbranch g).1 (hbranch g).2

/-- The imaginary part is odd for order-free conjugate reversal as well. -/
theorem pseudoEntropy_im_odd_up_to_swap
    (family : SpectralReducedFamily)
    (branch : LogBranch)
    (hspectrum : family.SpectrumReversalConjugateUpToSwap)
    (hbranch : family.BranchCompatible branch)
    (g : ℝ) :
    (family.pseudoEntropy branch (-g)).im =
      -(family.pseudoEntropy branch g).im := by
  have h := congrArg Complex.im
    (family.pseudoEntropy_neg_eq_conj_up_to_swap
      branch hspectrum hbranch g)
  simpa using h

/-- Order-free reversal also fixes the zero-gauge reading at the origin. -/
theorem pseudoEntropy_im_zero_up_to_swap
    (family : SpectralReducedFamily)
    (branch : LogBranch)
    (hspectrum : family.SpectrumReversalConjugateUpToSwap)
    (hbranch : family.BranchCompatible branch) :
    (family.pseudoEntropy branch 0).im = 0 := by
  have h :=
    family.pseudoEntropy_im_odd_up_to_swap
      branch hspectrum hbranch 0
  simp only [neg_zero] at h
  linarith

/-- Export one witnessed pseudo-entropy evaluation to the scalar clock API. -/
def transitionState
    (family : SpectralReducedFamily)
    (branch : LogBranch) (g : ℝ)
    (nonHermitian : Prop) : TransitionState where
  nonHermitian := nonHermitian
  pseudoEntropy := family.pseudoEntropy branch g

theorem atInternalTimeOrigin_zero
    (family : SpectralReducedFamily)
    (branch : LogBranch)
    (hspectrum : family.SpectrumReversalConjugate)
    (hbranch : family.BranchCompatible branch)
    (nonHermitian : Prop) :
    AtInternalTimeOrigin
      (family.transitionState branch 0 nonHermitian) := by
  exact family.pseudoEntropy_im_zero branch hspectrum hbranch

/--
The complete proof-chain endpoint.  Matrix reversal and spectral reversal are
kept as separate hypotheses: the former follows from boundary-data exchange,
whereas the latter additionally fixes the eigenvalue labelling (up to swap).
-/
theorem fullReversalChain
    (family : SpectralReducedFamily)
    (branch : LogBranch)
    (hraw :
      family.toAdmissibleReducedFamily.RawReversalConjugate)
    (hspectrum : family.SpectrumReversalConjugateUpToSwap)
    (hbranch : family.BranchCompatible branch)
    (g : ℝ) :
    family.toAdmissibleReducedFamily.normalized (-g) =
        (family.toAdmissibleReducedFamily.normalized g).map star ∧
      family.pseudoEntropy branch (-g) =
        star (family.pseudoEntropy branch g) ∧
      (family.pseudoEntropy branch (-g)).im =
        -(family.pseudoEntropy branch g).im := by
  refine ⟨?_, ?_, ?_⟩
  · exact family.toAdmissibleReducedFamily.normalized_neg_eq_conjugate
      hraw g
  · exact family.pseudoEntropy_neg_eq_conj_up_to_swap
      branch hspectrum hbranch g
  · exact family.pseudoEntropy_im_odd_up_to_swap
      branch hspectrum hbranch g

/--
All links of the validation chain in one theorem.  The component results
remain independently reusable; this statement records that their hypotheses
compose without adding an implicit physical assumption.
-/
theorem completeValidationChain
    (family : SpectralReducedFamily)
    (branch : LogBranch)
    (hraw :
      family.toAdmissibleReducedFamily.RawReversalConjugate)
    (hspectrum : family.SpectrumReversalConjugateUpToSwap)
    (hbranch : family.BranchCompatible branch)
    (g : ℝ) (μ : ℂ) :
    (family.toAdmissibleReducedFamily.raw g).full.trace =
        (family.toAdmissibleReducedFamily.raw g).χ ∧
      (family.toAdmissibleReducedFamily.raw g).reducedRaw.trace =
        (family.toAdmissibleReducedFamily.raw g).full.trace ∧
      (family.toAdmissibleReducedFamily.normalized g).trace = 1 ∧
      ((SpectrumWitness2.matrixEnd
          (family.toAdmissibleReducedFamily.normalized g)).HasEigenvalue μ ↔
        μ = (family.spectrum g).first ∨
          μ = (family.spectrum g).second) ∧
      family.toAdmissibleReducedFamily.normalized (-g) =
        (family.toAdmissibleReducedFamily.normalized g).map star ∧
      family.pseudoEntropy branch (-g) =
        star (family.pseudoEntropy branch g) ∧
      (family.pseudoEntropy branch (-g)).im =
        -(family.pseudoEntropy branch g).im := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (family.toAdmissibleReducedFamily.raw g).trace_full_eq_overlap
  · simpa [RawTransitionData.reducedRaw] using
      trace_partialTraceB
        (family.toAdmissibleReducedFamily.raw g).full
  · exact family.toAdmissibleReducedFamily.normalized_trace_one g
  · exact family.hasEigenvalue_iff g μ
  · exact family.toAdmissibleReducedFamily.normalized_neg_eq_conjugate
      hraw g
  · exact family.pseudoEntropy_neg_eq_conj_up_to_swap
      branch hspectrum hbranch g
  · exact family.pseudoEntropy_im_odd_up_to_swap
      branch hspectrum hbranch g

end SpectralReducedFamily

/--
Complete spectrum witness for an arbitrary normalized transition supported on
the Hatano--Nelson single-excitation sector.
-/
def singleExcitationSpectrumWitness
    (u v p q : ℂ)
    (hχ : (singleExcitationRaw u v p q).χ ≠ 0) :
    SpectrumWitness2
      ((singleExcitationRaw u v p q).normalizedReduced hχ) := by
  let d := singleExcitationRaw u v p q
  let x := singleExcitationX u p
  let y := singleExcitationY v q
  let first := x / d.χ
  let second := y / d.χ
  apply SpectrumWitness2.ofTraceDet _ first second
  · dsimp [first, second, x, y, d]
    rw [← add_div, ← singleExcitationRaw_chi]
    exact div_self hχ
  · exact RawTransitionData.normalizedReduced_trace_one _ hχ
  · rw [singleExcitationRaw_normalizedReduced]
    simp [first, second, x, y, d, Matrix.det_fin_two]

/--
The two displayed diagonal values are actual eigenvalues and exhaust every
eigenvalue, including the repeated-root case.
-/
theorem singleExcitation_hasEigenvalue_iff
    (u v p q : ℂ)
    (hχ : (singleExcitationRaw u v p q).χ ≠ 0)
    (z : ℂ) :
    (SpectrumWitness2.matrixEnd
      ((singleExcitationRaw u v p q).normalizedReduced hχ)).HasEigenvalue z ↔
      z =
        singleExcitationX u p / (singleExcitationRaw u v p q).χ ∨
      z =
        singleExcitationY v q / (singleExcitationRaw u v p q).χ := by
  let witness := singleExcitationSpectrumWitness u v p q hχ
  simpa [witness, singleExcitationSpectrumWitness] using
    witness.hasEigenvalue_iff z

/--
The concrete raw family obtained from Hatano--Nelson evolution with fixed
initial and left postselection boundaries.
-/
def fixedBoundaryRawFamily
    (J s : ℝ) (initial : KetAB) (postselect : BraAB) :
    ℝ → RawTransitionData :=
  fun g ↦ forwardRaw J g s initial postselect

/--
Package a fixed-boundary Hatano--Nelson family once nonvanishing of its overlap
has been proved on the intended parameter range.
-/
def fixedBoundaryAdmissibleFamily
    (J s : ℝ) (initial : KetAB) (postselect : BraAB)
    (hχ :
      ∀ g, (fixedBoundaryRawFamily J s initial postselect g).χ ≠ 0) :
    AdmissibleReducedFamily where
  raw := fixedBoundaryRawFamily J s initial postselect
  overlap_ne_zero := hχ

/--
Construct the complete spectral family for fixed Hatano--Nelson boundaries
from explicit eigenvalue formulas.  The only remaining matrix calculation is
the determinant identity; trace one is supplied by the transition
normalization theorem.
-/
def fixedBoundarySpectralFamily
    (J s : ℝ) (initial : KetAB) (postselect : BraAB)
    (hχ :
      ∀ g, (fixedBoundaryRawFamily J s initial postselect g).χ ≠ 0)
    (first second : ℝ → ℂ)
    (hsum : ∀ g, first g + second g = 1)
    (hdet : ∀ g,
      ((fixedBoundaryRawFamily J s initial postselect g).normalizedReduced
        (hχ g)).det = first g * second g) :
    SpectralReducedFamily where
  toAdmissibleReducedFamily :=
    fixedBoundaryAdmissibleFamily J s initial postselect hχ
  spectrumWitness := fun g ↦
    SpectrumWitness2.ofTraceDet
      ((fixedBoundaryRawFamily J s initial postselect g).normalizedReduced
        (hχ g))
      (first g) (second g)
      (hsum g)
      (RawTransitionData.normalizedReduced_trace_one
        (fixedBoundaryRawFamily J s initial postselect g) (hχ g))
      (hdet g)

@[simp]
theorem fixedBoundarySpectralFamily_spectrum_first
    (J s : ℝ) (initial : KetAB) (postselect : BraAB)
    (hχ :
      ∀ g, (fixedBoundaryRawFamily J s initial postselect g).χ ≠ 0)
    (first second : ℝ → ℂ)
    (hsum : ∀ g, first g + second g = 1)
    (hdet : ∀ g,
      ((fixedBoundaryRawFamily J s initial postselect g).normalizedReduced
        (hχ g)).det = first g * second g)
    (g : ℝ) :
    ((fixedBoundarySpectralFamily J s initial postselect hχ
      first second hsum hdet).spectrum g).first = first g :=
  rfl

@[simp]
theorem fixedBoundarySpectralFamily_spectrum_second
    (J s : ℝ) (initial : KetAB) (postselect : BraAB)
    (hχ :
      ∀ g, (fixedBoundaryRawFamily J s initial postselect g).χ ≠ 0)
    (first second : ℝ → ℂ)
    (hsum : ∀ g, first g + second g = 1)
    (hdet : ∀ g,
      ((fixedBoundaryRawFamily J s initial postselect g).normalizedReduced
        (hχ g)).det = first g * second g)
    (g : ℝ) :
    ((fixedBoundarySpectralFamily J s initial postselect hχ
      first second hsum hdet).spectrum g).second = second g :=
  rfl

/--
Forward/backward exchange condition for fixed boundaries.  It is deliberately
not derived from imaginary-gauge similarity alone.
-/
def FixedBoundaryForwardBackwardReversal
    (J s : ℝ) (initial : KetAB) (postselect : BraAB) : Prop :=
  ∀ g,
    forwardRaw J (-g) s initial postselect =
      backwardRaw J g s initial postselect

/-- The explicit forward/backward condition supplies raw conjugate reversal. -/
theorem fixedBoundary_rawReversalConjugate
    (J s : ℝ) (initial : KetAB) (postselect : BraAB)
    (hχ :
      ∀ g, (fixedBoundaryRawFamily J s initial postselect g).χ ≠ 0)
    (hreverse :
      FixedBoundaryForwardBackwardReversal J s initial postselect) :
    AdmissibleReducedFamily.RawReversalConjugate
      (fixedBoundaryAdmissibleFamily J s initial postselect hχ) := by
  intro g
  simpa [fixedBoundaryRawFamily, backwardRaw] using hreverse g

end

end HatanoNelsonPseudoEntropy
end QuantumValidation
end LeanPlayground

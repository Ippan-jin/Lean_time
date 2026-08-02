/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Photonic.GaugeSimilarity
import LeanPlayground.QuantumValidation.SpectralPseudoEntropy
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic

/-!
# Imaginary-gauge transport and branch-explicit pseudo entropy

This bridge contains three logically distinct controls:

* pure imaginary-gauge similarity, which cannot change a covariantly
  transported pseudo entropy;
* a smooth trace-one spectrum with nonzero imaginary response and no
  exceptional point;
* a two-by-two exceptional-point family whose location is independent of the
  pure gauge parameter.

The controls prevent exceptional points, logarithm branches, and imaginary
gauge strength from being identified with one another.
-/

namespace LeanPlayground
namespace QuantumValidation
namespace PhotonicImaginaryGaugeBridge

noncomputable section

open ConeGauge
open ConeGauge.Photonic
open scoped ComplexConjugate Matrix Topology

/-- Compatibility alias for the shared right-half-plane logarithm branch. -/
abbrev rightHalfPlaneLogBranch : LogBranch :=
  LogBranch.rightHalfPlane

@[simp]
theorem rightHalfPlaneLogBranch_domain :
    rightHalfPlaneLogBranch.domain = {z : ℂ | 0 < z.re} :=
  rfl

@[simp]
theorem rightHalfPlaneLogBranch_value (z : ℂ) :
    rightHalfPlaneLogBranch.value z = Complex.log z :=
  rfl

theorem rightHalfPlaneLogBranch_conjugationCompatible
    {z : ℂ} (hz : 0 < z.re) :
    rightHalfPlaneLogBranch.ConjugationCompatible z := by
  exact LogBranch.rightHalfPlane_conjugationCompatible hz

/-- First spectral value of the smooth non-EP control family. -/
def smoothFirst (p g : ℝ) : ℂ :=
  (p : ℂ) + Complex.I * (g : ℂ)

/-- Second spectral value; together with `smoothFirst` it has trace one. -/
def smoothSecond (p g : ℝ) : ℂ :=
  ((1 - p : ℝ) : ℂ) - Complex.I * (g : ℂ)

/-- Smooth normalized spectrum used to separate nonzero response from EPs. -/
def smoothSpectrum (p g : ℝ) : ReducedSpectrum2 where
  first := smoothFirst p g
  second := smoothSecond p g
  trace_one := by
    simp [smoothFirst, smoothSecond]

@[simp]
theorem smoothSpectrum_first (p g : ℝ) :
    (smoothSpectrum p g).first = smoothFirst p g :=
  rfl

@[simp]
theorem smoothSpectrum_second (p g : ℝ) :
    (smoothSpectrum p g).second = smoothSecond p g :=
  rfl

theorem smoothSpectrum_reverse (p g : ℝ) :
    smoothSpectrum p (-g) = (smoothSpectrum p g).conjugate := by
  ext <;> simp [smoothFirst, smoothSecond]

/-- The smooth spectrum as a reversal-conjugate family. -/
def smoothReversalFamily (p : ℝ) : ReversalConjugateSpectrumFamily where
  spectrum := smoothSpectrum p
  reverse_eq := smoothSpectrum_reverse p

theorem smoothSpectrum_inDomain
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (g : ℝ) :
    (smoothSpectrum p g).InDomain rightHalfPlaneLogBranch := by
  constructor
  · simpa [ReducedSpectrum2.InDomain, rightHalfPlaneLogBranch,
      smoothFirst] using hp
  · simpa [ReducedSpectrum2.InDomain, rightHalfPlaneLogBranch,
      smoothSecond] using sub_pos.mpr hp1

theorem smoothReversalFamily_branchCompatible
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (smoothReversalFamily p).BranchCompatible rightHalfPlaneLogBranch := by
  intro g
  constructor
  · apply rightHalfPlaneLogBranch_conjugationCompatible
    simpa [smoothReversalFamily, smoothSpectrum, smoothFirst] using hp
  · apply rightHalfPlaneLogBranch_conjugationCompatible
    simpa [smoothReversalFamily, smoothSpectrum, smoothSecond] using
      sub_pos.mpr hp1

/-- For `p ≠ 1/2` the smooth family never has a spectral collision. -/
theorem smoothSpectrum_ne
    {p : ℝ} (hp : p ≠ 1 / 2) (g : ℝ) :
    (smoothSpectrum p g).first ≠ (smoothSpectrum p g).second := by
  intro h
  have hre := congrArg Complex.re h
  simp [smoothFirst, smoothSecond] at hre
  apply hp
  linarith

/-- Pseudo entropy of the smooth control family on the right-half-plane branch. -/
def smoothPseudoEntropy (p g : ℝ) : ℂ :=
  spectralPseudoEntropy rightHalfPlaneLogBranch (smoothSpectrum p g)

/-- Complete validation sample for the smooth non-EP control. -/
def smoothValidationSample (p g : ℝ) : SpectralValidationSample where
  transition :=
    !![smoothFirst p g, 0;
       0, smoothSecond p g]
  reducedSpectrum := smoothSpectrum p g
  logBranch := rightHalfPlaneLogBranch
  nonHermitian :=
    ¬ (!![smoothFirst p g, 0;
          0, smoothSecond p g] : OpticalTensor2).IsHermitian

@[simp]
theorem smoothValidationSample_pseudoEntropy (p g : ℝ) :
    (smoothValidationSample p g).pseudoEntropy =
      smoothPseudoEntropy p g :=
  rfl

theorem smoothPseudoEntropy_reverse
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (g : ℝ) :
    smoothPseudoEntropy p (-g) = star (smoothPseudoEntropy p g) := by
  exact (smoothReversalFamily p).pseudoEntropy_reverse
    rightHalfPlaneLogBranch
    (smoothReversalFamily_branchCompatible hp hp1) g

theorem smoothPseudoEntropy_im_odd
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (g : ℝ) :
    (smoothPseudoEntropy p (-g)).im =
      -(smoothPseudoEntropy p g).im := by
  exact (smoothReversalFamily p).pseudoEntropy_im_odd
    rightHalfPlaneLogBranch
    (smoothReversalFamily_branchCompatible hp hp1) g

@[simp]
theorem smoothPseudoEntropy_im_zero
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (smoothPseudoEntropy p 0).im = 0 := by
  exact (smoothReversalFamily p).pseudoEntropy_im_zero
    rightHalfPlaneLogBranch
    (smoothReversalFamily_branchCompatible hp hp1)

theorem hasDerivAt_smoothFirst (p g : ℝ) :
    HasDerivAt (smoothFirst p) Complex.I g := by
  simpa only [smoothFirst, Complex.ofRealCLM_apply, Complex.ofReal_one,
    mul_one, mul_comm] using
    ((Complex.ofRealCLM.hasDerivAt (x := g)).mul_const Complex.I).const_add
      (p : ℂ)

theorem hasDerivAt_smoothSecond (p g : ℝ) :
    HasDerivAt (smoothSecond p) (-Complex.I) g := by
  simpa only [smoothSecond, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofRealCLM_apply, mul_neg, mul_one, sub_eq_add_neg,
    Complex.ofReal_one, mul_comm] using
    ((Complex.ofRealCLM.hasDerivAt (x := g)).mul_const (-Complex.I)).const_add
      ((1 - p : ℝ) : ℂ)

/-- Exact first derivative of the smooth pseudo entropy at the origin. -/
theorem hasDerivAt_smoothPseudoEntropy_zero
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt (smoothPseudoEntropy p)
      (-Complex.I *
        ((Real.log p : ℂ) - (Real.log (1 - p) : ℂ))) 0 := by
  have hmemFirst : smoothFirst p 0 ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa [smoothFirst] using hp
  have hmemSecond : smoothSecond p 0 ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa [smoothSecond] using sub_pos.mpr hp1
  have hfirst := hasDerivAt_smoothFirst p 0
  have hsecond := hasDerivAt_smoothSecond p 0
  have hlogFirst := hfirst.clog_real hmemFirst
  have hlogSecond := hsecond.clog_real hmemSecond
  have hsum := (hfirst.mul hlogFirst).add (hsecond.mul hlogSecond)
  have hlogp :
      Complex.log (p : ℂ) = (Real.log p : ℂ) :=
    (Complex.ofReal_log hp.le).symm
  have hlogq :
      Complex.log (1 - (p : ℂ)) = (Real.log (1 - p) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact (Complex.ofReal_log (sub_pos.mpr hp1).le).symm
  have hpC : (p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hp.ne'
  have hqC : (1 - (p : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hp1).ne'
  convert hsum.neg using 1
  simp only [neg_mul, smoothFirst, Complex.ofReal_zero, mul_zero, add_zero,
    smoothSecond, Complex.ofReal_sub, Complex.ofReal_one, sub_zero,
    neg_add_rev, neg_neg]
  rw [hlogp, hlogq]
  field_simp [hpC, hqC]
  ring

/-- The imaginary reading has a nonzero first derivative when `p ≠ 1/2`. -/
theorem hasDerivAt_smoothPseudoEntropy_im_zero
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun g ↦ (smoothPseudoEntropy p g).im)
      (-(Real.log p - Real.log (1 - p))) 0 := by
  have hcomplex := hasDerivAt_smoothPseudoEntropy_zero hp hp1
  simpa using
    (Complex.imCLM.hasFDerivAt.comp 0 hcomplex.hasFDerivAt).hasDerivAt

theorem smoothPseudoEntropy_im_derivative_ne_zero
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (hpHalf : p ≠ 1 / 2) :
    -(Real.log p - Real.log (1 - p)) ≠ 0 := by
  intro hzero
  have hlog : Real.log p = Real.log (1 - p) := by linarith
  have hexp := congrArg Real.exp hlog
  rw [Real.exp_log hp, Real.exp_log (sub_pos.mpr hp1)] at hexp
  apply hpHalf
  linarith

/--
Topological "sufficiently small nonzero `g`" statement.

On a punctured neighborhood of the origin the imaginary pseudo entropy is
nonzero.  The model is trace one, branch-cut-free, and nondegenerate there
(indeed, for every real `g`).
-/
theorem smoothPseudoEntropy_eventually_im_ne_zero
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (hpHalf : p ≠ 1 / 2) :
    ∀ᶠ g in 𝓝[≠] (0 : ℝ), (smoothPseudoEntropy p g).im ≠ 0 := by
  exact (hasDerivAt_smoothPseudoEntropy_im_zero hp hp1).eventually_ne
    (smoothPseudoEntropy_im_derivative_ne_zero hp hp1 hpHalf)

/-
### Exponential reparameterization

`Real.sinh g = (exp g - exp (-g))/2` turns the preceding affine calculation
into the exponential family used by the concrete control model.
-/

/-- Exponentially generated smooth spectrum. -/
def exponentialSmoothSpectrum (p g : ℝ) : ReducedSpectrum2 :=
  smoothSpectrum p (Real.sinh g)

/-- The reparameterization is explicitly generated by `exp g` and `exp (-g)`. -/
theorem exponentialSmoothSpectrum_eq_exp (p g : ℝ) :
    exponentialSmoothSpectrum p g =
      smoothSpectrum p ((Real.exp g - Real.exp (-g)) / 2) := by
  rw [exponentialSmoothSpectrum, Real.sinh_eq]

theorem exponentialSmoothSpectrum_reverse (p g : ℝ) :
    exponentialSmoothSpectrum p (-g) =
      (exponentialSmoothSpectrum p g).conjugate := by
  rw [exponentialSmoothSpectrum, Real.sinh_neg,
    exponentialSmoothSpectrum, smoothSpectrum_reverse]

theorem exponentialSmoothSpectrum_inDomain
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (g : ℝ) :
    (exponentialSmoothSpectrum p g).InDomain
      rightHalfPlaneLogBranch :=
  smoothSpectrum_inDomain hp hp1 (Real.sinh g)

/-- The exponential control never has an eigenvalue collision for `p ≠ 1/2`. -/
theorem exponentialSmoothSpectrum_ne
    {p : ℝ} (hpHalf : p ≠ 1 / 2) (g : ℝ) :
    (exponentialSmoothSpectrum p g).first ≠
      (exponentialSmoothSpectrum p g).second :=
  smoothSpectrum_ne hpHalf (Real.sinh g)

/-- Pseudo entropy of the exponentially generated smooth control. -/
def exponentialSmoothPseudoEntropy (p g : ℝ) : ℂ :=
  smoothPseudoEntropy p (Real.sinh g)

/-- Complete sample for the exponentially generated smooth control. -/
def exponentialSmoothValidationSample (p g : ℝ) :
    SpectralValidationSample :=
  smoothValidationSample p (Real.sinh g)

@[simp]
theorem exponentialSmoothValidationSample_pseudoEntropy (p g : ℝ) :
    (exponentialSmoothValidationSample p g).pseudoEntropy =
      exponentialSmoothPseudoEntropy p g :=
  rfl

theorem exponentialSmoothPseudoEntropy_reverse
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (g : ℝ) :
    exponentialSmoothPseudoEntropy p (-g) =
      star (exponentialSmoothPseudoEntropy p g) := by
  simp only [exponentialSmoothPseudoEntropy, Real.sinh_neg]
  exact smoothPseudoEntropy_reverse hp hp1 (Real.sinh g)

theorem exponentialSmoothPseudoEntropy_im_odd
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (g : ℝ) :
    (exponentialSmoothPseudoEntropy p (-g)).im =
      -(exponentialSmoothPseudoEntropy p g).im := by
  have h := congrArg Complex.im
    (exponentialSmoothPseudoEntropy_reverse hp hp1 g)
  simpa using h

@[simp]
theorem exponentialSmoothPseudoEntropy_im_zero
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (exponentialSmoothPseudoEntropy p 0).im = 0 := by
  simpa [exponentialSmoothPseudoEntropy] using
    smoothPseudoEntropy_im_zero hp hp1

/-- The exponential family has the same nonzero first response at `g = 0`. -/
theorem hasDerivAt_exponentialSmoothPseudoEntropy_im_zero
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt
      (fun g ↦ (exponentialSmoothPseudoEntropy p g).im)
      (-(Real.log p - Real.log (1 - p))) 0 := by
  have houter :
      HasDerivAt (fun u ↦ (smoothPseudoEntropy p u).im)
        (-(Real.log p - Real.log (1 - p))) (Real.sinh 0) := by
    simpa using hasDerivAt_smoothPseudoEntropy_im_zero hp hp1
  simpa [exponentialSmoothPseudoEntropy] using
    houter.comp 0 (Real.hasDerivAt_sinh 0)

/--
For asymmetric real weights, every sufficiently small nonzero gauge strength
produces a nonzero imaginary pseudo entropy without an EP or branch crossing.
-/
theorem exponentialSmoothPseudoEntropy_eventually_im_ne_zero
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (hpHalf : p ≠ 1 / 2) :
    ∀ᶠ g in 𝓝[≠] (0 : ℝ),
      (exponentialSmoothPseudoEntropy p g).im ≠ 0 := by
  exact
    (hasDerivAt_exponentialSmoothPseudoEntropy_im_zero hp hp1).eventually_ne
      (smoothPseudoEntropy_im_derivative_ne_zero hp hp1 hpHalf)

/-- The smooth control is at the selected internal-time origin at `g = 0`. -/
theorem smoothTransition_atInternalTimeOrigin
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    AtInternalTimeOrigin
      (spectralTransitionState rightHalfPlaneLogBranch
        (smoothSpectrum p 0) True) := by
  exact reversalFamily_atInternalTimeOrigin
    (smoothReversalFamily p) rightHalfPlaneLogBranch
    (smoothReversalFamily_branchCompatible hp hp1) True

/-
## Pure-gauge no-go control
-/

/-- The constant trace-one spectrum of `gaugeTransition (1/2) t g`. -/
def pureGaugeSpectrum (t : ℝ) : ReducedSpectrum2 where
  first := ((1 / 2 + t : ℝ) : ℂ)
  second := ((1 / 2 - t : ℝ) : ℂ)
  trace_one := by
    push_cast
    ring

/-- Spectral pseudo entropy of the pure-gauge control. -/
def pureGaugePseudoEntropy (t : ℝ) : ℂ :=
  spectralPseudoEntropy rightHalfPlaneLogBranch (pureGaugeSpectrum t)

/-- Complete validation sample for the pure-similarity control family. -/
def pureGaugeValidationSample (t g : ℝ) : SpectralValidationSample where
  transition := gaugeTransition (1 / 2) t g
  reducedSpectrum := pureGaugeSpectrum t
  logBranch := rightHalfPlaneLogBranch
  nonHermitian := ¬ (gaugeTransition (1 / 2) t g).IsHermitian

@[simp]
theorem pureGaugeValidationSample_pseudoEntropy (t g : ℝ) :
    (pureGaugeValidationSample t g).pseudoEntropy =
      pureGaugePseudoEntropy t :=
  rfl

theorem pureGaugeSpectrum_inDomain
    {t : ℝ} (htLower : -(1 / 2 : ℝ) < t) (htUpper : t < 1 / 2) :
    (pureGaugeSpectrum t).InDomain rightHalfPlaneLogBranch := by
  constructor
  · change 0 < (1 / 2 + t : ℝ)
    linarith
  · simpa [ReducedSpectrum2.InDomain, pureGaugeSpectrum,
      rightHalfPlaneLogBranch] using sub_pos.mpr htUpper

/-- The pure-gauge spectral pseudo entropy is real. -/
theorem pureGaugePseudoEntropy_im_eq_zero
    {t : ℝ} (htLower : -(1 / 2 : ℝ) < t) (htUpper : t < 1 / 2) :
    (pureGaugePseudoEntropy t).im = 0 := by
  have hplus : 0 ≤ (1 / 2 + t : ℝ) :=
    by linarith
  have hminus : 0 ≤ (1 / 2 - t : ℝ) :=
    (sub_pos.mpr htUpper).le
  rw [pureGaugePseudoEntropy, spectralPseudoEntropy]
  change
    (-(((1 / 2 + t : ℝ) : ℂ) *
        Complex.log ((1 / 2 + t : ℝ) : ℂ) +
      ((1 / 2 - t : ℝ) : ℂ) *
        Complex.log ((1 / 2 - t : ℝ) : ℂ))).im = 0
  rw [← Complex.ofReal_log hplus, ← Complex.ofReal_log hminus]
  simp

theorem pureGaugeTransition_atInternalTimeOrigin
    {t : ℝ} (htLower : -(1 / 2 : ℝ) < t) (htUpper : t < 1 / 2)
    (nonHermitian : Prop) :
    AtInternalTimeOrigin
      (spectralTransitionState rightHalfPlaneLogBranch
        (pureGaugeSpectrum t) nonHermitian) := by
  exact pureGaugePseudoEntropy_im_eq_zero htLower htUpper

/-- The optical transition uses exactly the existing right/left hoppings. -/
theorem gaugeTransition_entries_eq_hopping (H : ImaginaryGaugeHopping) :
    gaugeTransition (1 / 2) H.base H.strength =
      nonreciprocalTensor (1 / 2) H.right H.left := by
  rfl

/--
Nonzero gauge strength gives a nonreciprocal matrix while the pure-gauge
spectral entropy remains at the selected origin.
-/
theorem nonreciprocalPureGauge_atInternalTimeOrigin
    {t g : ℝ}
    (ht : t ≠ 0) (hg : g ≠ 0)
    (htLower : -(1 / 2 : ℝ) < t) (htUpper : t < 1 / 2) :
    ¬ IsReciprocal (gaugeTransition (1 / 2) t g) ∧
      AtInternalTimeOrigin
        (spectralTransitionState rightHalfPlaneLogBranch
          (pureGaugeSpectrum t) True) := by
  constructor
  · rw [gaugeTransition, nonreciprocalTensor_reciprocal_iff]
    simpa [ImaginaryGaugeHopping.right, ImaginaryGaugeHopping.left] using
      (ImaginaryGaugeHopping.directedHopping_ne_of_strength_ne_zero
        (H := ImaginaryGaugeHopping.mk t g) ht hg)
  · exact pureGaugeTransition_atInternalTimeOrigin htLower htUpper True

/-
## Exceptional-point family
-/

/-- The reciprocal representative of the exceptional-point family. -/
def exceptionalPointBase (t γ : ℝ) : OpticalTensor2 :=
  !![(1 / 2 : ℂ) + Complex.I * (γ : ℂ), (t : ℂ);
    (t : ℂ), (1 / 2 : ℂ) - Complex.I * (γ : ℂ)]

/-- Pure-gauge transport of the exceptional-point representative. -/
def exceptionalPointMatrix (t γ g : ℝ) : OpticalTensor2 :=
  gaugeMatrix g * exceptionalPointBase t γ * gaugeMatrix (-g)

@[simp]
theorem exceptionalPointMatrix_zero (t γ : ℝ) :
    exceptionalPointMatrix t γ 0 = exceptionalPointBase t γ := by
  simp [exceptionalPointMatrix]

/-- Entrywise form of the transported exceptional-point matrix. -/
theorem exceptionalPointMatrix_entries (t γ g : ℝ) :
    exceptionalPointMatrix t γ g =
      !![(1 / 2 : ℂ) + Complex.I * (γ : ℂ),
          ((t * Real.exp g : ℝ) : ℂ);
        ((t * Real.exp (-g) : ℝ) : ℂ),
          (1 / 2 : ℂ) - Complex.I * (γ : ℂ)] := by
  have hcancelC :
      Complex.exp ((g : ℂ) / 2) * Complex.exp (-(g : ℂ) / 2) = 1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 1
    all_goals ring_nf
  have hpositiveC :
      Complex.exp ((g : ℂ) / 2) * Complex.exp ((g : ℂ) / 2) =
        Complex.exp (g : ℂ) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hnegativeC :
      Complex.exp (-(g : ℂ) / 2) * Complex.exp (-(g : ℂ) / 2) =
        Complex.exp (-(g : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [exceptionalPointMatrix, gaugeMatrix, Complex.ofReal_exp,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_neg,
      exceptionalPointBase, one_div, Matrix.cons_mul, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, Matrix.smul_cons,
      smul_eq_mul, Matrix.smul_empty, Matrix.tail_cons, zero_smul,
      Matrix.empty_vecMul, add_zero, zero_add, Matrix.empty_mul,
      Equiv.symm_apply_apply, neg_neg, Fin.zero_eta, Fin.isValue,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two,
      Matrix.cons_val_one, mul_zero, Complex.ofReal_mul]
    calc
      Complex.exp ((g : ℂ) / 2) *
          ((2 : ℂ)⁻¹ + Complex.I * (γ : ℂ)) *
          Complex.exp (-(g : ℂ) / 2) =
        ((2 : ℂ)⁻¹ + Complex.I * (γ : ℂ)) *
          (Complex.exp ((g : ℂ) / 2) *
            Complex.exp (-(g : ℂ) / 2)) := by ring
      _ = (2 : ℂ)⁻¹ + Complex.I * (γ : ℂ) := by rw [hcancelC]; ring
  · simp only [exceptionalPointMatrix, gaugeMatrix, Complex.ofReal_exp,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_neg,
      exceptionalPointBase, one_div, Matrix.cons_mul, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, Matrix.smul_cons,
      smul_eq_mul, Matrix.smul_empty, Matrix.tail_cons, zero_smul,
      Matrix.empty_vecMul, add_zero, zero_add, Matrix.empty_mul,
      Equiv.symm_apply_apply, neg_neg, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_two, mul_zero, Complex.ofReal_mul]
    rw [← hpositiveC]
    ring
  · simp only [exceptionalPointMatrix, gaugeMatrix, Complex.ofReal_exp,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_neg,
      exceptionalPointBase, one_div, Matrix.cons_mul, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, Matrix.smul_cons,
      smul_eq_mul, Matrix.smul_empty, Matrix.tail_cons, zero_smul,
      Matrix.empty_vecMul, add_zero, zero_add, Matrix.empty_mul,
      Equiv.symm_apply_apply, neg_neg, Fin.mk_one, Fin.isValue, Fin.zero_eta,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      Fin.sum_univ_two, mul_zero, Complex.ofReal_mul]
    rw [← hnegativeC]
    ring
  · simp only [exceptionalPointMatrix, gaugeMatrix, Complex.ofReal_exp,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_neg,
      exceptionalPointBase, one_div, Matrix.cons_mul, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, Matrix.smul_cons,
      smul_eq_mul, Matrix.smul_empty, Matrix.tail_cons, zero_smul,
      Matrix.empty_vecMul, add_zero, zero_add, Matrix.empty_mul,
      Equiv.symm_apply_apply, neg_neg, Fin.mk_one, Fin.isValue,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Fin.sum_univ_two,
      Matrix.cons_val_zero, mul_zero, Complex.ofReal_mul]
    calc
      Complex.exp (-(g : ℂ) / 2) *
          ((2 : ℂ)⁻¹ - Complex.I * (γ : ℂ)) *
          Complex.exp ((g : ℂ) / 2) =
        ((2 : ℂ)⁻¹ - Complex.I * (γ : ℂ)) *
          (Complex.exp (-(g : ℂ) / 2) *
            Complex.exp ((g : ℂ) / 2)) := by ring
      _ = (2 : ℂ)⁻¹ - Complex.I * (γ : ℂ) := by
        rw [show Complex.exp (-(g : ℂ) / 2) *
          Complex.exp ((g : ℂ) / 2) = 1 by simpa [mul_comm] using hcancelC]
        ring

/-- Exceptional-point transport is a similarity, so `g` cannot move the EP. -/
def exceptionalPointSimilarity (t γ g : ℝ) :
    SimilarityWitness (exceptionalPointBase t γ)
      (exceptionalPointMatrix t γ g) where
  change := gaugeMatrix g
  inverse := gaugeMatrix (-g)
  change_mul_inverse := gaugeMatrix_mul_neg g
  inverse_mul_change := gaugeMatrix_neg_mul g
  target_eq := rfl

@[simp]
theorem exceptionalPointMatrix_trace (t γ g : ℝ) :
    (exceptionalPointMatrix t γ g).trace = 1 := by
  rw [(exceptionalPointSimilarity t γ g).trace_eq]
  simp [exceptionalPointBase, Matrix.trace_fin_two]
  ring

@[simp]
theorem exceptionalPointMatrix_det (t γ g : ℝ) :
    (exceptionalPointMatrix t γ g).det =
      (1 / 4 : ℂ) + (γ : ℂ) ^ 2 - (t : ℂ) ^ 2 := by
  rw [(exceptionalPointSimilarity t γ g).det_eq]
  simp [exceptionalPointBase, Matrix.det_fin_two]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem exceptionalPointMatrix_charpoly_independent (t γ g : ℝ) :
    (exceptionalPointMatrix t γ g).charpoly =
      (exceptionalPointMatrix t γ 0).charpoly := by
  rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two,
    exceptionalPointMatrix_trace, exceptionalPointMatrix_trace,
    exceptionalPointMatrix_det, exceptionalPointMatrix_det]

/-- Spectral equation; its right-hand side is independent of `g`. -/
theorem exceptionalPoint_hasEigenvalue_iff
    (t γ g : ℝ) (μ : ℂ) :
    (tensorEnd (exceptionalPointMatrix t γ g)).HasEigenvalue μ ↔
      (μ - (1 / 2 : ℂ)) ^ 2 =
        ((t ^ 2 - γ ^ 2 : ℝ) : ℂ) := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, tensorEnd,
    Matrix.charpoly_toLin', Matrix.charpoly_fin_two]
  change Polynomial.eval μ
      (Polynomial.X ^ 2 -
        Polynomial.C (exceptionalPointMatrix t γ g).trace *
          Polynomial.X +
        Polynomial.C (exceptionalPointMatrix t γ g).det) = 0 ↔ _
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    exceptionalPointMatrix_trace, exceptionalPointMatrix_det]
  push_cast
  constructor <;> intro h
  · ring_nf at h ⊢
    linear_combination h
  · ring_nf at h ⊢
    linear_combination h

/-- Positive-discriminant scale. -/
def exceptionalRealScale (t γ : ℝ) : ℝ :=
  Real.sqrt (t ^ 2 - γ ^ 2)

/-- Negative-discriminant scale. -/
def exceptionalComplexScale (t γ : ℝ) : ℝ :=
  Real.sqrt (γ ^ 2 - t ^ 2)

def exceptionalRealEigenvaluePlus (t γ : ℝ) : ℂ :=
  ((1 / 2 + exceptionalRealScale t γ : ℝ) : ℂ)

def exceptionalRealEigenvalueMinus (t γ : ℝ) : ℂ :=
  ((1 / 2 - exceptionalRealScale t γ : ℝ) : ℂ)

def exceptionalComplexEigenvaluePlus (t γ : ℝ) : ℂ :=
  (1 / 2 : ℂ) + Complex.I * (exceptionalComplexScale t γ : ℂ)

def exceptionalComplexEigenvalueMinus (t γ : ℝ) : ℂ :=
  (1 / 2 : ℂ) - Complex.I * (exceptionalComplexScale t γ : ℂ)

theorem exceptionalPoint_realEigenvalues
    {t γ : ℝ} (hdisc : γ ^ 2 < t ^ 2) (g : ℝ) :
    (tensorEnd (exceptionalPointMatrix t γ g)).HasEigenvalue
        (exceptionalRealEigenvaluePlus t γ) ∧
      (tensorEnd (exceptionalPointMatrix t γ g)).HasEigenvalue
        (exceptionalRealEigenvalueMinus t γ) := by
  have hs :
      exceptionalRealScale t γ ^ 2 = t ^ 2 - γ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hdisc.le)
  constructor
  · rw [exceptionalPoint_hasEigenvalue_iff, exceptionalRealEigenvaluePlus]
    have hsC :
        (exceptionalRealScale t γ : ℂ) ^ 2 =
          ((t ^ 2 - γ ^ 2 : ℝ) : ℂ) := by exact_mod_cast hs
    convert hsC using 1
    all_goals push_cast
    all_goals ring
  · rw [exceptionalPoint_hasEigenvalue_iff, exceptionalRealEigenvalueMinus]
    have hsC :
        (exceptionalRealScale t γ : ℂ) ^ 2 =
          ((t ^ 2 - γ ^ 2 : ℝ) : ℂ) := by exact_mod_cast hs
    convert hsC using 1
    all_goals push_cast
    all_goals ring

/-- Complete eigenvalue classification in the positive-discriminant region. -/
theorem exceptionalPoint_real_hasEigenvalue_iff
    {t γ : ℝ} (hdisc : γ ^ 2 < t ^ 2) (g : ℝ) (μ : ℂ) :
    (tensorEnd (exceptionalPointMatrix t γ g)).HasEigenvalue μ ↔
      μ = exceptionalRealEigenvaluePlus t γ ∨
        μ = exceptionalRealEigenvalueMinus t γ := by
  rw [exceptionalPoint_hasEigenvalue_iff]
  have hs :
      exceptionalRealScale t γ ^ 2 = t ^ 2 - γ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hdisc.le)
  have hsC :
      (exceptionalRealScale t γ : ℂ) ^ 2 =
        ((t ^ 2 - γ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hs
  rw [← hsC, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (hplus | hminus)
    · left
      rw [exceptionalRealEigenvaluePlus]
      push_cast
      linear_combination hplus
    · right
      rw [exceptionalRealEigenvalueMinus]
      push_cast
      linear_combination hminus
  · rintro (hplus | hminus)
    · left
      rw [exceptionalRealEigenvaluePlus] at hplus
      push_cast at hplus
      linear_combination hplus
    · right
      rw [exceptionalRealEigenvalueMinus] at hminus
      push_cast at hminus
      linear_combination hminus

theorem exceptionalPoint_complexEigenvalues
    {t γ : ℝ} (hdisc : t ^ 2 < γ ^ 2) (g : ℝ) :
    (tensorEnd (exceptionalPointMatrix t γ g)).HasEigenvalue
        (exceptionalComplexEigenvaluePlus t γ) ∧
      (tensorEnd (exceptionalPointMatrix t γ g)).HasEigenvalue
        (exceptionalComplexEigenvalueMinus t γ) := by
  have hs :
      exceptionalComplexScale t γ ^ 2 = γ ^ 2 - t ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hdisc.le)
  constructor <;> rw [exceptionalPoint_hasEigenvalue_iff]
  · have hsC :
        (exceptionalComplexScale t γ : ℂ) ^ 2 =
          ((γ ^ 2 - t ^ 2 : ℝ) : ℂ) := by exact_mod_cast hs
    rw [exceptionalComplexEigenvaluePlus]
    have hcancel :
        (1 / 2 : ℂ) + Complex.I * (exceptionalComplexScale t γ : ℂ) -
            1 / 2 =
          Complex.I * (exceptionalComplexScale t γ : ℂ) := by ring
    rw [hcancel]
    rw [mul_pow, Complex.I_sq, hsC]
    push_cast
    ring
  · have hsC :
        (exceptionalComplexScale t γ : ℂ) ^ 2 =
          ((γ ^ 2 - t ^ 2 : ℝ) : ℂ) := by exact_mod_cast hs
    rw [exceptionalComplexEigenvalueMinus]
    have hcancel :
        (1 / 2 : ℂ) - Complex.I * (exceptionalComplexScale t γ : ℂ) -
            1 / 2 =
          -Complex.I * (exceptionalComplexScale t γ : ℂ) := by ring
    rw [hcancel]
    rw [mul_pow, hsC]
    simp [Complex.I_sq]

/-- Complete eigenvalue classification in the negative-discriminant region. -/
theorem exceptionalPoint_complex_hasEigenvalue_iff
    {t γ : ℝ} (hdisc : t ^ 2 < γ ^ 2) (g : ℝ) (μ : ℂ) :
    (tensorEnd (exceptionalPointMatrix t γ g)).HasEigenvalue μ ↔
      μ = exceptionalComplexEigenvaluePlus t γ ∨
        μ = exceptionalComplexEigenvalueMinus t γ := by
  rw [exceptionalPoint_hasEigenvalue_iff]
  have hs :
      exceptionalComplexScale t γ ^ 2 = γ ^ 2 - t ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hdisc.le)
  have hsC :
      (exceptionalComplexScale t γ : ℂ) ^ 2 =
        ((γ ^ 2 - t ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hs
  have hroot :
      (Complex.I * (exceptionalComplexScale t γ : ℂ)) ^ 2 =
        ((t ^ 2 - γ ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, hsC]
    push_cast
    ring
  rw [← hroot, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (hplus | hminus)
    · left
      rw [exceptionalComplexEigenvaluePlus]
      linear_combination hplus
    · right
      rw [exceptionalComplexEigenvalueMinus]
      linear_combination hminus
  · rintro (hplus | hminus)
    · left
      rw [exceptionalComplexEigenvaluePlus] at hplus
      linear_combination hplus
    · right
      rw [exceptionalComplexEigenvalueMinus] at hminus
      linear_combination hminus

theorem exceptionalComplexEigenvalues_conjugate (t γ : ℝ) :
    exceptionalComplexEigenvalueMinus t γ =
      star (exceptionalComplexEigenvaluePlus t γ) := by
  simp [exceptionalComplexEigenvalueMinus,
    exceptionalComplexEigenvaluePlus, sub_eq_add_neg]

/-- Normalized conjugate-pair spectrum in the negative-discriminant region. -/
def exceptionalComplexSpectrum (t γ : ℝ) : ReducedSpectrum2 where
  first := exceptionalComplexEigenvaluePlus t γ
  second := exceptionalComplexEigenvalueMinus t γ
  trace_one := by
    simp [exceptionalComplexEigenvaluePlus,
      exceptionalComplexEigenvalueMinus]
    ring

theorem exceptionalComplexSpectrum_inDomain (t γ : ℝ) :
    (exceptionalComplexSpectrum t γ).InDomain
      rightHalfPlaneLogBranch := by
  constructor <;>
    simp [exceptionalComplexSpectrum,
      exceptionalComplexEigenvaluePlus, exceptionalComplexEigenvalueMinus,
      rightHalfPlaneLogBranch]

/--
A complex-conjugate eigenvalue pair can still have real pseudo entropy.

This is the entropy-side control showing that entering the broken spectral
region does not by itself force a nonzero internal-time reading.
-/
theorem exceptionalComplexSpectrum_pseudoEntropy_im_eq_zero (t γ : ℝ) :
    (spectralPseudoEntropy rightHalfPlaneLogBranch
      (exceptionalComplexSpectrum t γ)).im = 0 := by
  let z := exceptionalComplexEigenvaluePlus t γ
  have hz : 0 < z.re := by
    simp [z, exceptionalComplexEigenvaluePlus]
  have hcompat :=
    rightHalfPlaneLogBranch_conjugationCompatible (z := z) hz
  have hminus :
      exceptionalComplexEigenvalueMinus t γ = star z := by
    simpa [z] using exceptionalComplexEigenvalues_conjugate t γ
  rw [spectralPseudoEntropy]
  change
    (-(z * rightHalfPlaneLogBranch.value z +
      exceptionalComplexEigenvalueMinus t γ *
        rightHalfPlaneLogBranch.value
          (exceptionalComplexEigenvalueMinus t γ))).im = 0
  rw [hminus, hcompat.2.2]
  simp
  ring

/-- At zero discriminant the two algebraic eigenvalues coalesce completely. -/
theorem exceptionalPoint_coalesced_iff
    {t γ : ℝ} (hdisc : t ^ 2 = γ ^ 2) (g : ℝ) (μ : ℂ) :
    (tensorEnd (exceptionalPointMatrix t γ g)).HasEigenvalue μ ↔
      μ = (1 / 2 : ℂ) := by
  rw [exceptionalPoint_hasEigenvalue_iff, hdisc]
  norm_num
  exact sub_eq_zero

/-- A nonzero vector spanning the eigenspace at zero discriminant. -/
def exceptionalPointEigenvector (t γ g : ℝ) : Fin 2 → ℂ :=
  ![((t * Real.exp g : ℝ) : ℂ), -Complex.I * (γ : ℂ)]

theorem exceptionalPointEigenvector_ne_zero
    {t γ g : ℝ} (ht : t ≠ 0) :
    exceptionalPointEigenvector t γ g ≠ 0 := by
  intro hzero
  have hfirst := congrFun hzero 0
  simp only [exceptionalPointEigenvector, Complex.ofReal_mul,
    Complex.ofReal_exp, neg_mul, Fin.isValue, Matrix.cons_val_zero,
    Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero, Complex.exp_ne_zero,
    or_false] at hfirst
  exact ht hfirst

theorem exceptionalPointEigenvector_eigen
    {t γ : ℝ} (hdisc : t ^ 2 = γ ^ 2) (g : ℝ) :
    tensorEnd (exceptionalPointMatrix t γ g)
        (exceptionalPointEigenvector t γ g) =
      (1 / 2 : ℂ) • exceptionalPointEigenvector t γ g := by
  have hprodExpC :
      Complex.exp (-(g : ℂ)) * Complex.exp (g : ℂ) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hdiscC : (t : ℂ) ^ 2 = (γ : ℂ) ^ 2 := by
    exact_mod_cast hdisc
  rw [tensorEnd, Matrix.toLin'_apply, exceptionalPointMatrix_entries]
  funext i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, one_div, Complex.ofReal_mul,
      Complex.ofReal_exp, Complex.ofReal_neg, Fin.zero_eta, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, exceptionalPointEigenvector, neg_mul,
      Fin.sum_univ_two, Matrix.cons_val_one, mul_neg, Pi.smul_apply,
      smul_eq_mul]
    ring
  · simp only [one_div, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_neg, Fin.mk_one, Fin.isValue, Matrix.cons_mulVec,
      Matrix.cons_dotProduct, Matrix.dotProduct_of_isEmpty, add_zero,
      Matrix.empty_mulVec, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.smul_apply, smul_eq_mul, exceptionalPointEigenvector, neg_mul,
      Matrix.head_cons, Matrix.tail_cons]
    have htransport :
        (t : ℂ) ^ 2 * Complex.exp (-(g : ℂ)) *
            Complex.exp (g : ℂ) =
          (t : ℂ) ^ 2 := by
      calc
        (t : ℂ) ^ 2 * Complex.exp (-(g : ℂ)) *
            Complex.exp (g : ℂ) =
          (t : ℂ) ^ 2 *
            (Complex.exp (-(g : ℂ)) * Complex.exp (g : ℂ)) := by ring
        _ = (t : ℂ) ^ 2 := by rw [hprodExpC]; ring
    ring_nf
    rw [htransport]
    rw [hdiscC]
    simp [Complex.I_sq]

/--
Every eigenvector at the coalesced eigenvalue is a multiple of the displayed
vector.  Together with `exceptionalPointEigenvector_ne_zero`, this is the
one-dimensional eigenspace statement.
-/
theorem exceptionalPoint_eigenvector_isMultiple
    {t γ g : ℝ} (ht : t ≠ 0) (_hdisc : t ^ 2 = γ ^ 2)
    {v : Fin 2 → ℂ}
    (hv :
      tensorEnd (exceptionalPointMatrix t γ g) v =
        (1 / 2 : ℂ) • v) :
    ∃ c : ℂ, v = c • exceptionalPointEigenvector t γ g := by
  rw [tensorEnd, Matrix.toLin'_apply, exceptionalPointMatrix_entries] at hv
  have hrow := congrFun hv 0
  simp only [Matrix.mulVec, dotProduct, one_div, Complex.ofReal_mul,
    Complex.ofReal_exp, Complex.ofReal_neg, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    Fin.sum_univ_two, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at hrow
  have hdenR : t * Real.exp g ≠ 0 :=
    mul_ne_zero ht (Real.exp_ne_zero g)
  have hdenC : ((t * Real.exp g : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hdenR
  refine ⟨v 0 / ((t * Real.exp g : ℝ) : ℂ), ?_⟩
  funext i
  fin_cases i
  · change v 0 =
      (v 0 / ((t * Real.exp g : ℝ) : ℂ)) *
        ((t * Real.exp g : ℝ) : ℂ)
    rw [div_mul_cancel₀ _ hdenC]
  · change v 1 =
      (v 0 / ((t * Real.exp g : ℝ) : ℂ)) *
        (-Complex.I * (γ : ℂ))
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hdenC).2
    push_cast
    ring_nf at hrow ⊢
    linear_combination hrow

/-- Two independent eigenvectors cannot exist at the coalesced eigenvalue. -/
theorem exceptionalPoint_not_independentEigenvectorPair
    {t γ g : ℝ} (ht : t ≠ 0) (hdisc : t ^ 2 = γ ^ 2) :
    ¬ ∃ v w : Fin 2 → ℂ,
        tensorEnd (exceptionalPointMatrix t γ g) v =
            (1 / 2 : ℂ) • v ∧
          tensorEnd (exceptionalPointMatrix t γ g) w =
            (1 / 2 : ℂ) • w ∧
          LinearIndependent ℂ ![v, w] := by
  rintro ⟨v, w, hv, hw, hlin⟩
  obtain ⟨a, hva⟩ :=
    exceptionalPoint_eigenvector_isMultiple ht hdisc hv
  obtain ⟨b, hwb⟩ :=
    exceptionalPoint_eigenvector_isMultiple ht hdisc hw
  have hvne : v ≠ 0 := by
    simpa using hlin.ne_zero 0
  have ha : a ≠ 0 := by
    intro ha
    apply hvne
    rw [hva, ha]
    simp
  have hmultiple : (b / a) • v = w := by
    rw [hva, hwb, smul_smul]
    congr 1
    field_simp [ha]
  exact ((LinearIndependent.pair_iff' hvne).mp hlin (b / a)) hmultiple

/-- Parameter-level exceptional-point predicate for this concrete family. -/
def IsExceptionalPoint (t γ : ℝ) : Prop :=
  t ≠ 0 ∧ t ^ 2 = γ ^ 2

theorem isExceptionalPoint_defective
    {t γ : ℝ} (hEP : IsExceptionalPoint t γ) (g : ℝ) :
    ¬ ∃ v w : Fin 2 → ℂ,
        tensorEnd (exceptionalPointMatrix t γ g) v =
            (1 / 2 : ℂ) • v ∧
          tensorEnd (exceptionalPointMatrix t γ g) w =
            (1 / 2 : ℂ) • w ∧
          LinearIndependent ℂ ![v, w] :=
  exceptionalPoint_not_independentEigenvectorPair hEP.1 hEP.2

/-- The coalesced trace-one spectrum used for the entropy-side EP control. -/
def coalescedSpectrum : ReducedSpectrum2 where
  first := (1 / 2 : ℂ)
  second := (1 / 2 : ℂ)
  trace_one := by ring

/-- Complete sample connecting a coalesced spectrum to the concrete EP matrix. -/
def coalescedValidationSample (t γ g : ℝ) : SpectralValidationSample where
  transition := exceptionalPointMatrix t γ g
  reducedSpectrum := coalescedSpectrum
  logBranch := rightHalfPlaneLogBranch
  nonHermitian := ¬ (exceptionalPointMatrix t γ g).IsHermitian

@[simp]
theorem coalescedValidationSample_pseudoEntropy (t γ g : ℝ) :
    (coalescedValidationSample t γ g).pseudoEntropy =
      spectralPseudoEntropy rightHalfPlaneLogBranch coalescedSpectrum :=
  rfl

/-- An EP can still have a real pseudo entropy on a conjugation-compatible branch. -/
theorem coalescedSpectrum_atInternalTimeOrigin :
    AtInternalTimeOrigin
      (spectralTransitionState rightHalfPlaneLogBranch
        coalescedSpectrum True) := by
  change (spectralPseudoEntropy rightHalfPlaneLogBranch coalescedSpectrum).im = 0
  rw [spectralPseudoEntropy]
  change
    (-((1 / 2 : ℂ) * Complex.log (1 / 2 : ℂ) +
      (1 / 2 : ℂ) * Complex.log (1 / 2 : ℂ))).im = 0
  have him : (Complex.log (1 / 2 : ℂ)).im = 0 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.log_im]
    exact Complex.arg_ofReal_of_nonneg (by norm_num)
  rw [Complex.neg_im, Complex.add_im, Complex.mul_im, him]
  norm_num

/-- The same EP control remains at the origin under every pure gauge strength. -/
theorem exceptionalPointSample_atInternalTimeOrigin
    {t γ : ℝ} (hEP : IsExceptionalPoint t γ) (g : ℝ) :
    IsExceptionalPoint t γ ∧
      AtInternalTimeOrigin (coalescedValidationSample t γ g).transitionState :=
  ⟨hEP, coalescedSpectrum_atInternalTimeOrigin⟩

/-- Exact common-branch jump applied to the coalesced EP spectrum. -/
theorem coalescedSpectrum_commonBranchShift (k : ℤ) :
    spectralPseudoEntropyShifted rightHalfPlaneLogBranch k k
        coalescedSpectrum -
      spectralPseudoEntropy rightHalfPlaneLogBranch coalescedSpectrum =
        -(k : ℂ) * LogBranch.twoPiI :=
  spectralPseudoEntropy_commonShift_sub
    rightHalfPlaneLogBranch k coalescedSpectrum

end

end PhotonicImaginaryGaugeBridge
end QuantumValidation
end LeanPlayground

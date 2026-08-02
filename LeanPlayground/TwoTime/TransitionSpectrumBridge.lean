/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.SymplecticHolonomy
import LeanPlayground.QuantumValidation.SpectralPseudoEntropy

/-!
# From oriented gauge pairs to reduced transition spectra

The spectrum map is model data.  The only structural requirement is that
reversing an oriented gauge pair conjugates its two-value spectrum, possibly
after exchanging the two labels.  Existing branch-explicit pseudo-entropy
theorems then make the imaginary part odd under reversal.

A simple branch-resolved two-level spectrum is supplied as a toy model.  It is
not asserted to be the unique spectrum associated with a two-time path.
-/

namespace LeanPlayground
namespace TwoTime

noncomputable section

open ConeGauge
open QuantumValidation
open scoped ComplexConjugate

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/--
Model-dependent reduced spectrum attached to every oriented constrained gauge
pair, with order-free conjugation under reversal.
-/
structure TransitionSpectrumBridge (η : TwoTimeMetric V) where
  spectrum : OrientedGaugePair η → ReducedSpectrum2
  spectrum_reverse : ∀ pair,
    (spectrum pair.reverse).ConjugateUpToSwap (spectrum pair)

namespace TransitionSpectrumBridge

variable {η : TwoTimeMetric V}

/-- Two spectral bridges are equal when their spectrum maps are equal. -/
@[ext]
theorem ext
    (left right : TransitionSpectrumBridge η)
    (h : left.spectrum = right.spectrum) :
    left = right := by
  cases left
  cases right
  cases h
  rfl

/-- One logarithm branch is conjugation-compatible with every recorded spectrum. -/
def BranchCompatible
    (bridge : TransitionSpectrumBridge η) (branch : LogBranch) : Prop :=
  ∀ pair,
    branch.ConjugationCompatible (bridge.spectrum pair).first ∧
      branch.ConjugationCompatible (bridge.spectrum pair).second

/-- Invariance of a spectral bridge under one selected `Sp2R` element. -/
def Sp2Invariant
    (bridge : TransitionSpectrumBridge η) (g : Sp2R) : Prop :=
  ∀ pair, bridge.spectrum (g • pair) = bridge.spectrum pair

/-- A selected invariant `Sp2R` element leaves every reduced spectrum fixed. -/
theorem spectrum_sp2
    (bridge : TransitionSpectrumBridge η)
    (g : Sp2R) (hinvariant : bridge.Sp2Invariant g)
    (pair : OrientedGaugePair η) :
    bridge.spectrum (g • pair) = bridge.spectrum pair :=
  hinvariant pair

/-- Combining an invariant `Sp2R` action with orientation reversal conjugates
the spectrum, up to exchange of its two labels. -/
theorem spectrum_sp2_reverse
    (bridge : TransitionSpectrumBridge η)
    (g : Sp2R) (hinvariant : bridge.Sp2Invariant g)
    (pair : OrientedGaugePair η) :
    (bridge.spectrum (g • pair.reverse)).ConjugateUpToSwap
      (bridge.spectrum pair) := by
  rw [← OrientedGaugePair.reverse_smul]
  have h := bridge.spectrum_reverse (g • pair)
  rw [hinvariant pair] at h
  exact h

/-- Branch-explicit pseudo entropy of an oriented gauge pair. -/
def pseudoEntropy
    (bridge : TransitionSpectrumBridge η)
    (branch : LogBranch) (pair : OrientedGaugePair η) : ℂ :=
  spectralPseudoEntropy branch (bridge.spectrum pair)

/-- Spectral `Sp2R` invariance descends to branch-explicit pseudo entropy. -/
theorem pseudoEntropy_sp2
    (bridge : TransitionSpectrumBridge η)
    (branch : LogBranch)
    (g : Sp2R) (hinvariant : bridge.Sp2Invariant g)
    (pair : OrientedGaugePair η) :
    bridge.pseudoEntropy branch (g • pair) =
      bridge.pseudoEntropy branch pair := by
  unfold pseudoEntropy
  rw [hinvariant pair]

/-- Export one oriented spectral sample to the conservative scalar clock API. -/
def transitionState
    (bridge : TransitionSpectrumBridge η)
    (branch : LogBranch) (nonHermitian : Prop)
    (pair : OrientedGaugePair η) : TransitionState where
  nonHermitian := nonHermitian
  pseudoEntropy := bridge.pseudoEntropy branch pair

@[simp]
theorem transitionState_pseudoEntropy
    (bridge : TransitionSpectrumBridge η)
    (branch : LogBranch) (nonHermitian : Prop)
    (pair : OrientedGaugePair η) :
    (bridge.transitionState branch nonHermitian pair).pseudoEntropy =
      bridge.pseudoEntropy branch pair :=
  rfl

/-- Reversing the endpoint order conjugates pseudo entropy. -/
theorem pseudoEntropy_reverse
    (bridge : TransitionSpectrumBridge η)
    (branch : LogBranch)
    (hbranch : bridge.BranchCompatible branch)
    (pair : OrientedGaugePair η) :
    bridge.pseudoEntropy branch pair.reverse =
      star (bridge.pseudoEntropy branch pair) := by
  exact spectralPseudoEntropy_conj_up_to_swap
    branch (bridge.spectrum pair.reverse) (bridge.spectrum pair)
    (bridge.spectrum_reverse pair) (hbranch pair).1 (hbranch pair).2

/-- An invariant `Sp2R` transformation followed by orientation reversal
conjugates pseudo entropy. -/
theorem pseudoEntropy_sp2_reverse
    (bridge : TransitionSpectrumBridge η)
    (branch : LogBranch)
    (g : Sp2R) (hinvariant : bridge.Sp2Invariant g)
    (hbranch : bridge.BranchCompatible branch)
    (pair : OrientedGaugePair η) :
    bridge.pseudoEntropy branch (g • pair.reverse) =
      star (bridge.pseudoEntropy branch pair) := by
  rw [bridge.pseudoEntropy_sp2 branch g hinvariant pair.reverse]
  exact bridge.pseudoEntropy_reverse branch hbranch pair

/-- The pseudo-entropy imaginary part is odd under endpoint reversal. -/
theorem pseudoEntropy_im_reverse
    (bridge : TransitionSpectrumBridge η)
    (branch : LogBranch)
    (hbranch : bridge.BranchCompatible branch)
    (pair : OrientedGaugePair η) :
    (bridge.pseudoEntropy branch pair.reverse).im =
      -(bridge.pseudoEntropy branch pair).im := by
  have h := congrArg Complex.im
    (bridge.pseudoEntropy_reverse branch hbranch pair)
  simpa using h

/-- The pseudo-entropy imaginary part is odd under an invariant `Sp2R`
transformation combined with endpoint reversal. -/
theorem pseudoEntropy_im_sp2_reverse
    (bridge : TransitionSpectrumBridge η)
    (branch : LogBranch)
    (g : Sp2R) (hinvariant : bridge.Sp2Invariant g)
    (hbranch : bridge.BranchCompatible branch)
    (pair : OrientedGaugePair η) :
    (bridge.pseudoEntropy branch (g • pair.reverse)).im =
      -(bridge.pseudoEntropy branch pair).im := by
  have h := congrArg Complex.im
    (bridge.pseudoEntropy_sp2_reverse branch g hinvariant hbranch pair)
  simpa using h

/-- The pseudo-entropy real part is even under endpoint reversal. -/
theorem pseudoEntropy_re_reverse
    (bridge : TransitionSpectrumBridge η)
    (branch : LogBranch)
    (hbranch : bridge.BranchCompatible branch)
    (pair : OrientedGaugePair η) :
    (bridge.pseudoEntropy branch pair.reverse).re =
      (bridge.pseudoEntropy branch pair).re := by
  have h := congrArg Complex.re
    (bridge.pseudoEntropy_reverse branch hbranch pair)
  simpa using h

/-- The pseudo-entropy real part is even under an invariant `Sp2R`
transformation combined with endpoint reversal. -/
theorem pseudoEntropy_re_sp2_reverse
    (bridge : TransitionSpectrumBridge η)
    (branch : LogBranch)
    (g : Sp2R) (hinvariant : bridge.Sp2Invariant g)
    (hbranch : bridge.BranchCompatible branch)
    (pair : OrientedGaugePair η) :
    (bridge.pseudoEntropy branch (g • pair.reverse)).re =
      (bridge.pseudoEntropy branch pair).re := by
  have h := congrArg Complex.re
    (bridge.pseudoEntropy_sp2_reverse branch g hinvariant hbranch pair)
  simpa using h

/-- A reversal-fixed oriented pair lies at the pseudo-entropy imaginary origin. -/
theorem pseudoEntropy_im_eq_zero_of_reverse_eq
    (bridge : TransitionSpectrumBridge η)
    (branch : LogBranch)
    (hbranch : bridge.BranchCompatible branch)
    (pair : OrientedGaugePair η)
    (hfixed : pair.reverse = pair) :
    (bridge.pseudoEntropy branch pair).im = 0 := by
  have h := bridge.pseudoEntropy_im_reverse branch hbranch pair
  rw [hfixed] at h
  linarith

/-- The identity oriented pair has zero pseudo-entropy imaginary part. -/
theorem pseudoEntropy_im_refl_eq_zero
    (bridge : TransitionSpectrumBridge η)
    (branch : LogBranch)
    (hbranch : bridge.BranchCompatible branch)
    (z : ConstrainedPhasePoint η) :
    (bridge.pseudoEntropy branch (OrientedGaugePair.refl z)).im = 0 := by
  apply bridge.pseudoEntropy_im_eq_zero_of_reverse_eq branch hbranch
  exact OrientedGaugePair.refl_reverse z

end TransitionSpectrumBridge

/--
Trace-one branch-resolved two-level spectrum
`(p + i κ τ, 1-p-i κ τ)`.
-/
def phaseResolvedSpectrum (p κ τ : ℝ) : ReducedSpectrum2 where
  first := (p : ℂ) + Complex.I * ((κ * τ : ℝ) : ℂ)
  second := ((1 - p : ℝ) : ℂ) - Complex.I * ((κ * τ : ℝ) : ℂ)
  trace_one := by
    push_cast
    ring

@[simp]
theorem phaseResolvedSpectrum_first (p κ τ : ℝ) :
    (phaseResolvedSpectrum p κ τ).first =
      (p : ℂ) + Complex.I * ((κ * τ : ℝ) : ℂ) :=
  rfl

@[simp]
theorem phaseResolvedSpectrum_second (p κ τ : ℝ) :
    (phaseResolvedSpectrum p κ τ).second =
      ((1 - p : ℝ) : ℂ) - Complex.I * ((κ * τ : ℝ) : ℂ) :=
  rfl

@[simp]
theorem phaseResolvedSpectrum_reverse (p κ τ : ℝ) :
    phaseResolvedSpectrum p κ (-τ) =
      (phaseResolvedSpectrum p κ τ).conjugate := by
  ext <;> simp [phaseResolvedSpectrum]

theorem phaseResolvedSpectrum_rightHalfPlane_compatible
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (κ τ : ℝ) :
    LogBranch.rightHalfPlane.ConjugationCompatible
        (phaseResolvedSpectrum p κ τ).first ∧
      LogBranch.rightHalfPlane.ConjugationCompatible
        (phaseResolvedSpectrum p κ τ).second := by
  constructor
  · apply LogBranch.rightHalfPlane_conjugationCompatible
    simpa [phaseResolvedSpectrum] using hp
  · apply LogBranch.rightHalfPlane_conjugationCompatible
    simpa [phaseResolvedSpectrum] using sub_pos.mpr hp1

/-- Pseudo entropy of the branch-resolved two-level toy spectrum. -/
def phaseResolvedPseudoEntropy (p κ τ : ℝ) : ℂ :=
  spectralPseudoEntropy LogBranch.rightHalfPlane
    (phaseResolvedSpectrum p κ τ)

/--
At zero resolved phase the toy pseudo entropy is real.  The inequalities on
`p` keep both spectral values inside the open right-half-plane branch.
-/
@[simp]
theorem phaseResolvedPseudoEntropy_im_zero
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (κ : ℝ) :
    (phaseResolvedPseudoEntropy p κ 0).im = 0 := by
  have hconj :
      phaseResolvedPseudoEntropy p κ (-0) =
        star (phaseResolvedPseudoEntropy p κ 0) := by
    apply spectralPseudoEntropy_conj_up_to_swap
    · exact Or.inl (phaseResolvedSpectrum_reverse p κ 0)
    · exact (phaseResolvedSpectrum_rightHalfPlane_compatible
        hp hp1 κ 0).1
    · exact (phaseResolvedSpectrum_rightHalfPlane_compatible
        hp hp1 κ 0).2
  have him := congrArg Complex.im hconj
  have hodd :
      (phaseResolvedPseudoEntropy p κ 0).im =
        -(phaseResolvedPseudoEntropy p κ 0).im := by
    simpa using him
  linarith

/--
At zero resolved phase the real part is the binary Shannon entropy.  This
also records that vanishing oriented phase need not make the real part vanish.
-/
theorem phaseResolvedPseudoEntropy_re_at_zero
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (κ : ℝ) :
    (phaseResolvedPseudoEntropy p κ 0).re =
      -p * Real.log p - (1 - p) * Real.log (1 - p) := by
  have hlogp :
      Complex.log (p : ℂ) = (Real.log p : ℂ) :=
    (Complex.ofReal_log hp.le).symm
  have hlogOneSubP :
      Complex.log (1 - (p : ℂ)) =
        (Real.log (1 - p) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact (Complex.ofReal_log (sub_pos.mpr hp1).le).symm
  simp [phaseResolvedPseudoEntropy, spectralPseudoEntropy,
    phaseResolvedSpectrum, LogBranch.rightHalfPlane, hlogp, hlogOneSubP]
  ring

/--
Build the toy spectral bridge from any reversal-odd real parameter on oriented
gauge pairs.  A path model may supply this parameter as `Φ / ℏ`.
-/
def phaseResolvedBridge
    {η : TwoTimeMetric V}
    (parameter : OrientedGaugePair η → ℝ)
    (parameter_reverse : ∀ pair, parameter pair.reverse = -parameter pair)
    (p κ : ℝ) :
    TransitionSpectrumBridge η where
  spectrum pair := phaseResolvedSpectrum p κ (parameter pair)
  spectrum_reverse pair := by
    left
    rw [parameter_reverse]
    exact phaseResolvedSpectrum_reverse p κ (parameter pair)

theorem phaseResolvedBridge_branchCompatible
    {η : TwoTimeMetric V}
    (parameter : OrientedGaugePair η → ℝ)
    (parameter_reverse : ∀ pair, parameter pair.reverse = -parameter pair)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (κ : ℝ) :
    (phaseResolvedBridge parameter parameter_reverse p κ).BranchCompatible
      LogBranch.rightHalfPlane := by
  intro pair
  exact phaseResolvedSpectrum_rightHalfPlane_compatible
    hp hp1 κ (parameter pair)

/-- Spectrum obtained directly from one selected two-path symplectic phase. -/
def holonomySpectrum
    {η : TwoTimeMetric V} {n₀ n₁ : ℕ}
    (p κ hbar : ℝ)
    (interference : OrientedGaugeInterference η n₀ n₁) :
    ReducedSpectrum2 :=
  phaseResolvedSpectrum p κ (interference.relativePhase / hbar)

@[simp]
theorem holonomySpectrum_reverse
    {η : TwoTimeMetric V} {n₀ n₁ : ℕ}
    (p κ hbar : ℝ)
    (interference : OrientedGaugeInterference η n₀ n₁) :
    holonomySpectrum p κ hbar interference.reverse =
      (holonomySpectrum p κ hbar interference).conjugate := by
  rw [holonomySpectrum, holonomySpectrum,
    OrientedGaugeInterference.relativePhase_reverse]
  convert phaseResolvedSpectrum_reverse p κ
    (interference.relativePhase / hbar) using 1
  all_goals ring_nf

@[simp]
theorem holonomySpectrum_swap
    {η : TwoTimeMetric V} {n₀ n₁ : ℕ}
    (p κ hbar : ℝ)
    (interference : OrientedGaugeInterference η n₀ n₁) :
    holonomySpectrum p κ hbar interference.swap =
      (holonomySpectrum p κ hbar interference).conjugate := by
  rw [holonomySpectrum, holonomySpectrum,
    OrientedGaugeInterference.relativePhase_swap]
  convert phaseResolvedSpectrum_reverse p κ
    (interference.relativePhase / hbar) using 1
  all_goals ring_nf

/-- Pseudo entropy of the selected branch-resolved holonomy spectrum. -/
def holonomyPseudoEntropy
    {η : TwoTimeMetric V} {n₀ n₁ : ℕ}
    (p κ hbar : ℝ)
    (interference : OrientedGaugeInterference η n₀ n₁) : ℂ :=
  spectralPseudoEntropy LogBranch.rightHalfPlane
    (holonomySpectrum p κ hbar interference)

theorem holonomyPseudoEntropy_reverse
    {η : TwoTimeMetric V} {n₀ n₁ : ℕ}
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (κ hbar : ℝ)
    (interference : OrientedGaugeInterference η n₀ n₁) :
    holonomyPseudoEntropy p κ hbar interference.reverse =
      star (holonomyPseudoEntropy p κ hbar interference) := by
  apply spectralPseudoEntropy_conj_up_to_swap
  · exact Or.inl (holonomySpectrum_reverse p κ hbar interference)
  · exact (phaseResolvedSpectrum_rightHalfPlane_compatible
      hp hp1 κ (interference.relativePhase / hbar)).1
  · exact (phaseResolvedSpectrum_rightHalfPlane_compatible
      hp hp1 κ (interference.relativePhase / hbar)).2

theorem holonomyPseudoEntropy_im_reverse
    {η : TwoTimeMetric V} {n₀ n₁ : ℕ}
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (κ hbar : ℝ)
    (interference : OrientedGaugeInterference η n₀ n₁) :
    (holonomyPseudoEntropy p κ hbar interference.reverse).im =
      -(holonomyPseudoEntropy p κ hbar interference).im := by
  have h := congrArg Complex.im
    (holonomyPseudoEntropy_reverse hp hp1 κ hbar interference)
  simpa using h

/-- The holonomy pseudo-entropy real part is even under path reversal. -/
theorem holonomyPseudoEntropy_re_reverse
    {η : TwoTimeMetric V} {n₀ n₁ : ℕ}
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (κ hbar : ℝ)
    (interference : OrientedGaugeInterference η n₀ n₁) :
    (holonomyPseudoEntropy p κ hbar interference.reverse).re =
      (holonomyPseudoEntropy p κ hbar interference).re := by
  have h := congrArg Complex.re
    (holonomyPseudoEntropy_reverse hp hp1 κ hbar interference)
  simpa using h

theorem holonomyPseudoEntropy_im_swap
    {η : TwoTimeMetric V} {n₀ n₁ : ℕ}
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (κ hbar : ℝ)
    (interference : OrientedGaugeInterference η n₀ n₁) :
    (holonomyPseudoEntropy p κ hbar interference.swap).im =
      -(holonomyPseudoEntropy p κ hbar interference).im := by
  have hconj :
      holonomyPseudoEntropy p κ hbar interference.swap =
        star (holonomyPseudoEntropy p κ hbar interference) := by
    apply spectralPseudoEntropy_conj_up_to_swap
    · exact Or.inl (holonomySpectrum_swap p κ hbar interference)
    · exact (phaseResolvedSpectrum_rightHalfPlane_compatible
        hp hp1 κ (interference.relativePhase / hbar)).1
    · exact (phaseResolvedSpectrum_rightHalfPlane_compatible
        hp hp1 κ (interference.relativePhase / hbar)).2
  have h := congrArg Complex.im hconj
  simpa using h

/--
Explicit compatibility between a symplectic holonomy clock and a spectral
pseudo-entropy clock.  The equality of their readings remains model data.
-/
structure HolonomyPseudoEntropyClockRealization
    (η : TwoTimeMetric V) (Tick : Type v) [Preorder Tick]
    (n₀ n₁ : ℕ) where
  holonomy : SymplecticHolonomyClockRealization η Tick n₀ n₁
  orientedInterference :
    Tick → OrientedGaugeInterference η n₀ n₁
  interference_agrees : ∀ tick,
    (orientedInterference tick).toDiscreteInterference =
      holonomy.interference tick
  spectrumBridge : TransitionSpectrumBridge η
  branch : LogBranch
  branchCompatible : spectrumBridge.BranchCompatible branch
  nonHermitian : Tick → Prop
  reading_eq : ∀ tick,
    (spectrumBridge.pseudoEntropy branch
      (orientedInterference tick).pair).im =
        holonomy.clock.unwrappedTime tick

namespace HolonomyPseudoEntropyClockRealization

variable {η : TwoTimeMetric V} {Tick : Type v} [Preorder Tick]
variable {n₀ n₁ : ℕ}

/-- Forget geometric provenance and retain the existing progressing clock API. -/
def toPseudoEntropyClockRealization
    (realization :
      HolonomyPseudoEntropyClockRealization η Tick n₀ n₁) :
    PseudoEntropyClockRealization Tick where
  clock := realization.holonomy.clock
  trajectory tick :=
    realization.spectrumBridge.transitionState realization.branch
      (realization.nonHermitian tick)
      (realization.orientedInterference tick).pair
  reading_eq_unwrappedTime tick := realization.reading_eq tick

end HolonomyPseudoEntropyClockRealization

end

end TwoTime
end LeanPlayground

/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.SpinTransitionSpectrum

/-!
# CP covariance of symplectic-spin pseudo entropy

This module completes the chain

`Pin parity + charge conjugation → total tensor transport → reduced spectrum
→ branch-explicit pseudo entropy`.

The logarithm branch remains explicit.  Under conjugation compatibility, CP
path reversal conjugates pseudo entropy; consequently its real part is even
and its imaginary part is odd.
-/

namespace LeanPlayground
namespace TwoTime

noncomputable section

open QuantumValidation
open scoped ComplexConjugate

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℝ V]
variable {η : TwoTimeMetric V}
variable {Spinor : Type v} [AddCommGroup Spinor] [Module ℂ Spinor]
variable {n₀ n₁ : ℕ}

namespace SpinTransitionReduction

variable
  (cpStructure : SpinorCPStructure η Spinor)
  (model : SpinHolonomyModel cpStructure n₀ n₁)
  (reduction : SpinTransitionReduction cpStructure model)

/-- Branch validity and conjugation compatibility for one path spectrum. -/
def PathBranchCompatible
    (branch : LogBranch)
    (interference : OrientedGaugeInterference η n₀ n₁) : Prop :=
  branch.ConjugationCompatible
      (reduction.pathSpectrum cpStructure model interference).first ∧
    branch.ConjugationCompatible
      (reduction.pathSpectrum cpStructure model interference).second

/-- Branch-explicit pseudo entropy of one total symplectic-spin transition. -/
def pathPseudoEntropy
    (branch : LogBranch)
    (interference : OrientedGaugeInterference η n₀ n₁) : ℂ :=
  spectralPseudoEntropy branch
    (reduction.pathSpectrum cpStructure model interference)

/--
The path denoted `CP · γ` is the reversed interference whose total transition
was proved to be the Pin-plus-charge CP transform of that of `γ`.
-/
theorem pathPseudoEntropy_cp
    (branch : LogBranch)
    (interference : OrientedGaugeInterference η n₀ n₁)
    (hbranch :
      reduction.PathBranchCompatible cpStructure model branch interference) :
    reduction.pathPseudoEntropy cpStructure model branch
        interference.reverse =
      star
        (reduction.pathPseudoEntropy cpStructure model branch interference) := by
  exact spectralPseudoEntropy_conj_up_to_swap
    branch
    (reduction.pathSpectrum cpStructure model interference.reverse)
    (reduction.pathSpectrum cpStructure model interference)
    (reduction.pathSpectrum_reverse cpStructure model interference)
    hbranch.1 hbranch.2

/-- The real part of symplectic-spin pseudo entropy is CP even. -/
theorem pathPseudoEntropy_re_cp
    (branch : LogBranch)
    (interference : OrientedGaugeInterference η n₀ n₁)
    (hbranch :
      reduction.PathBranchCompatible cpStructure model branch interference) :
    (reduction.pathPseudoEntropy cpStructure model branch
      interference.reverse).re =
      (reduction.pathPseudoEntropy cpStructure model branch interference).re := by
  have h := congrArg Complex.re
    (reduction.pathPseudoEntropy_cp cpStructure model branch interference hbranch)
  simpa using h

/-- The imaginary part of symplectic-spin pseudo entropy is CP odd. -/
theorem pathPseudoEntropy_im_cp
    (branch : LogBranch)
    (interference : OrientedGaugeInterference η n₀ n₁)
    (hbranch :
      reduction.PathBranchCompatible cpStructure model branch interference) :
    (reduction.pathPseudoEntropy cpStructure model branch
      interference.reverse).im =
      -(reduction.pathPseudoEntropy cpStructure model branch interference).im := by
  have h := congrArg Complex.im
    (reduction.pathPseudoEntropy_cp cpStructure model branch interference hbranch)
  simpa using h

end SpinTransitionReduction

namespace SpinTransitionSpectrumRealization

variable
  (cpStructure : SpinorCPStructure η Spinor)
  (model : SpinHolonomyModel cpStructure n₀ n₁)
  (realization : SpinTransitionSpectrumRealization cpStructure model)

/--
Pair-indexed pseudo entropy of the coherent CP/spin-holonomy realization.

By `toTransitionSpectrumBridge_eq`, this is also the pseudo entropy of the
original `SpinorCPStructure` transition, not a second independently chosen
spectrum.
-/
def cpPseudoEntropy
    (branch : LogBranch) (pair : OrientedGaugePair η) : ℂ :=
  (realization.toTransitionSpectrumBridge cpStructure model).pseudoEntropy
    branch pair

/-- CP reversal conjugates the selected pair-indexed pseudo entropy. -/
theorem cpPseudoEntropy_reverse
    (branch : LogBranch)
    (hbranch :
      (realization.toTransitionSpectrumBridge cpStructure model).BranchCompatible
        branch)
    (pair : OrientedGaugePair η) :
    realization.cpPseudoEntropy cpStructure model branch pair.reverse =
      star
        (realization.cpPseudoEntropy cpStructure model branch pair) :=
  (realization.toTransitionSpectrumBridge cpStructure model).pseudoEntropy_reverse
    branch hbranch pair

/-- The selected pair-indexed pseudo-entropy real part is CP even. -/
theorem cpPseudoEntropy_re_reverse
    (branch : LogBranch)
    (hbranch :
      (realization.toTransitionSpectrumBridge cpStructure model).BranchCompatible
        branch)
    (pair : OrientedGaugePair η) :
    (realization.cpPseudoEntropy cpStructure model branch
      pair.reverse).re =
      (realization.cpPseudoEntropy cpStructure model branch pair).re :=
  (realization.toTransitionSpectrumBridge cpStructure model).pseudoEntropy_re_reverse
    branch hbranch pair

/-- The selected pair-indexed pseudo-entropy imaginary part is CP odd. -/
theorem cpPseudoEntropy_im_reverse
    (branch : LogBranch)
    (hbranch :
      (realization.toTransitionSpectrumBridge cpStructure model).BranchCompatible
        branch)
    (pair : OrientedGaugePair η) :
    (realization.cpPseudoEntropy cpStructure model branch
      pair.reverse).im =
      -(realization.cpPseudoEntropy cpStructure model branch pair).im :=
  (realization.toTransitionSpectrumBridge cpStructure model).pseudoEntropy_im_reverse
    branch hbranch pair

end SpinTransitionSpectrumRealization

end

end TwoTime
end LeanPlayground

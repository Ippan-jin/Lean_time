/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.SpinHolonomy

/-!
# Reduced spectra of symplectic-spin transitions

The total tensor transport constructed in `SpinHolonomy` is converted into a
state by acting on an explicitly chosen CP-invariant input.  The canonical
equivalence `ℂ ⊗[ℂ] Spinor ≃ Spinor` then reduces the result to the spinor
sector, where the single spectrum map already carried by
`SpinorCPStructure` is used.

To reuse the existing pair-indexed `TransitionSpectrumBridge`, a model must
also choose one interference path for each oriented gauge pair and prove that
the choice respects endpoint reversal.  No uniqueness of such a path is
assumed.  A final realization law identifies the path-constructed transition
with the transition already recorded by `SpinorCPStructure`; this prevents
the two constructions from silently defining unrelated spectral bridges.

The map from a spinor to `ReducedSpectrum2` remains a model-dependent contract.
This file does not claim to have formalized a partial trace or an eigenvalue
algorithm.
-/

namespace LeanPlayground
namespace TwoTime

noncomputable section

open QuantumValidation

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℝ V]
variable {η : TwoTimeMetric V}
variable {Spinor : Type v} [AddCommGroup Spinor] [Module ℂ Spinor]
variable {n₀ n₁ : ℕ}

/-- A CP-fixed input for the total symplectic-spin transport. -/
structure SpinTransitionReduction
    (cpStructure : SpinorCPStructure η Spinor)
    (model : SpinHolonomyModel cpStructure n₀ n₁) where
  initial : TotalSpinor Spinor
  initial_cp :
    SpinHolonomyModel.totalCP cpStructure initial = initial

namespace SpinTransitionReduction

variable
  (cpStructure : SpinorCPStructure η Spinor)
  (model : SpinHolonomyModel cpStructure n₀ n₁)
  (reduction : SpinTransitionReduction cpStructure model)

/-- The evolved total state obtained from the selected CP-invariant input. -/
def evolvedTransition
    (interference : OrientedGaugeInterference η n₀ n₁) :
    TotalSpinor Spinor :=
  SpinHolonomyModel.totalTransition cpStructure model interference
    reduction.initial

/-- Path reversal is realized by the full tensor-product CP action. -/
theorem evolvedTransition_reverse
    (interference : OrientedGaugeInterference η n₀ n₁) :
    reduction.evolvedTransition cpStructure model interference.reverse =
      SpinHolonomyModel.totalCP cpStructure
        (reduction.evolvedTransition cpStructure model interference) := by
  rw [evolvedTransition, evolvedTransition]
  calc
    SpinHolonomyModel.totalTransition cpStructure model
          interference.reverse reduction.initial =
        SpinHolonomyModel.totalTransition cpStructure model
          interference.reverse
            (SpinHolonomyModel.totalCP cpStructure reduction.initial) := by
              rw [reduction.initial_cp]
    _ =
        SpinHolonomyModel.totalCP cpStructure
          (SpinHolonomyModel.totalTransition cpStructure model
            interference reduction.initial) :=
      (SpinHolonomyModel.totalTransition_cp cpStructure model interference
        reduction.initial).symm

/--
Canonical reduction of the evolved tensor state to the spinor sector.

This is the structural identification `ℂ ⊗[ℂ] Spinor ≃ Spinor`; it is not a
partial trace over an additional physical subsystem.
-/
def reducedTransition
    (interference : OrientedGaugeInterference η n₀ n₁) :
    Spinor :=
  TensorProduct.lid ℂ Spinor
    (reduction.evolvedTransition cpStructure model interference)

/-- Path reversal acts on the reduced transition by spinorial CP. -/
theorem reducedTransition_reverse
    (interference : OrientedGaugeInterference η n₀ n₁) :
    reduction.reducedTransition cpStructure model interference.reverse =
      cpStructure.cp
        (reduction.reducedTransition cpStructure model interference) := by
  rw [reducedTransition, reduction.evolvedTransition_reverse]
  exact SpinHolonomyModel.lid_totalCP cpStructure
    (reduction.evolvedTransition cpStructure model interference)

/--
Reduced spectrum of one oriented symplectic-spin interference, using the
model-dependent spectrum map already stored in `SpinorCPStructure`.
-/
def pathSpectrum
    (interference : OrientedGaugeInterference η n₀ n₁) :
    ReducedSpectrum2 :=
  cpStructure.spectrum
    (reduction.reducedTransition cpStructure model interference)

/-- CP path reversal conjugates the reduced spectrum, up to label exchange. -/
theorem pathSpectrum_reverse
    (interference : OrientedGaugeInterference η n₀ n₁) :
    (reduction.pathSpectrum cpStructure model
      interference.reverse).ConjugateUpToSwap
        (reduction.pathSpectrum cpStructure model interference) := by
  rw [pathSpectrum, pathSpectrum, reduction.reducedTransition_reverse]
  exact cpStructure.spectrum_cp
    (reduction.reducedTransition cpStructure model interference)

end SpinTransitionReduction

/--
A selected interference representative for every oriented gauge pair.

The first law records the endpoints represented by the path.  The second law
ensures that reversing the pair selects the CP-reversed interference, rather
than an unrelated path with the same endpoints.
-/
structure ReversalCompatibleInterferenceSelection
    (η : TwoTimeMetric V) (n₀ n₁ : ℕ) where
  interference :
    OrientedGaugePair η → OrientedGaugeInterference η n₀ n₁
  pair_eq :
    ∀ pair, (interference pair).pair = pair
  reverse_eq :
    ∀ pair, interference pair.reverse = (interference pair).reverse

namespace ReversalCompatibleInterferenceSelection

variable
  (cpStructure : SpinorCPStructure η Spinor)
  (model : SpinHolonomyModel cpStructure n₀ n₁)
  (reduction : SpinTransitionReduction cpStructure model)
  (selection : ReversalCompatibleInterferenceSelection η n₀ n₁)

/-- The selected total transition representative of an oriented gauge pair. -/
def transition
    (pair : OrientedGaugePair η) : TotalSpinor Spinor :=
  reduction.evolvedTransition cpStructure model
    (selection.interference pair)

/-- The selected pair transition is transformed by tensor-product CP on reversal. -/
theorem transition_reverse
    (pair : OrientedGaugePair η) :
    selection.transition cpStructure model reduction pair.reverse =
      SpinHolonomyModel.totalCP cpStructure
        (selection.transition cpStructure model reduction pair) := by
  rw [transition, transition, selection.reverse_eq]
  exact reduction.evolvedTransition_reverse cpStructure model
    (selection.interference pair)

/--
The total symplectic-spin construction supplies the existing abstract
transition-spectrum bridge.
-/
def toTransitionSpectrumBridge :
    TransitionSpectrumBridge η where
  spectrum pair :=
    reduction.pathSpectrum cpStructure model
      (selection.interference pair)
  spectrum_reverse pair := by
    rw [selection.reverse_eq]
    exact reduction.pathSpectrum_reverse cpStructure model
      (selection.interference pair)

@[simp]
theorem toTransitionSpectrumBridge_spectrum
    (pair : OrientedGaugePair η) :
    (selection.toTransitionSpectrumBridge cpStructure model reduction).spectrum
        pair =
      reduction.pathSpectrum cpStructure model
        (selection.interference pair) :=
  rfl

end ReversalCompatibleInterferenceSelection

/--
A coherent realization of the abstract spinorial transition by the selected
symplectic-spin path construction.

The agreement field is deliberately explicit: neither endpoint data nor CP
covariance alone determines a unique physical path or transition amplitude.
-/
structure SpinTransitionSpectrumRealization
    (cpStructure : SpinorCPStructure η Spinor)
    (model : SpinHolonomyModel cpStructure n₀ n₁) where
  reduction : SpinTransitionReduction cpStructure model
  selection : ReversalCompatibleInterferenceSelection η n₀ n₁
  transition_agrees :
    ∀ pair,
      cpStructure.transition pair =
        reduction.reducedTransition cpStructure model
          (selection.interference pair)

namespace SpinTransitionSpectrumRealization

variable
  (cpStructure : SpinorCPStructure η Spinor)
  (model : SpinHolonomyModel cpStructure n₀ n₁)
  (realization : SpinTransitionSpectrumRealization cpStructure model)

/-- The path-constructed transition-spectrum bridge. -/
def toTransitionSpectrumBridge : TransitionSpectrumBridge η :=
  realization.selection.toTransitionSpectrumBridge cpStructure model
    realization.reduction

/--
The path-constructed spectrum is exactly the spectrum of the transition
already carried by `SpinorCPStructure`.
-/
theorem spectrum_eq_cpSpectrum
    (pair : OrientedGaugePair η) :
    (realization.toTransitionSpectrumBridge cpStructure model).spectrum pair =
      cpStructure.toTransitionSpectrumBridge.spectrum pair := by
  change
    cpStructure.spectrum
        (realization.reduction.reducedTransition cpStructure model
          (realization.selection.interference pair)) =
      cpStructure.spectrum (cpStructure.transition pair)
  rw [realization.transition_agrees]

/-- The realization produces no second, inequivalent spectral bridge. -/
theorem toTransitionSpectrumBridge_eq :
    realization.toTransitionSpectrumBridge cpStructure model =
      cpStructure.toTransitionSpectrumBridge := by
  apply TransitionSpectrumBridge.ext
  funext pair
  exact realization.spectrum_eq_cpSpectrum cpStructure model pair

end SpinTransitionSpectrumRealization

end

end TwoTime
end LeanPlayground

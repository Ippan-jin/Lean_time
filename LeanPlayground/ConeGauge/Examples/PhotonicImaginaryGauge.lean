/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Photonic
import LeanPlayground.ConeGauge.Entropy.Constructors
import LeanPlayground.ConeGauge.Entropy.Reality

/-!
# Concrete photonic and imaginary-gauge examples

These examples exercise the nonreciprocal, reciprocal, isotropic, positive
gauge, negative gauge, and zero-base branches.
-/

namespace LeanPlayground
namespace ConeGauge
namespace Examples

open Photonic
open scoped Matrix

example : IsTimeReversalInvariant (nonreciprocalTensor 5 1 (-1)) :=
  nonreciprocalTensor_timeReversalInvariant 5 1 (-1)

example : ¬ IsReciprocal (nonreciprocalTensor 5 1 (-1)) := by
  rw [nonreciprocalTensor_reciprocal_iff]
  norm_num

example : ¬ (nonreciprocalTensor 5 1 (-1)).IsHermitian :=
  nonreciprocalTensor_not_isHermitian (by norm_num)

example :
    (Photonic.tensorEnd (nonreciprocalTensor 5 1 (-1))).HasEigenvalue
      (eigenvaluePlus 5 1 (-1)) :=
  nonreciprocalTensor_hasEigenvalue_plus (by norm_num)

example :
    (Photonic.tensorEnd (nonreciprocalTensor 5 1 (-1))).HasEigenvalue
      (eigenvalueMinus 5 1 (-1)) :=
  nonreciprocalTensor_hasEigenvalue_minus (by norm_num)

example :
    circularBasisᴴ * nonreciprocalTensor 5 1 (-1) * circularBasis =
      !![(5 : ℂ) + Complex.I, 0; 0, (5 : ℂ) - Complex.I] := by
  simpa using circularBasis_diagonalizes 5 1

example : IsReciprocal (nonreciprocalTensor 5 1 1) :=
  reciprocalControl_reciprocal 5 1

example : (nonreciprocalTensor 5 1 1).IsHermitian :=
  reciprocalControl_isHermitian 5 1

example :
    nonreciprocalTensor 5 0 0 = (5 : ℂ) • (1 : OpticalTensor2) :=
  nonreciprocalTensor_isotropic 5

def positiveGaugeExample : ImaginaryGaugeHopping :=
  ⟨2, 1⟩

def negativeGaugeExample : ImaginaryGaugeHopping :=
  positiveGaugeExample.reverse

example : positiveGaugeExample.right ≠ positiveGaugeExample.left :=
  ImaginaryGaugeHopping.directedHopping_ne_of_strength_ne_zero
    (by norm_num [positiveGaugeExample])
    (by norm_num [positiveGaugeExample])

example :
    positiveGaugeExample.right * positiveGaugeExample.left =
      positiveGaugeExample.base ^ 2 :=
  positiveGaugeExample.right_mul_left

example :
    positiveGaugeExample.base < positiveGaugeExample.right ∧
      0 < positiveGaugeExample.left ∧
      positiveGaugeExample.left < positiveGaugeExample.base :=
  ImaginaryGaugeHopping.positiveStrength_hopping_regime
    (by norm_num [positiveGaugeExample])
    (by norm_num [positiveGaugeExample])

example :
    0 < negativeGaugeExample.right ∧
      negativeGaugeExample.right < negativeGaugeExample.base ∧
      negativeGaugeExample.base < negativeGaugeExample.left :=
  ImaginaryGaugeHopping.negativeStrength_hopping_regime
    (by norm_num [negativeGaugeExample, positiveGaugeExample,
      ImaginaryGaugeHopping.reverse])
    (by norm_num [negativeGaugeExample, positiveGaugeExample,
      ImaginaryGaugeHopping.reverse])

example :
    (ImaginaryGaugeHopping.mk 0 1).IsReciprocal :=
  ImaginaryGaugeHopping.zeroBase_reciprocal 1

/--
Nonzero imaginary-gauge transport is compatible with a real pseudo entropy
whose internal-time reading remains at the origin.
-/
theorem nonzeroImaginaryGauge_compatible_with_internalTimeOrigin :
    ∃ H : ImaginaryGaugeHopping, ∃ τ : TransitionState,
      H.base ≠ 0 ∧ H.strength ≠ 0 ∧ H.right ≠ H.left ∧
        AtInternalTimeOrigin τ := by
  refine ⟨positiveGaugeExample,
    TransitionState.realPseudoEntropy True 7, ?_, ?_, ?_, ?_⟩
  · norm_num [positiveGaugeExample]
  · norm_num [positiveGaugeExample]
  · exact ImaginaryGaugeHopping.directedHopping_ne_of_strength_ne_zero
      (by norm_num [positiveGaugeExample])
      (by norm_num [positiveGaugeExample])
  · exact TransitionState.realPseudoEntropy_atInternalTimeOrigin True 7

end Examples
end ConeGauge
end LeanPlayground

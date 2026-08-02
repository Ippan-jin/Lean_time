/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Entropy.Reality

/-!
# Constructors for transition states

These constructors make examples less repetitive and keep the relationship
between pseudo-entropy components and internal-time readings explicit.
-/

namespace LeanPlayground
namespace ConeGauge

namespace TransitionState

/-- Build a transition state from real and imaginary pseudo-entropy parts. -/
def ofParts (nonHermitian : Prop) (re im : ℝ) : TransitionState where
  nonHermitian := nonHermitian
  pseudoEntropy := ⟨re, im⟩

@[simp]
theorem pseudoEntropy_re_ofParts (nonHermitian : Prop) (re im : ℝ) :
    (ofParts nonHermitian re im).pseudoEntropy.re = re :=
  rfl

@[simp]
theorem pseudoEntropy_im_ofParts (nonHermitian : Prop) (re im : ℝ) :
    (ofParts nonHermitian re im).pseudoEntropy.im = im :=
  rfl

@[simp]
theorem internalTimeReading_ofParts (nonHermitian : Prop) (re im : ℝ) :
    InternalTimeReading (ofParts nonHermitian re im) = im :=
  rfl

@[simp]
theorem atInternalTimeOrigin_ofParts_iff (nonHermitian : Prop) (re im : ℝ) :
    AtInternalTimeOrigin (ofParts nonHermitian re im) ↔ im = 0 :=
  Iff.rfl

theorem hasNonzeroInternalTimeReading_ofParts_iff
    (nonHermitian : Prop) (re im : ℝ) :
    HasNonzeroInternalTimeReading (ofParts nonHermitian re im) ↔ im ≠ 0 :=
  Iff.rfl

@[deprecated internalTimeReading_ofParts (since := "2026-07-22")]
theorem internalTime_ofParts (nonHermitian : Prop) (re im : ℝ) :
    InternalTimeReading (ofParts nonHermitian re im) = im :=
  internalTimeReading_ofParts nonHermitian re im

@[deprecated hasNonzeroInternalTimeReading_ofParts_iff
  (since := "2026-07-22")]
theorem hasInternalTime_ofParts_iff (nonHermitian : Prop) (re im : ℝ) :
    HasNonzeroInternalTimeReading (ofParts nonHermitian re im) ↔ im ≠ 0 :=
  hasNonzeroInternalTimeReading_ofParts_iff nonHermitian re im

theorem isRealPseudoEntropy_ofParts_iff (nonHermitian : Prop) (re im : ℝ) :
    IsRealPseudoEntropy (ofParts nonHermitian re im) ↔ im = 0 :=
  Iff.rfl

theorem hasRealPseudoEntropyScale_ofParts_iff
    (nonHermitian : Prop) (re im : ℝ) :
    HasRealPseudoEntropyScale (ofParts nonHermitian re im) ↔ re ≠ 0 :=
  Iff.rfl

/-- Build a transition state whose pseudo entropy is real. -/
def realPseudoEntropy (nonHermitian : Prop) (re : ℝ) : TransitionState :=
  ofParts nonHermitian re 0

theorem hasRealPseudoEntropyScale_realPseudoEntropy_iff
    (nonHermitian : Prop) (re : ℝ) :
    HasRealPseudoEntropyScale (realPseudoEntropy nonHermitian re) ↔ re ≠ 0 :=
  Iff.rfl

theorem realPseudoEntropy_isReal (nonHermitian : Prop) (re : ℝ) :
    IsRealPseudoEntropy (realPseudoEntropy nonHermitian re) :=
  rfl

theorem realPseudoEntropy_atInternalTimeOrigin
    (nonHermitian : Prop) (re : ℝ) :
    AtInternalTimeOrigin (realPseudoEntropy nonHermitian re) :=
  isRealPseudoEntropy_atInternalTimeOrigin
    (realPseudoEntropy_isReal nonHermitian re)

@[deprecated realPseudoEntropy_atInternalTimeOrigin
  (since := "2026-07-22")]
theorem realPseudoEntropy_noInternalTime (nonHermitian : Prop) (re : ℝ) :
    AtInternalTimeOrigin (realPseudoEntropy nonHermitian re) :=
  realPseudoEntropy_atInternalTimeOrigin nonHermitian re

end TransitionState

end ConeGauge
end LeanPlayground

/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DecoratedTessellation.Syndrome
import LeanPlayground.ConeGauge.Entropy.Reality

/-!
# Bridge from decorated tessellations to ConeGauge

A split SU(2)/SU(3)-style observation does not by itself produce candidate
internal time.  The only bridge supplied here is an explicit contribution to a
nonzero imaginary part of pseudo entropy.
-/

namespace LeanPlayground
namespace DecoratedTessellation

universe u v w x y

open ConeGauge

/--
An explicit package saying that a surviving SU(3)-visible lift history
contributes to nonzero imaginary pseudo entropy for a particular transition.

The split witness is carried as a parameter, but the nonzero imaginary part is
still an explicit field.  This prevents a theorem from deriving internal time
from SU(3)-style distinguishability alone.
-/
structure LiftHistoryPseudoEntropyContribution
    {T : LeanPlayground.DecoratedTessellation.{u, v}}
    {pi2 : Observation.{u, v, w} T}
    {pi3 : Observation.{u, v, x} T}
    {s : LabelSequence T}
    (W : SplitSequenceWitness pi2 pi3 s)
    (τ : TransitionState) where
  historySurvives : Prop
  historySurvives_holds : historySurvives
  pseudoEntropyImaginaryNonzero : τ.pseudoEntropy.im ≠ 0

theorem hasNonzeroInternalTimeReading_of_liftHistoryContribution
    {T : LeanPlayground.DecoratedTessellation.{u, v}}
    {pi2 : Observation.{u, v, w} T}
    {pi3 : Observation.{u, v, x} T}
    {s : LabelSequence T}
    {W : SplitSequenceWitness pi2 pi3 s}
    {τ : TransitionState}
    (h : LiftHistoryPseudoEntropyContribution W τ) :
    HasNonzeroInternalTimeReading τ :=
  (hasNonzeroInternalTimeReading_iff_pseudoEntropy_im_ne_zero τ).mpr
    h.pseudoEntropyImaginaryNonzero

/--
Guardrail: even with a split SU(2)/SU(3)-style sequence witness, real pseudo
entropy still places the internal-time reading at its origin.
-/
theorem splitSequenceWitness_atInternalTimeOrigin_of_realPseudoEntropy
    {T : LeanPlayground.DecoratedTessellation.{u, v}}
    {pi2 : Observation.{u, v, w} T}
    {pi3 : Observation.{u, v, x} T}
    {s : LabelSequence T}
    (_W : SplitSequenceWitness pi2 pi3 s)
    {τ : TransitionState}
    (hreal : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  isRealPseudoEntropy_atInternalTimeOrigin hreal

/--
An explicit package saying that a syndrome-like readout survives into a
transition state as a nonzero imaginary pseudo-entropy contribution.

The syndrome readout is carried as context, but the nonzero imaginary part is
still an explicit field.  This prevents a theorem from deriving internal time
from syndrome-like distinguishability alone.
-/
structure SyndromePseudoEntropyContribution {Point : Type u} {Label : Type v}
    {Seen2 : Type w} {Seen3 : Type x} {Syndrome : Type y}
    {neighbors : Point → Finset Point} {label : Point → Label}
    {pi2 : Label → Seen2} {pi3 : Label → Seen3}
    (S : SyndromeReadoutProxy (Syndrome := Syndrome) neighbors label pi2 pi3)
    (τ : TransitionState) where
  syndromeSurvives : Prop
  syndromeSurvives_holds : syndromeSurvives
  pseudoEntropyImaginaryNonzero : τ.pseudoEntropy.im ≠ 0

theorem hasNonzeroInternalTimeReading_of_syndromePseudoEntropyContribution
    {Point : Type u} {Label : Type v}
    {Seen2 : Type w} {Seen3 : Type x} {Syndrome : Type y}
    {neighbors : Point → Finset Point} {label : Point → Label}
    {pi2 : Label → Seen2} {pi3 : Label → Seen3}
    {S : SyndromeReadoutProxy (Syndrome := Syndrome) neighbors label pi2 pi3}
    {τ : TransitionState}
    (h : SyndromePseudoEntropyContribution S τ) :
    HasNonzeroInternalTimeReading τ :=
  (hasNonzeroInternalTimeReading_iff_pseudoEntropy_im_ne_zero τ).mpr
    h.pseudoEntropyImaginaryNonzero

/--
Guardrail: a syndrome-like readout proxy alone does not override real pseudo
entropy, so the reading remains at the internal-time origin.
-/
theorem syndromeReadoutProxy_atInternalTimeOrigin_of_realPseudoEntropy
    {Point : Type u} {Label : Type v}
    {Seen2 : Type w} {Seen3 : Type x} {Syndrome : Type y}
    {neighbors : Point → Finset Point} {label : Point → Label}
    {pi2 : Label → Seen2} {pi3 : Label → Seen3}
    (_S : SyndromeReadoutProxy (Syndrome := Syndrome) neighbors label pi2 pi3)
    {τ : TransitionState}
    (hreal : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  isRealPseudoEntropy_atInternalTimeOrigin hreal

/--
Guardrail: even a shortest-candidate syndrome-like readout proxy does not
override the real pseudo-entropy internal-time-origin result.
-/
theorem shortestSyndromeReadoutProxy_atInternalTimeOrigin_of_realPseudoEntropy
    {Point : Type u} {Label : Type v}
    {Seen2 : Type w} {Seen3 : Type x} {Syndrome : Type y}
    {neighbors : Point → Finset Point} {label : Point → Label}
    {pi2 : Label → Seen2} {pi3 : Label → Seen3}
    (_S : ShortestSyndromeReadoutProxy (Syndrome := Syndrome) neighbors label pi2 pi3)
    {τ : TransitionState}
    (hreal : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  isRealPseudoEntropy_atInternalTimeOrigin hreal

@[deprecated hasNonzeroInternalTimeReading_of_liftHistoryContribution
    (since := "2026-07-22")]
theorem hasInternalTime_of_liftHistoryContribution
    {T : LeanPlayground.DecoratedTessellation.{u, v}}
    {pi2 : Observation.{u, v, w} T}
    {pi3 : Observation.{u, v, x} T}
    {s : LabelSequence T}
    {W : SplitSequenceWitness pi2 pi3 s}
    {τ : TransitionState}
    (h : LiftHistoryPseudoEntropyContribution W τ) :
    HasNonzeroInternalTimeReading τ :=
  hasNonzeroInternalTimeReading_of_liftHistoryContribution h

@[deprecated splitSequenceWitness_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem splitSequenceWitness_noInternalTime_of_realPseudoEntropy
    {T : LeanPlayground.DecoratedTessellation.{u, v}}
    {pi2 : Observation.{u, v, w} T}
    {pi3 : Observation.{u, v, x} T}
    {s : LabelSequence T}
    (W : SplitSequenceWitness pi2 pi3 s)
    {τ : TransitionState}
    (hreal : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  splitSequenceWitness_atInternalTimeOrigin_of_realPseudoEntropy W hreal

@[deprecated hasNonzeroInternalTimeReading_of_syndromePseudoEntropyContribution
    (since := "2026-07-22")]
theorem hasInternalTime_of_syndromePseudoEntropyContribution
    {Point : Type u} {Label : Type v}
    {Seen2 : Type w} {Seen3 : Type x} {Syndrome : Type y}
    {neighbors : Point → Finset Point} {label : Point → Label}
    {pi2 : Label → Seen2} {pi3 : Label → Seen3}
    {S : SyndromeReadoutProxy (Syndrome := Syndrome) neighbors label pi2 pi3}
    {τ : TransitionState}
    (h : SyndromePseudoEntropyContribution S τ) :
    HasNonzeroInternalTimeReading τ :=
  hasNonzeroInternalTimeReading_of_syndromePseudoEntropyContribution h

@[deprecated syndromeReadoutProxy_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem syndromeReadoutProxy_noInternalTime_of_realPseudoEntropy
    {Point : Type u} {Label : Type v}
    {Seen2 : Type w} {Seen3 : Type x} {Syndrome : Type y}
    {neighbors : Point → Finset Point} {label : Point → Label}
    {pi2 : Label → Seen2} {pi3 : Label → Seen3}
    (S : SyndromeReadoutProxy (Syndrome := Syndrome) neighbors label pi2 pi3)
    {τ : TransitionState}
    (hreal : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  syndromeReadoutProxy_atInternalTimeOrigin_of_realPseudoEntropy S hreal

@[deprecated shortestSyndromeReadoutProxy_atInternalTimeOrigin_of_realPseudoEntropy
    (since := "2026-07-22")]
theorem shortestSyndromeReadoutProxy_noInternalTime_of_realPseudoEntropy
    {Point : Type u} {Label : Type v}
    {Seen2 : Type w} {Seen3 : Type x} {Syndrome : Type y}
    {neighbors : Point → Finset Point} {label : Point → Label}
    {pi2 : Label → Seen2} {pi3 : Label → Seen3}
    (S : ShortestSyndromeReadoutProxy (Syndrome := Syndrome) neighbors label pi2 pi3)
    {τ : TransitionState}
    (hreal : IsRealPseudoEntropy τ) :
    AtInternalTimeOrigin τ :=
  shortestSyndromeReadoutProxy_atInternalTimeOrigin_of_realPseudoEntropy S hreal

end DecoratedTessellation
end LeanPlayground

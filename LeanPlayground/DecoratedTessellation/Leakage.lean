/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DecoratedTessellation.PathSwitch

/-!
# Hidden-history leakage proxies

This module treats leakage as an observational proxy: a path-history difference
that is collapsed by an SU(2)-like observation but remains visible to an
SU(3)-like readout.  It does not define entanglement, physical leakage, or
internal time.
-/

namespace LeanPlayground
namespace DecoratedTessellation

universe u v w x y

/-- A hidden history difference packaged from an SU-like path switch. -/
structure HiddenHistoryDifference {Point : Type u} {Label : Type v}
    {Seen2 : Type w} {Seen3 : Type x}
    (neighbors : Point → Finset Point) (label : Point → Label)
    (pi2 : Label → Seen2) (pi3 : Label → Seen3) where
  switch : SUObservedPathSwitchWitness neighbors label pi2 pi3

/-- A hidden history difference occurring between shortest path candidates. -/
structure ShortestHiddenHistoryDifference {Point : Type u} {Label : Type v}
    {Seen2 : Type w} {Seen3 : Type x}
    (neighbors : Point → Finset Point) (label : Point → Label)
    (pi2 : Label → Seen2) (pi3 : Label → Seen3) where
  switch : ShortestSUObservedPathSwitchWitness neighbors label pi2 pi3

/--
A leakage proxy: an SU(3)-visible history difference together with an explicit
readout that separates the two histories.
-/
structure LeakageProxy {Point : Type u} {Label : Type v}
    {Seen2 : Type w} {Seen3 : Type x} {Observable : Type y}
    (neighbors : Point → Finset Point) (label : Point → Label)
    (pi2 : Label → Seen2) (pi3 : Label → Seen3) where
  hidden : HiddenHistoryDifference neighbors label pi2 pi3
  readout : List Seen3 → Observable
  readoutDifferent :
    readout (ObservedPathHistory label pi3 hidden.switch.pathA) ≠
      readout (ObservedPathHistory label pi3 hidden.switch.pathB)

/-- A leakage proxy whose hidden difference occurs between shortest candidates. -/
structure ShortestLeakageProxy {Point : Type u} {Label : Type v}
    {Seen2 : Type w} {Seen3 : Type x} {Observable : Type y}
    (neighbors : Point → Finset Point) (label : Point → Label)
    (pi2 : Label → Seen2) (pi3 : Label → Seen3) where
  hidden : ShortestHiddenHistoryDifference neighbors label pi2 pi3
  readout : List Seen3 → Observable
  readoutDifferent :
    readout (ObservedPathHistory label pi3 hidden.switch.switch.pathA) ≠
      readout (ObservedPathHistory label pi3 hidden.switch.switch.pathB)

end DecoratedTessellation
end LeanPlayground

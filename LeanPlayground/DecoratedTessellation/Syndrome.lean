/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DecoratedTessellation.Leakage

/-!
# Syndrome-like readout proxies

This module repackages hidden-history leakage proxies as syndrome-like
readouts.  The readout is still only an observational proxy: it does not define
a QEC code, decoder, physical leakage, entanglement, or internal time.
-/

namespace LeanPlayground
namespace DecoratedTessellation

universe u v w x y

/--
A syndrome-like readout: an SU(3)-visible history difference together with an
external diagnostic readout that separates the two histories.
-/
structure SyndromeReadoutProxy {Point : Type u} {Label : Type v}
    {Seen2 : Type w} {Seen3 : Type x} {Syndrome : Type y}
    (neighbors : Point → Finset Point) (label : Point → Label)
    (pi2 : Label → Seen2) (pi3 : Label → Seen3) where
  hidden : HiddenHistoryDifference neighbors label pi2 pi3
  syndromeReadout : List Seen3 → Syndrome
  syndromeDifferent :
    syndromeReadout (ObservedPathHistory label pi3 hidden.switch.pathA) ≠
      syndromeReadout (ObservedPathHistory label pi3 hidden.switch.pathB)

namespace SyndromeReadoutProxy

/-- Interpret an existing leakage proxy as a syndrome-like readout proxy. -/
def ofLeakageProxy {Point : Type u} {Label : Type v}
    {Seen2 : Type w} {Seen3 : Type x} {Syndrome : Type y}
    {neighbors : Point → Finset Point} {label : Point → Label}
    {pi2 : Label → Seen2} {pi3 : Label → Seen3}
    (L : LeakageProxy (Observable := Syndrome) neighbors label pi2 pi3) :
    SyndromeReadoutProxy (Syndrome := Syndrome) neighbors label pi2 pi3 where
  hidden := L.hidden
  syndromeReadout := L.readout
  syndromeDifferent := L.readoutDifferent

end SyndromeReadoutProxy

/-- A syndrome-like readout whose hidden difference occurs between shortest candidates. -/
structure ShortestSyndromeReadoutProxy {Point : Type u} {Label : Type v}
    {Seen2 : Type w} {Seen3 : Type x} {Syndrome : Type y}
    (neighbors : Point → Finset Point) (label : Point → Label)
    (pi2 : Label → Seen2) (pi3 : Label → Seen3) where
  hidden : ShortestHiddenHistoryDifference neighbors label pi2 pi3
  syndromeReadout : List Seen3 → Syndrome
  syndromeDifferent :
    syndromeReadout (ObservedPathHistory label pi3 hidden.switch.switch.pathA) ≠
      syndromeReadout (ObservedPathHistory label pi3 hidden.switch.switch.pathB)

namespace ShortestSyndromeReadoutProxy

/-- Interpret an existing shortest leakage proxy as a shortest syndrome-like readout proxy. -/
def ofLeakageProxy {Point : Type u} {Label : Type v}
    {Seen2 : Type w} {Seen3 : Type x} {Syndrome : Type y}
    {neighbors : Point → Finset Point} {label : Point → Label}
    {pi2 : Label → Seen2} {pi3 : Label → Seen3}
    (L : ShortestLeakageProxy (Observable := Syndrome) neighbors label pi2 pi3) :
    ShortestSyndromeReadoutProxy (Syndrome := Syndrome) neighbors label pi2 pi3 where
  hidden := L.hidden
  syndromeReadout := L.readout
  syndromeDifferent := L.readoutDifferent

/-- Forget the shortest-path evidence and keep the underlying syndrome-like readout. -/
def toSyndromeReadoutProxy {Point : Type u} {Label : Type v}
    {Seen2 : Type w} {Seen3 : Type x} {Syndrome : Type y}
    {neighbors : Point → Finset Point} {label : Point → Label}
    {pi2 : Label → Seen2} {pi3 : Label → Seen3}
    (S : ShortestSyndromeReadoutProxy (Syndrome := Syndrome) neighbors label pi2 pi3) :
    SyndromeReadoutProxy (Syndrome := Syndrome) neighbors label pi2 pi3 where
  hidden := {
    switch := S.hidden.switch.switch
  }
  syndromeReadout := S.syndromeReadout
  syndromeDifferent := S.syndromeDifferent

end ShortestSyndromeReadoutProxy

end DecoratedTessellation
end LeanPlayground
